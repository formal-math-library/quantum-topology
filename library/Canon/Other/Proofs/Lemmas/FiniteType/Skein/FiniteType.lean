import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.Diagram
import Canon.Other.Proofs.Lemmas.FiniteType.Skein.Divisibility
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Finite type invariants from skein invariants with values in power series

If switching a positive crossing changes a power series invariant by multiples of the variable,
then on a singular knot with `m` double points the alternating sum is divisible by the `m`-th
power of the variable. So the `n`-th coefficient is an invariant of order at most `n`.
-/

noncomputable section

open Finset PowerSeries

namespace Canon

variable {k A : Type*} [CommRing k] [AddCommGroup A]

/-- A product of signs is `-1` to the number of its negative factors. -/
lemma prod_units_eq_neg_one_pow {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) :
    ((∏ p, ε p : ℤˣ) : ℤ) = (-1) ^ (univ.filter fun p => ε p = -1).card := by
  rw [← prod_filter_mul_prod_filter_not univ fun p => ε p = -1,
    prod_congr rfl (g := fun _ => (-1 : ℤˣ)) fun p hp => (mem_filter.1 hp).2,
    prod_eq_one (s := univ.filter fun p => ¬ε p = -1) fun p hp =>
      (Int.units_eq_one_or _).resolve_right (mem_filter.1 hp).2]
  simp

open scoped Classical in
/-- The alternating sums of a power series invariant of knots over the switches of `m` positive
crossings of a planar code are divisible by the `m`-th power of the variable. -/
def IsSwitchDivisible (v : KnotType → k⟦X⟧) : Prop :=
  ∀ (D : LinkDiagram) (C : Finset (Fin D.numCrossings)) (x : Finset (Fin D.numCrossings) → k⟦X⟧),
    D.IsPlanar → (∀ c ∈ C, D.isPositive c = true) →
    (∀ T ∈ C.powerset, ∃ K : Knot, (D.switchSet T).Represents K.1 ∧ x T = v K.type) →
    X ^ C.card ∣ ∑ T ∈ C.powerset, (-1) ^ T.card * x T

open scoped Classical in
/-- The `n`-th coefficient of a switch-divisible power series invariant has order at most `n`. -/
theorem isVassiliev_coeff_of_switches (φ : k →+ A) (v : KnotType → k⟦X⟧)
    (h : IsSwitchDivisible v)
    (n : ℕ) : IsVassiliev n fun t => φ (coeff n (v t)) := by
  intro S hS K hK
  obtain ⟨D, c, hc, hplanar, hpos, hD⟩ := S.exists_diagram
  let sgn : Finset (Fin D.numCrossings) → S.doublePoints → ℤˣ :=
    fun T p => if c p ∈ T then -1 else 1
  let neg : (S.doublePoints → ℤˣ) → Finset (Fin D.numCrossings) :=
    fun ε => (univ.filter fun p => ε p = -1).image c
  have hneg : ∀ T ∈ (univ.image c).powerset, neg (sgn T) = T := fun T hT => by
    ext d
    simp only [neg, sgn, mem_image, mem_filter, mem_univ, true_and, ite_eq_left_iff]
    refine ⟨fun ⟨p, hp, e⟩ => ?_, fun hd => ?_⟩
    · by_contra hd
      rw [e] at hp
      exact absurd (hp hd) (by decide)
    · obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_powerset.1 hT hd)
      exact ⟨p, fun h => absurd hd h, rfl⟩
  have hsgn : ∀ ε, sgn (neg ε) = ε := fun ε => funext fun p => by
    simp only [sgn, neg, mem_image, mem_filter, mem_univ, true_and, hc.eq_iff, exists_eq_right]
    rcases Int.units_eq_one_or (ε p) with h | h <;> simp [h]
  have hdvd := h D (univ.image c) (fun T => v (K (sgn T))) hplanar (fun d hd => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hd
    exact hpos p) fun T hT => by
    obtain ⟨K', hK', hrep⟩ := hD _ _ (hK (sgn T))
    rw [show (univ.filter fun p => sgn T p = -1).image c = T from hneg T hT] at hrep
    exact ⟨K', hrep, congrArg v hK'.symm⟩
  rw [X_pow_dvd_iff] at hdvd
  have hlt : n < (univ.image c).card := by
    rw [card_image_of_injective _ hc, card_univ]
    simpa [SingularKnot.numDoublePoints] using hS
  have h0 := congrArg φ (hdvd n hlt)
  rw [map_zero, map_sum, map_sum] at h0
  refine Eq.trans ?_ h0
  refine sum_nbij' neg sgn (fun ε _ => mem_powerset.2 (image_subset_image (filter_subset _ _)))
    (fun T _ => mem_univ _) (fun ε _ => hsgn ε) hneg fun ε _ => ?_
  rw [hsgn, prod_units_eq_neg_one_pow, card_image_of_injective _ hc]
  generalize (univ.filter fun p => ε p = -1).card = m
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

/-- A power series invariant of knots is switch-divisible when its values obey a skein relation
with coefficients divisible by the variable. -/
theorem isSwitchDivisible_of_skein {α β z : k⟦X⟧} (hα : constantCoeff α = 0)
    (hβ : constantCoeff β = 0) (hz : constantCoeff z = 0) (V : LinkDiagram → k⟦X⟧ → Prop)
    (hsmooth : ∀ (D : LinkDiagram) (c : Fin D.numCrossings) (a : k⟦X⟧), V D a →
      ∃ a₀, V (D.smooth c) a₀)
    (hskein : ∀ (D : LinkDiagram) (c : Fin D.numCrossings) (a b a₀ : k⟦X⟧),
      D.isPositive c = true → V D a → V (D.switchCrossing c) b → V (D.smooth c) a₀ →
        a - b = α * a + β * b + z * a₀)
    (v : KnotType → k⟦X⟧) (hv : ∀ (K : Knot) (D : LinkDiagram), D.Represents K.1 → V D (v K.type)) :
    IsSwitchDivisible v := fun D C x _ hC hx => by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  exact LinkDiagram.alternatingSum_mem_pow _ (Ideal.mem_span_singleton.2 (X_dvd_iff.2 hα))
    (Ideal.mem_span_singleton.2 (X_dvd_iff.2 hβ)) (Ideal.mem_span_singleton.2 (X_dvd_iff.2 hz))
    V hsmooth hskein D C x hC fun T hT => by
      obtain ⟨K, hK, e⟩ := hx T hT
      exact e ▸ hv K _ hK

end Canon
