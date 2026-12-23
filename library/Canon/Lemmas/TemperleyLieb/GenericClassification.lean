import Canon.Lemmas.Semisimple.Deformation
import Canon.Lemmas.TemperleyLieb.GenericSemisimple
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.QuantumInteger
import Canon.Lemmas.TemperleyLieb.TLBasic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Generic semisimplicity of the Temperley–Lieb algebra, with a polynomial condition

The Temperley–Lieb algebras `TL k[X] X n` with the diagram basis form a family over the ring of
polynomials in the loop value: change of coefficients `TemperleyLiebB.TL.mapCoeff` exhibits
`TL ℂ τ n` as the fibre at `τ` (`TemperleyLiebB.TL.isFibre`). At the loop value `2 + 2⁻¹` the
algebra is semisimple with the `n / 2 + 1` standard modules as its simple modules, by the generic
structure theorem of `Canon.Lemmas.TemperleyLieb.GenericSemisimple`. The deformation theorem of
`Canon.Lemmas.Semisimple.Deformation` then gives a nonzero polynomial off whose zeros the algebra
is semisimple with a centre of dimension `n / 2 + 1`, the number of partitions of `n` with at
most two parts (`TemperleyLiebB.card_partition_le_two`).

## Main result

* `TemperleyLiebB.exists_polynomial_classification`: for every `n` there is a nonzero polynomial
  `f` such that, for every `τ` with `f τ ≠ 0`, the algebra `TL ℂ τ n` is semisimple and has a
  complete list without repetition of simple modules indexed by the partitions of `n` with at
  most two parts.
-/

namespace TemperleyLiebB

open Module

section mapCoeff

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] (φ : R →+* S) {l m p : ℕ}

/-- Change of coefficients commutes with composition of combinations of diagrams. -/
theorem mapRange_compose (δ : R) (x : Diagram l m →₀ R) (y : Diagram m p →₀ R) :
    Finsupp.mapRange φ (map_zero φ) (compose δ x y) =
      compose (φ δ) (Finsupp.mapRange φ (map_zero φ) x) (Finsupp.mapRange φ (map_zero φ) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [Finsupp.mapRange_add, hx, hx']
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [Finsupp.mapRange_add, hy, hy']
    | single b s =>
      rw [compose_single_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
        Finsupp.mapRange_single, compose_single_single]
      simp

end mapCoeff

namespace TL

variable {R : Type} [CommRing R] {S : Type} [CommRing S] (φ : R →+* S) (δ : R) (n : ℕ)
  {τ : S} (hτ : φ δ = τ)

/-- Change of coefficients of the Temperley–Lieb algebra along a ring homomorphism that carries
the loop value `δ` to the loop value `τ`. -/
noncomputable def mapCoeff : TL R δ n →+* TL S τ n where
  toFun x := Finsupp.mapRange φ (map_zero φ) (show Diagram n n →₀ R from x)
  map_one' := by
    show Finsupp.mapRange φ (map_zero φ) (Finsupp.single (Diagram.id n) (1 : R)) =
      Finsupp.single (Diagram.id n) (1 : S)
    rw [Finsupp.mapRange_single, map_one]
  map_mul' x y := by
    have h := mapRange_compose φ δ (show Diagram n n →₀ R from y) (show Diagram n n →₀ R from x)
    rw [hτ] at h
    exact h
  map_zero' := Finsupp.mapRange_zero
  map_add' x y := Finsupp.mapRange_add (map_add φ) _ _

/-- `mapCoeff` is semilinear along the map of coefficients. -/
theorem mapCoeff_smul (r : R) (x : TL R δ n) :
    mapCoeff φ δ n hτ (r • x) = φ r • mapCoeff φ δ n hτ x := by
  show Finsupp.mapRange φ (map_zero φ) (r • (show Diagram n n →₀ R from x)) =
    φ r • Finsupp.mapRange φ (map_zero φ) (show Diagram n n →₀ R from x)
  ext D
  show φ (r * (show Diagram n n →₀ R from x) D) = φ r * φ ((show Diagram n n →₀ R from x) D)
  rw [map_mul]

/-- `mapCoeff` sends a diagram to the same diagram. -/
theorem mapCoeff_basis (D : Diagram n n) :
    mapCoeff φ δ n hτ (basis R δ n D) = basis S τ n D := by
  rw [basis_apply, basis_apply]
  show Finsupp.mapRange φ (map_zero φ) (Finsupp.single D (1 : R)) = Finsupp.single D (1 : S)
  rw [Finsupp.mapRange_single, map_one]

/-- The Temperley–Lieb algebra over a field with loop value `τ = φ δ` is the fibre at `φ` of the
Temperley–Lieb algebra over the ring of parameters with loop value `δ`. -/
theorem isFibre {F : Type} [Field F] (φ : R →+* F) {τ : F} (hτ : φ δ = τ) :
    RegularTrace.IsFibre (basis R δ n) φ (mapCoeff φ δ n hτ) (basis F τ n) :=
  ⟨mapCoeff_smul φ δ n hτ, mapCoeff_basis φ δ n hτ⟩

end TL

section count

/-- Removing the zeros does not change the supremum of a multiset of natural numbers. -/
theorem sup_filter_ne_zero (m : Multiset ℕ) : (m.filter (· ≠ 0)).sup = m.sup := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases ha : a = 0
    · simp [ha, ih]
    · simp [ha, ih]

/-- There are `n / 2 + 1` partitions of `n` with at most two parts. -/
theorem card_partition_le_two (n : ℕ) :
    Fintype.card {μ : Nat.Partition n // Multiset.card μ.parts ≤ 2} = n / 2 + 1 := by
  have hsum : ∀ p : Fin (n / 2 + 1), (({n - p.1, p.1} : Multiset ℕ)).sum = n := by
    intro p
    have := p.2
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  let f : Fin (n / 2 + 1) → {μ : Nat.Partition n // Multiset.card μ.parts ≤ 2} := fun p =>
    ⟨Nat.Partition.ofSums n {n - p.1, p.1} (hsum p), by
      show Multiset.card (Multiset.filter (· ≠ 0) ({n - p.1, p.1} : Multiset ℕ)) ≤ 2
      refine le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) ?_
      simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p p' h
      have h1 : (f p).1.parts.sup = (f p').1.parts.sup := by rw [h]
      simp only [f, Nat.Partition.ofSums, sup_filter_ne_zero, Multiset.insert_eq_cons,
        Multiset.sup_cons, Multiset.sup_singleton] at h1
      have := p.2
      have := p'.2
      apply Fin.ext
      omega
    · rintro ⟨μ, hμ⟩
      have hpos : ∀ a ∈ μ.parts, 0 < a := fun a ha => μ.parts_pos ha
      have hs := μ.parts_sum
      rcases Nat.lt_or_ge (Multiset.card μ.parts) 2 with h2 | h2
      · rcases Nat.lt_or_ge (Multiset.card μ.parts) 1 with h1 | h1
        · have h0 : μ.parts = 0 := Multiset.card_eq_zero.mp (by omega)
          rw [h0, Multiset.sum_zero] at hs
          refine ⟨⟨0, by omega⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
          simp only [f, Nat.Partition.ofSums, h0]
          subst hs
          rfl
        · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : Multiset.card μ.parts = 1)
          rw [ha, Multiset.sum_singleton] at hs
          have ha0 : 0 < a := hpos a (by rw [ha]; exact Multiset.mem_singleton_self a)
          refine ⟨⟨0, by omega⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
          simp only [f, Nat.Partition.ofSums, ha]
          subst hs
          rw [Nat.sub_zero, Multiset.insert_eq_cons, Multiset.filter_cons,
            Multiset.filter_singleton]
          simp [ha0.ne']
      · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (by omega : Multiset.card μ.parts = 2)
        rw [hab] at hs
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
        have ha0 : 0 < a := hpos a (by rw [hab]; simp)
        have hb0 : 0 < b := hpos b (by rw [hab]; simp)
        refine ⟨⟨min a b, by omega⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
        simp only [f, Nat.Partition.ofSums, hab]
        rcases le_total a b with h | h
        · have e1 : n - min a b = b := by rw [min_eq_left h]; omega
          rw [e1, min_eq_left h, Multiset.pair_comm]
          simp [ha0.ne', hb0.ne']
        · have e1 : n - min a b = a := by rw [min_eq_right h]; omega
          rw [e1, min_eq_right h]
          simp [ha0.ne', hb0.ne']
  rw [← Fintype.card_of_bijective hf, Fintype.card_fin]

end count

section generic

open Polynomial

/-- The loop value of the base point of the family: `q + q⁻¹` for `q = 2`. -/
noncomputable def baseLoop : ℂ := 2 + 2⁻¹

/-- At the loop value `2 + 2⁻¹` the Temperley–Lieb algebra on `n` strands is semisimple and the
standard modules `V_{n,p}`, `p ≤ n / 2`, are a complete list without repetition of its simple
modules. -/
theorem classification_baseLoop (n : ℕ) :
    IsSemisimpleRing (TL ℂ baseLoop n) ∧
      (∀ p : ℕ, p ≤ n / 2 → IsSimpleModule (TL ℂ baseLoop n) (StandardModule ℂ baseLoop n p)) ∧
      (∀ p p' : ℕ, p ≤ n / 2 → p' ≤ n / 2 →
        Nonempty (StandardModule ℂ baseLoop n p ≃ₗ[TL ℂ baseLoop n]
          StandardModule ℂ baseLoop n p') → p = p') ∧
      ∀ (S : Type) [AddCommGroup S] [Module (TL ℂ baseLoop n) S],
        IsSimpleModule (TL ℂ baseLoop n) S →
          ∃ p : ℕ, p ≤ n / 2 ∧ Nonempty (S ≃ₗ[TL ℂ baseLoop n] StandardModule ℂ baseLoop n p) := by
  have h2 : ∀ m : ℕ, 0 < m → ((2 : ℂ) ^ 2) ^ m ≠ 1 := by
    intro m hm h
    have h1 : ((4 ^ m : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast
      rw [← h]
      norm_num
    have h3 : 4 ^ m = 1 := Nat.cast_injective h1
    have h4 : 1 < 4 ^ m := Nat.one_lt_pow hm.ne' (by norm_num)
    omega
  have hS : ∀ j : ℕ, (Polynomial.Chebyshev.S ℂ j).eval baseLoop ≠ 0 :=
    QuantumInteger.eval_S_ne_zero (mul_inv_cancel₀ (two_ne_zero' ℂ)) h2
  have hΔ : ∀ t j : ℕ, j < t → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval baseLoop) :=
    fun _ j _ => (hS j).isUnit
  have hδ : baseLoop ≠ 0 := by
    have h := hS 1
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
  exact isSemisimpleRing_and_standardModule hδ (jonesWenzl ℂ baseLoop)
    (fun t => eps_jonesWenzl _ t)
    (fun t i hi => ⟨gen_mul_jonesWenzl (hΔ t) i hi, jonesWenzl_mul_gen (hΔ t) i hi⟩)
    jonesWenzl_zero jonesWenzl_one
    (fun t => ⟨_, eq_add_of_sub_eq (jonesWenzl_add_two t).symm⟩) n

instance (τ : ℂ) (n : ℕ) : Module.Finite ℂ (TL ℂ τ n) :=
  Module.Finite.of_basis (TL.basis ℂ τ n)

/-- The centre of the Temperley–Lieb algebra on `n` strands at the base point has dimension
`n / 2 + 1`. -/
theorem finrank_center_baseLoop (n : ℕ) :
    finrank ℂ (Subalgebra.center ℂ (TL ℂ baseLoop n)) = n / 2 + 1 := by
  obtain ⟨hss, hsimple, hne, hall⟩ := classification_baseLoop n
  have h := SimpleCount.card_eq_finrank_center ℂ (TL ℂ baseLoop n)
    (I := Fin (n / 2 + 1)) (fun i => StandardModule ℂ baseLoop n i.1)
    (fun i => hsimple i.1 (by have := i.2; omega))
    (fun i j hij => Fin.ext (hne i.1 j.1 (by have := i.2; omega) (by have := j.2; omega) hij))
    (fun M _ _ hM => by
      obtain ⟨p, hp, hiso⟩ := hall M hM
      exact ⟨⟨p, by omega⟩, hiso⟩)
  rw [← h, Fintype.card_fin]

/-- **Generic semisimplicity of the Temperley–Lieb algebra with a polynomial condition.** For
every `n` there is a nonzero polynomial `f` such that, for every loop value `τ` with `f τ ≠ 0`,
the Temperley–Lieb algebra on `n` strands over `ℂ` is semisimple and has a complete list without
repetition of simple modules indexed by the partitions of `n` with at most two parts. -/
theorem exists_polynomial_classification.{v} (n : ℕ) :
    ∃ f : ℂ[X], f ≠ 0 ∧
      ∀ τ : ℂ, f.eval τ ≠ 0 →
        IsSemisimpleRing (TL ℂ τ n) ∧
        ∃ V : {μ : Nat.Partition n // Multiset.card μ.parts ≤ 2} → ModuleCat.{0} (TL ℂ τ n),
          (∀ i, IsSimpleModule (TL ℂ τ n) (V i)) ∧
          (∀ i j, Nonempty (V i ≃ₗ[TL ℂ τ n] V j) → i = j) ∧
          ∀ (M : Type v) [AddCommGroup M] [Module (TL ℂ τ n) M],
            IsSimpleModule (TL ℂ τ n) M → ∃ i, Nonempty (M ≃ₗ[TL ℂ τ n] V i) := by
  have hX : ∀ τ : ℂ, ((aeval τ : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ) X = τ := fun τ => aeval_X τ
  obtain ⟨hss, -⟩ := classification_baseLoop n
  have key : ∀ τ : ℂ, IsSemisimpleRing (TL ℂ τ n) →
      ∃ f : ℂ[X], aeval τ f ≠ 0 ∧ ∀ σ : ℂ, aeval σ f ≠ 0 →
        IsSemisimpleRing (TL ℂ σ n) ∧
          finrank ℂ (Subalgebra.center ℂ (TL ℂ σ n)) =
            finrank ℂ (Subalgebra.center ℂ (TL ℂ τ n)) := by
    intro τ hτ
    obtain ⟨f, hf, hall⟩ := RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center
      (TL.basis ℂ[X] X n) (aeval τ) _ _
      (TL.isFibre (X : ℂ[X]) n ((aeval τ : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ) (hX τ))
    exact ⟨f, hf, fun σ hσ => hall (aeval σ) hσ (TL ℂ σ n) _ _
      (TL.isFibre (X : ℂ[X]) n ((aeval σ : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ) (hX σ))⟩
  obtain ⟨f, hf, hall⟩ := key baseLoop hss
  refine ⟨f, fun h0 => hf (by rw [h0, map_zero]), fun τ hτ => ?_⟩
  have hτ' : aeval τ f ≠ 0 := by rwa [coe_aeval_eq_eval]
  obtain ⟨hssτ, hrank⟩ := hall τ hτ'
  refine ⟨hssτ, ?_⟩
  exact SimpleCount.exists_simple_family ℂ (TL ℂ τ n)
    (by rw [hrank, finrank_center_baseLoop, card_partition_le_two])

end generic

end TemperleyLiebB
