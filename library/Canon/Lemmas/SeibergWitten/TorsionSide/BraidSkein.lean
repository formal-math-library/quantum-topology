import Canon.Alexander.ConwayPolynomial
import Canon.Lemmas.SeibergWitten.TorsionSide.Uniqueness.Skein
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries

/-!
# Exteriors of closed braids and the Conway polynomial

A valuation on exteriors of closed braids, normalised by a sign and a half-integral translation
for each braid, is a Markov invariant.  When the normalisation is coherent with the signs and the
translations of the crossings it satisfies Conway's skein relation in the Laurent series in
`T = t^{1/2}`, with `z = T - T⁻¹`.  So it is its value on the unknot times the Conway polynomial:
the torsion of the exterior, without computing any torsion.

* `SeibergWitten.TorsionSide.BraidExteriors`: the exteriors with their normalisation.
* `SeibergWitten.TorsionSide.BraidExteriors.normalized_eq_mul_conwayPolynomial`: the result.
-/

open GroupRing Braid Braid.BraidGroup

noncomputable section

namespace Burau

/-- A Markov invariant with values in a domain which satisfies a skein relation is its value on
the unknot times the Conway polynomial at the coefficient of the relation. -/
theorem eq_mul_aeval_conwayPolynomial {R : Type*} [CommRing R] [IsDomain R] [Algebra ℤ R] {z : R}
    (hz : z ≠ 0)
    {F : (Σ n, BraidGroup n) → R} (hM : ∀ x y, MarkovEquiv x y → F x = F y)
    (hS : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      F ⟨n, α * σ i * γ⟩ - F ⟨n, α * (σ i)⁻¹ * γ⟩ = z * F ⟨n, α * γ⟩)
    (n : ℕ) (β : BraidGroup (n + 1)) :
    F ⟨n + 1, β⟩ = F ⟨1, 1⟩ * Polynomial.aeval z (conwayPolynomial β) := by
  obtain ⟨hCM, hC1, hCS⟩ := existsUnique_conwaySkein.choose_spec.1
  set C : (Σ n, BraidGroup n) → Polynomial ℤ :=
    extendByZero fun n [NeZero n] β => conwayPolynomial β
  have hC : C ⟨n + 1, β⟩ = conwayPolynomial β := extendByZero_mk _ _ _
  rw [← hC]
  refine eq_of_skein_of_markovEquiv (G := fun x => F ⟨1, 1⟩ * Polynomial.aeval z (C x)) hz hM
    (fun x y h => ?_) hS (fun n α γ i => ?_) ?_ n β
  · exact congrArg (fun c => F ⟨1, 1⟩ * Polynomial.aeval z c) (extendByZero_markovEquiv hCM x y h)
  · show F ⟨1, 1⟩ * _ - F ⟨1, 1⟩ * _ = _
    rw [← mul_sub, ← map_sub,
      show C ⟨n, α * σ i * γ⟩ - C ⟨n, α * (σ i)⁻¹ * γ⟩ = Polynomial.X * C ⟨n, α * γ⟩ from
        extendByZero_skein hCS n α γ i,
      map_mul, Polynomial.aeval_X]
    ring
  · have h1 : C ⟨1, 1⟩ = 1 := (extendByZero_mk _ _ _).trans hC1
    rw [h1, map_one, mul_one]

end Burau

namespace GroupRing

/-- A polynomial in `t` read in `T = t^{1/2}`. -/
def doubleHom : AddMonoidAlgebra ℤ ℤ →ₐ[ℤ] LaurentSeries ℤ :=
  AddMonoidAlgebra.lift ℤ (LaurentSeries ℤ) ℤ
    { toFun := fun a => HahnSeries.single (2 * a.toAdd) 1
      map_one' := rfl
      map_mul' := fun a b => by rw [HahnSeries.single_mul_single, mul_one, toAdd_mul, mul_add] }

theorem doubleHom_single (a r : ℤ) :
    doubleHom (AddMonoidAlgebra.single a r) = HahnSeries.single (2 * a) r := by
  rw [doubleHom, AddMonoidAlgebra.lift_single, Algebra.smul_def, eq_intCast,
    ← HahnSeries.single_zero_intCast]
  simp [HahnSeries.single_mul_single]

open Classical in
/-- A series in `t` read in `T = t^{1/2}`; zero for a series which is not finite below. -/
def doubledSeries (f : ℤ → ℤ) : LaurentSeries ℤ :=
  if h : BddBelow (Function.support fun n : ℤ => if Even n then f (n / 2) else 0) then
    HahnSeries.ofSuppBddBelow _ h
  else 0

theorem coeff_doubledSeries {f : ℤ → ℤ} (hf : IsFiniteBelow (AddMonoidHom.id ℤ) f) (n : ℤ) :
    (doubledSeries f).coeff n = if Even n then f (n / 2) else 0 := by
  obtain ⟨B, hB⟩ := hf.exists_lower_bound
  have h : BddBelow (Function.support fun n : ℤ => if Even n then f (n / 2) else 0) := by
    refine ⟨2 * B, fun m hm => ?_⟩
    rw [Function.mem_support, ite_ne_right_iff] at hm
    have := hB _ hm.2
    simp only [AddMonoidHom.id_apply] at this
    omega
  rw [doubledSeries, dif_pos h, HahnSeries.coeff_ofSuppBddBelow]

/-- Reading in `T` carries the action of polynomials to multiplication. -/
theorem doubledSeries_seriesAction {f : ℤ → ℤ} (hf : IsFiniteBelow (AddMonoidHom.id ℤ) f)
    (x : AddMonoidAlgebra ℤ ℤ) :
    doubledSeries (seriesAction x f) = doubleHom x * doubledSeries f := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero, LinearMap.zero_apply, zero_mul]
    ext n
    rw [coeff_doubledSeries (isFiniteBelow_zero _)]
    simp
  | add x y hx hy =>
    rw [map_add doubleHom, add_mul, ← hx, ← hy]
    ext n
    rw [HahnSeries.coeff_add, coeff_doubledSeries (hf.seriesAction _),
      coeff_doubledSeries (hf.seriesAction _), coeff_doubledSeries (hf.seriesAction _)]
    split_ifs <;> simp
  | single a r =>
    ext n
    rw [coeff_doubledSeries (hf.seriesAction _), doubleHom_single, HahnSeries.coeff_single_mul,
      coeff_doubledSeries hf]
    by_cases h : Even n
    · rw [if_pos h, if_pos (h.sub (even_two_mul a)), seriesAction_single]
      congr 2
      omega
    · rw [if_neg h, if_neg, mul_zero]
      exact fun h' => h (by simpa using h'.add (even_two_mul a))

/-- Reading in `T` is injective on series finite below. -/
theorem eq_of_doubledSeries_eq {f g : ℤ → ℤ} (hf : IsFiniteBelow (AddMonoidHom.id ℤ) f)
    (hg : IsFiniteBelow (AddMonoidHom.id ℤ) g) (h : doubledSeries f = doubledSeries g) : f = g :=
  funext fun n => by
    simpa [coeff_doubledSeries hf, coeff_doubledSeries hg] using
      congrArg (fun s : LaurentSeries ℤ => s.coeff (2 * n)) h

end GroupRing

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- The exteriors of closed braids in a torus system, each with a sign and a centre which make
the values of `J` a Markov invariant which satisfies Conway's relation. -/
structure BraidExteriors (J : Valuation 𝒯) where
  /-- The exterior of the closure. -/
  piece : (Σ n, BraidGroup n) → 𝒯.Piece
  /-- The class which is one on every meridian. -/
  cls : ∀ x, 𝒯.H (piece x) →+ ℤ
  isAdmissible : ∀ x, 𝒯.IsAdmissible (piece x) (cls x)
  /-- The sign of the normalisation. -/
  sign : (Σ n, BraidGroup n) → ℤˣ
  /-- The centre of the normalisation, as an exponent of `T = t^{1/2}`. -/
  centre : (Σ n, BraidGroup n) → ℤ
  markov : ∀ x y, MarkovEquiv x y →
    HahnSeries.single (centre x) (sign x : ℤ) * doubledSeries (J.valueAlong (piece x) (cls x)) =
      HahnSeries.single (centre y) (sign y : ℤ) * doubledSeries (J.valueAlong (piece y) (cls y))
  /-- At each crossing the normalised values satisfy Conway's relation. -/
  skein : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
    HahnSeries.single (centre ⟨n, α * σ i * γ⟩) (sign ⟨n, α * σ i * γ⟩ : ℤ) *
          doubledSeries (J.valueAlong (piece ⟨n, α * σ i * γ⟩) (cls ⟨n, α * σ i * γ⟩)) -
        HahnSeries.single (centre ⟨n, α * (σ i)⁻¹ * γ⟩) (sign ⟨n, α * (σ i)⁻¹ * γ⟩ : ℤ) *
          doubledSeries
            (J.valueAlong (piece ⟨n, α * (σ i)⁻¹ * γ⟩) (cls ⟨n, α * (σ i)⁻¹ * γ⟩)) =
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
        (HahnSeries.single (centre ⟨n, α * γ⟩) (sign ⟨n, α * γ⟩ : ℤ) *
          doubledSeries (J.valueAlong (piece ⟨n, α * γ⟩) (cls ⟨n, α * γ⟩)))

/-- **The skein relation of normalised values**: at a crossing whose units are coherent with the
signs and centres of the three pieces up to one sign `κ`, the normalised values satisfy Conway's
relation up to `κ`. -/
theorem Valuation.Crossing.skein_normalized {J : Valuation 𝒯} {D : Type*} {piece : D → 𝒯.Piece}
    {cls : ∀ d, 𝒯.H (piece d) →+ ℤ} {d d' d₀ : D} (C : Valuation.Crossing piece cls d d' d₀)
    (hadm : ∀ x, 𝒯.IsAdmissible (piece x) (cls x)) {k b : ℤ} {ε κ s s' s₀ : ℤˣ} {c c' c₀ : ℤ}
    (hk : k ≠ 0) (hold : cls d (𝒯.core C.fillOld) = k) (hnew : cls d' (𝒯.core C.fillNew) = k)
    (hsmooth : C.summedCls (𝒯.core C.fillSmooth) = k)
    (hband : J.valueAlong C.band (C.summedCls.comp (𝒯.incl₂ C.gluing)) =
      ⇑(AddMonoidAlgebra.single b (ε : ℤ) *
        (AddMonoidAlgebra.single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hs' : C.newSign * s' = C.oldSign * s)
    (hs₀ : C.q * ((C.smoothSign * ε * s₀ : ℤˣ) : ℤ) = (κ * (C.oldSign * s) : ℤˣ))
    (hc' : 2 * C.newShift - c' = 2 * C.oldShift - c)
    (hc₀ : 2 * (C.smoothShift + b) - c₀ + 1 = 2 * C.oldShift - c) :
    HahnSeries.single c (s : ℤ) * doubledSeries (J.valueAlong (piece d) (cls d)) -
        HahnSeries.single c' (s' : ℤ) * doubledSeries (J.valueAlong (piece d') (cls d')) =
      HahnSeries.single 0 (κ : ℤ) * (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
        (HahnSeries.single c₀ (s₀ : ℤ) *
          doubledSeries (J.valueAlong (piece d₀) (cls d₀))) := by
  have hJ : ∀ x, IsFiniteBelow (AddMonoidHom.id ℤ) (J.valueAlong (piece x) (cls x)) :=
    fun x => J.isFiniteBelow_valueAlong (hadm x)
  have h := congrArg doubledSeries (C.skein hk hold hnew hsmooth hband)
  rw [← LinearMap.smul_apply, ← map_zsmul] at h
  have hsub : ∀ {f g : ℤ → ℤ}, IsFiniteBelow (AddMonoidHom.id ℤ) f →
      IsFiniteBelow (AddMonoidHom.id ℤ) g →
      doubledSeries (f - g) = doubledSeries f - doubledSeries g := fun hf hg => by
    ext m
    rw [HahnSeries.coeff_sub, coeff_doubledSeries (hf.sub hg), coeff_doubledSeries hf,
      coeff_doubledSeries hg]
    split_ifs <;> simp
  rw [hsub ((hJ _).seriesAction _) ((hJ _).seriesAction _), doubledSeries_seriesAction (hJ _),
    doubledSeries_seriesAction (hJ _), doubledSeries_seriesAction (hJ _)] at h
  simp only [map_mul, map_sub, map_one, map_intCast, doubleHom_single, mul_one,
    zsmul_eq_mul, ← HahnSeries.single_zero_intCast, Int.cast_id] at h
  set w : ℤˣ := C.oldSign * s
  set m : ℤ := 2 * C.oldShift - c
  have hp : HahnSeries.single (2 * C.oldShift) (C.oldSign : ℤ) =
      HahnSeries.single m (w : ℤ) *
        HahnSeries.single (c) (s : ℤ) := by
    rw [HahnSeries.single_mul_single, ← Units.val_mul, mul_assoc C.oldSign, Int.units_mul_self,
      mul_one]
    rw [show m + c = 2 * C.oldShift by ring]
  have hm : HahnSeries.single (2 * C.newShift) (C.newSign : ℤ) =
      HahnSeries.single m (w : ℤ) *
        HahnSeries.single (c') (s' : ℤ) := by
    rw [← hs', HahnSeries.single_mul_single, ← Units.val_mul, mul_assoc C.newSign,
      Int.units_mul_self, mul_one]
    rw [show m + c' = 2 * C.newShift by omega]
  have hz : HahnSeries.single 0 C.q *
      (HahnSeries.single (2 * (C.smoothShift + b)) ((C.smoothSign * ε : ℤˣ) : ℤ) *
        (HahnSeries.single 2 1 - 1)) =
      HahnSeries.single m (w : ℤ) * (HahnSeries.single 0 (κ : ℤ) *
        (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
          HahnSeries.single c₀ (s₀ : ℤ)) := by
    have e : (1 : LaurentSeries ℤ) = HahnSeries.single 0 1 := rfl
    have hq : C.q * ((C.smoothSign * ε : ℤˣ) : ℤ) = (w : ℤ) * ((κ : ℤ) * s₀) := by
      rw [← mul_assoc, mul_comm (w : ℤ), ← Units.val_mul κ, ← hs₀, mul_assoc C.q, ← Units.val_mul,
        mul_assoc (C.smoothSign * ε), Int.units_mul_self, mul_one]
    rw [e]
    simp only [mul_sub, sub_mul, HahnSeries.single_mul_single, mul_one, hq]
    rw [show m + (0 + 1 + c₀) = 0 + (2 * (C.smoothShift + b) + 2) by omega,
      show m + (0 + -1 + c₀) = 0 + (2 * (C.smoothShift + b) + 0) by omega]
  rw [hp, hm, hz] at h
  have hne : HahnSeries.single m (w : ℤ) ≠ 0 := HahnSeries.single_ne_zero w.ne_zero
  refine mul_left_cancel₀ hne ?_
  linear_combination -h

namespace BraidExteriors

variable {J : Valuation 𝒯} (B : BraidExteriors J)

/-- The normalised value at the exterior of a closed braid. -/
def normalized (x : Σ n, BraidGroup n) : LaurentSeries ℤ :=
  HahnSeries.single (B.centre x) (B.sign x : ℤ) *
    doubledSeries (J.valueAlong (B.piece x) (B.cls x))

/-- The normalised values satisfy Conway's skein relation. -/
theorem normalized_skein (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)) :
    B.normalized ⟨n, α * σ i * γ⟩ - B.normalized ⟨n, α * (σ i)⁻¹ * γ⟩ =
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) * B.normalized ⟨n, α * γ⟩ :=
  B.skein n α γ i

/-- **The values on exteriors of closed braids are the Conway polynomial.** -/
theorem normalized_eq_mul_conwayPolynomial (n : ℕ) (β : BraidGroup (n + 1)) :
    B.normalized ⟨n + 1, β⟩ = B.normalized ⟨1, 1⟩ *
      Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
        (Burau.conwayPolynomial β) := by
  refine Burau.eq_mul_aeval_conwayPolynomial (fun h => ?_) B.markov B.normalized_skein n β
  simpa using congrArg (fun s : LaurentSeries ℤ => s.coeff 1) h

end BraidExteriors

end SeibergWitten.TorsionSide
