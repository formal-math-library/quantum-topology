/-
Tests for the symmetric algebra of a module.
-/
import Canon.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Tests for `TensorAlgebra.SymmetricAlgebra`

Here `π = SymmetricAlgebra.algHom k g : T(g) → S(g)` is the projection and
`SymmetricAlgebra.ι k g : g → S(g)` is the inclusion of `g` in `T(g)` followed by the projection
(`algHom_ι`).

* The quotient: the projection is onto (`algHom_surjective`), and an element of `T(g)` goes to
  `0` exactly when it lies in the smallest two-sided ideal containing the commutators
  `x ⊗ y - y ⊗ x` with `x`, `y` in `g` (`algHom_eq_zero_iff`). This is the source's definition
  of `S(g)` as `T(g)/I`.
* Properties: `S(g)` is commutative (`mul_comm_symmetricAlgebra`); a linear map from `g` to a
  commutative algebra extends to exactly one homomorphism of algebras from `S(g)`
  (`existsUnique_algHom`); `g` is a submodule of `S(g)` (`ι_injective`).
* The symmetric powers: `symmetricPower k g n` is the image `Sⁿ(g)` of `g^{⊗n}`. It is the
  `n`-th power of the submodule `g` of `S(g)` (`symmetricPower_eq`); `S⁰(g)` is the scalars
  (`symmetricPower_zero`), `S¹(g)` is `g` (`symmetricPower_one`), products add degrees
  (`mul_mem_symmetricPower`), and `S(g)` is the direct sum of the `Sⁿ(g)`
  (`isInternal_symmetricPower`).
* Examples and values: for a free module the symmetric algebra is the polynomial algebra on a
  basis (`exists_algEquiv_mvPolynomial`); for the plane `ℚ²` it is `ℚ[x₀, x₁]`
  (`exists_algEquiv_plane`), and for the line `ℚ` its `n`-th symmetric power is the line spanned
  by `xⁿ`, which is not `0` (`symmetricPower_line`, `ι_one_pow_ne_zero`).
* Things that fail: the projection from `T(ℚ²)` is not injective, the commutator of the two basis
  vectors being a non-zero element that goes to `0` (`not_injective_algHom`), so `S(g)` is not
  `T(g)`; over a field the square of a non-zero element of `g` is not `0` in `S(g)`
  (`ι_mul_self_ne_zero`), as it would be in the exterior algebra.
-/

namespace TensorAlgebra.SymmetricAlgebraSanity

open scoped DirectSum
open Polynomial

variable (k : Type*) [CommRing k] (g : Type*) [AddCommGroup g] [Module k g]

/-- The map `g → S(g)` is the inclusion of `g` in `T(g)` followed by the projection. -/
theorem algHom_ι (x : g) :
    (SymmetricAlgebra.algHom k g (ι k x) : SymmetricAlgebra k g) = SymmetricAlgebra.ι k g x :=
  rfl

/-- The set of the commutators `x ⊗ y - y ⊗ x` in `T(g)` of the elements `x`, `y` of `g`. -/
def commutators : Set (TensorAlgebra k g) :=
  {c | ∃ x y : g, c = ι k x * ι k y - ι k y * ι k x}

/-- Every element of `S(g)` is the image of an element of `T(g)`. -/
theorem algHom_surjective (s : SymmetricAlgebra k g) :
    ∃ a : TensorAlgebra k g, SymmetricAlgebra.algHom k g a = s :=
  SymmetricAlgebra.algHom_surjective k g s

/-- The congruence on `T(g)` whose quotient is `S(g)` is that of the smallest two-sided ideal
containing the commutators. -/
theorem symRingCon_eq :
    symRingCon k g = (TwoSidedIdeal.span (commutators k g)).ringCon := by
  apply le_antisymm
  · change ringConGen _ ≤ _
    rw [RingCon.ringConGen_le]
    rintro _ _ ⟨x, y⟩
    rw [TwoSidedIdeal.rel_iff]
    exact TwoSidedIdeal.subset_span ⟨x, y, rfl⟩
  · have h : TwoSidedIdeal.span (commutators k g) ≤ TwoSidedIdeal.ofRingCon (symRingCon k g) := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨x, y, rfl⟩
      change symRingCon k g _ 0
      have h1 : symRingCon k g (ι k x * ι k y) (ι k y * ι k x) :=
        RingCon.le_ringConGen (r := SymRel k g) _ _ (SymRel.mul_comm x y)
      simpa using (symRingCon k g).sub h1 ((symRingCon k g).refl (ι k y * ι k x))
    exact TwoSidedIdeal.ringCon_le_iff.mp h

/-- The kernel of the projection `T(g) → S(g)` is the smallest two-sided ideal of `T(g)` that
contains the commutators `x ⊗ y - y ⊗ x` of the elements of `g`: so `S(g) = T(g)/I`. -/
theorem algHom_eq_zero_iff (a : TensorAlgebra k g) :
    (SymmetricAlgebra.algHom k g a : SymmetricAlgebra k g) = 0 ↔
      a ∈ TwoSidedIdeal.span (commutators k g) := by
  rw [TwoSidedIdeal.mem_iff, ← symRingCon_eq]
  exact RingCon.eq (symRingCon k g) (a := a) (b := 0)

/-- The algebra `S(g)` is commutative. -/
theorem mul_comm_symmetricAlgebra (s t : SymmetricAlgebra k g) : s * t = t * s :=
  mul_comm s t

/-- The universal property: a linear map from `g` to a commutative algebra `A` extends to exactly
one homomorphism of algebras `S(g) → A`. -/
theorem existsUnique_algHom {A : Type*} [CommRing A] [Algebra k A] (f : g →ₗ[k] A) :
    ∃! F : SymmetricAlgebra k g →ₐ[k] A, ∀ x, F (SymmetricAlgebra.ι k g x) = f x := by
  refine ⟨SymmetricAlgebra.lift f, fun x => SymmetricAlgebra.lift_ι_apply f x, fun F hF => ?_⟩
  apply SymmetricAlgebra.algHom_ext
  ext x
  simpa using hF x

/-- The map `g → S(g)` is injective: `g` is a submodule of `S(g)`. -/
theorem ι_injective (x y : g)
    (h : (SymmetricAlgebra.ι k g x : SymmetricAlgebra k g) = SymmetricAlgebra.ι k g y) :
    x = y := by
  let _ : Module kᵐᵒᵖ g := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k g := ⟨fun r m => rfl⟩
  have h' := congrArg (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom k g)) h
  exact TrivSqZeroExt.inr_injective (by simpa using h')

/-- The `n`-th symmetric power `Sⁿ(g)`: the image in `S(g)` of the summand `g^{⊗n}` of `T(g)`,
which is the `n`-th power of the submodule `g` of `T(g)`. -/
def symmetricPower (n : ℕ) : Submodule k (SymmetricAlgebra k g) :=
  (LinearMap.range (ι k (M := g)) ^ n).map (SymmetricAlgebra.algHom k g).toLinearMap

/-- `Sⁿ(g)` is the `n`-th power of the submodule `g` of `S(g)`: the span of the products of `n`
elements of `g`. -/
theorem symmetricPower_eq (n : ℕ) :
    symmetricPower k g n = LinearMap.range (SymmetricAlgebra.ι k g) ^ n := by
  rw [symmetricPower, Submodule.map_pow, ← LinearMap.range_comp]
  rfl

/-- `S⁰(g)` consists of the scalars. -/
theorem symmetricPower_zero : symmetricPower k g 0 = 1 := by
  rw [symmetricPower_eq, pow_zero]

/-- `S¹(g)` is `g`. -/
theorem symmetricPower_one :
    symmetricPower k g 1 = LinearMap.range (SymmetricAlgebra.ι k g) := by
  rw [symmetricPower_eq, pow_one]

/-- The product of an element of `Sᵐ(g)` and an element of `Sⁿ(g)` lies in `Sᵐ⁺ⁿ(g)`. -/
theorem mul_mem_symmetricPower {m n : ℕ} {s t : SymmetricAlgebra k g}
    (hs : s ∈ symmetricPower k g m) (ht : t ∈ symmetricPower k g n) :
    s * t ∈ symmetricPower k g (m + n) := by
  rw [symmetricPower_eq] at *
  rw [pow_add]
  exact Submodule.mul_mem_mul hs ht

/-- The homomorphism of algebras `S(g) → S(g)[t]` that sends `x ∈ g` to `x t`. -/
noncomputable def scale : SymmetricAlgebra k g →ₐ[k] (SymmetricAlgebra k g)[X] :=
  SymmetricAlgebra.lift
    ((Polynomial.monomial 1 : SymmetricAlgebra k g →ₗ[SymmetricAlgebra k g] _).restrictScalars k ∘ₗ
      SymmetricAlgebra.ι k g)

/-- The homomorphism `scale` multiplies an element of `Sⁿ(g)` by `tⁿ`. -/
theorem scale_of_mem {n : ℕ} {s : SymmetricAlgebra k g} (hs : s ∈ symmetricPower k g n) :
    scale k g s = Polynomial.monomial n s := by
  rw [symmetricPower_eq] at hs
  induction hs using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.monomial_zero_left]
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, map_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨y, rfl⟩ := hm
    rw [map_mul, ih, scale, SymmetricAlgebra.lift_ι_apply]
    simp [Polynomial.monomial_mul_monomial, add_comm]

/-- The symmetric algebra is the direct sum of the symmetric powers: `S(g) = ⨁ₙ Sⁿ(g)`. -/
theorem isInternal_symmetricPower : DirectSum.IsInternal (symmetricPower k g) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext n
    have key : ∀ y : ⨁ n, symmetricPower k g n,
        (scale k g (DirectSum.coeAddMonoidHom (symmetricPower k g) y)).coeff n = y n := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i s =>
        rw [DirectSum.coeAddMonoidHom_of, scale_of_mem k g s.2, Polynomial.coeff_monomial]
        by_cases h : i = n
        · subst h; simp
        · simp [h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      | add a b ha hb => simp [map_add, ha, hb]
    have := key x
    rw [hx] at this
    simpa using this.symm
  · have hT : (⨆ n, LinearMap.range (ι k (M := g)) ^ n) = ⊤ :=
      (DirectSum.Decomposition.isInternal
        (fun n => LinearMap.range (ι k (M := g)) ^ n)).submodule_iSup_eq_top
    have hS : (⨆ n, symmetricPower k g n) = ⊤ := by
      simp only [symmetricPower]
      rw [← Submodule.map_iSup, hT, Submodule.map_top, LinearMap.range_eq_top]
      exact SymmetricAlgebra.algHom_surjective k g
    have hr := DirectSum.range_coeLinearMap (A := symmetricPower k g)
    rw [hS, LinearMap.range_eq_top] at hr
    exact hr

/-- For a free module with basis `b`, the symmetric algebra is the polynomial algebra on the
elements of the basis. -/
theorem exists_algEquiv_mvPolynomial {κ : Type*} (b : Module.Basis κ k g) :
    ∃ e : SymmetricAlgebra k g ≃ₐ[k] MvPolynomial κ k,
      ∀ i, e (SymmetricAlgebra.ι k g (b i)) = MvPolynomial.X i :=
  ⟨SymmetricAlgebra.equivMvPolynomial b, fun i => SymmetricAlgebra.equivMvPolynomial_ι_apply b i⟩

/-- The symmetric algebra of the plane `ℚ²` is the polynomial algebra `ℚ[x₀, x₁]`, the basis
vectors going to the variables. -/
theorem exists_algEquiv_plane :
    ∃ e : SymmetricAlgebra ℚ (Fin 2 → ℚ) ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ,
      ∀ i, e (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) = MvPolynomial.X i := by
  obtain ⟨e, he⟩ := exists_algEquiv_mvPolynomial ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2))
  exact ⟨e, fun i => by simpa using he i⟩

/-- The `n`-th symmetric power of the line `ℚ` is the line spanned by `xⁿ`, where `x` is the
image of `1`. -/
theorem symmetricPower_line (n : ℕ) :
    symmetricPower ℚ ℚ n = Submodule.span ℚ {SymmetricAlgebra.ι ℚ ℚ 1 ^ n} := by
  have h : LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) =
      Submodule.span ℚ {SymmetricAlgebra.ι ℚ ℚ 1} := by
    rw [← Set.image_singleton, ← Submodule.map_span, LinearMap.range_eq_map]
    congr 1
    exact (Ideal.span_singleton_one (α := ℚ)).symm
  rw [symmetricPower_eq, h, Submodule.span_pow, Set.singleton_pow]

/-- In the symmetric algebra of the line `ℚ` the powers `xⁿ` of the image `x` of `1` are not
`0`. -/
theorem ι_one_pow_ne_zero (n : ℕ) :
    (SymmetricAlgebra.ι ℚ ℚ 1 ^ n : SymmetricAlgebra ℚ ℚ) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_algEquiv_mvPolynomial ℚ ℚ (Module.Basis.singleton Unit ℚ)
  intro h
  have h' := congrArg e h
  rw [map_pow, map_zero] at h'
  have h1 : e (SymmetricAlgebra.ι ℚ ℚ 1) = MvPolynomial.X () := by simpa using he ()
  rw [h1] at h'
  exact pow_ne_zero n (MvPolynomial.X_ne_zero ()) h'

/-- Over a field the square of a non-zero element of `g` is not `0` in `S(g)`, as it would be in
the exterior algebra. -/
theorem ι_mul_self_ne_zero (K V : Type*) [Field K] [AddCommGroup V] [Module K V] {x : V}
    (hx : x ≠ 0) :
    (SymmetricAlgebra.ι K V x * SymmetricAlgebra.ι K V x : SymmetricAlgebra K V) ≠ 0 := by
  have h : SymmetricAlgebra.ι K V x ≠ 0 :=
    fun h => hx (ι_injective K V x 0 (h.trans (map_zero _).symm))
  exact mul_ne_zero h h

/-- The tensor algebra is bigger than the symmetric algebra: in `T(ℚ²)` the commutator of the two
basis vectors is not `0`, and the projection sends it to `0`. -/
theorem not_injective_algHom :
    ¬ Function.Injective
      (SymmetricAlgebra.algHom ℚ (Fin 2 → ℚ) :
        TensorAlgebra ℚ (Fin 2 → ℚ) → SymmetricAlgebra ℚ (Fin 2 → ℚ)) := by
  intro h
  have h0 : SymmetricAlgebra.algHom ℚ (Fin 2 → ℚ)
      (ι ℚ (Pi.single 0 1) * ι ℚ (Pi.single 1 1) - ι ℚ (Pi.single 1 1) * ι ℚ (Pi.single 0 1)) =
        SymmetricAlgebra.algHom ℚ (Fin 2 → ℚ) 0 := by
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self, map_zero]
  let f : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (LinearMap.proj 0).smulRight (Matrix.single 0 1 (1 : ℚ)) +
      (LinearMap.proj 1).smulRight (Matrix.single 1 0 (1 : ℚ))
  have h2 := congrArg (TensorAlgebra.lift ℚ f) (h h0)
  have h3 := congrFun (congrFun h2 0) 0
  simp [f] at h3

end TensorAlgebra.SymmetricAlgebraSanity
