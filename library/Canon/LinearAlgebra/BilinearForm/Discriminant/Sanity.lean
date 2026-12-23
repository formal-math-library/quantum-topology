import Canon.LinearAlgebra.BilinearForm.Discriminant
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Trace.Basic

namespace Given_630e11de

namespace GivenExample

def target : Prop :=
    ∃ (k : Type)
      (V : Type)
      (inst2 : Field.{0} k)
      (inst3 : AddCommGroup.{0} V)
      (inst4 : _root_.Module.{0, 0} k V),
      Nontrivial.{0} k ∧
      Nontrivial.{0} V ∧
      Nonempty.{1} (SymplecticSpace.{0, 0} k V)

end GivenExample

namespace GivenExample

namespace Sol

def form : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2 - x.2 * y.1)
    (by intro x x' y; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intro c x y; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by intro x y y'; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intro c x y; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem form_apply (x y : ℚ × ℚ) : form x y = x.1 * y.2 - x.2 * y.1 := rfl

theorem form_isAlt : form.IsAlt := by
  intro x
  rw [form_apply]
  ring

theorem form_nondegenerate : form.Nondegenerate := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have h1 := hx (0, 1)
    have h2 := hx (1, 0)
    rw [form_apply] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · intro y hy
    have h1 := hy (0, 1)
    have h2 := hy (1, 0)
    rw [form_apply] at h1 h2
    simp only [one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2

end Sol

theorem solution : target :=
  ⟨ℚ, ℚ × ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨Sol.form, Sol.form_isAlt, Sol.form_nondegenerate, inferInstance⟩⟩⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for
`SymplecticSpace`. -/
theorem example_SymplecticSpace : Nonempty (SymplecticSpace ℚ (ℚ × ℚ)) :=
  Nonempty.intro { form := GivenExample.Sol.form, isAlt := GivenExample.Sol.form_isAlt, nondegenerate := GivenExample.Sol.form_nondegenerate, finiteDimensional := inferInstance }

end Given_630e11de

open Polynomial
open LinearMap (BilinForm)
open scoped TensorProduct

/-- The standard alternating form `ψ(x, y) = x₀ y₁ - x₁ y₀` on `k²`, with Gram matrix
`!![0, 1; -1, 0]` in the standard basis. -/
noncomputable def discSanityStdSymplecticForm (k : Type*) [Field k] : BilinForm k (Fin 2 → k) :=
  Matrix.toBilin' !![0, 1; -1, 0]

/-- The value of the standard alternating form. -/
theorem discSanityStdSymplecticForm_apply {k : Type*} [Field k] (x y : Fin 2 → k) :
    discSanityStdSymplecticForm k x y = x 0 * y 1 - x 1 * y 0 := by
  simp [discSanityStdSymplecticForm, Matrix.toBilin'_apply, Fin.sum_univ_two]
  ring

namespace LinearMap.BilinForm

/-- The trace pairing `(x, y) ↦ Tr_{L/K}(xy)` of a finite separable extension is
nondegenerate.
Catalogue: nt-def-nondegenerate-bilinear-form. -/
theorem traceForm_nondegenerate_of_separable (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : (Algebra.traceForm K L).Nondegenerate :=
  traceForm_nondegenerate K L

/-- The symmetric hyperbolic form `x₀ y₁ + x₁ y₀` on `ℚ²` has discriminant `-1` in the standard
basis (a sign test: the trace or the permanent of the Gram matrix would give `0` or `1`).
Catalogue: nt-def-discriminant-of-a-bilinear-form. -/
theorem discr_hyperbolic :
    (Matrix.toBilin (Pi.basisFun ℚ (Fin 2)) !![0, 1; 1, 0]).discr (Pi.basisFun ℚ (Fin 2)) = -1 := by
  rw [discr, toMatrix_toBilin, Matrix.det_fin_two_of]
  norm_num

/-- Dimension zero: every form on the zero space has discriminant `1` relative to the empty
basis (the determinant of the empty matrix).
Catalogue: nt-def-discriminant-of-a-bilinear-form. -/
theorem discr_fin_zero {K : Type*} [Field K] (φ : BilinForm K (Fin 0 → K)) :
    φ.discr (Pi.basisFun K (Fin 0)) = 1 := by
  rw [discr]
  exact Matrix.det_isEmpty

/-- Milne's condition (a): a form on a finite-dimensional space is nondegenerate iff its
discriminant relative to a basis is nonzero.
Catalogue: nt-def-discriminant-of-a-bilinear-form. -/
theorem nondegenerate_iff_discr_ne_zero {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (φ : BilinForm K V) (b : Module.Basis ι K V) :
    φ.Nondegenerate ↔ φ.discr b ≠ 0 :=
  nondegenerate_iff_det_ne_zero b

/-- `N(δ)` for the standard alternating form on `ℚ²`, `δ = e₀`: it sends `e₁` to
`e₁ + ψ(e₁, e₀) e₀ = (-1, 1)`.
Catalogue: nt-not-transvection-type-endomorphism-n. -/
theorem transvection_std_apply :
    (discSanityStdSymplecticForm ℚ).transvection ![1, 0] ![0, 1] = ![-1, 1] := by
  rw [LinearMap.BilinForm.transvection, LinearMap.transvection.apply, LinearMap.flip_apply,
    discSanityStdSymplecticForm_apply]
  ext i
  fin_cases i <;> simp

/-- For an isotropic vector, `N(δ)` fixes `δ`.
Catalogue: nt-not-transvection-type-endomorphism-n. -/
theorem transvection_apply_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ψ : BilinForm R M) (δ : M) (h : ψ δ δ = 0) : ψ.transvection δ δ = δ := by
  rw [LinearMap.BilinForm.transvection, LinearMap.transvection.apply, LinearMap.flip_apply, h,
    zero_smul, add_zero]

/-- For an isotropic vector, the two signs `x ↦ x ± ψ(x, δ) δ` are mutually inverse.
Catalogue: nt-not-transvection-type-endomorphism-n. -/
theorem transvection_neg_comp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ψ : BilinForm R M) (δ : M) (h : ψ δ δ = 0) :
    (-ψ).transvection δ ∘ₗ ψ.transvection δ = LinearMap.id := by
  ext x
  simp only [LinearMap.BilinForm.transvection, LinearMap.transvection.apply, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearMap.id_apply, LinearMap.neg_apply, map_add, map_smul, h,
    neg_smul, neg_zero]
  rw [zero_smul, add_zero]
  abel

/-- For an alternating form, `N(δ)` preserves the form.
Catalogue: nt-not-transvection-type-endomorphism-n. -/
theorem transvection_isometry {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ψ : BilinForm R M) (hψ : ψ.IsAlt) (δ x y : M) :
    ψ (ψ.transvection δ x) (ψ.transvection δ y) = ψ x y := by
  have h1 := hψ.self_eq_zero δ
  have h2 := hψ.neg_eq δ y
  simp only [LinearMap.BilinForm.transvection, LinearMap.transvection.apply, LinearMap.flip_apply,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination (-(ψ x δ)) * h2 + (ψ x δ * ψ y δ) * h1

end LinearMap.BilinForm

namespace SymplecticSpace

/-- `k²` with `ψ(x, y) = x₀ y₁ - x₁ y₀` is a symplectic space (the hyperbolic plane).
Catalogue: nt-def-symplectic-vector-space. -/
theorem exists_std (k : Type*) [Field k] :
    ∃ S : SymplecticSpace k (Fin 2 → k), S.form = discSanityStdSymplecticForm k :=
  ⟨{ form := discSanityStdSymplecticForm k
     isAlt := by
       intro x
       rw [discSanityStdSymplecticForm_apply]
       ring
     nondegenerate := by
       rw [discSanityStdSymplecticForm, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
         Matrix.det_fin_two_of]
       norm_num
     finiteDimensional := inferInstance }, rfl⟩

/-- A line carries no symplectic structure (an alternating form on a line is zero, hence
degenerate): the dimension of a symplectic space is never `1`.
Catalogue: nt-def-symplectic-vector-space. -/
theorem isEmpty_self (k : Type*) [Field k] : IsEmpty (SymplecticSpace k k) := by
  constructor
  intro S
  have h : ∀ y : k, S.form 1 y = 0 := fun y => by
    have e : S.form 1 y = y * S.form 1 1 := by
      rw [← smul_eq_mul y (S.form 1 1), ← map_smul, smul_eq_mul, mul_one]
    rw [e, S.isAlt.self_eq_zero, mul_zero]
  exact one_ne_zero (S.nondegenerate.1 1 h)

/-- Dimension zero (`n = 0`): the zero space is a symplectic space, with the zero form.
Catalogue: nt-def-symplectic-vector-space. -/
theorem nonempty_fin_zero (k : Type*) [Field k] : Nonempty (SymplecticSpace k (Fin 0 → k)) :=
  ⟨{ form := 0
     isAlt := by
       intro x
       simp
     nondegenerate := ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
     finiteDimensional := inferInstance }⟩

end SymplecticSpace

namespace LinearMap

/-- The tensor power of a scalar: `(c · id)^{⊗m} = c^m · id` on `V^{⊗m}`.
Catalogue: nt-con-tensor-power-of-a-vector-space. -/
theorem tensorPower_smul_id {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (m : ℕ) (c : R) :
    LinearMap.tensorPower m (c • LinearMap.id : V →ₗ[R] V) = c ^ m • LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.tensorPower,
    PiTensorProduct.map_tprod, LinearMap.smul_apply, LinearMap.id_apply]
  rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Degenerate case `m = 0`: `α^{⊗0}` is the identity of `V^{⊗0} = R`.
Catalogue: nt-con-tensor-power-of-a-vector-space. -/
theorem tensorPower_zero {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (α : V →ₗ[R] V) : LinearMap.tensorPower 0 α = LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.tensorPower,
    PiTensorProduct.map_tprod, LinearMap.id_apply]
  congr 1
  funext i
  exact i.elim0

section Charpoly

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Agreement: `P_φ` is `det(1 - t M)` for the matrix `M` of `φ` in any basis (Mathlib's
`Matrix.charpolyRev`).
Catalogue: nt-def-characteristic-polynomial. -/
theorem charpolyRev_eq_matrix_charpolyRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (φ : V →ₗ[K] V) :
    φ.charpolyRev = (LinearMap.toMatrix b b φ).charpolyRev := by
  rw [← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix, LinearMap.charpolyRev]

/-- The constant term of `P_φ(t) = det(1 - φ t)` is `1`.
Catalogue: nt-def-characteristic-polynomial. -/
theorem eval_zero_charpolyRev (φ : V →ₗ[K] V) : φ.charpolyRev.eval 0 = 1 := by
  rw [charpolyRev_eq_matrix_charpolyRev (Module.finBasis K V), Matrix.eval_charpolyRev]

/-- The coefficient of `t` in `P_φ(t)` is `-Tr(φ)`.
Catalogue: nt-def-characteristic-polynomial. -/
theorem coeff_one_charpolyRev (φ : V →ₗ[K] V) :
    φ.charpolyRev.coeff 1 = -LinearMap.trace K V φ := by
  rw [charpolyRev_eq_matrix_charpolyRev (Module.finBasis K V),
    Matrix.coeff_charpolyRev_eq_neg_trace, LinearMap.trace_eq_matrix_trace K (Module.finBasis K V)]

/-- Degenerate case: on the zero space `P_φ = 1` (the determinant of the empty matrix).
Catalogue: nt-def-characteristic-polynomial. -/
theorem charpolyRev_fin_zero (φ : (Fin 0 → K) →ₗ[K] (Fin 0 → K)) : φ.charpolyRev = 1 := by
  rw [charpolyRev_eq_matrix_charpolyRev (Pi.basisFun K (Fin 0)), Matrix.charpolyRev,
    Matrix.det_isEmpty]

/-- The characteristic polynomial of a scalar endomorphism `c · 1` is `(X - c)^{dim V}`. -/
theorem charpoly_smul_one (c : K) :
    (c • (1 : Module.End K V)).charpoly = (X - C c) ^ Module.finrank K V := by
  have h := LinearMap.charpoly_sub_smul (0 : Module.End K V) (-c)
  rw [zero_sub, neg_smul, neg_neg, LinearMap.charpoly_zero, X_pow_comp] at h
  rw [h, C_neg, ← sub_eq_add_neg]

/-- Every rational scalar `q · 1` is a rational endomorphism (for `q = 1/2` this separates
⸢coefficients in `ℚ`⸣ from ⸢coefficients in `ℤ`⸣).
Catalogue: nt-def-rational-endomorphism-of-a-vector-space-over-a-field-contain. -/
theorem isRational_algebraMap_smul [CharZero K] (q : ℚ) :
    (algebraMap ℚ K q • (1 : Module.End K V)).IsRational := by
  rw [LinearMap.IsRational, charpoly_smul_one, Polynomial.mem_lifts]
  exact ⟨(X - C q) ^ Module.finrank K V, by simp⟩

end Charpoly

/-- Non-instance: multiplication by `√2` on the real line is not rational.
Catalogue: nt-def-rational-endomorphism-of-a-vector-space-over-a-field-contain. -/
theorem not_isRational_sqrt_two : ¬ (Real.sqrt 2 • (1 : Module.End ℝ ℝ)).IsRational := by
  rw [LinearMap.IsRational, charpoly_smul_one, Module.finrank_self, pow_one, Polynomial.mem_lifts]
  rintro ⟨p, hp⟩
  have h0 := congrArg (fun f => Polynomial.coeff f 0) hp
  simp only [Polynomial.coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
    eq_ratCast] at h0
  exact irrational_sqrt_two (Set.mem_range.mpr ⟨-(p.coeff 0), by rw [Rat.cast_neg, h0, neg_neg]⟩)

end LinearMap

