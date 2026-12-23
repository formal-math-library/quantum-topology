import Canon.NumberTheory.QuadraticRing.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open QuadraticAlgebra

namespace QuadraticRing.Sanity

theorem basis_zero (a b : ℤ) : QuadraticAlgebra.basis a b 0 = 1 := by
  ext <;> simp [QuadraticAlgebra.basis]

theorem basis_one (a b : ℤ) : QuadraticAlgebra.basis a b 1 = ω := by
  ext <;> simp [QuadraticAlgebra.basis]

/-- The `ℤ`-trace of multiplication on `QuadraticAlgebra ℤ a b`. -/
theorem algebraTrace_quadraticAlgebra (a b : ℤ) (z : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) z = 2 * z.re + b * z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, basis_zero, basis_one]
  simp
  ring

/-- The discriminant of the basis `1, ω` of `QuadraticAlgebra ℤ a b` is `b² + 4a`. -/
theorem algebraDiscr_basis (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = b ^ 2 + 4 * a := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_zero, basis_one,
    algebraTrace_quadraticAlgebra]
  simp
  ring

/-- `IsQuadraticRing R` is Mathlib's `Algebra.IsQuadraticExtension ℤ R`. -/
theorem isQuadraticRing_iff_isQuadraticExtension (R : Type*) [CommRing R] :
    IsQuadraticRing R ↔ Algebra.IsQuadraticExtension ℤ R :=
  Iff.rfl

/-- Agreement with the source's reading of ⸢additive group `ℤ²`⸣: free, finitely generated and of
rank `2` over `ℤ`; finite generation follows from rank `2 > 0`. -/
theorem isQuadraticRing_iff_free_finite_finrank (R : Type*) [CommRing R] :
    IsQuadraticRing R ↔ Module.Free ℤ R ∧ Module.Finite ℤ R ∧ Module.finrank ℤ R = 2 :=
  ⟨fun h => ⟨h.toFree, Module.finite_of_finrank_pos (by rw [h.finrank_eq_two']; omega),
      h.finrank_eq_two'⟩,
    fun ⟨_, _, h⟩ => { finrank_eq_two' := h }⟩

/-- `ℤ × ℤ` (Bhargava's `S(1)`, a non-domain) is a quadratic ring. -/
theorem isQuadraticRing_intProd : IsQuadraticRing (ℤ × ℤ) :=
  { finrank_eq_two' := by rw [Module.finrank_prod, Module.finrank_self] }

/-- Every `S(D)` is a quadratic ring. -/
theorem isQuadraticRing_ofDiscr (D : {D : ℤ // D % 4 = 0 ∨ D % 4 = 1}) :
    IsQuadraticRing (QuadraticRing.ofDiscr D) :=
  { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two _ _ }

/-- The degenerate `S(0) = ℤ[x]/(x²)` is a quadratic ring (Bhargava allows `D = 0`). -/
theorem isQuadraticRing_ofDiscr_zero : IsQuadraticRing (QuadraticRing.ofDiscr ⟨0, by decide⟩) :=
  isQuadraticRing_ofDiscr _

/-- `ℤ` (rank 1) is not a quadratic ring. -/
theorem not_isQuadraticRing_int : ¬ IsQuadraticRing ℤ := fun h => by
  have h2 := h.finrank_eq_two'
  rw [Module.finrank_self] at h2
  exact absurd h2 (by decide)

/-- The zero ring (rank 0) is not a quadratic ring. -/
theorem not_isQuadraticRing_punit : ¬ IsQuadraticRing PUnit := fun h => by
  have h2 := h.finrank_eq_two'
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by decide)

/-- `ℤ × ℤ × ℤ/2` has rank 2 over `ℤ` but is not free (it has `2`-torsion): not a quadratic ring. -/
theorem not_isQuadraticRing_torsion : ¬ IsQuadraticRing (ℤ × ℤ × ZMod 2) := fun h => by
  have := h.toFree
  have hx : ((0, 0, 1) : ℤ × ℤ × ZMod 2) ≠ 0 := by decide
  have h2 : (2 : ℤ) • ((0, 0, 1) : ℤ × ℤ × ZMod 2) = 0 :=
    Prod.ext (by simp) (Prod.ext (by simp) (by rw [Prod.smul_snd, Prod.smul_snd]; decide))
  exact hx ((smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).1 h2)

/-- `Disc(R)` is `Algebra.discr ℤ b` for every `ℤ`-basis `b` of `R`, whatever its index type. -/
theorem discr_eq_algebraDiscr {R : Type*} [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ R) :
    Algebra.discr ℤ b = QuadraticRing.discr R := by
  let b₀ := (Module.Free.chooseBasis ℤ R).reindex ((Module.Free.chooseBasis ℤ R).indexEquiv b)
  rw [Algebra.discr_eq_discr R b b₀, Module.Basis.coe_reindex, Algebra.discr_reindex]
  rfl

/-- The Gaussian integers `ℤ[i] = QuadraticAlgebra ℤ (-1) 0` have discriminant `-4`, and `Disc`
is Mathlib's `Algebra.discr ℤ` of the basis `1, i`. -/
theorem discr_gaussianInt :
    QuadraticRing.discr (QuadraticAlgebra ℤ (-1) 0) =
        Algebra.discr ℤ (QuadraticAlgebra.basis (-1 : ℤ) 0) ∧
      Algebra.discr ℤ (QuadraticAlgebra.basis (-1 : ℤ) 0) = -4 := by
  refine ⟨?_, by rw [algebraDiscr_basis]; norm_num⟩
  let b := QuadraticAlgebra.basis (-1 : ℤ) 0
  let b₀ := (Module.Free.chooseBasis ℤ (QuadraticAlgebra ℤ (-1) 0)).reindex
    ((Module.Free.chooseBasis ℤ (QuadraticAlgebra ℤ (-1) 0)).indexEquiv b)
  rw [Algebra.discr_eq_discr _ b b₀, Module.Basis.coe_reindex, Algebra.discr_reindex]
  rfl

/-- `S(D)` has discriminant `D`, for every `D ≡ 0, 1 (mod 4)`. -/
theorem discr_ofDiscr (D : {D : ℤ // D % 4 = 0 ∨ D % 4 = 1}) :
    QuadraticRing.discr (QuadraticRing.ofDiscr D) = D := by
  rw [← discr_eq_algebraDiscr (QuadraticAlgebra.basis _ _), algebraDiscr_basis]
  obtain ⟨D, hD⟩ := D
  have hsq : (D % 4) ^ 2 = D % 4 := by rcases hD with h | h <;> rw [h] <;> norm_num
  dsimp only
  rw [hsq]
  omega

/-- `Disc(S(-3)) = -3` (the Eisenstein integers `ℤ[(1 + √-3)/2]`). -/
theorem discr_ofDiscr_neg_three :
    QuadraticRing.discr (QuadraticRing.ofDiscr ⟨-3, by decide⟩) = -3 :=
  discr_ofDiscr _

/-- `S(5) = ℤ[(1 + √5)/2]` is Mathlib's `QuadraticAlgebra ℤ 1 1` (`τ² = 1 + τ`), not `ℤ[√5]`. -/
theorem ofDiscr_five : QuadraticRing.ofDiscr ⟨5, by decide⟩ = QuadraticAlgebra ℤ 1 1 := rfl

/-- In `S(5)` the generator satisfies the golden-ratio relation `τ² = 1 + τ`. -/
theorem omega_sq_ofDiscr_five :
    (ω : QuadraticRing.ofDiscr ⟨5, by decide⟩) ^ 2 = 1 + ω := by
  ext <;> simp [pow_two]

/-- In the degenerate `S(0) = ℤ[x]/(x²)` the generator is a nonzero element of square `0`. -/
theorem omega_sq_ofDiscr_zero :
    (ω : QuadraticRing.ofDiscr ⟨0, by decide⟩) ^ 2 = 0 ∧
      (ω : QuadraticRing.ofDiscr ⟨0, by decide⟩) ≠ 0 := by
  refine ⟨by ext <;> simp [pow_two], fun h => ?_⟩
  have := congrArg QuadraticAlgebra.im h
  simp at this

/-- `S(1) ≅ ℤ × ℤ` is not a domain: `τ(τ - 1) = 0` with `τ ≠ 0, 1`. -/
theorem not_isDomain_ofDiscr_one : ¬ IsDomain (QuadraticRing.ofDiscr ⟨1, by decide⟩) := by
  intro h
  have hω : (ω : QuadraticRing.ofDiscr ⟨1, by decide⟩) * (ω - 1) = 0 := by
    ext <;> simp
  rcases mul_eq_zero.1 hω with h0 | h1
  · have := congrArg QuadraticAlgebra.im h0
    simp at this
  · have := congrArg QuadraticAlgebra.im h1
    simp at this

end QuadraticRing.Sanity

