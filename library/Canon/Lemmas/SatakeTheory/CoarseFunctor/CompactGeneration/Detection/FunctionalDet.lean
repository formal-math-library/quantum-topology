import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.SymmetricConnection

/-!
# Determinants of functionals on the sections of a bundle

A family of torsors on a two-chart curve with a frame of sections of a twist, and functionals on the
restrictions of sections to a divisor, have a determinant: that of the pairing of the frame at
infinity bordered by the values of the functionals.  It is homogeneous in the functionals, and the
Atiyah algebra of the family acts on it by a multiple of the trace form.

* `SatakeTheory.CoarseFunctor.Detection.functionalDet`: the determinant.
* `SatakeTheory.CoarseFunctor.Detection.parts_functionalDet`: it is homogeneous.
* `SatakeTheory.CoarseFunctor.Detection.lie_functionalDet`: it is semi-invariant.
-/

noncomputable section

open Matrix Polynomial
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands (IsFlatConnection)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Scaling the border of a matrix scales the determinant. -/
theorem Matrix.det_bordered_smul {R n a : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] (x : R) (M : Matrix n n R) (W : Matrix a n R) :
    (bordered M (x • W)).det = x ^ (2 * Fintype.card a) * (bordered M W).det := by
  have h : bordered M (x • W) =
      fromBlocks 1 0 0 (x • (1 : Matrix a a R)) * bordered M W * fromBlocks 1 0 0 (x • 1) := by
    simp [bordered, fromBlocks_multiply, transpose_smul]
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_smul, det_one, det_one]
  ring

attribute [local instance] SymmetricAlgebra.lieRingModule

namespace SatakeTheory.CoarseFunctor.Detection

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (τ : C.A₁ →ₗ[k] k)
  {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {b : ℕ} {I : Ideal C.A₀}
  (v : Fin b → T.P₀.rows c × T.P₁.rows c) {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable {B : Type*} [CommRing B] [Algebra R B] (r : ι → EvalModule T.P₀ c I →ₗ[R] B)

/-- The determinant of the pairing at infinity of sections, bordered by the values of functionals
on their restrictions to a divisor. -/
def functionalDet : B :=
  (bordered ((infinityGram hσ τ v).map (algebraMap R B))
    (Matrix.of fun l i ↦ r l (EvalModule.mk T.P₀ c I (v i).1))).det

/-- The determinant of functionals is natural. -/
theorem map_functionalDet {B' : Type*} [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B') :
    φ (functionalDet hσ τ v r) = functionalDet hσ τ v fun l ↦ φ.toLinearMap ∘ₗ r l := by
  rw [functionalDet, functionalDet, ← AlgHom.coe_toRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, bordered_map]
  congr 2
  ext i j
  simp

end

variable {v} {P : Type u} [AddCommGroup P] [Module R P] (s : ι → EvalModule T.P₀ c I →ₗ[R] P)

/-- **The determinant is homogeneous in the functionals.** -/
theorem parts_functionalDet :
    SymmetricAlgebra.parts R P (functionalDet hσ τ v fun l ↦ SymmetricAlgebra.ι R P ∘ₗ s l) =
      monomial (2 * Fintype.card ι)
        (functionalDet hσ τ v fun l ↦ SymmetricAlgebra.ι R P ∘ₗ s l) := by
  rw [map_functionalDet, ← C_mul_X_pow_eq_monomial, mul_comm]
  have h := map_functionalDet hσ τ v (fun l ↦ SymmetricAlgebra.ι R P ∘ₗ s l)
    (IsScalarTower.toAlgHom R (SymmetricAlgebra R P) (SymmetricAlgebra R P)[X])
  refine Eq.trans ?_ (congrArg _ h.symm)
  rw [functionalDet, functionalDet, ← det_bordered_smul]
  congr 2
  ext i j
  simp

variable [LieRingModule (Atiyah T) P] [IsFlatConnection R (Atiyah T) P] {m : ℤ}

attribute [local instance] AffineTorsor.rowsModule in
/-- **The determinant is semi-invariant.** -/
theorem lie_functionalDet (hs : ∀ l (x : Atiyah T) e, s l ⁅x, e⁆ = ⁅x, s l e⁆)
    (hv : T.IsFrame c m v) (x : Atiyah T) :
    ⁅x, functionalDet hσ τ v fun l ↦ SymmetricAlgebra.ι R P ∘ₗ s l⁆ =
      (2 * (frameTrace hv).1 x) • functionalDet hσ τ v fun l ↦ SymmetricAlgebra.ι R P ∘ₗ s l := by
  obtain ⟨N, hN⟩ := exists_isMatrixOf hv x
  rw [Algebra.smul_def, map_mul, map_ofNat]
  refine apply_det_bordered_infinityGram hσ τ hv (SymmetricAlgebra.lieDerivation P x)
    (SymmetricAlgebra.lie_mul x) (SymmetricAlgebra.lie_algebraMap x) hN fun l i ↦ ?_
  have h : ⁅x, EvalModule.mk T.P₀ c I (v i).1⁆ = ∑ j, N i j • EvalModule.mk T.P₀ c I (v j).1 := by
    have h := congrArg (fun p ↦ EvalModule.mk T.P₀ c I p.1) (hN i)
    refine h.trans ?_
    rw [Prod.fst_sum, map_sum]
    rfl
  refine (SymmetricAlgebra.lie_ι x (s l (EvalModule.mk T.P₀ c I (v i).1))).trans ?_
  rw [← hs, h, map_sum, map_sum]
  simp [Algebra.smul_def]

end SatakeTheory.CoarseFunctor.Detection
