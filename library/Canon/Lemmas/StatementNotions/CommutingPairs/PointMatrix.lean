/-
Products and images of matrices of points, and polynomials of semisimple matrices.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.StatementNotions.CommutingPairs.Points

/-!
# Calculations with matrices of points

The matrix of a product of points is the product of their matrices, and a point is known from its
matrix if the entries generate the functions.  A matrix over an algebra of finite dimension is
semisimple if and only if a polynomial without multiple factors kills it.

## Main results

* `StatementNotions.CommutingPairs.pointMatrix_mul`, `pointMatrix_injective`.
* `StatementNotions.CommutingPairs.isSemisimpleMatrix_iff`.
-/

noncomputable section

open AffineGroup HopfAlgebra Polynomial

namespace StatementNotions.CommutingPairs

variable {N : ℕ} {H R S : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]
  [CommRing S] [Algebra ℂ S] {c : Fin N → Fin N → H}

theorem pointMatrix_one (hc : FDComod.IsComatrix (k := ℂ) c) :
    pointMatrix c (1 : Points ℂ H R) = 1 :=
  map_comatrix_convOne hc

theorem pointMatrix_mul (hc : FDComod.IsComatrix (k := ℂ) c) (x y : Points ℂ H R) :
    pointMatrix c (x * y) = pointMatrix c x * pointMatrix c y :=
  map_comatrix_convMul hc x y

theorem pointMatrix_map (f : R →ₐ[ℂ] S) (x : Points ℂ H R) :
    pointMatrix c (Points.map f x) = (pointMatrix c x).map f :=
  rfl

/-- A point is known from its matrix. -/
theorem pointMatrix_injective
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤) :
    Function.Injective (pointMatrix c : Points ℂ H R → Matrix (Fin N) (Fin N) R) := fun x y h ↦ by
  refine WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hgen ?_)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrFun (congrFun h i) j

/-- Matrices over an algebra as linear maps over `ℂ`. -/
def matrixEnd : Matrix (Fin N) (Fin N) R →ₐ[ℂ] Module.End ℂ (Fin N → R) :=
  AlgHom.ofLinearMap
    { toFun := fun M ↦ M.mulVecLin.restrictScalars ℂ
      map_add' := fun M M' ↦ LinearMap.ext fun v ↦ M.add_mulVec M' v
      map_smul' := fun z M ↦ LinearMap.ext fun v ↦ M.smul_mulVec z v }
    (LinearMap.ext fun v ↦ Matrix.one_mulVec v)
    fun M M' ↦ LinearMap.ext fun v ↦ (Matrix.mulVec_mulVec v M M').symm

theorem matrixEnd_injective :
    Function.Injective (matrixEnd : Matrix (Fin N) (Fin N) R →ₐ[ℂ] Module.End ℂ (Fin N → R)) :=
  fun _ _ h ↦ Matrix.ext_of_mulVec_single fun i ↦ LinearMap.congr_fun h (Pi.single i 1)

/-- **A matrix is semisimple if and only if a polynomial without multiple factors kills it.** -/
theorem isSemisimpleMatrix_iff [Module.Finite ℂ R] {M : Matrix (Fin N) (Fin N) R} :
    IsSemisimpleMatrix M ↔ ∃ p : ℂ[X], Squarefree p ∧ aeval M p = 0 := by
  refine ⟨fun h ↦ ⟨_, h.minpoly_squarefree, matrixEnd_injective ?_⟩, fun ⟨p, hp, h⟩ ↦
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp ?_⟩
  · rw [map_zero, ← aeval_algHom_apply]
    exact minpoly.aeval ℂ _
  · have h1 := congrArg matrixEnd h
    rwa [map_zero, ← aeval_algHom_apply] at h1

/-- The image of a semisimple matrix under a map of algebras is semisimple. -/
theorem IsSemisimpleMatrix.map [Module.Finite ℂ R] [Module.Finite ℂ S]
    {M : Matrix (Fin N) (Fin N) R} (h : IsSemisimpleMatrix M) (f : R →ₐ[ℂ] S) :
    IsSemisimpleMatrix (M.map f) := by
  obtain ⟨p, hp, h⟩ := isSemisimpleMatrix_iff.1 h
  refine isSemisimpleMatrix_iff.2 ⟨p, hp, ?_⟩
  rw [← AlgHom.mapMatrix_apply, aeval_algHom_apply, h, map_zero]

/-- The conjugates of a semisimple point are semisimple. -/
theorem isSemisimpleMatrix_conj [Module.Finite ℂ R] (hc : FDComod.IsComatrix (k := ℂ) c)
    {x : Points ℂ H R} (h : IsSemisimpleMatrix (pointMatrix c x)) (g : Points ℂ H R) :
    IsSemisimpleMatrix (pointMatrix c (g * x * g⁻¹)) := by
  obtain ⟨p, hp, h⟩ := isSemisimpleMatrix_iff.1 h
  refine isSemisimpleMatrix_iff.2 ⟨p, hp, ?_⟩
  have h1 : pointMatrix c g * pointMatrix c g⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  have h2 : pointMatrix c g⁻¹ * pointMatrix c g = 1 := by
    rw [← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc]
  let u : (Matrix (Fin N) (Fin N) R)ˣ := ⟨pointMatrix c g, pointMatrix c g⁻¹, h1, h2⟩
  have h3 := aeval_algHom_apply (MulSemiringAction.toAlgHom ℂ _ (ConjAct.toConjAct u))
    (pointMatrix c x) p
  rw [h, map_zero] at h3
  rw [pointMatrix_mul hc, pointMatrix_mul hc]
  exact h3

end StatementNotions.CommutingPairs

end
