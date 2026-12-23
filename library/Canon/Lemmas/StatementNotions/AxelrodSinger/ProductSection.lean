/-
The constant sections of the product connection.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Gauge.ProductFlatConnection

/-!
# The constant section of the product connection

* `StatementNotions.AxelrodSinger.isParallelSection_product`: over Euclidean three-space the section
  `x ↦ (x, 1)` of the trivial bundle of a group of units is parallel for the product connection.
-/

open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The constant section is parallel for the product connection. -/
theorem isParallelSection_product :
    Gauge.IsParallelSection (M := EuclideanSpace ℝ (Fin 3))
      (⟨PrincipalBundle.unitsForm (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] R),
          PrincipalBundle.productConnection_mem_flatConnections⟩ :
        (PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 3)) Rˣ).flatConnections 𝓘(ℝ, R)
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, R)) PrincipalBundle.isSmooth_productBundle)
      Set.univ fun x => ((x, 1) : EuclideanSpace ℝ (Fin 3) × Rˣ) := by
  refine ⟨isOpen_univ, (contMDiff_id.prodMk contMDiff_const).contMDiffOn,
    fun x _ => ⟨rfl, fun v => ?_⟩⟩
  have h := ((hasMFDerivAt_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I' := 𝓘(ℝ, R)) (1 : Rˣ) x)).mfderiv
  have e : (mfderiv (𝓡 3) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, R))
      (fun x : EuclideanSpace ℝ (Fin 3) => ((x, 1) : EuclideanSpace ℝ (Fin 3) × Rˣ)) x v :
        EuclideanSpace ℝ (Fin 3) × R) = (@id (EuclideanSpace ℝ (Fin 3)) v, 0) := by
    erw [h]
    rfl
  exact (congrArg (PrincipalBundle.unitsFormAt
    (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] R) (x, 1)) e).trans (by
      rw [PrincipalBundle.unitsFormAt_apply]; simp; rfl)

end StatementNotions.AxelrodSinger

end
