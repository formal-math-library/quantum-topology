/-
A field on a sutured manifold that points out on the whole boundary.
-/
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Sutured.BoundaryHeight

/-!
# Outward fields

## Main result

* `Sutured.exists_outward_field`: a continuous field that points out on the whole boundary.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- The model space of the tangent spaces of the manifold. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- There is a continuous field that points out of the manifold at every boundary point. -/
theorem exists_outward_field :
    ∃ ν : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      Continuous (fun q => (⟨q, ν q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
        ∀ q ∈ (𝓡∂ 3).boundary M, (show EuclideanSpace ℝ (Fin 3) from ν q) 0 < 0 := by
  classical
  letI := boundaryCharts M
  haveI := isManifold_boundaryCharts M
  have hb : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨c, hc, -, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  change IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c at hc
  let σ : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    if h : q ∈ (𝓡∂ 3).boundary M then
      -(show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, ⟨q, h⟩)
        ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
    else (0 : EuclideanSpace ℝ (Fin 3))
  have hσ : ∀ y : (𝓡∂ 3).boundary M, (show EuclideanSpace ℝ (Fin 3) from σ y) =
      -(show EuclideanSpace ℝ (Fin 3) from mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
        ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))) := fun y =>
    dif_pos y.2
  have hcont : ContinuousOn (fun q => (⟨q, σ q⟩ : TangentBundle (𝓡∂ 3) M))
      ((𝓡∂ 3).boundary M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun y : (𝓡∂ 3).boundary M => tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c
        (⟨(halfLineMk 0, y), ((halfLineInward, 0) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))⟩ :
          TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M)) :=
      (hc.contMDiff.continuous_tangentMap (by simp)).comp
        (Manifold.contMDiff_halfLineInward_prod.continuous.comp
          (continuous_const.prodMk continuous_id))
    refine ((continuous_tangent_smul_add_smul (p := fun y : (𝓡∂ 3).boundary M => (y : M))
      (σ := fun y => (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
        ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))))
      (τ := fun y => (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
        ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))))
      (a := fun _ => (-1 : ℝ)) (b := fun _ => (0 : ℝ))
      (h1.congr fun y => ?_) (h1.congr fun y => ?_) continuous_const continuous_const).congr
        fun y => ?_)
    · exact Bundle.TotalSpace.ext (hc0 y) HEq.rfl
    · exact Bundle.TotalSpace.ext (hc0 y) HEq.rfl
    · refine congrArg (Bundle.TotalSpace.mk (y : M)) ?_
      show (-1 : ℝ) • _ + (0 : ℝ) • _ = (show EuclideanSpace ℝ (Fin 3) from σ y)
      rw [hσ, neg_one_smul, zero_smul, add_zero]
  obtain ⟨ν, hν, hνσ⟩ := Manifold.exists_continuous_tangent_extension (p := id) continuous_id hb
    hcont
  refine ⟨ν, hν, fun q hq => ?_⟩
  rw [hνσ q hq]
  show (show EuclideanSpace ℝ (Fin 3) from σ (⟨q, hq⟩ : (𝓡∂ 3).boundary M)) 0 < 0
  rw [hσ ⟨q, hq⟩, PiLp.neg_apply, neg_lt_zero]
  exact (apply_zero_collar_velocity_pos hc hc0 ⟨q, hq⟩).1

end Sutured
