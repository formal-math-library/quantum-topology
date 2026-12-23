/-
Products of a surface with boundary and a surface, charted over the half-space of dimension four.
-/
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Products of surfaces over the half-space of dimension four

A space charted over the product of the half-plane and the plane, such as `D² × ℝ²` or
`D² × S²`, is charted here over `EuclideanHalfSpace 4`, by putting the coordinates of the
half-plane first.

* `TopologicalFour.OverFourHalfSpace P`: such a space, charted over the half-space.
* `TopologicalFour.OverFourHalfSpace.diffeomorph P`: the identity, as a diffeomorphism.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace TopologicalFour

/-- The point `(y₀, y₁, v₀, v₁)` of four-space made of two points of the plane. -/
def joinPlanes (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[p.1 0, p.1 1, p.2 0, p.2 1]

/-- The two halves of the coordinates of a point of four-space. -/
def splitPlanes (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (!₂[z 0, z 1], !₂[z 2, z 3])

theorem contDiff_joinPlanes : ContDiff ℝ ∞ joinPlanes := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 2))).comp contDiff_fst
  · exact (contDiff_piLp_apply 2 (i := (1 : Fin 2))).comp contDiff_fst
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 2))).comp contDiff_snd
  · exact (contDiff_piLp_apply 2 (i := (1 : Fin 2))).comp contDiff_snd

theorem contDiff_splitPlanes : ContDiff ℝ ∞ splitPlanes := by
  refine ContDiff.prodMk ?_ ?_ <;> refine contDiff_piLp' 2 fun i => ?_ <;> fin_cases i
  exacts [contDiff_piLp_apply 2, contDiff_piLp_apply 2, contDiff_piLp_apply 2,
    contDiff_piLp_apply 2]

/-- The homeomorphism from the product of the half-plane and the plane onto the half-space of
dimension four that puts the coordinates of the half-plane first. -/
def halfPlaneProdPlane :
    ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) ≃ₜ EuclideanHalfSpace 4 where
  toFun p := ⟨joinPlanes (p.1.val, p.2), by simpa [joinPlanes] using p.1.property⟩
  invFun z := (⟨(splitPlanes z.val).1, by simpa [splitPlanes] using z.property⟩,
    (splitPlanes z.val).2)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_ <;> ext i <;> fin_cases i <;>
      simp [joinPlanes, splitPlanes]
  right_inv z := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [joinPlanes, splitPlanes]
  continuous_toFun := Continuous.subtype_mk
    (contDiff_joinPlanes.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    fun p => by simpa [joinPlanes] using p.1.property
  continuous_invFun := by
    have h : Continuous fun z : EuclideanHalfSpace 4 => splitPlanes z.val :=
      contDiff_splitPlanes.continuous.comp continuous_subtype_val
    exact (Continuous.subtype_mk (continuous_fst.comp h) _).prodMk (continuous_snd.comp h)

/-- `halfPlaneProdPlane` is smooth from the product model to the half-space model. -/
theorem contMDiffOn_halfPlaneProdPlane
    (s : Set (ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)))) :
    ContMDiffOn ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ halfPlaneProdPlane s :=
  Manifold.contMDiffOn_of_model_eq (U := univ) (Φ := joinPlanes)
    halfPlaneProdPlane.continuous.continuousOn contDiff_joinPlanes.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- The inverse of `halfPlaneProdPlane` is smooth from the half-space model to the product
model. -/
theorem contMDiffOn_halfPlaneProdPlane_symm (s : Set (EuclideanHalfSpace 4)) :
    ContMDiffOn (𝓡∂ 4) ((𝓡∂ 2).prod (𝓡 2)) ∞ halfPlaneProdPlane.symm s :=
  Manifold.contMDiffOn_of_model_eq (U := univ) (Φ := splitPlanes)
    halfPlaneProdPlane.symm.continuous.continuousOn contDiff_splitPlanes.contDiffOn
    (subset_univ _) fun _ _ => rfl

/-- The hypothesis of `Manifold.ModelChange` for `halfPlaneProdPlane`, defined everywhere. -/
theorem chartAt_mem_source_halfPlaneProdPlane (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))) P] (x : P) :
    chartAt (ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))) x x ∈
      halfPlaneProdPlane.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over the product of the half-plane and the plane, charted instead over the
half-space of dimension four. -/
abbrev OverFourHalfSpace (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))) P] : Type _ :=
  Manifold.ModelChange halfPlaneProdPlane.toOpenPartialHomeomorph P
    (chartAt_mem_source_halfPlaneProdPlane P)

namespace OverFourHalfSpace

variable (P : Type*) [TopologicalSpace P]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))) P]
  [IsManifold ((𝓡∂ 2).prod (𝓡 2)) ∞ P]

instance instIsManifold : IsManifold (𝓡∂ 4) ∞ (OverFourHalfSpace P) :=
  Manifold.ModelChange.isManifold ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4)
    (contMDiffOn_halfPlaneProdPlane _) (contMDiffOn_halfPlaneProdPlane_symm _) P _

/-- The identity of `P`, as a diffeomorphism onto `OverFourHalfSpace P`. -/
def diffeomorph : P ≃ₘ⟮(𝓡∂ 2).prod (𝓡 2), 𝓡∂ 4⟯ OverFourHalfSpace P :=
  Manifold.ModelChange.diffeomorph ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4)
    (contMDiffOn_halfPlaneProdPlane _) (contMDiffOn_halfPlaneProdPlane_symm _) P
    (chartAt_mem_source_halfPlaneProdPlane P)

/-- A point lies on the boundary over the half-space exactly when it does over the product. -/
theorem isBoundaryPoint_diffeomorph_iff (x : P) :
    (𝓡∂ 4).IsBoundaryPoint (diffeomorph P x) ↔ ((𝓡∂ 2).prod (𝓡 2)).IsBoundaryPoint x := by
  have h := (diffeomorph P).image_boundary (n := (∞ : WithTop ℕ∞)) (by simp)
  change diffeomorph P x ∈ (𝓡∂ 4).boundary (OverFourHalfSpace P) ↔ _
  rw [← h, Function.Injective.mem_set_image (f := diffeomorph P) (diffeomorph P).injective]
  rfl

end OverFourHalfSpace

end TopologicalFour
