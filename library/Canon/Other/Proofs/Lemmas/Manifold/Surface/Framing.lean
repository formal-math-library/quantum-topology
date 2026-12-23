import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Manifold.SurfaceWithCorners

/-!
# Framings of surfaces on open subsets, and their orientations

A framing of a surface restricts to open subsets and determines the orientation in which it is
positive.

## Main definitions

* `Canon.SurfaceFraming.basis`, `Canon.SurfaceFraming.restrict`,
  `Canon.SurfaceFraming.toOrientation`;
* `Canon.SurfaceStructure.restrict`, `Canon.SurfaceStructure.toOrientation`.
-/

noncomputable section

open Module Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]
  [IsManifold surfaceModel ∞ M]

/-- A continuous vector field restricts to a continuous vector field on an open subset. -/
theorem continuous_vectorField_restrict {v : M → EuclideanSpace ℝ (Fin 2)}
    (hv : Continuous fun x ↦ (⟨x, v x⟩ : TangentBundle surfaceModel M)) (W : Opens M) :
    Continuous fun x : W ↦ (⟨x, v x.1⟩ : TangentBundle surfaceModel W) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set e := W.openPartialHomeomorphSubtypeCoe ⟨x₀⟩
  have het : e.target = (W : Set M) := W.openPartialHomeomorphSubtypeCoe_target ⟨x₀⟩
  have hev : ∀ y ∈ (W : Set M), (e.symm y).1 = y := fun y hy ↦ e.right_inv (het ▸ hy)
  have hec : ContMDiffOn surfaceModel surfaceModel ∞ e.symm W := by
    intro y hy
    refine ContMDiffWithinAt.congr_of_eventuallyEq (f := e.symm) ?_ .rfl rfl
    exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      ((contMDiffWithinAt_id.congr hev (hev y hy)))
  have hcont := hec.continuousOn_tangentMapWithin (by simp) W.isOpen.uniqueMDiffOn
  have hsec := hcont.comp_continuous (hv.comp continuous_subtype_val) fun x : W ↦ x.2
  refine hsec.continuousAt.congr (Eventually.of_forall fun x ↦ ?_)
  have hx : e.symm x.1 = x := Subtype.ext (hev _ x.2)
  have hd : mfderivWithin surfaceModel surfaceModel e.symm (W : Set M) x.1 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have h1 : HasMFDerivWithinAt surfaceModel surfaceModel
        ((Subtype.val : W → M) ∘ e.symm) (W : Set M) x.1
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ((hasMFDerivAt_id x.1 : HasMFDerivAt surfaceModel surfaceModel id x.1 _)).hasMFDerivWithinAt
        |>.congr_mono hev (hev _ x.2) subset_rfl
    have hmd := (hec.mdifferentiableOn (by simp)) x.1 x.2
    have hu : UniqueMDiffWithinAt surfaceModel (W : Set M) x.1 :=
      W.isOpen.uniqueMDiffWithinAt x.2
    have h2 := mfderiv_comp_mfderivWithin (I' := surfaceModel)
      (I'' := surfaceModel) x.1 (g := (Subtype.val : W → M))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _) hmd hu
    rw [h1.mfderivWithin hu, mfderiv_subtypeVal_opens] at h2
    exact (ContinuousLinearMap.id_comp _).symm.trans h2.symm
  simp only [Function.comp_apply, tangentMapWithin, hd]
  exact congrArg (fun z : W ↦ (⟨z, v x.1⟩ : TangentBundle surfaceModel W)) hx

namespace SurfaceFraming

/-- The frame of a framed surface at a point, as a basis of the model plane. -/
def basis (σ : SurfaceFraming M) (x : M) : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank (σ.linearIndependent x) finrank_euclideanSpace_fin.symm

theorem basis_apply (σ : SurfaceFraming M) (x : M) (a : Fin 2) : σ.basis x a = σ.vec a x :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) a

/-- A framing on an open subset: the same vectors. -/
def restrict (σ : SurfaceFraming M) (W : Opens M) : SurfaceFraming W where
  vec a x := σ.vec a x.1
  continuous_vec a := continuous_vectorField_restrict (σ.continuous_vec a) W
  linearIndependent x := σ.linearIndependent x.1

/-- The orientation in which a framing is positive. -/
def toOrientation (σ : SurfaceFraming M) : ManifoldOrientation surfaceModel M where
  orient x := ((σ.basis x).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
  eventually_preserves x := by
    set b := fun y ↦ (σ.basis y).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
    have hb : ∀ y i, b y i = σ.vec (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) y := fun y i ↦
      (Basis.reindex_apply _ _ _).trans (σ.basis_apply y _)
    let g := fun y i ↦ tangentCoordChange surfaceModel y x y (b y i)
    have hgi : ∀ i, ContinuousAt (fun y ↦ g y i) x := fun i ↦ by
      simp only [g, hb]
      exact ((FiberBundle.continuousAt_totalSpace (x₀ := x) (EuclideanSpace ℝ (Fin 2))
        fun y ↦ (⟨y, σ.vec (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) y⟩ :
          TangentBundle surfaceModel M)).1 (σ.continuous_vec _).continuousAt).2
    have hdet : ContinuousAt (fun y ↦ (b x).det (g y)) x := by
      simp only [Basis.det_apply]
      exact (continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun i ↦
        continuousAt_pi.2 fun j ↦ ((b x).coord i).continuous_of_finiteDimensional.continuousAt.comp
          (hgi j))
    have h1 : (b x).det (g x) = 1 := by
      rw [show g x = ⇑(b x) from funext fun i ↦
        tangentCoordChange_self (mem_extChartAt_source x), Basis.det_self]
    filter_upwards [hdet.preimage_mem_nhds (isOpen_Ioi.mem_nhds
      (show (b x).det (g x) ∈ Ioi (0 : ℝ) from h1.symm ▸ Set.mem_Ioi.2 zero_lt_one))] with y hy
    refine (preservesOrientation_rayOfNeZero_iff _ _ rfl (b y)).2 ?_
    rw [Basis.det_self, one_mul]
    exact hy

end SurfaceFraming

/-- A framing or orientation on an open subset of the surface. -/
def SurfaceStructure.restrict : ∀ {k : SurfaceStructureKind} (_ : SurfaceStructure M k)
    (W : Opens M), SurfaceStructure W k
  | .framed, σ, W => SurfaceFraming.restrict σ W
  | .oriented, σ, W => ManifoldOrientation.restrict σ W

/-- The orientation of a framed or oriented surface. -/
def SurfaceStructure.toOrientation : ∀ {k : SurfaceStructureKind} (_ : SurfaceStructure M k),
    ManifoldOrientation surfaceModel M
  | .framed, σ => SurfaceFraming.toOrientation σ
  | .oriented, σ => σ

end Canon
