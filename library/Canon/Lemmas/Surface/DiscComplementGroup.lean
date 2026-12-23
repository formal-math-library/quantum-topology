/-
The complement of a closed disc in a compact surface has a finitely generated fundamental group.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Surface.DiscPush

/-!
# The complement of a closed disc in a compact surface

Let `N` be a compact Hausdorff surface and `D` an open embedding of the plane into `N`.  The
complement of the closed disc `D '' closedBall 0 1` is not compact, but it deformation retracts
onto the complement of the open disc `D '' ball 0 2`, which is: the points `D v` with
`1 < ‖v‖ < 2` are pushed radially out to the circle of radius `2`.  A compact, locally
path-connected, semilocally simply connected space has a finitely generated fundamental group.

## Main result

* `Surface.fg_fundamentalGroup_compl_image_closedBall`: the fundamental group of the complement
  of the closed disc is finitely generated, when this complement is path-connected.
-/

open Set Metric Topology unitInterval

namespace Surface

variable {N : Type*} {D : EuclideanSpace ℝ (Fin 2) → N}

/-- **The complement of a closed disc in a compact surface has a finitely generated fundamental
group.**  Let `N` be a compact Hausdorff surface and `D` an open embedding of the plane into `N`.
If the complement of the image of the closed unit disc is path-connected, its fundamental group
is finitely generated: the complement deformation retracts onto the complement of the image of
the open disc of radius `2`, which is compact. -/
theorem fg_fundamentalGroup_compl_image_closedBall [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] (hD : IsOpenEmbedding D)
    (hX : IsPathConnected (D '' closedBall 0 1)ᶜ) (x : ↥(D '' closedBall 0 1)ᶜ) :
    Group.FG (FundamentalGroup ↥(D '' closedBall 0 1)ᶜ x) := by
  have hinj := hD.injective
  have hcl1 : IsClosed (D '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed
  have hop2 : IsOpen (D '' ball 0 2) := hD.isOpenMap _ isOpen_ball
  let U : TopologicalSpace.Opens N := ⟨(D '' closedBall 0 1)ᶜ, hcl1.isOpen_compl⟩
  let C : Set N := (D '' ball 0 2)ᶜ
  have hCU : C ⊆ (D '' closedBall 0 1)ᶜ :=
    compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num)))
  -- the inclusion of the compact core, the retraction onto it and the deformation
  let ι : C(↥C, ↥U) := ⟨fun c => ⟨c.1, hCU c.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hpush : Continuous fun q : ℝ × ↥U => discPush D q.1 (q.2 : N) :=
    (continuousOn_discPush hD).comp_continuous (f := fun q : ℝ × ↥U => (q.1, (q.2 : N)))
      (by fun_prop) fun q => q.2.2
  let r : C(↥U, ↥C) := ⟨fun y => ⟨discPush D 1 y, discPush_one_notMem_image_ball hinj y.2⟩,
    (hpush.comp (by fun_prop : Continuous fun y : ↥U => ((1 : ℝ), y))).subtype_mk _⟩
  have hrι : ∀ c, r (ι c) = c := fun c =>
    Subtype.ext (discPush_of_notMem_image_ball hinj c.2 1)
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥U) (ι.comp r) :=
    { toFun := fun q => ⟨discPush D (q.1 : ℝ) (q.2 : N),
        discPush_notMem_image_closedBall hinj q.1.2.1 q.2.2⟩
      continuous_toFun := (hpush.comp (by fun_prop :
        Continuous fun q : I × ↥U => ((q.1 : ℝ), q.2))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (discPush_zero hinj _)
      map_one_left := fun y => rfl }
  let he : ContinuousMap.HomotopyEquiv ↥C ↥U :=
    { toFun := ι
      invFun := r
      left_inv := by
        have h : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext hrι
        rw [h]
      right_inv := ContinuousMap.Homotopic.symm ⟨H⟩ }
  have hUpc : PathConnectedSpace ↥U := isPathConnected_iff_pathConnectedSpace.1 hX
  have hNl : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) N
  have hUl : LocallyPathConnectedSpace ↥U := U.isOpen.locallyPathConnectedSpace
  have h1 : CompactSpace ↥C := isCompact_iff_compactSpace.1 hop2.isClosed_compl.isCompact
  have h2 : LocallyPathConnectedSpace ↥C :=
    (Topology.IsQuotientMap.of_inverse ι.continuous r.continuous hrι).locallyPathConnectedSpace
  have h3 : PathConnectedSpace ↥C :=
    Function.Surjective.pathConnectedSpace (fun c => ⟨ι c, hrι c⟩) r.continuous
  have h4 : SemilocallySimplyConnected ↥C :=
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) ↥U).of_retraction ι r hrι
  have h5 : Group.FG (FundamentalGroup ↥C (r x)) := h4.fundamentalGroup_fg _
  let f₁ := FundamentalGroup.mulEquivOfHomotopyEquiv he (r x)
  let f₂ := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (he (r x)) x)
  exact Group.fg_of_surjective (f := (f₁.trans f₂).toMonoidHom) (f₁.trans f₂).surjective

end Surface
