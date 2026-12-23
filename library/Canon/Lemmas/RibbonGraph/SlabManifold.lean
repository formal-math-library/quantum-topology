/-
The slab between two parallel planes of space, as an oriented 3-manifold with boundary.
-/
import Canon.RibbonGraph.SpaceOrientation
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The slab as an oriented manifold with boundary

The slab `ℝ² × [0, 1]`, the set of the points `(x, y, t)` of space of height `0 ≤ t ≤ 1`, is
convex with non-empty interior, so it is the model space of a model with corners.  As a manifold
over itself it is an oriented 3-manifold whose boundary consists of the bottom plane `t = 0` and
the top plane `t = 1`.  It is the manifold in which ribbon diagrams of the cube are ribbon graphs
with ends on the boundary.

## Main definitions

* `RibbonGraphB.SlabSpace`: the slab as a type.
* `RibbonGraphB.slabModel`: the model with corners of the slab in space.
* `RibbonGraphB.slabClamp`: the retraction of space onto the slab, which is the inverse of the
  model on the slab.
* `RibbonGraphB.slabOrientation`: the standard orientation of the slab.
* `RibbonGraphB.slabBottom`: the bottom plane of the slab.

## Main results

* `RibbonGraphB.mem_boundary_slab_iff`: the boundary of the slab consists of the points of
  heights `0` and `1`.
* `RibbonGraphB.mfderivWithin_slabClamp`: the differential of the retraction within a part of
  the slab is the identity.
* `RibbonGraphB.preservesAt_slabClamp`: the retraction preserves orientation at the points of
  height strictly between `0` and `1`.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The slab `ℝ² × [0, 1]`: the points `(x, y, t)` of space of height `0 ≤ t ≤ 1`. -/
abbrev SlabSpace : Type :=
  {p : ℝ × ℝ × ℝ // p.2.2 ∈ Icc (0 : ℝ) 1}

/-- The retraction of space onto the slab, which moves a point vertically to the nearest point
of the slab. -/
def slabClamp (p : ℝ × ℝ × ℝ) : SlabSpace :=
  ⟨(p.1, p.2.1, max 0 (min 1 p.2.2)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A point of the slab is kept by the retraction. -/
theorem coe_slabClamp_of_mem {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    (slabClamp p : ℝ × ℝ × ℝ) = p := by
  simp only [slabClamp, min_eq_right hp.2, max_eq_right hp.1]

/-- The retraction of a point of the slab, as a point of the slab. -/
theorem slabClamp_coe (x : SlabSpace) : slabClamp (x : ℝ × ℝ × ℝ) = x :=
  Subtype.ext (coe_slabClamp_of_mem x.2)

/-- The retraction onto the slab is continuous. -/
theorem continuous_slabClamp : Continuous slabClamp := by
  unfold slabClamp
  fun_prop

/-- The slab is convex. -/
theorem convex_slab : Convex ℝ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := by
  have h : {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} =
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) ⁻¹'
        Icc (0 : ℝ) 1 := rfl
  rw [h]
  exact (convex_Icc (0 : ℝ) 1).linear_preimage _

/-- The interior of the slab contains the points of height strictly between `0` and `1`. -/
theorem mem_interior_slab {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    p ∈ interior {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := by
  have ho : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  have hsub : {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (0 : ℝ) 1} ⊆
      {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := fun q hq => Ioo_subset_Icc_self hq
  exact interior_maximal hsub ho hp

/-- The model with corners of the slab: the inclusion of the slab in space, with the retraction
of space onto the slab as its inverse. -/
def slabModel : ModelWithCorners ℝ (ℝ × ℝ × ℝ) SlabSpace where
  toFun := Subtype.val
  invFun := slabClamp
  source := univ
  target := {p | p.2.2 ∈ Icc (0 : ℝ) 1}
  map_source' x _ := x.2
  map_target' _ _ := mem_univ _
  left_inv' x _ := slabClamp_coe x
  right_inv' _ hp := coe_slabClamp_of_mem hp
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    have h : range (Subtype.val : SlabSpace → ℝ × ℝ × ℝ) =
        {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := Subtype.range_coe
    change Convex ℝ (range (Subtype.val : SlabSpace → ℝ × ℝ × ℝ))
    rw [h]
    exact convex_slab
  nonempty_interior' := by
    have h : range (Subtype.val : SlabSpace → ℝ × ℝ × ℝ) =
        {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := Subtype.range_coe
    change (interior (range (Subtype.val : SlabSpace → ℝ × ℝ × ℝ))).Nonempty
    rw [h]
    exact ⟨(0, 0, 1 / 2), mem_interior_slab (by norm_num)⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_slabClamp

/-- The range of the model of the slab is the slab. -/
theorem range_slabModel : range slabModel = {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} :=
  Subtype.range_coe

/-- The standard orientation of the slab, for which the coordinate directions form a positive
basis at every point. -/
def slabOrientation : Manifold.Orientation slabModel SlabSpace :=
  Manifold.Orientation.ofModel slabModel spaceOrientation

/-- The bottom plane of the slab: its points of height `0`. -/
def slabBottom : Set SlabSpace :=
  {x | (x : ℝ × ℝ × ℝ).2.2 = 0}

/-- The top plane of the slab: its points of height `1`. -/
def slabTop : Set SlabSpace :=
  {x | (x : ℝ × ℝ × ℝ).2.2 = 1}

/-- The frontier of the slab consists of the two planes. -/
theorem frontier_slab : frontier {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} =
    {p : ℝ × ℝ × ℝ | p.2.2 = 0 ∨ p.2.2 = 1} := by
  have ho : IsOpenMap (fun p : ℝ × ℝ × ℝ => p.2.2) := isOpenMap_snd.comp isOpenMap_snd
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have h := ho.preimage_frontier_eq_frontier_preimage hc (Icc (0 : ℝ) 1)
  rw [frontier_Icc zero_le_one] at h
  exact h.symm

/-- The boundary of the slab consists of its points of height `0` and of height `1`. -/
theorem mem_boundary_slab_iff (x : SlabSpace) :
    x ∈ slabModel.boundary SlabSpace ↔
      (x : ℝ × ℝ × ℝ).2.2 = 0 ∨ (x : ℝ × ℝ × ℝ).2.2 = 1 := by
  change slabModel.IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, range_slabModel, frontier_slab]
  simp only [mfld_simps]
  rfl

/-- The retraction onto the slab is smooth on the slab, as a map of space into the manifold. -/
theorem contMDiffOn_slabClamp :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel ∞ slabClamp {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := by
  have h := ModelWithCorners.contMDiffOn_symm (I := slabModel) (n := ∞)
  rw [range_slabModel] at h
  exact h

/-- The retraction onto the slab is injective on the slab. -/
theorem injOn_slabClamp : InjOn slabClamp {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := by
  intro p hp q hq h
  have h1 := congrArg (Subtype.val : SlabSpace → ℝ × ℝ × ℝ) h
  rwa [coe_slabClamp_of_mem hp, coe_slabClamp_of_mem hq] at h1

/-- The differential of the retraction onto the slab within a part of the slab with unique
differentials is the identity. -/
theorem mfderivWithin_slabClamp {S : Set (ℝ × ℝ × ℝ)}
    (hS : S ⊆ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) {p : ℝ × ℝ × ℝ} (hp : p ∈ S)
    (hu : UniqueDiffWithinAt ℝ S p) (v : ℝ × ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabClamp S p v = v := by
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabClamp S p :=
    ((contMDiffOn_slabClamp.mono hS).mdifferentiableOn (by simp)) p hp
  rw [hd.mfderivWithin]
  have h1 : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel p slabClamp)
      ((extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm ⁻¹' S ∩ range 𝓘(ℝ, ℝ × ℝ × ℝ))
      (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) p p) = fderivWithin ℝ (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) S p := by
    simp only [writtenInExtChartAt, mfld_simps]
    refine fderivWithin_congr (fun q hq => ?_) ?_
    · exact coe_slabClamp_of_mem (hS hq)
    · exact coe_slabClamp_of_mem (hS hp)
  rw [h1, fderivWithin_id hu]
  rfl

/-- The part of the slab in an open set of space has unique differentials. -/
theorem uniqueDiffWithinAt_inter_slab {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ N ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) :
    UniqueDiffWithinAt ℝ (N ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) p := by
  have h : UniqueDiffOn ℝ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} :=
    uniqueDiffOn_convex convex_slab ⟨(0, 0, 1 / 2), mem_interior_slab (by norm_num)⟩
  rw [inter_comm]
  exact (h.inter hN) p ⟨hp.2, hp.1⟩

/-- The differential of the retraction onto the slab within the part of the slab in an open set
is the identity. -/
theorem mfderivWithin_slabClamp_inter {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ N ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) (v : ℝ × ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabClamp
      (N ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) p v = v :=
  mfderivWithin_slabClamp inter_subset_right hp (uniqueDiffWithinAt_inter_slab hN hp) v

/-- The differential of the retraction onto the slab within the part of the slab in an open set
is bijective. -/
theorem bijective_mfderivWithin_slabClamp_inter {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ N ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) :
    Function.Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabClamp
      (N ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1}) p) := by
  refine ⟨fun v w h => ?_, fun w => ⟨w, mfderivWithin_slabClamp_inter hN hp w⟩⟩
  exact ((mfderivWithin_slabClamp_inter hN hp v).symm.trans h).trans
    (mfderivWithin_slabClamp_inter hN hp w)

/-- At a point of height strictly between `0` and `1` the differential of the retraction onto the
slab is the identity. -/
theorem mfderiv_slabClamp {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabClamp p v = v := by
  have hn : {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 p :=
    mem_interior_iff_mem_nhds.1 (mem_interior_slab hp)
  rw [← mfderivWithin_of_mem_nhds hn]
  exact mfderivWithin_slabClamp subset_rfl (Ioo_subset_Icc_self hp)
    (uniqueDiffWithinAt_of_mem_nhds hn) v

/-- The retraction onto the slab preserves orientation at the points of height strictly between
`0` and `1`. -/
theorem preservesAt_slabClamp {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt slabOrientation
      slabClamp p := by
  refine ⟨LinearEquiv.refl ℝ _, fun v => (mfderiv_slabClamp hp v).symm, ?_⟩
  have h := (Manifold.Orientation.preservesAt_id
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) p)
  obtain ⟨A, hA, hAo⟩ := h
  have hA' : A = LinearEquiv.refl ℝ _ := by
    ext v : 1
    rw [hA, mfderiv_id]
    rfl
  subst hA'
  exact hAo

/-- A point of the slab goes to a boundary point of the bottom plane exactly when its height is
`0`. -/
theorem slabClamp_mem_boundary_inter_slabBottom_iff {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    slabClamp p ∈ slabModel.boundary SlabSpace ∩ slabBottom ↔ p.2.2 = 0 := by
  rw [mem_inter_iff, mem_boundary_slab_iff, slabBottom, mem_ofPred_eq, coe_slabClamp_of_mem hp]
  exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩

/-- A point of the slab goes to a boundary point outside the bottom plane exactly when its height
is `1`. -/
theorem slabClamp_mem_boundary_diff_slabBottom_iff {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    slabClamp p ∈ slabModel.boundary SlabSpace \ slabBottom ↔ p.2.2 = 1 := by
  rw [mem_sdiff, mem_boundary_slab_iff, slabBottom, mem_ofPred_eq, coe_slabClamp_of_mem hp]
  constructor
  · rintro ⟨h | h, h0⟩
    · exact absurd h h0
    · exact h
  · intro h
    exact ⟨Or.inr h, by rw [h]; exact one_ne_zero⟩

/-- A point of the slab goes to a boundary point of the top plane exactly when its height is
`1`. -/
theorem slabClamp_mem_boundary_inter_slabTop_iff {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    slabClamp p ∈ slabModel.boundary SlabSpace ∩ slabTop ↔ p.2.2 = 1 := by
  rw [mem_inter_iff, mem_boundary_slab_iff, slabTop, mem_ofPred_eq, coe_slabClamp_of_mem hp]
  exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩

/-- A point of the slab goes to a boundary point outside the top plane exactly when its height
is `0`. -/
theorem slabClamp_mem_boundary_diff_slabTop_iff {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    slabClamp p ∈ slabModel.boundary SlabSpace \ slabTop ↔ p.2.2 = 0 := by
  rw [mem_sdiff, mem_boundary_slab_iff, slabTop, mem_ofPred_eq, coe_slabClamp_of_mem hp]
  constructor
  · rintro ⟨h | h, h0⟩
    · exact h
    · exact absurd h h0
  · intro h
    exact ⟨Or.inl h, by rw [h]; exact zero_ne_one⟩

end RibbonGraphB
