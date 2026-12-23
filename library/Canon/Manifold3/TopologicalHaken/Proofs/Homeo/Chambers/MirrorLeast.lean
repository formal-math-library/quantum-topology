/-
Deletions from a mirror surface of least measure.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Walls
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.DeleteRegion
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Deleting components of mirror surfaces

Part of a mirror surface may be deleted when labels of the complement of the rest are at hand
that agree off it and lie in the given sets on the boundary.  So when the surface has least
measure, the regions on the two sides of each wall have different labels.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.exists_diff`: the deletion.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.regionLabel_ne`: two labels at each wall.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon (Labelling Piece TwoSidedCut manifoldBoundary surfaceMeasure IsSmoothTwoSidedSurface
  IsPi1Injective)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- A part that is closed with closed rest of a π₁-injective set is π₁-injective. -/
theorem isPi1Injective_of_isClosed_sdiff {M : Type*} [TopologicalSpace M] {S A : Set M}
    (hS : IsPi1Injective S) (hAS : A ⊆ S) (hA : IsClosed A) (hrest : IsClosed (S \ A)) :
    IsPi1Injective A := by
  classical
  intro a
  let i : C(A, S) := ⟨inclusion hAS, continuous_inclusion hAS⟩
  -- a retraction of the set onto the part
  have hclopen : IsClopen (Subtype.val ⁻¹' A : Set S) := by
    refine ⟨hA.preimage continuous_subtype_val, ?_⟩
    rw [show (Subtype.val ⁻¹' A : Set S) = (Subtype.val ⁻¹' (S \ A))ᶜ by ext; simp]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  let r : C(S, A) := ⟨fun s => if h : (s : M) ∈ A then ⟨s, h⟩ else a, by
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases hs : (s : M) ∈ A
    · refine ContinuousOn.continuousAt ?_ (hclopen.2.mem_nhds hs)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (p := (· ∈ A)) (fun z => z.2) |>.congr fun z => ?_
      simp only [Set.domRestrict_apply, dif_pos (show (z.1 : M) ∈ A from z.2)]
      rfl
    · refine continuousAt_const.congr (f := fun _ => a) ?_
      filter_upwards [hclopen.1.isOpen_compl.mem_nhds hs] with z hz
      rw [dif_neg (show (z : M) ∉ A from hz)]⟩
  have hri : r.comp i = ContinuousMap.id A := ContinuousMap.ext fun z => dif_pos z.2
  have hi : Function.Injective (FundamentalGroup.map i a) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := r)
      (hri ▸ Canon.fundamentalGroup_map_id_injective a)
  refine fun p q h => hi (hS (i a) ?_)
  rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- A closed part may be deleted when labels of the new complement agree off it with the old ones
and lie in the sets at its boundary points. -/
theorem exists_diff (S : MirrorSurface T B) {K : Set M} (hK : IsClosed K)
    (hS' : IsSmoothTwoSidedSurface (S.surface \ K))
    (L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (S.surface \ K)ᶜ)
    (hL' : ∀ x hx' (hx : x ∈ S.surfaceᶜ), x ∉ K → ∀ p,
      L'.toFun x hx' p = S.label.toFun x hx p)
    (hmem : ∀ x ∈ K, ∀ (hb : x ∈ manifoldBoundary 3 M) hx p,
      L'.toFun x hx p ∈ B.toFun x hb p) :
    ∃ S' : MirrorSurface T B, S'.surface = S.surface \ K := by
  have hrest : IsClosed (S.surface \ (S.surface \ K)) := by
    rw [sdiff_sdiff_right_self]
    exact S.isSurface.1.inter hK
  refine ⟨{
    surface := S.surface \ K
    isSurface := hS'
    isPi1Injective :=
      isPi1Injective_of_isClosed_sdiff S.isPi1Injective sdiff_subset hS'.1 hrest
    noSphere := fun x hx => ?_
    label := L'
    edge := S.edge.restrict sdiff_subset
    edge_adj := fun x hx p => S.edge_adj x hx.1 p
    near := fun y hy p => ?_
    label_mem := fun x hx hb p => ?_
    edge_mem := fun x hx hb p => S.edge_mem x hx.1 hb p }, rfl⟩
  · -- the components of the rest are components
    have hcomp : connectedComponentIn (S.surface \ K) x = connectedComponentIn S.surface x := by
      refine (connectedComponentIn_mono x sdiff_subset).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx.1) fun z hz => ?_)
      by_contra hzK
      have hz' : z ∈ S.surface \ (S.surface \ K) :=
        ⟨connectedComponentIn_subset _ _ hz, hzK⟩
      obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
        (S.surface \ K) _ hS'.1 hrest (fun w hw => (em (w ∈ S.surface \ K)).imp id
          fun h => ⟨connectedComponentIn_subset _ _ hw, h⟩)
        ⟨x, mem_connectedComponentIn hx.1, hx⟩ ⟨z, hz, hz'⟩
      exact hw2.2 hw1
    exact hcomp ▸ S.noSphere x hx.1
  · obtain ⟨O, hO, hyO, hends⟩ := S.near y hy.1 p
    refine ⟨O \ K, hO.sdiff hK, ⟨hyO, hy.2⟩, fun x hx η hη => ?_⟩
    have hxK : x ∉ K := η.target ▸ (hη 1).2
    rw [hL' x hx (fun h => hx ⟨h, hxK⟩) hxK]
    exact hends x _ η fun t => (hη t).1
  · by_cases hxK : x ∈ K
    · exact hmem x hxK hb hx p
    · rw [hL' x hx (fun h => hx ⟨h, hxK⟩) hxK]
      exact S.label_mem x _ hb p

/-- In a surface of least measure the regions on the two sides of a wall have different
labels. -/
theorem IsLeast.regionLabel_ne [T2Space M] [CompactSpace M] {S : MirrorSurface T B}
    (h : S.IsLeast) (C : TwoSidedCut M) (hC : C.surface = S.surface) (e : Piece x₀ C.surface) :
    S.regionLabel C hC (C.minus e) ≠ S.regionLabel C hC (C.plus e) := fun he => by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have := C.locallyPathConnectedSpace_surface
  set f := S.regionLabel C hC
  have hf : ∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P := S.regionLabel_smul C hC
  set D₀ : Set C.surface := {s | ∃ p : Path.Homotopic.Quotient x₀ (s : M),
    f (C.minus (Piece.of s.2 p)) = f (C.plus (Piece.of s.2 p))}
  have hjoin : ∀ s t : C.surface, Joined s t → s ∈ D₀ → t ∈ D₀ := fun s t ⟨η⟩ ⟨p, hp⟩ =>
    ⟨p.trans (qmk (η.map continuous_subtype_val)),
      by rwa [Piece.of_trans s.2 t.2 p _ fun u => (η u).2]⟩
  have hD₀ : IsClopen D₀ := by
    refine ⟨isOpen_compl_iff.1 ?_, ?_⟩ <;> refine isOpen_iff_mem_nhds.2 fun s hs =>
      Filter.mem_of_superset ((IsOpen.pathComponent s).mem_nhds (mem_pathComponent_self s))
        fun t ht => ?_
    · exact fun ht' => hs (hjoin t s (Joined.symm ht) ht')
    · exact hjoin s t ht hs
  set D : Set M := Subtype.val '' D₀
  have hpre : (Subtype.val ⁻¹' D : Set C.surface) = D₀ :=
    preimage_image_eq D₀ Subtype.val_injective
  have hsurf : IsClosed C.surface := C.isCompact.isClosed
  have hD : IsClosed D := hsurf.isClosedMap_subtype_val _ hD₀.1
  obtain ⟨L, hL⟩ := C.exists_labelling_compl_diff (hpre ▸ hD₀.2) f hf fun y hy hyD q => by
    obtain ⟨q₀, hq₀⟩ : (⟨y, hy⟩ : C.surface) ∈ D₀ := hpre ▸ hyD
    obtain ⟨k, rfl⟩ := Canon.exists_loop_trans_eq q₀ q
    rw [show Piece.of hy (k.toPath.trans q₀) = k⁻¹ • Piece.of hy q₀ by
      rw [Piece.smul_of, inv_inv], C.minus_smul, C.plus_smul, hf, hf, hq₀]
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  have hDS : D ⊆ S.surface := by
    rintro _ ⟨s, -, rfl⟩
    exact hC ▸ s.2
  have hrest : IsClosed (S.surface \ D) := by
    rw [← hC, show C.surface \ D = Subtype.val '' D₀ᶜ by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]]
    exact hsurf.isClosedMap_subtype_val _ hD₀.2.isClosed_compl
  obtain ⟨hS', hlt⟩ := S.isSurface.surfaceMeasure_diff_lt_of_isClosed hD hrest
    ⟨x, hC ▸ hx, ⟨⟨x, hx⟩, ⟨p, he⟩, rfl⟩⟩
  have hsub : (S.surface \ D)ᶜ ⊆ (C.surface \ D)ᶜ := by rw [hC]
  have hmem : ∀ y ∈ D, ∀ (hb : y ∈ manifoldBoundary 3 M) hy q,
      (L.restrict hsub).toFun y hy q ∈ B.toFun y hb q := by
    intro y hyD hb hy q
    obtain ⟨O, hO, hyO, hnear⟩ := S.near y (hDS hyD) q
    have hyC : y ∈ C.surface := hC.symm ▸ hDS hyD
    have hline : Continuous fun t : ℝ => C.collar (⟨y, hyC⟩, t) :=
      C.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hline) 0
      (show C.collar (⟨y, hyC⟩, 0) ∈ O by rw [C.collar_zero]; exact hyO)
    let η : Path y (C.collar (⟨y, hyC⟩, r / 2)) :=
      { toFun := fun t => C.collar (⟨y, hyC⟩, t * (r / 2))
        continuous_toFun := hline.comp (continuous_subtype_val.mul continuous_const)
        source' := by simp [C.collar_zero]
        target' := by simp }
    have hout : C.collar (⟨y, hyC⟩, r / 2) ∈ C.surfaceᶜ := fun h =>
      (by linarith : r / 2 ≠ 0) (C.collar_mem_surface_iff.1 h)
    have hη : ∀ t, η t ∈ (C.surface \ D)ᶜ := fun t ht => by
      have h0 : (t : ℝ) * (r / 2) = 0 := C.collar_mem_surface_iff.1 ht.1
      refine ht.2 ?_
      show C.collar (⟨y, hyC⟩, (t : ℝ) * (r / 2)) ∈ D
      rwa [h0, C.collar_zero]
    show L.toFun y _ q ∈ _
    rw [← L.map_path y _ _ (fun h => hout h.1) q η hη, hL _ hout]
    show S.label.toFun _ _ _ ∈ _
    rcases hnear _ (hC ▸ hout) η fun t => hball (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1,
        abs_of_pos (half_pos hr)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (half_pos hr).le t.2.2) (half_lt_self hr))
      with h1 | h1
    · exact h1.symm ▸ (S.edge_mem y (hDS hyD) hb q).1
    · exact h1.symm ▸ (S.edge_mem y (hDS hyD) hb q).2
  obtain ⟨S', hS'eq⟩ := S.exists_diff hD hS' (L.restrict hsub)
    (fun y _ hy _ q => (hL y (hC.symm ▸ hy) q).trans (S.regionLabel_of C hC _ q)) hmem
  exact h.not_lt S' (hS'eq ▸ hlt)

end MirrorSurface

end LowDimensionalTopology.Chambers
