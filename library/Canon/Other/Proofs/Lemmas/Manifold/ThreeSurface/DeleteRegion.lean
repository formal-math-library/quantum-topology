import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BandLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# Deleting walls with one label on both sides

An equivariant map on the regions of a labelled surface that takes the two sides of every
component in a part of the surface to one label labels what is left when this part is deleted,
agreeing with the labels off the surface. So a surface of least measure has no wall with one label
on both sides, whatever equivariant map labels its regions.

## Main results

* `Canon.TwoSidedCut.exists_labelling_compl_diff`
* `Canon.TwoSidedCut.exists_finset_forall_exists_smul`
* `Canon.IsLabelledSurface.exists_lt_of_ends_eq`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

variable {V : Type*} [MulAction (FundamentalGroup M x₀) V]

/-- An equivariant map of regions that takes both sides of every component in an open part of the
set to one label labels the complement of the rest. -/
theorem TwoSidedCut.exists_labelling_compl_diff [T2Space M] (C : TwoSidedCut M) {D : Set M}
    (hD : IsOpen (Subtype.val ⁻¹' D : Set C.surface)) (f : Piece x₀ C.surfaceᶜ → V)
    (hf : ∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P)
    (hfD : ∀ x (hx : x ∈ C.surface), x ∈ D → ∀ p : Quotient x₀ x,
      f (C.minus (Piece.of hx p)) = f (C.plus (Piece.of hx p))) :
    ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (C.surface \ D)ᶜ,
      ∀ x (h : x ∈ C.surfaceᶜ) (p : Quotient x₀ x),
        L.toFun x (fun hx => h hx.1) p = f (Piece.of h p) := by
  set W : Set M := C.collar '' (Prod.fst ⁻¹' (Subtype.val ⁻¹' D)) with hW
  let L₁ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) C.surfaceᶜ :=
    (Piece.labelling x₀ C.surfaceᶜ).mapLabel f hf
  let L₂ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W :=
    ((C.endLabelling x₀ (one_ne_zero (α := ℝ))).mapLabel f hf).restrict (image_subset_range _ _)
  have hagree : ∀ x (h₁ : x ∈ C.surfaceᶜ) (h₂ : x ∈ W) (p : Quotient x₀ x),
      L₁.toFun x h₁ p = L₂.toFun x h₂ p := by
    intro x h₁ h₂ p
    obtain ⟨⟨s, t⟩, hs, rfl⟩ := h₂
    have ht : t ≠ 0 := fun h => h₁ (C.collar_mem_surface_iff.2 h)
    show f (Piece.of h₁ p) = f (C.plus (C.collarLabelling.toFun _ (mem_range_self (s, t)) p))
    rw [C.collarLabelling_collar]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [← C.side_edgeAt (neg_ne_zero.2 one_ne_zero) ht (by linarith) p]
      exact hfD _ _ hs _
    · rw [← C.side_edgeAt one_ne_zero ht (by linarith) p]
  refine ⟨(L₁.union L₂ C.isCompact.isClosed.isOpen_compl
    (C.isOpenEmbedding.isOpenMap _ (hD.preimage continuous_fst)) hagree).restrict fun x hx => ?_,
    fun x h p => dif_pos h⟩
  by_cases hxS : x ∈ C.surface
  · exact .inr ⟨(⟨x, hxS⟩, 0), not_not.1 fun h => hx ⟨hxS, h⟩, C.collar_zero ⟨x, hxS⟩⟩
  · exact .inl hxS

omit [MulAction (FundamentalGroup M x₀) V] in
/-- Finitely many walls meet every orbit of walls. -/
theorem TwoSidedCut.exists_finset_forall_exists_smul [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (C : TwoSidedCut M) :
    ∃ R : Finset (Piece x₀ C.surface),
      ∀ e, ∃ e' ∈ R, ∃ g : FundamentalGroup M x₀, g • e' = e := by
  classical
  have := C.locallyPathConnectedSpace_surface
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun s : C.surface => pathComponent s)
    (fun s => IsOpen.pathComponent s) fun s _ => mem_iUnion.2 ⟨s, mem_pathComponent_self s⟩
  refine ⟨F.image fun s : C.surface => Piece.of s.2 (qmk (PathConnectedSpace.somePath x₀ (s : M))),
    fun e => ?_⟩
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨s, hsF, ⟨η⟩⟩ := mem_iUnion₂.1 (hF (mem_univ (⟨x, hx⟩ : C.surface)))
  obtain ⟨k, hk⟩ := exists_loop_trans_eq
    ((qmk (PathConnectedSpace.somePath x₀ (s : M))).trans (qmk (η.map continuous_subtype_val))) p
  refine ⟨_, Finset.mem_image_of_mem _ hsF, k⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv, ← hk, ← Path.Homotopic.Quotient.trans_assoc]
  exact (Piece.of_trans s.2 hx _ _ fun u => (η u).2).symm

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- If an equivariant map on the regions gives one label to the two sides of some wall, deleting
the walls with this property leaves a smaller labelled surface. -/
theorem IsLabelledSurface.exists_lt_of_ends_eq [T2Space M] [CompactSpace M] (C : TwoSidedCut M)
    {E : Type*} {actE : FundamentalGroup M x₀ → E → E}
    (hL : IsLabelledSurface (fun g (v : V) => g • v) actE C.surface) (f : Piece x₀ C.surfaceᶜ → V)
    (hf : ∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P) {e : Piece x₀ C.surface}
    (he : f (C.minus e) = f (C.plus e)) :
    ∃ S', IsLabelledSurface (fun g (v : V) => g • v) actE S' ∧ S' ⊆ C.surface ∧
      surfaceMeasure S' < surfaceMeasure C.surface := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have := C.locallyPathConnectedSpace_surface
  obtain ⟨hS, -, ⟨Ls⟩⟩ := hL
  set D₀ : Set C.surface := {s | ∃ p : Quotient x₀ (s : M),
    f (C.minus (Piece.of s.2 p)) = f (C.plus (Piece.of s.2 p))}
  have hjoin : ∀ s t : C.surface, Joined s t → s ∈ D₀ → t ∈ D₀ := by
    rintro s t ⟨η⟩ ⟨p, h⟩
    refine ⟨p.trans (qmk (η.map continuous_subtype_val)), ?_⟩
    rwa [Piece.of_trans s.2 t.2 p _ fun u => (η u).2]
  have hopen : IsOpen D₀ := isOpen_iff_mem_nhds.2 fun s hs =>
    Filter.mem_of_superset ((IsOpen.pathComponent s).mem_nhds (mem_pathComponent_self s))
      fun t ht => hjoin s t ht hs
  have hclosed : IsClosed D₀ := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs =>
    Filter.mem_of_superset ((IsOpen.pathComponent s).mem_nhds (mem_pathComponent_self s))
      fun t ht h => hs (hjoin t s (Joined.symm ht) h))
  set D : Set M := Subtype.val '' D₀
  have hpre : (Subtype.val ⁻¹' D : Set C.surface) = D₀ :=
    preimage_image_eq D₀ Subtype.val_injective
  have hsurf : IsClosed C.surface := C.isCompact.isClosed
  have hD : IsClosed D := hsurf.isClosedMap_subtype_val _ hclosed
  have hrest : IsClosed (C.surface \ D) := by
    rw [show C.surface \ D = Subtype.val '' D₀ᶜ by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]]
    exact hsurf.isClosedMap_subtype_val _ hopen.isClosed_compl
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨L', -⟩ := C.exists_labelling_compl_diff (hpre ▸ hopen) f hf fun y hy hyD q => by
    obtain ⟨q₀, hq₀⟩ : (⟨y, hy⟩ : C.surface) ∈ D₀ := hpre ▸ hyD
    obtain ⟨k, rfl⟩ := exists_loop_trans_eq q₀ q
    rw [show Piece.of hy (k.toPath.trans q₀) = k⁻¹ • Piece.of hy q₀ by
      rw [Piece.smul_of, inv_inv], C.minus_smul, C.plus_smul, hf, hf, hq₀]
  obtain ⟨hS', hlt⟩ :=
    hS.surfaceMeasure_diff_lt_of_isClosed hD hrest ⟨x, hx, ⟨x, hx⟩, ⟨p, he⟩, rfl⟩
  exact ⟨_, ⟨hS', ⟨L'⟩, ⟨Ls.restrict sdiff_subset⟩⟩, sdiff_subset, hlt⟩

end Canon

end
