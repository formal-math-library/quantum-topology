import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.PlacedOrientation

/-!
# Two copies of a cut-off complex in a double

A complex with ideal vertices is cut off along the cells of these vertices. A closed manifold is
made of two copies of it when it is covered by two images, meeting exactly in the boundaries of
the cells with the same points, and the copies have opposite orientations.

## Main definitions

* `Canon.TruncatedGluing.cutSpace`, `offIdeal`: the complex without the open, the closed cells;
* `Canon.TruncatedGluing.IsDoubleCopies`: two copies make the manifold.

## Main results

* `Canon.TruncatedGluing.IsDoubleCopies.isCellChart`: each copy is a cell chart;
* `Canon.TruncatedGluing.IsDoubleCopies.swap`: the copies may be exchanged.
-/

open Set Topology Function Filter
open scoped Manifold

noncomputable section

namespace Canon.TruncatedGluing

open ChainMail

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The complex without the open cells of the ideal vertices. -/
def cutSpace (T : OrientedSingularManifold V) (I : Set V) : Set (ChainMail.Space T) :=
  {x | ∀ i ∈ I, x ∉ _root_.interior (vertexCell T i)}

/-- The complex without the closed cells of the ideal vertices. -/
def offIdeal (T : OrientedSingularManifold V) (I : Set V) : Set (ChainMail.Space T) :=
  {x | ∀ i ∈ I, x ∉ vertexCell T i}

variable {T : OrientedSingularManifold V} {I : Set V}

/-- The complex without the open cells is closed. -/
theorem isClosed_cutSpace : IsClosed (cutSpace T I) := by
  simp only [cutSpace, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isOpen_interior.isClosed_compl

/-- The complex without the closed cells is open. -/
theorem isOpen_offIdeal : IsOpen (offIdeal T I) := by
  simp only [offIdeal, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    (isClosed_vertexCell i).isOpen_compl

/-- The closed cells hold the open ones. -/
theorem offIdeal_subset_cutSpace : offIdeal T I ⊆ cutSpace T I :=
  fun _ hx i hi h => hx i hi (interior_subset h)

/-- The points off all cells are off those of the ideal vertices. -/
theorem offCells_subset_offIdeal : offCells T ⊆ offIdeal T I := fun _ hx i _ => hx i

variable (T I) in
/-- Two maps make a closed oriented manifold of two copies of the cut-off complex: they are
embeddings with union the manifold, meeting exactly in the boundaries of the cells, where they
agree, and the second reverses the orientation that the first gives. -/
structure IsDoubleCopies (D : ClosedOrientedManifold 3)
    (h h' : ChainMail.Space T → D.carrier) : Prop where
  continuousOn_left : ContinuousOn h (cutSpace T I)
  continuousOn_right : ContinuousOn h' (cutSpace T I)
  injOn_left : InjOn h (cutSpace T I)
  injOn_right : InjOn h' (cutSpace T I)
  union_eq : h '' cutSpace T I ∪ h' '' cutSpace T I = univ
  eq_iff : ∀ x ∈ cutSpace T I, ∀ y ∈ cutSpace T I,
    h x = h' y ↔ x = y ∧ ∃ i ∈ I, x ∈ vertexCell T i
  reversing : ∀ g : D.carrier → ChainMail.Space T, LeftInvOn g h (offIdeal T I) →
    ∀ x ∈ offIdeal T I,
      IsTopologicallyOrientationPreservingAt D.orientation (-D.orientation) (h' ∘ g) (h x)

namespace IsDoubleCopies

variable {D : ClosedOrientedManifold 3} {h h' : ChainMail.Space T → D.carrier}
  (hd : IsDoubleCopies T I D h h')
include hd

/-- The image of the first copy off the closed cells is what the second copy leaves. -/
theorem image_offIdeal : h '' offIdeal T I = (h' '' cutSpace T I)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, e⟩
    obtain ⟨-, i, hi, hxi⟩ := (hd.eq_iff x (offIdeal_subset_cutSpace hx) z hz).1 e.symm
    exact hx i hi hxi
  · intro hy
    rcases hd.union_eq.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | hy'
    · exact ⟨x, fun i hi hxi => hy ⟨x, hx,
        ((hd.eq_iff x hx x hx).2 ⟨rfl, i, hi, hxi⟩).symm⟩, rfl⟩
    · exact absurd hy' hy

/-- The first copy off the closed cells is an open embedding. -/
theorem isOpenEmbedding_left : IsOpenEmbedding ((offIdeal T I).domRestrict h) := by
  have : CompactSpace (cutSpace T I) := isCompact_iff_compactSpace.1 isClosed_cutSpace.isCompact
  have he : IsClosedEmbedding ((cutSpace T I).domRestrict h) :=
    (continuousOn_iff_continuous_domRestrict.1 hd.continuousOn_left).isClosedEmbedding
      (injOn_iff_injective.1 hd.injOn_left)
  refine ⟨he.isEmbedding.comp (Topology.IsEmbedding.inclusion offIdeal_subset_cutSpace), ?_⟩
  rw [range_domRestrict, hd.image_offIdeal]
  exact (isClosed_cutSpace.isCompact.image_of_continuousOn
    hd.continuousOn_right).isClosed.isOpen_compl

/-- The first copy is a cell chart. -/
theorem isCellChart : IsCellChart h :=
  ⟨hd.isOpenEmbedding_left.comp (IsOpenEmbedding.inclusion offCells_subset_offIdeal
    (isOpen_offCells.preimage continuous_subtype_val))⟩

/-- The two copies may be exchanged. -/
theorem swap [Nonempty (ChainMail.Space T)] : IsDoubleCopies T I D h' h where
  continuousOn_left := hd.continuousOn_right
  continuousOn_right := hd.continuousOn_left
  injOn_left := hd.injOn_right
  injOn_right := hd.injOn_left
  union_eq := (union_comm _ _).trans hd.union_eq
  eq_iff x hx y hy := by
    rw [eq_comm, hd.eq_iff y hy x hx]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  reversing g' hg' x hx := by
    set g := invFunOn h (offIdeal T I)
    have hg : LeftInvOn g h (offIdeal T I) :=
      (hd.injOn_left.mono offIdeal_subset_cutSpace).leftInvOn_invFunOn
    have hU : IsOpen (h '' offIdeal T I) := hd.image_offIdeal ▸
      (isClosed_cutSpace.isCompact.image_of_continuousOn
        hd.continuousOn_right).isClosed.isOpen_compl
    have hd' : h' '' offIdeal T I = (h '' cutSpace T I)ᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
        obtain ⟨rfl, i, hi, hwi⟩ := (hd.eq_iff w hw z (offIdeal_subset_cutSpace hz)).1 e
        exact hz i hi hwi
      · intro hy
        rcases hd.union_eq.symm.subset (mem_univ y) with hy' | ⟨z, hz, rfl⟩
        · exact absurd hy' hy
        · exact ⟨z, fun i hi hzi => hy ⟨z, hz, (hd.eq_iff z hz z hz).2 ⟨rfl, i, hi, hzi⟩⟩,
            rfl⟩
    have hU' : IsOpen (h' '' offIdeal T I) := hd' ▸
      (isClosed_cutSpace.isCompact.image_of_continuousOn
        hd.continuousOn_left).isClosed.isOpen_compl
    have hcont : ∀ {k : ChainMail.Space T → D.carrier} {s : D.carrier → ChainMail.Space T},
        ContinuousOn k (cutSpace T I) → InjOn k (cutSpace T I) →
        LeftInvOn s k (offIdeal T I) → ContinuousOn s (k '' offIdeal T I) := fun hk hki hs =>
      ((continuousOn_invFunOn isClosed_cutSpace.isCompact hk hki).mono
        (image_mono offIdeal_subset_cutSpace)).congr (by
          rintro _ ⟨z, hz, rfl⟩
          rw [hs hz, hki.leftInvOn_invFunOn (offIdeal_subset_cutSpace hz)])
    have hmap : MapsTo g (h '' offIdeal T I) (offIdeal T I) := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [hg hz]
    have hmap' : MapsTo g' (h' '' offIdeal T I) (offIdeal T I) := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [hg' hz]
    have hinj : InjOn g (h '' offIdeal T I) := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      rw [hg hz, hg hw] at e
      rw [e]
    have hinj' : InjOn g' (h' '' offIdeal T I) := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      rw [hg' hz, hg' hw] at e
      rw [e]
    have hid : IsTopologicallyOrientationPreservingAt D.orientation D.orientation
        (id : D.carrier → D.carrier) (h x) :=
      isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
        continuousOn_id injective_id.injOn mdifferentiableAt_id (by
          rw [show differential (𝓡 3) (𝓡 3) (id : D.carrier → D.carrier) (h x) =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) from mfderiv_id]
          exact preservesOrientation_id _)
    have hcancel : IsTopologicallyOrientationPreservingAt D.orientation D.orientation
        ((h ∘ g') ∘ (h' ∘ g)) (h x) := hid.congr (eventuallyEq_of_mem
      (hU.mem_nhds (mem_image_of_mem h hx)) fun y ⟨z, hz, e⟩ => by
        subst e
        show h z = h (g' (h' (g (h z))))
        rw [hg hz, hg' hz])
    have key := (isTopologicallyOrientationPreservingAt_comp_iff (g := h ∘ g') hU
      (mem_image_of_mem h hx)
      ((hd.continuousOn_right.mono offIdeal_subset_cutSpace).comp
        (hcont hd.continuousOn_left hd.injOn_left hg) hmap)
      ((hd.injOn_right.mono offIdeal_subset_cutSpace).comp hinj hmap) hU'
      (show h' (g (h x)) ∈ _ by rw [hg hx]; exact mem_image_of_mem h' hx)
      ((hd.continuousOn_left.mono offIdeal_subset_cutSpace).comp
        (hcont hd.continuousOn_right hd.injOn_right hg') hmap')
      ((hd.injOn_left.mono offIdeal_subset_cutSpace).comp hinj' hmap')
      (hd.reversing g hg x hx)).1 hcancel
    rw [comp_apply, hg hx] at key
    have key' := key.neg
    rwa [neg_neg] at key'

end IsDoubleCopies

end Canon.TruncatedGluing

end
