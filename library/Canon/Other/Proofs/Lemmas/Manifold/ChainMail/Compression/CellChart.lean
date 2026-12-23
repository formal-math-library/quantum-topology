import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Shift

/-!
# Charts off the cells of the vertices

Away from the cells of the vertices a singular complex of dimension three looks like a manifold,
whatever the vertices are. A cell chart is a map of the complex that embeds this part openly.

## Main definitions

* `Canon.ChainMail.offCells`: the points off all cells of vertices;
* `Canon.ChainMail.IsCellChart`: a map embedding them openly.
-/

open Set Topology Function

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

variable (T) in
/-- The points off all cells of vertices. -/
def offCells : Set (Space T) := {x | ∀ v, x ∉ vertexCell T v}

/-- The points off the cells form an open set. -/
theorem isOpen_offCells : IsOpen (offCells T) := by
  simp only [offCells, ofPred_forall]
  exact isOpen_iInter_of_finite fun v => (isClosed_vertexCell v).isOpen_compl

/-- Below height `1/2` there are no cells of vertices. -/
theorem mem_offCells_of_height_lt [Nontrivial V] {x : Space T} (h : height x < 1 / 2) :
    x ∈ offCells T :=
  fun _ hv => h.not_ge ((mem_highSet_iff_cutHeight (by norm_num) x).1 hv.1)

/-- A map of the complex is a cell chart if it embeds the points off the cells openly. -/
structure IsCellChart {X : Type*} [TopologicalSpace X] (h : Space T → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding ((offCells T).domRestrict h)

variable {X : Type*} [TopologicalSpace X] {h : Space T → X}

/-- A homeomorphism is a cell chart. -/
theorem isCellChart_homeomorph (h : Space T ≃ₜ X) : IsCellChart h :=
  ⟨h.isOpenEmbedding.comp isOpen_offCells.isOpenEmbedding_subtypeVal⟩

namespace IsCellChart

variable (hh : IsCellChart h) {O : Set (Space T)}
include hh

/-- A cell chart is continuous off the cells. -/
theorem continuousOn : ContinuousOn h (offCells T) :=
  continuousOn_iff_continuous_domRestrict.2 hh.isOpenEmbedding.continuous

/-- A cell chart is injective off the cells. -/
theorem injOn : InjOn h (offCells T) := injOn_iff_injective.2 hh.isOpenEmbedding.injective

/-- A cell chart carries open sets off the cells to open sets. -/
theorem isOpen_image (hO : IsOpen O) (hsub : O ⊆ offCells T) : IsOpen (h '' O) := by
  have e : h '' O = (offCells T).domRestrict h '' (Subtype.val ⁻¹' O) := by
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hsub hx⟩, hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x.1, hx, e⟩⟩
  rw [e]
  exact hh.isOpenEmbedding.isOpenMap _ (hO.preimage continuous_subtype_val)

variable {g : X → Space T} (hg : LeftInvOn g h (offCells T))
include hg

/-- A left inverse of a cell chart is continuous on the image. -/
theorem continuousOn_leftInverse : ContinuousOn g (h '' offCells T) := by
  rw [continuousOn_open_iff (hh.isOpen_image isOpen_offCells subset_rfl)]
  intro U hU
  have e : h '' offCells T ∩ g ⁻¹' U = h '' (offCells T ∩ U) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by rw [mem_preimage, hg hx] at hy; exact hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxU⟩, rfl⟩
      exact ⟨mem_image_of_mem h hx, by rw [mem_preimage, hg hx]; exact hxU⟩
  rw [e]
  exact hh.isOpen_image (isOpen_offCells.inter hU) inter_subset_left

/-- A map that is continuous and injective on an open set off the cells is so on its image, read
through a left inverse of the chart. -/
theorem continuousOn_injOn_comp {Y : Type*} [TopologicalSpace Y] {φ : Space T → Y}
    (hsub : O ⊆ offCells T) (hc : ContinuousOn φ O) (hi : InjOn φ O) :
    ContinuousOn (φ ∘ g) (h '' O) ∧ InjOn (φ ∘ g) (h '' O) := by
  refine ⟨hc.comp ((hh.continuousOn_leftInverse hg).mono (image_mono hsub)) ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hg (hsub hx)]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    simp only [comp_apply, hg (hsub hx), hg (hsub hy)] at e
    rw [hi hx hy e]

end IsCellChart

end Canon.ChainMail

end
