/-
The models and the core as patches of the model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Points
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Patches of the model curve

Each model, read in its own place in the plane, and the core are holomorphic open patches of the
normalisation of the model curve; two of them meet only in the collars.

## Main definitions

* `CoverDiscs.piecePatch`, `CoverDiscs.corePatch`.

## Main results

* `CoverDiscs.piecePatch_inj`, `CoverDiscs.corePatch_eq_piecePatch_iff`.
* `CoverDiscs.exists_patch`: the patches cover.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Opens

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {U : Opens X}

/-- An open embedding of an open set as a partial homeomorphism of the ambient space. -/
def opensPatch (hU : Nonempty U) {f : U → Z} (he : IsOpenEmbedding f) :
    OpenPartialHomeomorph X Z :=
  (U.openPartialHomeomorphSubtypeCoe hU).symm.trans
    (haveI := hU; he.toOpenPartialHomeomorph f)

/-- The patch is defined on the open set. -/
theorem source_opensPatch (hU : Nonempty U) {f : U → Z} (he : IsOpenEmbedding f) :
    (opensPatch hU he).source = U := by
  simp [opensPatch]

/-- The patch is the embedding. -/
theorem opensPatch_apply (hU : Nonempty U) {f : U → Z} (he : IsOpenEmbedding f) (x : U) :
    opensPatch hU he x = f x := by
  have h := (U.openPartialHomeomorphSubtypeCoe hU).left_inv (x := x) (by simp)
  rw [Opens.openPartialHomeomorphSubtypeCoe_coe] at h
  simp [opensPatch, h]

variable [ChartedSpace ℂ X] [ChartedSpace ℂ Z]

/-- The patch of a holomorphic embedding is holomorphic. -/
theorem mdifferentiableOn_opensPatch (hU : Nonempty U) {f : U → Z} (he : IsOpenEmbedding f)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (opensPatch hU he) (opensPatch hU he).source := by
  rw [source_opensPatch]
  intro x hx
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : U => opensPatch hU he y) ⟨x, hx⟩ := by
    simp only [opensPatch_apply]
    exact hf _
  exact ((contMDiffAt_subtype_iff.1 h).mdifferentiableAt (by simp)).mdifferentiableWithinAt

end Opens

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)

/-- The model at a cut disc, read in its place, as a patch. -/
def piecePatch (q : Cut F.crit C.nodes) : OpenPartialHomeomorph ℂ (F.Carrier w hw) :=
  ((Homeomorph.addLeft (F.shift q)).toOpenPartialHomeomorph.trans
    (opensPatch (U := F.pieces w) ⟨F.somePiece w hw⟩
      (F.model w hw).isOpenEmbedding_inr)).restrOpen (pieceDom w q) (isOpen_pieceDom w q)

/-- The core as a patch. -/
def corePatch : OpenPartialHomeomorph C.carrier (F.Carrier w hw) :=
  opensPatch F.nonempty_core (F.model w hw).isOpenEmbedding_inl

/-- The patch of a model is defined on the model. -/
theorem source_piecePatch (q : Cut F.crit C.nodes) :
    (F.piecePatch w hw q).source = pieceDom w q := by
  ext u
  simp only [piecePatch, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    source_opensPatch, mem_inter_iff, mem_univ, true_and, mem_preimage,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addLeft]
  exact ⟨fun h => h.2, fun h => ⟨shift_add_mem h, h⟩⟩

/-- The patch of the core is defined on the core. -/
theorem source_corePatch : (F.corePatch w hw).source = F.core :=
  source_opensPatch _ _

/-- The patch of a model in the glued surface. -/
theorem piecePatch_apply {q : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom w q) :
    F.piecePatch w hw q u = F.ofPiece w hw ⟨F.shift q + u, shift_add_mem hu⟩ := by
  rw [piecePatch, OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.coe_trans, comp_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addLeft]
  exact opensPatch_apply (U := F.pieces w) _ _ ⟨F.shift q + u, shift_add_mem hu⟩

/-- The patch of the core in the glued surface. -/
theorem corePatch_apply {x : C.carrier} (hx : x ∈ F.core) :
    F.corePatch w hw x = F.ofCore w hw ⟨x, hx⟩ :=
  opensPatch_apply (U := F.core) _ _ ⟨x, hx⟩

/-- The patches are holomorphic. -/
theorem mdifferentiableOn_patches :
    (∀ q, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F.piecePatch w hw q) (F.piecePatch w hw q).source) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F.corePatch w hw) (F.corePatch w hw).source := by
  obtain ⟨hc, hp⟩ := F.isLocalDiffeomorph_ofCore_ofPiece w hw
  refine ⟨fun q => ?_, mdifferentiableOn_opensPatch _ _ hc.contMDiff⟩
  refine (MDifferentiableOn.comp (f := fun u : ℂ => F.shift q + u)
    (mdifferentiableOn_opensPatch (U := F.pieces w) ⟨F.somePiece w hw⟩
      (F.model w hw).isOpenEmbedding_inr hp.contMDiff)
    (s := (F.piecePatch w hw q).source) (mdifferentiableOn_iff_differentiableOn.2
      (differentiableOn_const _ |>.add differentiableOn_id)) ?_).congr fun u _ => rfl
  intro u hu
  rw [source_piecePatch] at hu
  rw [mem_preimage, source_opensPatch]
  exact shift_add_mem hu

/-- Different models do not meet. -/
theorem piecePatch_inj {q q' : Cut F.crit C.nodes} {u u' : ℂ} (hu : u ∈ pieceDom w q)
    (hu' : u' ∈ pieceDom w q') (h : F.piecePatch w hw q u = F.piecePatch w hw q' u') :
    q = q' ∧ u = u' := by
  rw [F.piecePatch_apply w hw hu, F.piecePatch_apply w hw hu'] at h
  have h' : F.shift q + u = F.shift q' + u' :=
    congrArg Subtype.val ((F.model w hw).inr_injective h)
  obtain rfl : q = q' := by
    refine piece_unique hw (y := F.shift q + u) ?_ ?_
    · rwa [add_sub_cancel_left]
    · rwa [h', add_sub_cancel_left]
  exact ⟨rfl, add_left_cancel h'⟩

/-- The core meets the models in the collars. -/
theorem corePatch_eq_piecePatch_iff {x : C.carrier} (hx : x ∈ F.core) {q : Cut F.crit C.nodes}
    {u : ℂ} (hu : u ∈ pieceDom w q) :
    F.corePatch w hw x = F.piecePatch w hw q u ↔
      ∃ s, x ∈ F.collar s ∧ pieceSource w s = q ∧ toPiece w s (F.coord (.inl s) x) = u := by
  rw [F.corePatch_apply w hw hx, F.piecePatch_apply w hw hu, F.ofCore_eq_ofPiece w hw]
  constructor
  · rintro ⟨⟨s, hs⟩, he⟩
    have he' := congrArg Subtype.val he
    rw [F.gluingMap_eq w hw hs] at he'
    simp only at he'
    obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar hs
    have hq : pieceSource w s = q := by
      refine piece_unique hw (y := F.shift q + u) ?_ ?_
      · rw [← he', add_sub_cancel_left]
        exact toPiece_mem hw s h₁ h₂
      · rwa [add_sub_cancel_left]
    exact ⟨s, hs, hq, by rw [hq] at he'; exact add_left_cancel he'⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨⟨s, hs⟩, Subtype.ext (F.gluingMap_eq w hw (x := ⟨x, hx⟩) hs)⟩

/-- A collar is glued to its model. -/
theorem corePatch_of_mem_collar {x : C.carrier} {s : Cut F.crit C.nodes} (hs : x ∈ F.collar s) :
    F.corePatch w hw x =
      F.piecePatch w hw (pieceSource w s) (toPiece w s (F.coord (.inl s) x)) := by
  obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar hs
  exact (F.corePatch_eq_piecePatch_iff w hw (F.collar_subset_core s hs)
    (toPiece_mem hw s h₁ h₂)).2 ⟨s, hs, rfl, rfl⟩

/-- The models and the core outside the collars cover. -/
theorem exists_patch (y : F.Carrier w hw) :
    (∃ q, ∃ u ∈ pieceDom w q, F.piecePatch w hw q u = y) ∨
      ∃ x ∈ F.core, (∀ s, x ∉ F.collar s) ∧ F.corePatch w hw x = y := by
  obtain ⟨x | v, rfl⟩ := (F.model w hw).surjective_proj y
  · by_cases h : ∃ s, (x : C.carrier) ∈ F.collar s
    · obtain ⟨s, hs⟩ := h
      obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar hs
      exact Or.inl ⟨_, _, toPiece_mem hw s h₁ h₂,
        (F.corePatch_of_mem_collar w hw hs).symm.trans (F.corePatch_apply w hw x.2)⟩
    · exact Or.inr ⟨x, x.2, not_exists.1 h, F.corePatch_apply w hw x.2⟩
  · obtain ⟨q, hq⟩ := mem_iUnion.1 v.2
    refine Or.inl ⟨q, _, hq, (F.piecePatch_apply w hw hq).trans ?_⟩
    simp only [add_sub_cancel]
    rfl

/-- The distinguished points and the marks in the patches. -/
theorem specialPoint_markPoint_eq :
    (∀ s, F.specialPoint w hw s =
      F.piecePatch w hw (pieceSource w s) (F.specialValue w s)) ∧
    ∀ i, F.markPoint w hw i =
      F.corePatch w hw ((F.coord (.inr i)).symm (w.2.2 i)) :=
  ⟨fun s => (F.piecePatch_apply w hw (specialValue_mem hw s).1).symm,
    fun _ => (F.corePatch_apply w hw _).symm⟩

end CoverDiscs

end StableMappingClass.Moduli
