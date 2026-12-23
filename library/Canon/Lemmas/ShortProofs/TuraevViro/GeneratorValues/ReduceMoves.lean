/-
Forward moves between decompositions with a protected set of edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutErase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutVertexErase

/-!
# Forward moves away from a spine

A decomposition reduces to another one when the other is obtained by erasing edges off the spine
between kept cells and vertices of valency two whose two edges are such edges.  The darts of the
new decomposition are darts of the old one, and its cells are unions of old ones.

## Main definitions

* `ReducesTo M A Γ M' ι Φ A' Γ'`: the relation.

## Main results

* `ReducesTo.face_apply`, `ReducesTo.mem_cells`, `ReducesTo.mem_spine`,
  `ReducesTo.vert_eq_iff`: what the darts and the cells below say.
* `ReducesTo.exists_eraseEdge`, `ReducesTo.exists_eraseVertex`: one more move.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv StringNet

variable {D V E F : Type t} [Finite D]

/-- `M'` is obtained from `M` by erasing edges and vertices of valency two away from the spine;
`ι` is the dart below a dart and `Φ` the cell into which an old cell is merged. -/
inductive ReducesTo (M : CombinatorialMapB D V E F) (A : Set F) (Γ : Set E) :
    ∀ {D' V' E' F' : Type t} [Finite D'], CombinatorialMapB D' V' E' F' → (D' → D) → (F → F') →
      Set F' → Set E' → Prop
  | refl : ReducesTo M A Γ M id id A Γ
  | eraseEdge {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {ι₁ : D₁ → D} {Φ₁ : F → F₁} {A₁ : Set F₁} {Γ₁ : Set E₁} {ι₂ : D₂ → D₁} {d : D₁}
      {A₂ : Set F₂} {Γ₂ : Set E₂} (h₁ : ReducesTo M A Γ M₁ ι₁ Φ₁ A₁ Γ₁)
      (he : M₁.IsEdgeErasure M₂ ι₂ d) (hk : KeepsSpine he A₁ Γ₁ A₂ Γ₂) :
      ReducesTo M A Γ M₂ (ι₁ ∘ ι₂) (he.faceMap ∘ Φ₁) A₂ Γ₂
  | eraseVertex {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {ι₁ : D₁ → D} {Φ₁ : F → F₁} {A₁ : Set F₁} {Γ₁ : Set E₁} {ι₂ : D₂ → D₁} {d : D₁}
      {A₂ : Set F₂} {Γ₂ : Set E₂} (h₁ : ReducesTo M A Γ M₁ ι₁ Φ₁ A₁ Γ₁)
      (he : M₁.IsVertexErasure M₂ ι₂ d) (hk : KeepsSpineVertex he A₁ Γ₁ A₂ Γ₂) :
      ReducesTo M A Γ M₂ (ι₁ ∘ ι₂) (he.faceEquiv.symm ∘ Φ₁) A₂ Γ₂

namespace ReducesTo

variable {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {Φ : F → F'}
  {A' : Set F'} {Γ' : Set E'} (h : ReducesTo M A Γ M' ι Φ A' Γ')

include h

/-- The darts of the new decomposition are darts of the old one. -/
theorem injective : Function.Injective ι := by
  induction h with
  | refl => exact Function.injective_id
  | eraseEdge h₁ he hk ih => exact ih.comp he.injective
  | eraseVertex h₁ he hk ih => exact ih.comp he.injective

/-- The cell at a dart is that of the cell below. -/
theorem face_apply (x : D') : Φ (M.face (ι x)) = M'.face x := by
  induction h with
  | refl => rfl
  | eraseEdge h₁ he hk ih =>
    exact (congrArg he.faceMap (ih _)).trans (he.faceMap_face _)
  | eraseVertex h₁ he hk ih =>
    exact (congrArg he.faceEquiv.symm (ih _)).trans
      ((Equiv.symm_apply_eq _).2 (he.faceEquiv_face _).symm)

/-- Every new cell is the image of an old one. -/
theorem face_surjective : Function.Surjective Φ := by
  induction h with
  | refl => exact Function.surjective_id
  | eraseEdge h₁ he hk ih => exact he.faceMap_surjective.comp ih
  | eraseVertex h₁ he hk ih => exact he.faceEquiv.symm.surjective.comp ih

/-- The new kept cells are the images of the kept cells. -/
theorem mem_cells (f : F) : Φ f ∈ A' ↔ f ∈ A := by
  induction h with
  | refl => rfl
  | eraseEdge h₁ he hk ih => exact (hk.mem_cells _).trans ih
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ _ M₂ _ Φ₁ _ _ _ _ _ _ h₁ he hk ih =>
    obtain ⟨x, hx⟩ := M₂.face_surjective (he.faceEquiv.symm (Φ₁ f))
    rw [Function.comp_apply, ← hx, hk.face_mem_iff, ← he.faceEquiv_face, hx,
      Equiv.apply_symm_apply, ih]

/-- An edge is on the new spine exactly when the edge below is on the spine. -/
theorem mem_spine (x : D') : M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ := by
  induction h with
  | refl => rfl
  | eraseEdge h₁ he hk ih => exact (hk.edge_mem_iff _).trans (ih _)
  | eraseVertex h₁ he hk ih => exact (hk.edge_mem_iff _).trans (ih _)

/-- Two darts are at one vertex exactly when the darts below are. -/
theorem vert_eq_iff (x y : D') : M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y) := by
  induction h with
  | refl => rfl
  | eraseEdge h₁ he hk ih => exact (he.vert_eq_iff _ _).trans (ih _ _)
  | eraseVertex h₁ he hk ih => exact (he.vert_eq_iff _ _).trans (ih _ _)

/-- An edge off the spine between two kept cells can be erased. -/
theorem exists_eraseEdge {y : D'} (hy : M'.edge y ∉ Γ')
    (hv : M'.vert y ≠ M'.vert (M'.flip y)) (hf : M'.face y ≠ M'.face (M'.flip y))
    (hA : M'.face y ∈ A') (hA' : M'.face (M'.flip y) ∈ A') :
    ∃ (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂)
      (ι₂ : D₂ → D') (he : M'.IsEdgeErasure M₂ ι₂ y) (A₂ : Set F₂) (Γ₂ : Set E₂),
      ReducesTo M A Γ M₂ (ι ∘ ι₂) (he.faceMap ∘ Φ) A₂ Γ₂ := by
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, he⟩ := M'.exists_isEdgeErasure hv hf
  refine ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, ι₂, he, he.faceMap '' A', {e | he.edgeMap e ∈ Γ'},
    h.eraseEdge he ⟨hy, hA, fun f => ⟨?_, fun hf => ⟨f, hf, rfl⟩⟩, fun _ => Iff.rfl⟩⟩
  rintro ⟨g, hg, e⟩
  rcases (he.faceMap_eq_iff g f).1 e with rfl | ⟨-, rfl | rfl⟩
  exacts [hg, hA, hA']

/-- A vertex of valency two with both edges off the spine can be erased. -/
theorem exists_eraseVertex {y : D'} (hr : M'.rot (M'.rot y) = y)
    (hne : M'.rot y ≠ y) (hnf : M'.rot y ≠ M'.flip y) (hy : M'.edge y ∉ Γ')
    (hy' : M'.edge (M'.rot y) ∉ Γ') (hA : M'.face y ∈ A') (hA' : M'.face (M'.rot y) ∈ A') :
    ∃ (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂)
      (ι₂ : D₂ → D') (he : M'.IsVertexErasure M₂ ι₂ y) (A₂ : Set F₂) (Γ₂ : Set E₂),
      ReducesTo M A Γ M₂ (ι ∘ ι₂) (he.faceEquiv.symm ∘ Φ) A₂ Γ₂ := by
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, he⟩ := M'.exists_isVertexErasure hr hne hnf
  refine ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, ι₂, he, he.faceEquiv ⁻¹' A',
    {e | ∃ x, M₂.edge x = e ∧ M'.edge (ι₂ x) ∈ Γ'},
    h.eraseVertex he ⟨hy, hy', hA, hA', fun x => ?_, fun x => ?_⟩⟩
  · rw [Set.mem_preimage, he.faceEquiv_face]
  · refine ⟨fun ⟨x', e, hx'⟩ => ?_, fun hx => ⟨x, rfl, hx⟩⟩
    have key : M'.edge (ι₂ (M₂.flip x')) = M'.edge (ι₂ x') := by
      rw [he.flip_apply x' (fun e => hy (by rwa [e, M'.edge_flip_eq] at hx'))
        fun e => hy' (by rwa [e, M'.edge_flip_eq] at hx'), M'.edge_flip_eq]
    rcases (M₂.edge_eq_iff x' x).1 e with rfl | rfl
    exacts [hx', key ▸ hx']

end ReducesTo

end ShortProofs.TuraevViroExtended
