/-
A decomposition with some edges removed by forward moves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceMoves

/-!
# Removing edges by forward moves

A reduction is a decomposition reached by forward moves in which every edge has the two ends it
has below.  Erasing an edge removes one edge; erasing a vertex of valency two and then the edge
left in its place removes two.

## Main definitions

* `Reduction M A Γ`: the reached decompositions.

## Main results

* `Reduction.exists_removeEdge`: one edge removed.
* `Reduction.exists_removeVertex`: the two edges at a vertex of valency two removed.
* `merge_classes_iff`: the classes of cells after such a step.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv

variable {D V E F : Type t} [Finite D]

/-- A decomposition reached by forward moves in which every edge has the two ends it has below. -/
structure Reduction (M : CombinatorialMapB D V E F) (A : Set F) (Γ : Set E) : Type (t + 1) where
  /-- The darts. -/
  Dart : Type t
  /-- The vertices. -/
  Vertex : Type t
  /-- The edges. -/
  Edge : Type t
  /-- The 2-cells. -/
  Cell : Type t
  [finite : Finite Dart]
  /-- The decomposition. -/
  map : CombinatorialMapB Dart Vertex Edge Cell
  /-- The dart below a dart. -/
  dartBelow : Dart → D
  /-- The cell into which a cell is merged. -/
  cellMap : F → Cell
  /-- The kept cells. -/
  cells : Set Cell
  /-- The spine. -/
  spine : Set Edge
  reduces : ReducesTo M A Γ map dartBelow cellMap cells spine
  flip_apply : ∀ x, dartBelow (map.flip x) = M.flip (dartBelow x)

/-- Merging two classes into one. -/
theorem merge_classes_iff {α β γ : Type*} {P : α → β} {Q : α → γ} {S₁ S₂ : Set α} {f₁ f₂ : α}
    (hc₁ : ∀ f, P f = P f₁ ↔ f ∈ S₁)
    (hc₂ : ∀ f, P f = P f₂ ↔ f ∈ S₂)
    (hQ : ∀ f g, Q f = Q g ↔ P f = P g ∨
      ((P f = P f₁ ∨ P f = P f₂) ∧ (P g = P f₁ ∨ P g = P f₂))) (f g : α) :
    Q f = Q g ↔ P f = P g ∨ f ∈ S₁ ∪ S₂ ∧ g ∈ S₁ ∪ S₂ := by
  rw [hQ, hc₁, hc₁, hc₂, hc₂]
  rfl

namespace Reduction

variable {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E} (X : Reduction M A Γ)

/-- An edge between two cells and two vertices can be removed. -/
theorem exists_removeEdge {y : D} (hy : y ∈ Set.range X.dartBelow) (he : M.edge y ∉ Γ)
    (hv : M.vert y ≠ M.vert (M.flip y))
    (hf : X.cellMap (M.face y) ≠ X.cellMap (M.face (M.flip y))) (hA : M.face y ∈ A)
    (hA' : M.face (M.flip y) ∈ A) :
    ∃ Y : Reduction M A Γ,
      (∀ z, z ∈ Set.range Y.dartBelow ↔ z ∈ Set.range X.dartBelow ∧ M.edge z ≠ M.edge y) ∧
      ∀ f g, Y.cellMap f = Y.cellMap g ↔ X.cellMap f = X.cellMap g ∨
        ((X.cellMap f = X.cellMap (M.face y) ∨ X.cellMap f = X.cellMap (M.face (M.flip y))) ∧
          (X.cellMap g = X.cellMap (M.face y) ∨ X.cellMap g = X.cellMap (M.face (M.flip y)))) := by
  let := X.finite
  obtain ⟨x, rfl⟩ := hy
  have hx := X.flip_apply x
  have hf₁ : X.cellMap (M.face (X.dartBelow x)) = X.map.face x := X.reduces.face_apply x
  have hf₂ : X.cellMap (M.face (M.flip (X.dartBelow x))) = X.map.face (X.map.flip x) := by
    rw [← hx]
    exact X.reduces.face_apply _
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, hE, A₂, Γ₂, h₂⟩ := X.reduces.exists_eraseEdge (y := x)
    (by rwa [X.reduces.mem_spine]) (by rwa [Ne, X.reduces.vert_eq_iff, hx])
    (hf₁ ▸ hf₂ ▸ hf) (by rwa [← hf₁, X.reduces.mem_cells])
    (by rwa [← hf₂, X.reduces.mem_cells])
  refine ⟨⟨D₂, V₂, E₂, F₂, M₂, X.dartBelow ∘ ι₂, hE.faceMap ∘ X.cellMap, A₂, Γ₂, h₂,
    fun z => (congrArg X.dartBelow (hE.flip_apply z)).trans (X.flip_apply _)⟩, fun z => ?_,
    fun f g => ?_⟩
  · constructor
    · rintro ⟨w, rfl⟩
      refine ⟨⟨_, rfl⟩, fun e => ?_⟩
      rcases (M.edge_eq_iff _ _).1 e.symm with e | e
      · exact hE.ne_left w (X.reduces.injective e)
      · exact hE.ne_right w (X.reduces.injective (e.trans hx.symm))
    · rintro ⟨⟨u, rfl⟩, hne⟩
      obtain ⟨w, rfl⟩ := hE.exists_eq (y := u) (fun e => hne (by rw [e]))
        fun e => hne (by rw [e, hx, M.edge_flip_eq])
      exact ⟨w, rfl⟩
  · refine (hE.faceMap_eq_iff _ _).trans ?_
    rw [hf₁, hf₂]

/-- A vertex of valency two and its two edges can be removed. -/
theorem exists_removeVertex {p q : D} (hp : p ∈ Set.range X.dartBelow)
    (hq : q ∈ Set.range X.dartBelow) (hpq : p ≠ q) (hvert : M.vert p = M.vert q)
    (honly : ∀ z ∈ Set.range X.dartBelow, M.vert z = M.vert p → z = p ∨ z = q)
    (hep : M.edge p ∉ Γ) (heq : M.edge q ∉ Γ) (hvp : M.vert (M.flip p) ≠ M.vert p)
    (hv : M.vert (M.flip p) ≠ M.vert (M.flip q))
    (hf : X.cellMap (M.face (M.flip p)) ≠ X.cellMap (M.face p)) (hAp : M.face p ∈ A)
    (hAp' : M.face (M.flip p) ∈ A) (hAq : M.face q ∈ A) :
    ∃ Y : Reduction M A Γ,
      (∀ z, z ∈ Set.range Y.dartBelow ↔
        z ∈ Set.range X.dartBelow ∧ M.edge z ≠ M.edge p ∧ M.edge z ≠ M.edge q) ∧
      ∀ f g, Y.cellMap f = Y.cellMap g ↔ X.cellMap f = X.cellMap g ∨
        ((X.cellMap f = X.cellMap (M.face (M.flip p)) ∨ X.cellMap f = X.cellMap (M.face p)) ∧
          (X.cellMap g = X.cellMap (M.face (M.flip p)) ∨
            X.cellMap g = X.cellMap (M.face p))) := by
  let := X.finite
  obtain ⟨xp, rfl⟩ := hp
  obtain ⟨xq, rfl⟩ := hq
  have hxpq : xp ≠ xq := fun e => hpq (e ▸ rfl)
  have hvx : X.map.vert xp = X.map.vert xq := (X.reduces.vert_eq_iff _ _).2 hvert
  have honly' : ∀ z, X.map.vert z = X.map.vert xp → z = xp ∨ z = xq := fun z hz =>
    (honly _ ⟨z, rfl⟩ ((X.reduces.vert_eq_iff _ _).1 hz)).imp
      (fun e => X.reduces.injective e) fun e => X.reduces.injective e
  have hrot : ∀ z, (X.map.vert z = X.map.vert xp) → X.map.rot z ≠ z := fun z hz e => by
    have hfix : ∀ w, X.map.vert w = X.map.vert z → w = z := fun w hw => by
      obtain ⟨i, hi⟩ := ((X.map.vert_eq_iff z w).1 hw.symm).exists_nat_pow_eq
      rw [← hi, ← Perm.iterate_eq_pow]
      exact Function.IsFixedPt.iterate e i
    exact hxpq ((hfix xp hz.symm).trans (hfix xq (hvx.symm.trans hz.symm)).symm)
  have hrp : X.map.rot xp = xq :=
    (honly' _ (X.map.vert_rot_eq xp)).resolve_left (hrot xp rfl)
  have hrq : X.map.rot xq = xp :=
    (honly' _ ((X.map.vert_rot_eq xq).trans hvx.symm)).resolve_right (hrot xq hvx.symm)
  have hflip := X.flip_apply xp
  have hflipq := X.flip_apply xq
  have hnf : X.map.rot xp ≠ X.map.flip xp := fun e => hvp (by
    rw [← hflip, ← e, hrp, hvert])
  have hAc : ∀ z, M.face (X.dartBelow z) ∈ A → X.map.face z ∈ X.cells := fun z hz => by
    rwa [← X.reduces.face_apply, X.reduces.mem_cells]
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, hV, A₂, Γ₂, h₂⟩ := X.reduces.exists_eraseVertex (y := xp)
    (by rw [hrp, hrq]) (hrot xp rfl) hnf (by rwa [X.reduces.mem_spine])
    (by rwa [hrp, X.reduces.mem_spine]) (hAc _ hAp) (hrp ▸ hAc _ hAq)
  obtain ⟨u, hu⟩ := hV.exists_eq_flip
  have hu' : ι₂ (M₂.flip u) = X.map.flip xq := by rw [hV.flip_apply_flip u hu, hrp]
  have hfq : X.map.face (X.map.flip xq) = X.map.face xp := by
    rw [← hrp]
    rw [X.map.face_flip_eq, Equiv.symm_apply_apply]
  have hfp : X.cellMap (M.face (M.flip (X.dartBelow xp))) = X.map.face (X.map.flip xp) := by
    rw [← hflip]
    exact X.reduces.face_apply _
  have hfne : X.map.face (X.map.flip xp) ≠ X.map.face xp := by
    rwa [hfp, X.reduces.face_apply] at hf
  obtain ⟨D₃, V₃, E₃, F₃, _, M₃, ι₃, hE, A₃, Γ₃, h₃⟩ := h₂.exists_eraseEdge (y := u)
    (by
      rw [h₂.mem_spine, Function.comp_apply, hu, hflip, M.edge_flip_eq]
      exact hep)
    (by
      rw [Ne, h₂.vert_eq_iff, Function.comp_apply, Function.comp_apply, hu, hu', hflip, hflipq]
      exact hv)
    (by
      rw [Ne, hV.face_eq_iff, hu, hu', hfq]
      exact hfne)
    (by
      rw [← h₂.face_apply, h₂.mem_cells, Function.comp_apply, hu, hflip]
      exact hAp')
    (by
      rw [← h₂.face_apply, Function.comp_apply, Function.comp_apply, hu', X.reduces.face_apply,
        hfq, ← X.reduces.face_apply]
      exact (h₂.mem_cells _).2 hAp)
  have hM₂u : hV.faceEquiv (M₂.face u) = X.map.face (X.map.flip xp) := by
    rw [hV.faceEquiv_face, hu]
  have hM₂u' : hV.faceEquiv (M₂.face (M₂.flip u)) = X.map.face xp := by
    rw [hV.faceEquiv_face, hu', hfq]
  refine ⟨⟨D₃, V₃, E₃, F₃, M₃, (X.dartBelow ∘ ι₂) ∘ ι₃,
    hE.faceMap ∘ (hV.faceEquiv.symm ∘ X.cellMap), A₃, Γ₃, h₃, fun z => ?_⟩, fun z => ?_,
    fun f g => ?_⟩
  · simp only [Function.comp_apply]
    rw [hE.flip_apply, hV.flip_apply _ (fun e => hE.ne_left z (hV.injective (e.trans hu.symm)))
      (fun e => hE.ne_right z (hV.injective (by rw [e, hu', hrp]))), X.flip_apply]
  · constructor
    · rintro ⟨w, rfl⟩
      refine ⟨⟨_, rfl⟩, fun e => ?_, fun e => ?_⟩
      · rcases (M.edge_eq_iff _ _).1 e.symm with e | e
        · exact hV.ne_left _ (X.reduces.injective e)
        · exact hE.ne_left w (hV.injective ((X.reduces.injective
            (e.trans hflip.symm)).trans hu.symm))
      · rcases (M.edge_eq_iff _ _).1 e.symm with e | e
        · exact hV.ne_right _ ((X.reduces.injective e).trans hrp.symm)
        · exact hE.ne_right w (hV.injective ((X.reduces.injective
            (e.trans hflipq.symm)).trans hu'.symm))
    · rintro ⟨⟨z, rfl⟩, hnp, hnq⟩
      obtain ⟨w, rfl⟩ := hV.exists_eq (y := z) (fun e => hnp (by rw [e]))
        fun e => hnq (by rw [e, hrp])
      obtain ⟨w', rfl⟩ := hE.exists_eq (y := w)
        (fun e => hnp (by rw [e, hu, hflip, M.edge_flip_eq]))
        fun e => hnq (by rw [e, hu', hflipq, M.edge_flip_eq])
      exact ⟨w', rfl⟩
  · refine (hE.faceMap_eq_iff _ _).trans ?_
    simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_eq, hM₂u,
      hM₂u', hfp, X.reduces.face_apply]

end Reduction

end ShortProofs.TuraevViroExtended
