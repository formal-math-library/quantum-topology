/-
Decomposed cylinders over a complex of 3-cells.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Refinement
import Canon.Lemmas.TuraevViro.CellMoves.BothEnds
import Canon.Lemmas.TuraevViro.CellMoves.Ends
import Canon.Lemmas.TuraevViro.CellMoves.Operator
import Canon.Lemmas.TuraevViro.CylinderCells.Carried

/-!
# Cylinders over a complex of 3-cells

A cylinder that is decomposed into the cells of a complex follows the complex when cells are removed
or added, inside or on the ends.

## Main definitions

* `TuraevViro.DecomposedCylinder.IsOver`: the cylinder has the cells of a complex, and the 2-cells
  of its ends lie in given sets.
-/

universe s

namespace TuraevViro.DecomposedCylinder

open BordismPresentation.StringNet BordismPresentation.StringNets CombinatorialMapB DartComplex
  Function Set
open scoped Manifold

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- The decomposed cylinder `X` has the darts `A`, and the 2-cell at a dart outside lies in `G`. -/
def IsOver (X : DecomposedCylinder σ) {Y : Type} (A : DartComplex Y)
    (G : Y → Set (S × Icc (0 : ℝ) 1)) : Prop :=
  ∃ (κ : (Σ p, X.cobordism.manifold.Dart p) → Y) (out : X.D ⊕ X.D' → Y),
    X.cobordism.HasDarts A κ out ∧
      (∀ x, (·, 0) '' (X.source.cell (X.M.face x) '' unitSquare) ⊆ G (A.flip (out (.inl x)))) ∧
      ∀ x, (·, 1) '' (X.target.cell (X.M'.face x) '' unitSquare) ⊆ G (out (.inr x))

variable {Y Z : Type} {A : DartComplex Y} {B : DartComplex Z} {ι : Z → Y}
  {G : Y → Set (S × Icc (0 : ℝ) 1)} {X : DecomposedCylinder σ} [Finite Y]

omit [Finite Y] in
/-- Two cylinders with the same darts differ by the names of their cells. -/
theorem Erases.of_hasDarts {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}
    {W W' : CombinatorialCobordism M M'} {κ : (Σ p, W.manifold.Dart p) → Y}
    {κ' : (Σ p, W'.manifold.Dart p) → Y} {out : D ⊕ D' → Y} (h : W.HasDarts A κ out)
    (h' : W'.HasDarts A κ' out) : Erases ⟨Δ, Δ', W⟩ ⟨Δ, Δ', W'⟩ :=
  .rename (h'.isRenaming h bijective_id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

/-- Cells are added inside the cylinder. -/
theorem IsOver.exists_finer (h : IsReduction A B ι) (hr : A.outer ⊆ range ι)
    (hX : X.IsOver B (G ∘ ι)) :
    ∃ X' : DecomposedCylinder σ, X'.IsOver A G ∧ Relation.EqvGen Erases X' X := by
  obtain ⟨Δ, Δ', W⟩ := X
  obtain ⟨κ, out, hW, hc, hc'⟩ := hX
  obtain ⟨W', κ', h', he⟩ := h.exists_finer hr hW
  refine ⟨⟨Δ, Δ', W'⟩, ⟨κ', _, h', fun x => ?_, hc'⟩, Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
    (he.lift (mk Δ Δ') fun _ _ he => Erases.inside he)⟩
  rw [comp_apply, ← (h.flip_step_apply hr (hW.range_out ▸ ⟨_, rfl⟩)).1]
  exact hc x

/-- Cells are removed inside the cylinder. -/
theorem IsOver.exists_coarser (h : IsReduction A B ι) (hr : A.outer ⊆ range ι)
    (hX : X.IsOver A G) :
    ∃ X' : DecomposedCylinder σ, X'.IsOver B (G ∘ ι) ∧ Relation.EqvGen Erases X X' := by
  obtain ⟨Δ, Δ', W⟩ := X
  obtain ⟨κ, out, hW, hc, hc'⟩ := hX
  obtain ⟨W', κ', out', h', rfl⟩ := h.exists_coarser hr hW
  obtain ⟨W₂, κ₂, h₂, he⟩ := h.exists_finer hr h'
  refine ⟨⟨Δ, Δ', W'⟩, ⟨κ', out', h', fun x => ?_, hc'⟩, .trans _ ⟨Δ, Δ', W₂⟩ _
    (.rel _ _ (.of_hasDarts hW h₂)) (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
      (he.lift (mk Δ Δ') fun _ _ he => .inside he))⟩
  rw [comp_apply, (h.flip_step_apply hr (h'.range_out ▸ ⟨_, rfl⟩)).1]
  exact hc x

section Cells

variable [T2Space S] {D V E F D₁ V₁ E₁ F₁ : Type} [Finite D] [Finite D₁]
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ₁ : CellDecomposition σ M₁ base₁} {τ : D₁ → D} {ρ : F → F₁} {α : Type*} (j : S → α)
  {g : D → Set α} {g₁ : D₁ → Set α}

/-- The 2-cells of a finer decomposition lie in given sets when those of a coarser one do. -/
theorem forall_cell_subset_iff (hsk : Δ₁.skeleton ⊆ Δ.skeleton) (hE : Extends Δ₁ Δ τ)
    (hρ : ∀ x, ρ (M.face (τ x)) = M₁.face x) (hτ : ∀ f, ∃ x, M.face (τ x) = f)
    (hg : ∀ x, g ((M.rot⁻¹ * M.flip) x) = g x) (hg₁ : ∀ x, g₁ ((M₁.rot⁻¹ * M₁.flip) x) = g₁ x)
    (h : ∀ x, g (τ x) = g₁ x) :
    (∀ x, j '' (Δ.cell (M.face x) '' unitSquare) ⊆ g x) ↔
      ∀ x, j '' (Δ₁.cell (M₁.face x) '' unitSquare) ⊆ g₁ x := by
  have hc := cell_image_eq_biUnion hsk hE hρ hτ
  constructor
  · intro hΔ x
    rw [hc]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨f, hf, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨y, rfl⟩ := hτ f
    rw [mem_preimage, mem_singleton_iff, hρ] at hf
    rw [← apply_eq_of_sameCycle hg₁ ((M₁.face_eq_iff _ _).1 hf), ← h]
    exact hΔ _ ⟨z, hz, rfl⟩
  · intro hΔ x
    obtain ⟨y, hy⟩ := hτ (M.face x)
    rw [← apply_eq_of_sameCycle hg ((M.face_eq_iff _ _).1 hy), h, ← hy]
    refine (image_mono ?_).trans (hΔ y)
    rw [hc, ← hρ]
    exact subset_biUnion_of_mem (u := fun f => Δ.cell f '' unitSquare) rfl

end Cells

section Deletion

variable {β : Type*} {G : Y → β} (hG : ∀ x ∈ A.outer, G (A.step x) = G x) {d : Y} {x : Z}
  (hx : x ∈ B.outer)
include hG hx

omit [Finite Y] in
/-- A function of the 2-cells outside when an edge between equal values is removed. -/
theorem _root_.TuraevViro.DartComplex.IsEdgeDeletion.apply_step_eq (h : A.IsEdgeDeletion B ι d)
    (hd : d ∈ A.outer) (hd' : G (A.flip d) = G d) : G (ι (B.step x)) = G (ι x) := by
  have hx' := (h.mem_outer_iff x).2 hx
  by_cases hx : A.step (ι x) ∈ range ι
  · rw [h.step_apply x hx, hG _ hx']
  · have hs := (A.step_mem_iff _).2 hx'
    rw [h.step_apply_of_notMem x hx, hG _ ((A.flip_mem_iff _).2 hs), ← hG _ hx']
    rcases h.eq_or_eq_of_mem_outer hd hs hx with e | e <;> rw [e]
    exacts [hd', (congrArg G (A.flip_flip d)).trans hd'.symm]

variable (h : A.IsVertexDeletion B ι d)
include h

omit [Finite Y] in
/-- A function of the 2-cells outside when a vertex is removed. -/
theorem _root_.TuraevViro.DartComplex.IsVertexDeletion.apply_step_eq :
    G (ι (B.step x)) = G (ι x) := by
  have hx' := (h.mem_outer_iff x).2 hx
  by_cases hx : A.flip (ι x) ∈ range ι
  · rw [h.step_apply x hx, hG _ hx']
  · rw [h.step_apply_of_notMem x hx, hG _ ((A.step_mem_iff _).2 hx'), hG _ hx']

omit [Finite Y] in
/-- The two halves of an edge lie on the same 2-cells outside. -/
theorem _root_.TuraevViro.DartComplex.IsVertexDeletion.apply_flip_eq :
    G (ι (B.flip x)) = G (A.flip (ι x)) := by
  by_cases hx' : A.flip (ι x) ∈ range ι
  · rw [h.flip_apply x hx']
  · rw [← hG _ ((h.mem_outer_iff _).2 ((B.flip_mem_iff x).2 hx)), h.flip_apply_eq hx', A.step_flip,
      Equiv.Perm.inv_def, A.rot.symm_apply_apply]

end Deletion

section Darts

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂} {κ : (Σ p, W.manifold.Dart p) → Y} {out : D₁ ⊕ D₂ → Y}
  (h : W.HasDarts A κ out) {β : Type*} {G : Y → β} (hG : ∀ x ∈ A.outer, G (A.step x) = G x)
include h hG

omit [Finite Y] in
/-- A function of the 2-cells outside on the first surface. -/
theorem _root_.TuraevViro.CombinatorialCobordism.HasDarts.apply_inl (x : D₁) :
    G (A.flip (out (.inl ((N₁.rot⁻¹ * N₁.flip) x)))) = G (A.flip (out (.inl x))) :=
  (congrArg G (h.hasEnds.isEnd_inl.step_apply x)).trans (hG _ (h.hasEnds.isEnd_inl.mem_outer x))

omit [Finite Y] in
/-- A function of the 2-cells outside on the second surface. -/
theorem _root_.TuraevViro.CombinatorialCobordism.HasDarts.apply_inr (x : D₂) :
    G (out (.inr ((N₂.rot⁻¹ * N₂.flip) x))) = G (out (.inr x)) :=
  (hG _ (h.range_out ▸ ⟨_, rfl⟩)).symm.trans (congrArg G (h.step_out (.inr x)))

end Darts

section Carried

variable [T2Space S] {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D] [Finite D₁] [Finite D₂]
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ₁ : CellDecomposition σ M₁ base₁} {Δ₂ : CellDecomposition σ M₂ base₂} {τ : D₁ → D} {ρ : F → F₁}
  (hsk : Δ₁.skeleton ⊆ Δ.skeleton) (hE : Extends Δ₁ Δ τ)
  (hρ : ∀ x, ρ (M.face (τ x)) = M₁.face x) (hτ : ∀ f, ∃ x, M.face (τ x) = f)
  (hG : ∀ x ∈ A.outer, G (A.step x) = G x) (hG₁ : ∀ x ∈ B.outer, G (ι (B.step x)) = G (ι x))
  (hG₂ : ∀ x ∈ B.outer, G (ι (B.flip x)) = G (A.flip (ι x)))
include hsk hE hρ hτ hG hG₁ hG₂

omit [Finite Y] in
/-- A finer decomposition of the first end. -/
theorem isOver_source_iff {W : CombinatorialCobordism M M₂} {κ : (Σ p, W.manifold.Dart p) → Y}
    {out : D ⊕ D₂ → Y} (h : W.HasDarts A κ out) {W₁ : CombinatorialCobordism M₁ M₂}
    {κ₁ : (Σ p, W₁.manifold.Dart p) → Z} {out₁ : D₁ ⊕ D₂ → Z} (h₁ : W₁.HasDarts B κ₁ out₁)
    (hout : ∀ y, A.flip (out (Sum.map τ id y)) = ι (B.flip (out₁ y))) :
    ((∀ x, (·, 0) '' (Δ.cell (M.face x) '' unitSquare) ⊆ G (A.flip (out (.inl x)))) ∧
      ∀ x, (·, 1) '' (Δ₂.cell (M₂.face x) '' unitSquare) ⊆ G (out (.inr x))) ↔
    (∀ x, (·, 0) '' (Δ₁.cell (M₁.face x) '' unitSquare) ⊆ G (ι (B.flip (out₁ (.inl x))))) ∧
      ∀ x, (·, 1) '' (Δ₂.cell (M₂.face x) '' unitSquare) ⊆ G (ι (out₁ (.inr x))) := by
  refine and_congr (forall_cell_subset_iff _ hsk hE hρ hτ (h.apply_inl hG)
    (h₁.apply_inl (G := G ∘ ι) hG₁) fun x => congrArg G (hout (.inl x))) (forall_congr' fun x => ?_)
  have := hG₂ (B.flip (out₁ (.inr x))) ((B.flip_mem_iff _).2 (h₁.range_out ▸ ⟨.inr x, rfl⟩))
  rw [← hout, Sum.map_inr, id, A.flip_flip, B.flip_flip] at this
  rw [this]

omit [Finite Y] in
/-- A finer decomposition of the second end. -/
theorem isOver_target_iff {W : CombinatorialCobordism M₂ M} {κ : (Σ p, W.manifold.Dart p) → Y}
    {out : D₂ ⊕ D → Y} (h : W.HasDarts A κ out) {W₁ : CombinatorialCobordism M₂ M₁}
    {κ₁ : (Σ p, W₁.manifold.Dart p) → Z} {out₁ : D₂ ⊕ D₁ → Z} (h₁ : W₁.HasDarts B κ₁ out₁)
    (hout : ∀ y, A.flip (out (Sum.map id τ y)) = ι (B.flip (out₁ y))) :
    ((∀ x, (·, 0) '' (Δ₂.cell (M₂.face x) '' unitSquare) ⊆ G (A.flip (out (.inl x)))) ∧
      ∀ x, (·, 1) '' (Δ.cell (M.face x) '' unitSquare) ⊆ G (out (.inr x))) ↔
    (∀ x, (·, 0) '' (Δ₂.cell (M₂.face x) '' unitSquare) ⊆ G (ι (B.flip (out₁ (.inl x))))) ∧
      ∀ x, (·, 1) '' (Δ₁.cell (M₁.face x) '' unitSquare) ⊆ G (ι (out₁ (.inr x))) := by
  refine and_congr (forall_congr' fun x => by rw [← hout, Sum.map_inl, id])
    (forall_cell_subset_iff _ hsk hE hρ hτ (h.apply_inr hG) (h₁.apply_inr (G := G ∘ ι) hG₁)
      fun x => ?_)
  have := hG₂ (B.flip (out₁ (.inr x))) ((B.flip_mem_iff _).2 (h₁.range_out ▸ ⟨.inr x, rfl⟩))
  rwa [← hout, Sum.map_inr, A.flip_flip, B.flip_flip, eq_comm] at this

end Carried

section Ends

variable [T2Space S] (hG : ∀ x ∈ A.outer, G (A.step x) = G x)
include hG

/-- An edge is added on one of the ends. -/
theorem IsOver.exists_finer_edge {d : Y} (h : A.IsEdgeDeletion B ι d) (hd : d ∈ A.outer)
    (hd' : G (A.flip d) = G d) (hX : X.IsOver B (G ∘ ι)) :
    ∃ X' : DecomposedCylinder σ, X'.IsOver A G ∧ Erases X' X := by
  obtain ⟨Δ, Δ', W⟩ := X
  obtain ⟨κ, out, hW, hc⟩ := hX
  have h' := hW.hasEnds
  obtain ⟨z, hz⟩ := h.rot_mem ((h.notMem_range_iff d).2 (.inl rfl))
  obtain ⟨y | y, rfl⟩ := h'.range_eq ▸ (h.mem_outer_iff z).1 (hz ▸ (A.rot_mem_outer_iff d).2 hd)
  · obtain ⟨D, V, E, F, _, N, τ, e, q, hE, hN, he, hτ⟩ := h.exists_finer_inl hd h' ⟨y, hz⟩
    obtain ⟨Δ₂, hΔ⟩ := exists_finer_of_edgeErasure Δ hE ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨κ₂, h₂⟩ := hW.exists_cutSource (A.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg A.flip (hN.flip_apply y).symm) hN.step_flip_apply h hE.flip (fun y => by
        rw [comp_apply, hτ, ← h.flip_apply, comp_apply, B.flip_flip])
      ((congrArg A.flip (hN.flip_apply (.inl e))).trans ((A.flip_flip _).trans he))
    exact ⟨⟨Δ₂, Δ', W.cutSource hE.flip⟩, ⟨κ₂, _, h₂, (isOver_source_iff
      (skeleton_subset_of_edgeErasure hE hΔ) hΔ hE.faceMap_face (exists_face_eq_of_edgeErasure hE)
      hG (fun _ hx => h.apply_step_eq hG hx hd hd') (fun x _ => congrArg G (h.flip_apply x)) h₂ hW
      fun y => (A.flip_flip _).trans (hτ y)).2 hc⟩, .sourceEdge W hE.flip hΔ⟩
  · obtain ⟨D, V, E, F, _, N, τ, e, q, hE, hN, he, hτ⟩ := h.exists_finer_inr hd h' ⟨y, hz⟩
    obtain ⟨Δ₂, hΔ⟩ := exists_finer_of_edgeErasure Δ' hE ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨κ₂, h₂⟩ := hW.exists_cutTarget (A.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg A.flip (hN.flip_apply y).symm) hN.step_flip_apply h hE.flip (fun y => by
        rw [comp_apply, hτ, ← h.flip_apply, comp_apply, B.flip_flip])
      ((congrArg A.flip (hN.flip_apply (.inr e))).trans ((A.flip_flip _).trans he))
    exact ⟨⟨Δ, Δ₂, W.cutTarget hE.flip⟩, ⟨κ₂, _, h₂, (isOver_target_iff
      (skeleton_subset_of_edgeErasure hE hΔ) hΔ hE.faceMap_face (exists_face_eq_of_edgeErasure hE)
      hG (fun _ hx => h.apply_step_eq hG hx hd hd') (fun x _ => congrArg G (h.flip_apply x)) h₂ hW
      fun y => (A.flip_flip _).trans (hτ y)).2 hc⟩, .targetEdge W hE.flip hΔ⟩

/-- An edge is removed on one of the ends. -/
theorem IsOver.exists_coarser_edge {d : Y} (h : A.IsEdgeDeletion B ι d) (hd : d ∈ A.outer)
    (hd' : G (A.flip d) = G d) (hX : X.IsOver A G) :
    ∃ X' : DecomposedCylinder σ, X'.IsOver B (G ∘ ι) ∧ Relation.EqvGen Erases X X' := by
  obtain ⟨Δ, Δ', W⟩ := X
  obtain ⟨κ, out, hW, hc⟩ := hX
  have := Finite.of_injective _ h.injective
  have h' := hW.hasEnds
  have hB := h.isManifold_iff.1 hW.isManifold
  obtain ⟨e | e, he⟩ := h'.range_eq ▸ hd
  · obtain ⟨D, V, E, F, _, N, τ, q, hE, hN, hτ⟩ := h.exists_coarser_inl hd h' he
    obtain ⟨Δ₂, hΔ⟩ := exists_coarser_of_edgeErasure Δ hE
      ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨W₂, κ₂, h₂⟩ := hB.exists_hasDarts (B.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg B.flip (hN.flip_apply y).symm) hN.step_flip_apply
    obtain ⟨κ₃, h₃⟩ := h₂.exists_cutSource hW.out_injective hW.range_out hW.flip_out hW.step_out h
      hE.flip (fun y => by rw [comp_apply, h.flip_apply, ← hτ, comp_apply, A.flip_flip])
      ((hW.flip_out (.inl e)).symm.trans he)
    exact ⟨⟨Δ₂, Δ', W₂⟩, ⟨κ₂, _, h₂, (isOver_source_iff (skeleton_subset_of_edgeErasure hE hΔ) hΔ
      hE.faceMap_face (exists_face_eq_of_edgeErasure hE) hG
      (fun _ hx => h.apply_step_eq hG hx hd hd') (fun x _ => congrArg G (h.flip_apply x)) hW h₂
      fun y => (hτ y).trans (congrArg ι (B.flip_flip _).symm)).1 hc⟩,
      .trans _ _ _ (.rel _ _ (.of_hasDarts hW h₃)) (.rel _ _ (.sourceEdge W₂ hE.flip hΔ))⟩
  · obtain ⟨D, V, E, F, _, N, τ, q, hE, hN, hτ⟩ := h.exists_coarser_inr hd h' he
    obtain ⟨Δ₂, hΔ⟩ := exists_coarser_of_edgeErasure Δ' hE
      ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨W₂, κ₂, h₂⟩ := hB.exists_hasDarts (B.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg B.flip (hN.flip_apply y).symm) hN.step_flip_apply
    obtain ⟨κ₃, h₃⟩ := h₂.exists_cutTarget hW.out_injective hW.range_out hW.flip_out hW.step_out h
      hE.flip (fun y => by rw [comp_apply, h.flip_apply, ← hτ, comp_apply, A.flip_flip])
      ((hW.flip_out (.inr e)).symm.trans he)
    exact ⟨⟨Δ, Δ₂, W₂⟩, ⟨κ₂, _, h₂, (isOver_target_iff (skeleton_subset_of_edgeErasure hE hΔ) hΔ
      hE.faceMap_face (exists_face_eq_of_edgeErasure hE) hG
      (fun _ hx => h.apply_step_eq hG hx hd hd') (fun x _ => congrArg G (h.flip_apply x)) hW h₂
      fun y => (hτ y).trans (congrArg ι (B.flip_flip _).symm)).1 hc⟩,
      .trans _ _ _ (.rel _ _ (.of_hasDarts hW h₃)) (.rel _ _ (.targetEdge W₂ hE.flip hΔ))⟩

/-- A vertex is added on one of the ends. -/
theorem IsOver.exists_finer_vertex {d : Y} (h : A.IsVertexDeletion B ι d) (hd : d ∈ A.outer)
    (hX : X.IsOver B (G ∘ ι)) : ∃ X' : DecomposedCylinder σ, X'.IsOver A G ∧ Erases X' X := by
  obtain ⟨Δ, Δ', W⟩ := X
  obtain ⟨κ, out, hW, hc⟩ := hX
  have := Finite.of_injective _ h.injective
  have h' := hW.hasEnds
  have hA := h.isManifold_iff.2 hW.isManifold
  obtain ⟨z, hz⟩ := h.flip_mem d fun hd => (h.mem_range_iff d).1 hd rfl
  obtain ⟨y | y, rfl⟩ := h'.range_eq ▸ (h.mem_outer_iff z).1 (hz ▸ (A.flip_mem_iff d).2 hd)
  · obtain ⟨D, V, E, F, _, N, τ, e, q, hE, hN, hτ⟩ := h.exists_finer_inl hA hd h' ⟨y, hz⟩
    obtain ⟨Δ₂, hΔ⟩ := exists_finer_of_vertexErasure Δ hE ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨f, hf⟩ := hE.exists_edge
    obtain ⟨κ₂, h₂⟩ := hW.exists_subdivideSource (A.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg A.flip (hN.flip_apply y).symm) hN.step_flip_apply h hE hf fun y => by
        rw [comp_apply, A.flip_flip, hτ, comp_apply]
    exact ⟨⟨Δ₂, Δ', W.subdivideSource hE.isSubdivision hf⟩, ⟨κ₂, _, h₂, (isOver_source_iff
      (skeleton_subset_of_vertexErasure hE hΔ) hΔ (ρ := hE.faceEquiv.symm)
      (fun x => by rw [Equiv.symm_apply_eq, hE.faceEquiv_face]) hE.exists_face_eq hG
      (fun _ hx => h.apply_step_eq hG hx) (fun _ hx => h.apply_flip_eq hG hx) h₂ hW
      fun y => (A.flip_flip _).trans (hτ y)).2 hc⟩, .sourceVertex W hE hf hΔ⟩
  · obtain ⟨D, V, E, F, _, N, τ, e, q, hE, hN, hτ⟩ := h.exists_finer_inr hA hd h' ⟨y, hz⟩
    obtain ⟨Δ₂, hΔ⟩ := exists_finer_of_vertexErasure Δ' hE ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨f, hf⟩ := hE.exists_edge
    obtain ⟨κ₂, h₂⟩ := hW.exists_subdivideTarget (A.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg A.flip (hN.flip_apply y).symm) hN.step_flip_apply h hE hf fun y => by
        rw [comp_apply, A.flip_flip, hτ, comp_apply]
    exact ⟨⟨Δ, Δ₂, W.subdivideTarget hE.isSubdivision hf⟩, ⟨κ₂, _, h₂, (isOver_target_iff
      (skeleton_subset_of_vertexErasure hE hΔ) hΔ (ρ := hE.faceEquiv.symm)
      (fun x => by rw [Equiv.symm_apply_eq, hE.faceEquiv_face]) hE.exists_face_eq hG
      (fun _ hx => h.apply_step_eq hG hx) (fun _ hx => h.apply_flip_eq hG hx) h₂ hW
      fun y => (A.flip_flip _).trans (hτ y)).2 hc⟩, .targetVertex W hE hf hΔ⟩

/-- A vertex is removed on one of the ends. -/
theorem IsOver.exists_coarser_vertex {d : Y} (h : A.IsVertexDeletion B ι d) (hd : d ∈ A.outer)
    (hX : X.IsOver A G) :
    ∃ X' : DecomposedCylinder σ, X'.IsOver B (G ∘ ι) ∧ Relation.EqvGen Erases X X' := by
  obtain ⟨Δ, Δ', W⟩ := X
  obtain ⟨κ, out, hW, hc⟩ := hX
  have := Finite.of_injective _ h.injective
  have h' := hW.hasEnds
  have hB := h.isManifold_iff.1 hW.isManifold
  obtain ⟨e | e, he⟩ := h'.range_eq ▸ hd
  · obtain ⟨D, V, E, F, _, N, τ, q, hE, hN, hτ⟩ := h.exists_coarser_inl hW.isManifold hd h' he
    obtain ⟨Δ₂, hΔ⟩ := exists_coarser_of_vertexErasure Δ hE
      ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨f, hf⟩ := hE.exists_edge
    obtain ⟨W₂, κ₂, h₂⟩ := hB.exists_hasDarts (B.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg B.flip (hN.flip_apply y).symm) hN.step_flip_apply
    obtain ⟨κ₃, h₃⟩ := h₂.exists_subdivideSource hW.out_injective hW.range_out hW.flip_out
      hW.step_out h hE hf fun y => by rw [comp_apply, B.flip_flip, ← hτ, comp_apply]
    exact ⟨⟨Δ₂, Δ', W₂⟩, ⟨κ₂, _, h₂, (isOver_source_iff (skeleton_subset_of_vertexErasure hE hΔ) hΔ
      (ρ := hE.faceEquiv.symm) (fun x => by rw [Equiv.symm_apply_eq, hE.faceEquiv_face])
      hE.exists_face_eq hG (fun _ hx => h.apply_step_eq hG hx) (fun _ hx => h.apply_flip_eq hG hx)
      hW h₂ fun y => (hτ y).trans (congrArg ι (B.flip_flip _).symm)).1 hc⟩,
      .trans _ _ _ (.rel _ _ (.of_hasDarts hW h₃)) (.rel _ _ (.sourceVertex W₂ hE hf hΔ))⟩
  · obtain ⟨D, V, E, F, _, N, τ, q, hE, hN, hτ⟩ := h.exists_coarser_inr hW.isManifold hd h' he
    obtain ⟨Δ₂, hΔ⟩ := exists_coarser_of_vertexErasure Δ' hE
      ⟨surjInv N.face_surjective, surjInv_eq _⟩
    obtain ⟨f, hf⟩ := hE.exists_edge
    obtain ⟨W₂, κ₂, h₂⟩ := hB.exists_hasDarts (B.flip.injective.comp hN.injective) hN.range_flip
      (fun y => congrArg B.flip (hN.flip_apply y).symm) hN.step_flip_apply
    obtain ⟨κ₃, h₃⟩ := h₂.exists_subdivideTarget hW.out_injective hW.range_out hW.flip_out
      hW.step_out h hE hf fun y => by rw [comp_apply, B.flip_flip, ← hτ, comp_apply]
    exact ⟨⟨Δ, Δ₂, W₂⟩, ⟨κ₂, _, h₂, (isOver_target_iff (skeleton_subset_of_vertexErasure hE hΔ) hΔ
      (ρ := hE.faceEquiv.symm) (fun x => by rw [Equiv.symm_apply_eq, hE.faceEquiv_face])
      hE.exists_face_eq hG (fun _ hx => h.apply_step_eq hG hx) (fun _ hx => h.apply_flip_eq hG hx)
      hW h₂ fun y => (hτ y).trans (congrArg ι (B.flip_flip _).symm)).1 hc⟩,
      .trans _ _ _ (.rel _ _ (.of_hasDarts hW h₃)) (.rel _ _ (.targetVertex W₂ hE hf hΔ))⟩

end Ends

section Predicate

variable {p : DecomposedCylinder σ → Prop} (hp : ∀ X Y, Erases X Y → (p X ↔ p Y))
include hp

omit [Finite Y] in
/-- A predicate that is kept by the moves. -/
theorem iff_of_eqvGen {X X' : DecomposedCylinder σ} (h : Relation.EqvGen Erases X X') :
    p X ↔ p X' :=
  (Equivalence.eqvGen_iff (r := fun X X' => p X ↔ p X') ⟨fun _ => .rfl, .symm, .trans⟩).1
    (Relation.EqvGen.mono hp _ _ h)

/-- Cells are added or removed inside. -/
theorem exists_isOver_iff_of_isReduction (h : IsReduction A B ι) (hr : A.outer ⊆ range ι) :
    (∃ X : DecomposedCylinder σ, X.IsOver A G ∧ p X) ↔
      ∃ X : DecomposedCylinder σ, X.IsOver B (G ∘ ι) ∧ p X := by
  constructor <;> rintro ⟨X, hX, hpX⟩
  · obtain ⟨X', hX', he⟩ := hX.exists_coarser h hr
    exact ⟨X', hX', (iff_of_eqvGen hp he).1 hpX⟩
  · obtain ⟨X', hX', he⟩ := hX.exists_finer h hr
    exact ⟨X', hX', (iff_of_eqvGen hp he).2 hpX⟩

variable [T2Space S] (hG : ∀ x ∈ A.outer, G (A.step x) = G x) {d : Y} (hd : d ∈ A.outer)
include hG hd

/-- An edge is added or removed on one of the ends. -/
theorem exists_isOver_iff_of_isEdgeDeletion (h : A.IsEdgeDeletion B ι d)
    (hd' : G (A.flip d) = G d) : (∃ X : DecomposedCylinder σ, X.IsOver A G ∧ p X) ↔
      ∃ X : DecomposedCylinder σ, X.IsOver B (G ∘ ι) ∧ p X := by
  constructor <;> rintro ⟨X, hX, hpX⟩
  · obtain ⟨X', hX', he⟩ := hX.exists_coarser_edge hG h hd hd'
    exact ⟨X', hX', (iff_of_eqvGen hp he).1 hpX⟩
  · obtain ⟨X', hX', he⟩ := hX.exists_finer_edge hG h hd hd'
    exact ⟨X', hX', (hp _ _ he).2 hpX⟩

/-- A vertex is added or removed on one of the ends. -/
theorem exists_isOver_iff_of_isVertexDeletion (h : A.IsVertexDeletion B ι d) :
    (∃ X : DecomposedCylinder σ, X.IsOver A G ∧ p X) ↔
      ∃ X : DecomposedCylinder σ, X.IsOver B (G ∘ ι) ∧ p X := by
  constructor <;> rintro ⟨X, hX, hpX⟩
  · obtain ⟨X', hX', he⟩ := hX.exists_coarser_vertex hG h hd
    exact ⟨X', hX', (iff_of_eqvGen hp he).1 hpX⟩
  · obtain ⟨X', hX', he⟩ := hX.exists_finer_vertex hG h hd
    exact ⟨X', hX', (hp _ _ he).2 hpX⟩

end Predicate

end TuraevViro.DecomposedCylinder
