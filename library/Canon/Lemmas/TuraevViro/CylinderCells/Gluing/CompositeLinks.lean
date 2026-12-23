/-
The links of the vertices of two cobordisms glued along their common surface.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.Identifications

/-!
# The links of the vertices of a composite

The link of a vertex on the common surface of two cobordisms is glued from two discs, and the other
links do not change, so the composite is a manifold.

## Main results

* `TuraevViro.CombinatorialCobordism.isManifold_seam`: the composite is a manifold.
-/

open Function

/-- Elements with a property, and more elements without it. -/
theorem Set.ncard_setOf_or_mem_range {α D : Type*} [Finite α] (X : Set α) (p : α → Prop) {j : D → α}
    (hj : Injective j) (hp : ∀ d, ¬ p (j d)) :
    {a | a ∈ X ∧ (p a ∨ a ∈ Set.range j)}.ncard = {a | a ∈ X ∧ p a}.ncard + (j ⁻¹' X).ncard ∧
      {a | a ∈ X ∧ ¬ (p a ∨ a ∈ Set.range j)}.ncard + (j ⁻¹' X).ncard =
        {a | a ∈ X ∧ ¬ p a}.ncard := by
  have h : (j '' (j ⁻¹' X)).ncard = (j ⁻¹' X).ncard := Set.ncard_image_of_injective _ hj
  rw [← h]
  constructor
  · rw [← Set.ncard_union_eq]
    · congr 1
      ext a
      constructor
      · rintro ⟨ha, hp | ⟨d, rfl⟩⟩
        · exact .inl ⟨ha, hp⟩
        · exact .inr ⟨d, ha, rfl⟩
      · rintro (⟨ha, hp⟩ | ⟨d, ha, rfl⟩)
        · exact ⟨ha, .inl hp⟩
        · exact ⟨ha, .inr ⟨d, rfl⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ha⟩ ⟨d, _, rfl⟩
      exact hp d ha
  · rw [← Set.ncard_union_eq]
    · congr 1
      ext a
      constructor
      · rintro (⟨ha, h⟩ | ⟨d, ha, rfl⟩)
        · exact ⟨ha, fun h' => h (.inl h')⟩
        · exact ⟨ha, hp d⟩
      · rintro ⟨ha, h⟩
        by_cases hr : a ∈ Set.range j
        · obtain ⟨d, rfl⟩ := hr
          exact .inr ⟨d, ha, rfl⟩
        · exact .inl ⟨ha, fun h' => h'.elim h hr⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ha⟩ ⟨d, _, rfl⟩
      exact ha (.inr ⟨d, rfl⟩)

namespace TuraevViro

namespace CellGluing

/-- Twice the Euler characteristic of the part of a link with the corners of 2-cells `X` and the
corners of 3-cells `Y`. -/
noncomputable def linkChar (G : CellGluing) (X : Set (Σ p, G.Dart p)) (Y : Set (Σ p, G.Vertex p)) :
    ℤ :=
  2 * ((Quot.mk G.SameDirection '' X).ncard : ℤ) - {d | d ∈ X ∧ G.IsInterior d}.ncard -
    2 * {d | d ∈ X ∧ ¬ G.IsInterior d}.ncard + 2 * Y.ncard

namespace Seam

variable {G H : CellGluing} {D : Type} (S : Seam G H D)

/-- The Euler characteristic of a link in a glued space, from the corners in both parts. -/
theorem twiceLinkEulerChar_eq_add (v : S.cells.MVertex)
    (hT : {d | S.cells.vertexOf (inr G H (S.right d)) = v}.ncard =
      {d | S.cells.vertexOf (inl G H (S.left d)) = v}.ncard)
    (hE : (Quot.mk S.cells.SameDirection '' {d | S.cells.vertexOf d = v}).ncard +
        {d | S.cells.vertexOf (inl G H (S.left d)) = v}.ncard =
      (Quot.mk G.SameDirection '' {d | S.cells.vertexOf (inl G H d) = v}).ncard +
        (Quot.mk H.SameDirection '' {d | S.cells.vertexOf (inr G H d) = v}).ncard) :
    S.cells.twiceLinkEulerChar v =
      linkChar G {d | S.cells.vertexOf (inl G H d) = v}
          {w | (Quot.mk _ ⟨.inl w.1, w.2⟩ : S.cells.MVertex) = v} +
        linkChar H {d | S.cells.vertexOf (inr G H d) = v}
          {w | (Quot.mk _ ⟨.inr w.1, w.2⟩ : S.cells.MVertex) = v} := by
  have := fun p => Finite.of_surjective _ (G.sphere p).vert_surjective
  have := fun p => Finite.of_surjective _ (H.sphere p).vert_surjective
  have hW : {w | Quot.mk S.cells.SameVertex w = v}.ncard =
      {w : Σ p, G.Vertex p | (Quot.mk _ ⟨.inl w.1, w.2⟩ : S.cells.MVertex) = v}.ncard +
        {w : Σ p, H.Vertex p | (Quot.mk _ ⟨.inr w.1, w.2⟩ : S.cells.MVertex) = v}.ncard :=
    Set.ncard_sigma_sum _
  have hG := Set.ncard_setOf_or_mem_range {d | S.cells.vertexOf (inl G H d) = v} G.IsInterior
    S.left_injective fun d h => h (S.free_left d)
  have hH := Set.ncard_setOf_or_mem_range {d | S.cells.vertexOf (inr G H d) = v} H.IsInterior
    S.right_injective fun d h => h (S.free_right d)
  have hI : {d | S.cells.vertexOf d = v ∧ S.cells.IsInterior d}.ncard =
      {d | d ∈ {d | S.cells.vertexOf (inl G H d) = v} ∧
        (G.IsInterior d ∨ d ∈ Set.range S.left)}.ncard +
      {d | d ∈ {d | S.cells.vertexOf (inr G H d) = v} ∧
        (H.IsInterior d ∨ d ∈ Set.range S.right)}.ncard :=
    (Set.ncard_sigma_sum _).trans (congrArg₂ (· + ·)
      (congrArg Set.ncard (Set.ext fun _ => and_congr Iff.rfl S.isInterior_inl))
      (congrArg Set.ncard (Set.ext fun _ => and_congr Iff.rfl S.isInterior_inr)))
  have hF : {d | S.cells.vertexOf d = v ∧ ¬ S.cells.IsInterior d}.ncard =
      {d | d ∈ {d | S.cells.vertexOf (inl G H d) = v} ∧
        ¬ (G.IsInterior d ∨ d ∈ Set.range S.left)}.ncard +
      {d | d ∈ {d | S.cells.vertexOf (inr G H d) = v} ∧
        ¬ (H.IsInterior d ∨ d ∈ Set.range S.right)}.ncard :=
    (Set.ncard_sigma_sum _).trans (congrArg₂ (· + ·)
      (congrArg Set.ncard (Set.ext fun _ => and_congr Iff.rfl (not_congr S.isInterior_inl)))
      (congrArg Set.ncard (Set.ext fun _ => and_congr Iff.rfl (not_congr S.isInterior_inr))))
  rw [Set.preimage_ofPred_eq] at hG hH
  rw [CellGluing.twiceLinkEulerChar, linkChar, linkChar, hW, hI, hF]
  omega

end Seam

end CellGluing

namespace CombinatorialCobordism

open CellGluing CellGluing.Seam

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃)

/-- The sides of the seam at a vertex of the common surface. -/
theorem vertexOf_right (d : D₂) : (W.seam W').cells.vertexOf (inr _ _ (W'.side (.inl d)).1) =
    (W.seam W').cells.vertexOf (inl _ _ ((W.seam W').left d)) := by
  have h := (W.vertexInl_eq_vertexInr_iff W').2
    ⟨N₂.vert d, W.target.vertex_apply d, W'.source.vertex_apply d⟩
  exact h.symm

theorem ncard_right (v : (W.seam W').cells.MVertex) :
    {d | (W.seam W').cells.vertexOf (inr _ _ ((W.seam W').right d)) = v}.ncard =
      {d | (W.seam W').cells.vertexOf (inl _ _ ((W.seam W').left d)) = v}.ncard := by
  have h : {d | (W.seam W').cells.vertexOf (inr _ _ ((W.seam W').right d)) = v} =
      N₂.flip ⁻¹' {d | (W.seam W').cells.vertexOf (inl _ _ ((W.seam W').left d)) = v} :=
    Set.ext fun d => iff_of_eq (congrArg (· = v) (W.vertexOf_right W' (N₂.flip d)))
  rw [h]
  exact Set.ncard_preimage_of_injective_subset_range N₂.flip.injective
    (N₂.flip.range_eq_univ ▸ Set.subset_univ _)

theorem ncard_direction (v : (W.seam W').cells.MVertex) :
    (Quot.mk (W.seam W').cells.SameDirection '' {d | (W.seam W').cells.vertexOf d = v}).ncard +
        {d | (W.seam W').cells.vertexOf (inl _ _ ((W.seam W').left d)) = v}.ncard =
      (Quot.mk W.manifold.toCellGluing.SameDirection ''
          {d | (W.seam W').cells.vertexOf (inl _ _ d) = v}).ncard +
        (Quot.mk W'.manifold.toCellGluing.SameDirection ''
          {d | (W.seam W').cells.vertexOf (inr _ _ d) = v}).ncard := by
  have := fun p => Finite.of_surjective _ (W.manifold.sphere p).vert_surjective
  let P : Set (W.seam W').cells.OrientedEdge := (W.seam W').directionInl ''
    (Quot.mk _ '' {d | (W.seam W').cells.vertexOf (inl _ _ d) = v})
  let Q : Set (W.seam W').cells.OrientedEdge := (W.seam W').directionInr ''
    (Quot.mk _ '' {d | (W.seam W').cells.vertexOf (inr _ _ d) = v})
  have hP : P.ncard = _ := Set.ncard_image_of_injective _ (W.directionInl_injective W')
  have hQ : Q.ncard = _ := Set.ncard_image_of_injective _ (W.directionInr_injective W')
  have hT := Set.ncard_image_of_injective
    {d | (W.seam W').cells.vertexOf (inl _ _ ((W.seam W').left d)) = v}
    ((W.directionInl_injective W').comp W.directionLeft_injective)
  have hfin : Finite (W.seam W').cells.OrientedEdge := Finite.of_surjective _ Quot.exists_rep
  refine Eq.trans ?_ ((Set.ncard_union_add_ncard_inter P Q).trans (congrArg₂ _ hP hQ))
  rw [← hT]
  refine congrArg₂ (fun X Y : Set (W.seam W').cells.OrientedEdge => X.ncard + Y.ncard) ?_ ?_
  · apply Set.Subset.antisymm
    · rintro _ ⟨d, hd, rfl⟩
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart d
      · exact .inl ⟨_, ⟨a, hd, rfl⟩, rfl⟩
      · exact .inr ⟨_, ⟨a, hd, rfl⟩, rfl⟩
    · rintro _ (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, ha, rfl⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨d, hd, rfl⟩
      refine ⟨⟨_, ⟨_, hd, rfl⟩, rfl⟩, ⟨_, ⟨_, (W.vertexOf_right W' d).trans hd, rfl⟩, ?_⟩⟩
      exact ((W.directionInl_eq_directionInr_iff W').2 ⟨d, rfl, rfl⟩).symm
    · rintro _ ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, ⟨_, ⟨b, hb, rfl⟩, h⟩⟩
      obtain ⟨d, hd, -⟩ := (W.directionInl_eq_directionInr_iff W').1 h.symm
      refine ⟨d, ?_, congrArg _ hd⟩
      exact (congrArg (W.seam W').vertexInl
        (W.manifold.vertexOf_eq_of_eqvGen (Quot.eqvGen_exact hd))).trans ha

/-- The part of the link of a vertex in the first manifold is the link of a vertex there. -/
theorem linkChar_inl (a : W.manifold.toCellGluing.MVertex) :
    linkChar W.manifold.toCellGluing
        {d | (W.seam W').cells.vertexOf (inl _ _ d) = (W.seam W').vertexInl a}
        {w | (Quot.mk _ ⟨.inl w.1, w.2⟩ : (W.seam W').cells.MVertex) = (W.seam W').vertexInl a} =
      W.manifold.toCellGluing.twiceLinkEulerChar a :=
  congrArg₂ (linkChar W.manifold.toCellGluing)
    (Set.ext fun d => (W.vertexInl_injective W').eq_iff (a := W.manifold.toCellGluing.vertexOf d))
    (Set.ext fun w => (W.vertexInl_injective W').eq_iff (a := Quot.mk _ w))

/-- The part of the link of a vertex in the second manifold is the link of a vertex there. -/
theorem linkChar_inr (b : W'.manifold.toCellGluing.MVertex) :
    linkChar W'.manifold.toCellGluing
        {d | (W.seam W').cells.vertexOf (inr _ _ d) = (W.seam W').vertexInr b}
        {w | (Quot.mk _ ⟨.inr w.1, w.2⟩ : (W.seam W').cells.MVertex) = (W.seam W').vertexInr b} =
      W'.manifold.toCellGluing.twiceLinkEulerChar b :=
  congrArg₂ (linkChar W'.manifold.toCellGluing)
    (Set.ext fun d => (W.vertexInr_injective W').eq_iff (a := W'.manifold.toCellGluing.vertexOf d))
    (Set.ext fun w => (W.vertexInr_injective W').eq_iff (a := Quot.mk _ w))

theorem linkChar_empty (G : CellGluing) : linkChar G ∅ ∅ = 0 := by
  simp [linkChar]

theorem exists_vertex (v : (W.seam W').cells.MVertex) :
    (∃ a, (W.seam W').vertexInl a = v) ∨ ∃ b, (W.seam W').vertexInr b = v := by
  obtain ⟨⟨p | p, w⟩, rfl⟩ := Quot.exists_rep v
  · exact .inl ⟨Quot.mk _ ⟨p, w⟩, rfl⟩
  · exact .inr ⟨Quot.mk _ ⟨p, w⟩, rfl⟩

/-- A free side of the first manifold at a vertex of the common surface belongs to the surface. -/
theorem mem_left_of_vertexOf_eq {d : Σ p, W.manifold.Dart p}
    (hd : ¬ W.manifold.toCellGluing.IsInterior d) {v : V₂}
    (hv : W.target.vertex v = W.manifold.toCellGluing.vertexOf d) :
    d ∈ Set.range (W.seam W').left := by
  obtain ⟨e | e, he⟩ := W.side.surjective ⟨d, hd⟩
  · have h₁ : W.source.vertex (N₁.vert e) = W.target.vertex v :=
      (W.source.vertex_apply e).trans
        ((congrArg (fun x => W.manifold.toCellGluing.vertexOf x.1) he).trans hv.symm)
    exact absurd (W.injective_vertex (a₁ := .inl _) (a₂ := .inr _) h₁) Sum.inl_ne_inr
  · exact ⟨e, congrArg Subtype.val he⟩

/-- A free side of the second manifold at a vertex of the common surface belongs to the surface. -/
theorem mem_right_of_vertexOf_eq {d : Σ p, W'.manifold.Dart p}
    (hd : ¬ W'.manifold.toCellGluing.IsInterior d) {v : V₂}
    (hv : W'.source.vertex v = W'.manifold.toCellGluing.vertexOf d) :
    d ∈ Set.range (W.seam W').right := by
  obtain ⟨e | e, he⟩ := W'.side.surjective ⟨d, hd⟩
  · exact ⟨N₂.flip e, (congrArg (fun x => (W'.side (.inl x)).1) (N₂.flip_flip e)).trans
      (congrArg Subtype.val he)⟩
  · have h₁ : W'.target.vertex (N₃.vert e) = W'.source.vertex v :=
      (W'.target.vertex_apply e).trans
        ((congrArg (fun x => W'.manifold.toCellGluing.vertexOf x.1) he).trans hv.symm)
    exact absurd (W'.injective_vertex (a₁ := .inr _) (a₂ := .inl _) h₁) Sum.inr_ne_inl

/-- The vertices of the common surface are interior vertices of the composite. -/
theorem not_isBoundaryVertex (v : V₂) :
    ¬ (W.seam W').cells.IsBoundaryVertex ((W.seam W').vertexInl (W.target.vertex v)) := by
  rintro ⟨x, hx, hv⟩
  obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
  · rw [(W.seam W').isInterior_inl, not_or] at hx
    have hv' : (W.seam W').vertexInl (W.manifold.toCellGluing.vertexOf d) = _ := hv
    exact hx.2 (W.mem_left_of_vertexOf_eq W' hx.1 (W.vertexInl_injective W' hv').symm)
  · rw [(W.seam W').isInterior_inr, not_or] at hx
    refine hx.2 (W.mem_right_of_vertexOf_eq W' hx.1 (v := v) (W.vertexInr_injective W' ?_))
    exact ((W.vertexInl_eq_vertexInr_iff W').2 ⟨v, rfl, rfl⟩).symm.trans hv.symm

/-- The other vertices of the first manifold lie on the boundary as they did. -/
theorem isBoundaryVertex_vertexInl {a : W.manifold.toCellGluing.MVertex}
    (ha : a ∉ Set.range W.target.vertex) :
    (W.seam W').cells.IsBoundaryVertex ((W.seam W').vertexInl a) ↔
      W.manifold.toCellGluing.IsBoundaryVertex a := by
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
    · exact ⟨d, fun h => hx ((W.seam W').isInterior_inl.2 (.inl h)), W.vertexInl_injective W' hv⟩
    · have hv' : (W.seam W').vertexInr (W'.manifold.toCellGluing.vertexOf d) = _ := hv
      obtain ⟨v, hv, -⟩ := (W.vertexInl_eq_vertexInr_iff W').1 hv'.symm
      exact absurd ⟨v, hv⟩ ha
  · rintro ⟨d, hd, rfl⟩
    refine ⟨inl _ _ d, fun h => ?_, rfl⟩
    obtain h | ⟨e, rfl⟩ := (W.seam W').isInterior_inl.1 h
    · exact hd h
    · exact ha ⟨N₂.vert e, W.target.vertex_apply e⟩

/-- The other vertices of the second manifold lie on the boundary as they did. -/
theorem isBoundaryVertex_vertexInr {b : W'.manifold.toCellGluing.MVertex}
    (hb : b ∉ Set.range W'.source.vertex) :
    (W.seam W').cells.IsBoundaryVertex ((W.seam W').vertexInr b) ↔
      W'.manifold.toCellGluing.IsBoundaryVertex b := by
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
    · have hv' : (W.seam W').vertexInl (W.manifold.toCellGluing.vertexOf d) = _ := hv
      obtain ⟨v, -, hv⟩ := (W.vertexInl_eq_vertexInr_iff W').1 hv'
      exact absurd ⟨v, hv⟩ hb
    · exact ⟨d, fun h => hx ((W.seam W').isInterior_inr.2 (.inl h)), W.vertexInr_injective W' hv⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨inr _ _ d, fun h => ?_, rfl⟩
    obtain h | ⟨e, rfl⟩ := (W.seam W').isInterior_inr.1 h
    · exact hd h
    · exact hb ⟨N₂.vert (N₂.flip e), W'.source.vertex_apply _⟩

/-- **The composite is a manifold.** -/
theorem isManifold_seam : (W.seam W').IsManifold := by
  intro v
  rw [(W.seam W').twiceLinkEulerChar_eq_add v (W.ncard_right W' v) (W.ncard_direction W' v)]
  by_cases hl : ∃ a, (W.seam W').vertexInl a = v <;> by_cases hr : ∃ b, (W.seam W').vertexInr b = v
  · obtain ⟨a, rfl⟩ := hl
    obtain ⟨b, hb⟩ := hr
    rw [W.linkChar_inl W', ← hb, W.linkChar_inr W']
    obtain ⟨v, rfl, rfl⟩ := (W.vertexInl_eq_vertexInr_iff W').1 hb.symm
    obtain ⟨d, rfl⟩ := N₂.vert_surjective v
    refine ⟨fun h => absurd (hb ▸ h) (W.not_isBoundaryVertex W' _), fun _ => ?_⟩
    exact congrArg₂ (· + ·)
      ((W.manifold.twiceLinkEulerChar_eq _).1
        ⟨_, (W.side (.inr d)).2, (W.target.vertex_apply d).symm⟩)
      ((W'.manifold.twiceLinkEulerChar_eq _).1
        ⟨_, (W'.side (.inl d)).2, (W'.source.vertex_apply d).symm⟩)
  · obtain ⟨a, rfl⟩ := hl
    have ha : a ∉ Set.range W.target.vertex := by
      rintro ⟨v, rfl⟩
      exact hr ⟨_, ((W.vertexInl_eq_vertexInr_iff W').2 ⟨v, rfl, rfl⟩).symm⟩
    have h₁ : {d | (W.seam W').cells.vertexOf (inr _ _ d) = (W.seam W').vertexInl a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d hd => hr ⟨W'.manifold.toCellGluing.vertexOf d, hd⟩
    have h₂ : {w : Σ p, W'.manifold.Vertex p | (Quot.mk _ ⟨.inr w.1, w.2⟩ :
        (W.seam W').cells.MVertex) = (W.seam W').vertexInl a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => hr ⟨Quot.mk _ w, hw⟩
    rw [W.linkChar_inl W', h₁, h₂, linkChar_empty, add_zero, W.isBoundaryVertex_vertexInl W' ha]
    exact W.manifold.twiceLinkEulerChar_eq a
  · obtain ⟨b, rfl⟩ := hr
    have hb : b ∉ Set.range W'.source.vertex := by
      rintro ⟨v, rfl⟩
      exact hl ⟨_, (W.vertexInl_eq_vertexInr_iff W').2 ⟨v, rfl, rfl⟩⟩
    have h₁ : {d | (W.seam W').cells.vertexOf (inl _ _ d) = (W.seam W').vertexInr b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d hd => hl ⟨W.manifold.toCellGluing.vertexOf d, hd⟩
    have h₂ : {w : Σ p, W.manifold.Vertex p | (Quot.mk _ ⟨.inl w.1, w.2⟩ :
        (W.seam W').cells.MVertex) = (W.seam W').vertexInr b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => hl ⟨Quot.mk _ w, hw⟩
    rw [W.linkChar_inr W', h₁, h₂, linkChar_empty, zero_add, W.isBoundaryVertex_vertexInr W' hb]
    exact W'.manifold.twiceLinkEulerChar_eq b
  · exact ((W.exists_vertex W' v).elim hl hr).elim

end CombinatorialCobordism

end TuraevViro
