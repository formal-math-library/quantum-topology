import Canon.Other.Proofs.FiniteType.Jacobi.Stack
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Presentation
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Stack

/-!
# Presentations of open diagrams

A presentation may be carried along a bijection of the points, and presentations of two open
diagrams give one of their disjoint union. Two open diagrams with one presentation, the same
colours and the same internal vertices are isomorphic.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {C : Type*} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {ι g : Equiv.Perm α} {hι : Function.Involutive ι} {hg : Function.Involutive g}
  {V : α → α → Prop} {B : α → Prop}

/-- The colour at an end, if it is a leg. -/
def endColour {X : Skeleton} (D : JacobiDiagram X C) : D.Ends → Option C :=
  Sum.elim (fun _ ↦ none) (Sum.elim (fun _ ↦ none) (some ∘ D.colour))

/-- A presentation is carried along a bijection of the points. -/
theorem Presents.congr {X : Skeleton} {E : JacobiDiagram X C} {f : E.Ends → α}
    (hP : Presents hι hg V B E f) (e : α ≃ β) {ι' g' : Equiv.Perm β}
    (hι' : Function.Involutive ι') (hg' : Function.Involutive g')
    (heι : ∀ x, e (ι x) = ι' (e x)) (heg : ∀ x, e (g x) = g' (e x))
    {V' : β → β → Prop} (hV : ∀ x y, V' (e x) (e y) ↔ V x y)
    {B' : β → Prop} (hB : ∀ x, B' (e x) ↔ B x) :
    Presents hι' hg' V' B' E (e ∘ f) where
  injective := e.injective.comp hP.injective
  unglued a := (heg _).symm.trans (congrArg e (hP.unglued a))
  exists_end x hx := by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨a, rfl⟩ := hP.exists_end y (e.injective ((heg y).trans hx))
    exact ⟨a, rfl⟩
  mate a := (congrArg e (hP.mate a)).trans
    (glueArcs_map hι hg hι' hg' e heι heg ⟨f a, hP.unglued a⟩).symm
  vertex a b := (hV _ _).trans (hP.vertex a b)
  vertex_unglued x y h := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨hx, hy⟩ := hP.vertex_unglued x y ((hV x y).1 h)
    exact ⟨(heg x).symm.trans (congrArg e hx), (heg y).symm.trans (congrArg e hy)⟩
  boundary a := (hB _).trans (hP.boundary a)

variable {E E' : JacobiDiagram (Skeleton.circles 0) C} {f : E.Ends → α} {f' : E'.Ends → α}

/-- Open diagrams with one presentation, the same colours and the same internal vertices are
isomorphic. -/
theorem Presents.nonempty_iso (hP : Presents hι hg V B E f) (hP' : Presents hι hg V B E' f')
    (σ : Fin E.numVertices ≃ Fin E'.numVertices)
    (hσ : ∀ w i, f' (vertexEnd (σ w) i) = f (vertexEnd w i)) (c : α → Option C)
    (hc : ∀ j, c (f (legEnd j)) = some (E.colour j))
    (hc' : ∀ j, c (f' (legEnd j)) = some (E'.colour j)) :
    Nonempty (E.Iso E') := by
  have hleg : ∀ {G G' : JacobiDiagram (Skeleton.circles 0) C} {p : G.Ends → α} {p' : G'.Ends → α},
      Presents hι hg V B G p → Presents hι hg V B G' p' →
        ∀ j, ∃ k, p' (legEnd k) = p (legEnd j) := by
    intro G G' p p' hG hG' j
    obtain ⟨a, ha⟩ := hG'.exists_end _ (hG.unglued (legEnd j))
    have hb : G'.IsBoundary a := (hG'.boundary a).1 (ha ▸ (hG.boundary _).2 rfl)
    rcases a with a | ⟨x, q⟩ | k
    · simp [IsBoundary] at hb
    · exact x.elim (fun i ↦ i.elim0) fun i ↦ i.elim0
    · exact ⟨k, ha⟩
  choose τ hτ using hleg hP hP'
  choose τ' hτ' using hleg hP' hP
  have hinj : ∀ {G : JacobiDiagram (Skeleton.circles 0) C} {p : G.Ends → α},
      Presents hι hg V B G p → ∀ {j k}, p (legEnd j) = p (legEnd k) → j = k := fun hG _ _ h ↦
    Sum.inr_injective (Sum.inr_injective (hG.injective h))
  let τe : Fin E.numLegs ≃ Fin E'.numLegs :=
    ⟨τ, τ', fun j ↦ hinj hP ((hτ' _).trans (hτ j)), fun j ↦ hinj hP' ((hτ _).trans (hτ' j))⟩
  refine ⟨hP.iso hι hg hP' σ (fun _ ↦ 0) (funext fun x ↦ x.elim (fun i ↦ i.elim0) fun i ↦ i.elim0)
    τe (fun j ↦ ?_) ?_⟩
  · refine Option.some_injective _ ?_
    rw [← hc', ← hc]
    exact congrArg c (hτ j)
  · rintro (⟨w, i⟩ | ⟨x, q⟩ | j)
    · exact (congrArg (fun i ↦ f' (vertexEnd (σ w) i)) (add_zero i)).trans (hσ w i)
    · exact x.elim (fun i ↦ i.elim0) fun i ↦ i.elim0
    · exact hτ j

section Stack

variable {D D' : JacobiDiagram (Skeleton.strands 0) C} {ι' g' : Equiv.Perm β}
  {hι' : Function.Involutive ι'} {hg' : Function.Involutive g'} {V' : β → β → Prop}
  {B' : β → Prop} {p : D.Ends → α} {p' : D'.Ends → β}

/-- The ends of a disjoint union as the ends of its two parts. -/
noncomputable def stackEquiv (D D' : JacobiDiagram (Skeleton.strands 0) C) :
    D.Ends ⊕ D'.Ends ≃ (D.stack D').Ends :=
  Equiv.ofBijective (D.stackEnd D') (D.stackEnd_bijective D')

/-- Ends of a disjoint union share a vertex exactly if they do in one part. -/
theorem sameVertex_stackEnd (x y : D.Ends ⊕ D'.Ends) :
    (D.stack D').SameVertex (D.stackEnd D' x) (D.stackEnd D' y) ↔
      Sum.LiftRel D.SameVertex D'.SameVertex x y := by
  constructor
  · rintro ⟨w, i, j, hx, hy⟩
    induction w using Fin.addCases with
    | left w =>
      rw [(D.stackEnd_bijective D').1 (hx.trans (show _ = D.stackEnd D' (.inl (vertexEnd w i))
        from rfl)), (D.stackEnd_bijective D').1 (hy.trans (show _ = D.stackEnd D'
        (.inl (vertexEnd w j)) from rfl))]
      exact .inl ⟨w, i, j, rfl, rfl⟩
    | right w =>
      rw [(D.stackEnd_bijective D').1 (hx.trans (show _ = D.stackEnd D' (.inr (vertexEnd w i))
        from rfl)), (D.stackEnd_bijective D').1 (hy.trans (show _ = D.stackEnd D'
        (.inr (vertexEnd w j)) from rfl))]
      exact .inr ⟨w, i, j, rfl, rfl⟩
  · rintro (⟨w, i, j, rfl, rfl⟩ | ⟨w, i, j, rfl, rfl⟩)
    · exact ⟨w.castAdd _, i, j, rfl, rfl⟩
    · exact ⟨w.natAdd _, i, j, rfl, rfl⟩

/-- The boundary of a disjoint union is that of its two parts. -/
theorem isBoundary_stackEnd (x : D.Ends ⊕ D'.Ends) :
    (D.stack D').IsBoundary (D.stackEnd D' x) ↔ Sum.elim D.IsBoundary D'.IsBoundary x := by
  rcases x with (⟨w, i⟩ | ⟨c, q⟩ | j) | (⟨w, i⟩ | ⟨c, q⟩ | j) <;> exact Iff.rfl

/-- Presentations of two diagrams side by side present their disjoint union. -/
theorem Presents.stack (hP : Presents hι hg V B D p) (hP' : Presents hι' hg' V' B' D' p')
    (hne : ∀ x, ι x ≠ x) (hne' : ∀ x, ι' x ≠ x)
    (hιs : Function.Involutive (Equiv.sumCongr ι ι'))
    (hgs : Function.Involutive (Equiv.sumCongr g g')) :
    Presents hιs hgs (Sum.LiftRel V V') (Sum.elim B B') (D.stack D')
      (Sum.map p p' ∘ (stackEquiv D D').symm) where
  injective := (Sum.map_injective.2 ⟨hP.injective, hP'.injective⟩).comp (Equiv.injective _)
  unglued a := by
    obtain ⟨x, rfl⟩ := (stackEquiv D D').surjective a
    rcases x with x | x
    · simpa using hP.unglued x
    · simpa using hP'.unglued x
  exists_end x hx := by
    rcases x with x | x
    · obtain ⟨a, rfl⟩ := hP.exists_end x (Sum.inl_injective hx)
      exact ⟨stackEquiv D D' (.inl a), by simp⟩
    · obtain ⟨a, rfl⟩ := hP'.exists_end x (Sum.inr_injective hx)
      exact ⟨stackEquiv D D' (.inr a), by simp⟩
  mate a := by
    obtain ⟨x, rfl⟩ := (stackEquiv D D').surjective a
    have hm : (stackEquiv D D').symm ((D.stack D').mate (stackEquiv D D' x)) =
        Sum.map D.mate D'.mate x :=
      (congrArg (stackEquiv D D').symm (D.mate_stack D' x)).trans
        ((stackEquiv D D').symm_apply_apply _)
    simp only [Function.comp_apply, hm, Equiv.symm_apply_apply]
    rcases x with x | x
    · exact (congrArg Sum.inl (hP.mate x)).trans
        (glueArcs_sum_inl hι hg hιs hgs hne ⟨p x, hP.unglued x⟩).symm
    · exact (congrArg Sum.inr (hP'.mate x)).trans
        (glueArcs_sum_inr hι' hg' hιs hgs hne' ⟨p' x, hP'.unglued x⟩).symm
  vertex a b := by
    obtain ⟨x, rfl⟩ := (stackEquiv D D').surjective a
    obtain ⟨y, rfl⟩ := (stackEquiv D D').surjective b
    refine Iff.trans ?_ (sameVertex_stackEnd x y).symm
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;> rcases y with y | y <;> simp [hP.vertex, hP'.vertex]
  vertex_unglued x y h := by
    cases h with
    | inl h => exact (hP.vertex_unglued _ _ h).imp (congrArg Sum.inl) (congrArg Sum.inl)
    | inr h => exact (hP'.vertex_unglued _ _ h).imp (congrArg Sum.inr) (congrArg Sum.inr)
  boundary a := by
    obtain ⟨x, rfl⟩ := (stackEquiv D D').surjective a
    refine Iff.trans ?_ (isBoundary_stackEnd x).symm
    rcases x with x | x
    · simpa using hP.boundary x
    · simpa using hP'.boundary x

end Stack

end Canon.FiniteType.JacobiDiagram
