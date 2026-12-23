import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Flip
import Canon.Other.Proofs.LinkHomology.BarNatan.Dotted

/-!
# A further circle beside a smoothing

The cobordisms between a smoothing and the same smoothing with further circles: discs on the
circles, and the two saddles that join one further circle to an arc or circle.
-/

namespace Canon.BarNatan.Cobordism

open ComponentData Sum

variable {n : ℕ} {S T : Smoothing n}

/-- Discs under the further circles, beside the product cobordism. -/
abbrev capOff (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] :
    Cobordism (S.addCircles C) S :=
  sideBySide (Cobordism.id S) (caps fun _ => 0)

/-- Discs that give birth to the further circles, beside the product cobordism. -/
abbrev cupOn (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] :
    Cobordism S (S.addCircles C) :=
  (capOff S C).flip

/-- The saddle that merges one further circle into the curve at `x`. -/
abbrev mergeAt (S : Smoothing n) (x : S.Circle ⊕ Fin n) : Cobordism (S.addCircles Unit) S :=
  (capOff S Unit).addTube (Sum.elim (inl ∘ inl) (inr ∘ inr) x) (inl (inr ()))

/-- The saddle that splits one further circle off the curve at `x`. -/
abbrev splitAt (S : Smoothing n) (x : S.Circle ⊕ Fin n) : Cobordism S (S.addCircles Unit) :=
  (cupOn S Unit).addTube (Sum.map id inr x) (inr (inl (inr ())))

theorem mergeAt_flip (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (mergeAt S x).flip = splitAt S x := by
  rw [flip_addTube]
  rcases x with c | i
  · refine addTube_congr ?_ (sameComponent_self _ _)
    obtain ⟨p, hp, h₁, h₂⟩ : SameComponent (capOff S Unit).components
        (inr (inl c) : Atom (S.addCircles Unit) S) (inl (inl c)) :=
      ⟨(cylinder c).map (atomMap inl id id), Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
        (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c)))))),
        by simp [cylinder, atomMap], by simp [cylinder, atomMap]⟩
    exact ⟨p.map flipAtom, Multiset.mem_map_of_mem _ hp, Finset.mem_image_of_mem _ h₂,
      Finset.mem_image_of_mem _ h₁⟩
  · rfl

theorem addCircles_comp_capOff (g : Cobordism S T) (C : Type) [Fintype C] [DecidableEq C] :
    (g.addCircles C).comp (capOff T C) = (capOff S C).comp g := by
  rw [addCircles_comp_sideBySide, sideBySide_id_comp]

theorem comp_cupOn (g : Cobordism S T) (C : Type) [Fintype C] [DecidableEq C] :
    g.comp (cupOn T C) = (cupOn S C).comp (g.addCircles C) := by
  rw [← flip_flip (g.comp (cupOn T C)), flip_comp, flip_flip, ← addCircles_comp_capOff,
    flip_comp, ← flip_addCircles, flip_flip]

theorem sameComponent_addCircles (g : Cobordism S T) {C : Type} [Fintype C] [DecidableEq C]
    (c : C) :
    SameComponent (g.addCircles C).components (inl (inr c) : Atom (S.addCircles C) (T.addCircles C))
      (inr (inl (inr c))) :=
  ⟨(cylinder (S := Smoothing.ofCircles C) c).map (atomMap inr inr Fin.elim0),
    Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _
      (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c)))))),
    by simp [cylinder, atomMap], by simp [cylinder, atomMap]⟩

/-- A further circle may be split off below or above a cobordism at two curves of one component. -/
theorem comp_splitAt (g : Cobordism S T) {x : S.Circle ⊕ Fin n} {x' : T.Circle ⊕ Fin n}
    (h : SameComponent g.components (Sum.map id inr x : Atom S T) (inr x')) :
    g.comp (splitAt T x') = (splitAt S x).comp (g.addCircles Unit) := by
  let a : Atom S (T.addCircles Unit) := Sum.map id inr x
  let b : Atom S (T.addCircles Unit) := inr (inl (inr ()))
  rw [comp_addTube g (a' := a) (b' := b), addTube_comp (g.addCircles Unit) (a' := a) (b' := b),
    comp_cupOn]
  · rcases x with c | i <;> exact joined_lower _ (sameComponent_self _ _)
  · exact joined_upper _ (sameComponent_addCircles g ())
  · rcases x with c | i <;> rcases x' with c' | i' <;> exact joined_lower _ h.symm
  · exact joined_upper _ (sameComponent_self _ _)

/-- A further circle may be merged below or above a cobordism at two curves of one component. -/
theorem addCircles_comp_mergeAt (g : Cobordism S T) {x : S.Circle ⊕ Fin n} {x' : T.Circle ⊕ Fin n}
    (h : SameComponent g.components (Sum.map id inr x : Atom S T) (inr x')) :
    (g.addCircles Unit).comp (mergeAt T x') = (mergeAt S x).comp g := by
  obtain ⟨p, hp, h₁, h₂⟩ := h
  have h' : SameComponent g.flip.components (Sum.map id inr x' : Atom T S) (inr x) :=
    ⟨p.map flipAtom, Multiset.mem_map_of_mem _ hp,
      Finset.mem_image.2 ⟨_, h₂, by rcases x' with c | i <;> rfl⟩,
      Finset.mem_image.2 ⟨_, h₁, by rcases x with c | i <;> rfl⟩⟩
  have key := congrArg Cobordism.flip (comp_splitAt g.flip h')
  rw [flip_comp, flip_comp, ← flip_addCircles, flip_flip, flip_flip, ← mergeAt_flip,
    ← mergeAt_flip, flip_flip, flip_flip] at key
  exact key.symm

end Canon.BarNatan.Cobordism
