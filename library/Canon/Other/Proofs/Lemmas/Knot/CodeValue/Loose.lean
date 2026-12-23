import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordIsotopy

/-!
# Isotopy of sliced diagrams without framing

The Turaev moves and the removal of a curl generate isotopy of plain oriented tangle diagrams,
read on words of slices.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u} {s t u' : List (TangleEnd κ)} {w w' w'' : List (Slice κ (NoCoupon κ))}

open Generator in
/-- Turaev moves, and a curl on the right of a strand may be taken out. -/
inductive PlainMove : List (Slice κ (NoCoupon κ)) → List (Slice κ (NoCoupon κ)) → Prop
  | turaev {w w' : List (Slice κ (NoCoupon κ))} (h : Move w w') : PlainMove w w'
  | uncurl (a : TangleEnd κ) (o : Bool) :
      PlainMove [⟨[a], cup a, []⟩, ⟨[], crossing a a o, [a.flip]⟩, ⟨[a], cap a, []⟩] []

/-- Two words of slices between the same ends that give isotopic plain diagrams. -/
def PlainIsotopic (s t : List (TangleEnd κ)) (w w' : List (Slice κ (NoCoupon κ))) : Prop :=
  ∃ (h : IsPath s w t) (h' : IsPath s w' t), LocallyEquivalent PlainMove ⟨w, h⟩ ⟨w', h'⟩

theorem WordIsotopic.plain : WordIsotopic s t w w' → PlainIsotopic s t w w' := by
  rintro ⟨h, h', e⟩
  refine ⟨h, h', Relation.EqvGen.mono (fun x y hxy => ?_) _ _ e⟩
  obtain ⟨b, a, v, v', l, r, hm | hm, hx, hy⟩ := hxy
  · exact ⟨b, a, v, v', l, r, .turaev hm, hx, hy⟩
  · obtain ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := hm <;> exact box.elim

theorem PlainIsotopic.refl (h : IsPath s w t) : PlainIsotopic s t w w :=
  ⟨h, h, .refl _⟩

@[symm]
theorem PlainIsotopic.symm : PlainIsotopic s t w w' → PlainIsotopic s t w' w :=
  fun ⟨h, h', e⟩ => ⟨h', h, e.symm⟩

@[trans]
theorem PlainIsotopic.trans :
    PlainIsotopic s t w w' → PlainIsotopic s t w' w'' → PlainIsotopic s t w w'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', e.trans _ _ _ e'⟩

theorem PlainIsotopic.cast {s' t' : List (TangleEnd κ)} (e : PlainIsotopic s t w w') (hs : s = s')
    (ht : t = t') : PlainIsotopic s' t' w w' :=
  hs ▸ ht ▸ e

theorem PlainIsotopic.append {v v' : List (Slice κ (NoCoupon κ))} :
    PlainIsotopic s t w w' → PlainIsotopic t u' v v' → PlainIsotopic s u' (w ++ v) (w' ++ v') :=
  fun ⟨h, h', e⟩ ⟨k, k', f⟩ =>
    ⟨h.append k, h'.append k', LocallyEquivalent.comp e f⟩

theorem PlainIsotopic.whisker (e : PlainIsotopic s t w w') (l r : List (TangleEnd κ)) :
    PlainIsotopic (l ++ (s ++ r)) (l ++ (t ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) := by
  obtain ⟨h, h', e⟩ := e
  refine ⟨h.whisker l r, h'.whisker l r, ?_⟩
  simpa [SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, Function.comp_def,
    Slice.whisker_whisker] using (e.whiskerRight r).whiskerLeft l

theorem PlainIsotopic.uncurl (a : TangleEnd κ) (o : Bool) :
    PlainIsotopic [a] [a] [⟨[a], .cup a, []⟩, ⟨[], .crossing a a o, [a.flip]⟩, ⟨[a], .cap a, []⟩]
      [] :=
  ⟨by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt], rfl,
    .rel _ _ ⟨[], [], _, _, [], [], .uncurl a o, by simp, by simp⟩⟩

end Canon.SlicedTangle
