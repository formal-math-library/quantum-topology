import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction

/-!
# Which kept points share a circle after contraction

When the runs through the points that are not kept are contracted, two kept points lie on one
circle before exactly if they do after, and a circle without kept points consists of the same
points whatever happens at the kept ones.
-/

namespace Canon.IsStopAt

variable {α β : Type*} [Finite α] {f g h : α → α} {ι : β → α}

omit [Finite α] in
theorem rel_of_lost (H : IsStopAt g h ι) {x y : α}
    (hx : ∀ z, ¬ generatedSetoid f h x (ι z)) (hxy : generatedSetoid f g x y) :
    generatedSetoid f h x y := by
  suffices key : ∀ a b, generatedSetoid f g a b →
      ((∀ z, ¬ generatedSetoid f h a (ι z)) ∨ ∀ z, ¬ generatedSetoid f h b (ι z)) →
      generatedSetoid f h a b from key x y hxy (Or.inl hx)
  intro a b hab
  induction hab with
  | rel a b r =>
    rcases r with rfl | rfl
    · exact fun _ => .rel _ _ (Or.inl rfl)
    · intro hor
      have ha : a ∉ Set.range ι := by
        rintro ⟨z, rfl⟩
        rcases hor with hl | hl
        · exact hl z (.refl _)
        · obtain ⟨w, hw⟩ := H.map_kept z
          exact hl w (by rw [hw])
      exact .rel _ _ (Or.inr (H.other a ha))
  | refl a => exact fun _ => .refl _
  | symm a b _ ih => exact fun hor => .symm _ _ (ih hor.symm)
  | trans a b c _ _ ih1 ih2 =>
    rintro (ha | hc)
    · have h1 := ih1 (Or.inl ha)
      exact .trans _ _ _ h1 (ih2 (Or.inl fun z hz => ha z (.trans _ _ _ h1 hz)))
    · have h2 := ih2 (Or.inr hc)
      exact .trans _ _ _ (ih1 (Or.inr fun z hz => hc z (.trans _ _ _ (.symm _ _ h2) hz))) h2

theorem rel_kept_iff (H : IsStopAt g h ι) (hι : ι.Injective) (hf : f.Involutive)
    (hf₀ : ∀ x, f x ≠ x) (hg : g.Involutive) (hg₀ : ∀ x, g x ≠ x) {f' g' : β → β}
    (hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y))) (hne : ∀ y, f' y ≠ y)
    (hg' : ∀ y, ι (g' y) = g (ι y)) {u v : β} :
    generatedSetoid f g (ι u) (ι v) ↔ generatedSetoid f' g' u v := by
  refine ⟨fun huv => ?_, fun huv =>
    generatedSetoid_map ι (fun y => H.le (hf' y)) (fun y => hg' y ▸ .rel _ _ (Or.inr rfl)) huv⟩
  -- two kept points joined without passing a kept point are equal or the ends of one edge
  have two : ∀ a b, generatedSetoid f h (ι a) (ι b) → generatedSetoid f' g' a b := by
    intro a b hab
    by_cases hba : b = a
    · rw [hba]
    · exact .rel _ _ (Or.inl ((H.existsUnique_exit hι hf hf₀ hg hg₀ a).unique ⟨hne a, hf' a⟩
        ⟨hba, hab⟩))
  suffices key : ∀ x y, generatedSetoid f g x y →
      ((∃ a, generatedSetoid f h x (ι a)) ↔ ∃ b, generatedSetoid f h y (ι b)) ∧
        ∀ a b, generatedSetoid f h x (ι a) → generatedSetoid f h y (ι b) →
          generatedSetoid f' g' a b from
    (key _ _ huv).2 u v (.refl _) (.refl _)
  intro x y hxy
  induction hxy with
  | rel x y r =>
    have hstep : generatedSetoid f h x y →
        ((∃ a, generatedSetoid f h x (ι a)) ↔ ∃ b, generatedSetoid f h y (ι b)) ∧
          ∀ a b, generatedSetoid f h x (ι a) → generatedSetoid f h y (ι b) →
            generatedSetoid f' g' a b := fun hh =>
      ⟨⟨fun ⟨a, ha⟩ => ⟨a, .trans _ _ _ (.symm _ _ hh) ha⟩,
          fun ⟨b, hb⟩ => ⟨b, .trans _ _ _ hh hb⟩⟩,
        fun a b ha hb => two a b (.trans _ _ _ (.symm _ _ ha) (.trans _ _ _ hh hb))⟩
    rcases r with rfl | rfl
    · exact hstep (.rel _ _ (Or.inl rfl))
    · by_cases hx : x ∈ Set.range ι
      · obtain ⟨z, rfl⟩ := hx
        rw [← hg']
        exact ⟨⟨fun _ => ⟨g' z, .refl _⟩, fun _ => ⟨z, .refl _⟩⟩, fun a b ha hb =>
          .trans _ _ _ (.symm _ _ (two z a ha))
            (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (two (g' z) b hb))⟩
      · exact hstep (.rel _ _ (Or.inr (H.other x hx)))
  | refl x => exact ⟨Iff.rfl, fun a b ha hb => two a b (.trans _ _ _ (.symm _ _ ha) hb)⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun a b ha hb => .symm _ _ (ih.2 b a hb ha)⟩
  | trans x y z _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun a b ha hb => ?_⟩
    obtain ⟨m, hm⟩ := ih1.1.1 ⟨a, ha⟩
    exact .trans _ _ _ (ih1.2 a m ha hm) (ih2.2 m b hm hb)

end Canon.IsStopAt
