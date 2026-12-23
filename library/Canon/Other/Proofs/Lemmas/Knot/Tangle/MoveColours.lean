import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Mathlib.Tactic.Tauto

/-!
# The colours of the strands in a move

A move changes a diagram between two lines, and every strand between these lines has the colour
of one of the ends on them.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t : List (TangleEnd κ)}

/-- The line after the last slice of a non-empty path is the top of that slice. -/
theorem IsPath.eq_or_exists_tgt {u : List (TangleEnd κ)} :
    ∀ {p : List (Slice κ Coupon)}, IsPath u p s → s = u ∨ ∃ x ∈ p, x.tgt = s
  | [], h => Or.inl (show u = s from h).symm
  | x :: p, h => by
    rcases IsPath.eq_or_exists_tgt h.2 with e | ⟨y, hy, e⟩
    · exact Or.inr ⟨x, by simp, e.symm⟩
    · exact Or.inr ⟨y, by simp [hy], e⟩

/-- The colours that appear in the lines above the slices of the word all appear on the lines
`s` and `t`. -/
def ColoursFrom (s t : List (TangleEnd κ)) (w : List (Slice κ Coupon)) : Prop :=
  ∀ x ∈ w, ∀ a ∈ x.tgt, a.1 ∈ (s ++ t).map Prod.fst

theorem mem_dualEnds_fst {a : TangleEnd κ} (h : a ∈ dualEnds s) : a.1 ∈ s.map Prod.fst := by
  simp only [dualEnds, List.mem_reverse, List.mem_map] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact List.mem_map.2 ⟨b, hb, rfl⟩

theorem fst_mem_dualEnds {c : κ} (h : c ∈ s.map Prod.fst) : c ∈ (dualEnds s).map Prod.fst := by
  simpa [dualEnds, List.map_reverse, Function.comp_def, TangleEnd.flip] using h

/-- The strands of a passage are the passing one and the ends that it passes. -/
theorem mem_tgt_passRight (x : TangleEnd κ) (o : Bool) :
    ∀ {t : List (TangleEnd κ)} {y : Slice κ Coupon}, y ∈ passRight x o t →
      ∀ a ∈ y.tgt, a ∈ x :: t
  | [], _, hy => by simp [passRight] at hy
  | b :: t, y, hy => by
    intro a ha
    simp only [passRight, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨y, hy, rfl⟩
    · simp only [Slice.tgt, Generator.tgt, List.nil_append, List.cons_append,
        List.mem_cons] at ha ⊢
      tauto
    · simp only [Slice.tgt_whisker, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons] at ha ⊢
      rcases ha with rfl | ha
      · exact Or.inr (Or.inl rfl)
      · have := mem_tgt_passRight x o hy a ha
        simp only [List.mem_cons] at this
        tauto

/-- The strands of nested minima have the colours of the ends that they create. -/
theorem mem_tgt_cupsWord :
    ∀ {s : List (TangleEnd κ)} {y : Slice κ Coupon}, y ∈ cupsWord s →
      ∀ a ∈ y.tgt, a.1 ∈ s.map Prod.fst
  | [], _, hy => by simp [cupsWord] at hy
  | b :: s, y, hy => by
    intro a ha
    simp only [cupsWord, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨y, hy, rfl⟩
    · simp only [Slice.tgt, Generator.tgt, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [TangleEnd.flip]
    · simp only [Slice.tgt_whisker, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | ha | rfl
      · simp
      · exact List.mem_cons_of_mem _ (mem_tgt_cupsWord hy a ha)
      · simp [TangleEnd.flip]

/-- The strands of nested maxima have the colours of the ends that they close. -/
theorem mem_tgt_capsWord :
    ∀ {s : List (TangleEnd κ)} {y : Slice κ Coupon}, y ∈ capsWord s →
      ∀ a ∈ y.tgt, a.1 ∈ s.map Prod.fst
  | [], _, hy => by simp [capsWord] at hy
  | b :: s, y, hy => by
    intro a ha
    simp only [capsWord, List.mem_append, List.mem_singleton, List.mem_map] at hy
    rcases hy with ⟨y, hy, rfl⟩ | rfl
    · simp only [Slice.tgt_whisker, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | ha | rfl
      · simp
      · exact List.mem_cons_of_mem _ (mem_tgt_capsWord hy a ha)
      · simp [TangleEnd.flip]
    · simp [Slice.tgt, Generator.tgt] at ha

/-- In each Turaev move every strand has the colour of an end of the two boundary lines. -/
theorem coloursFrom_of_move {w w' : List (Slice κ Coupon)} (m : Move w w')
    (h : IsPath s w t) : ColoursFrom s t (w ++ w') := by
  cases m
  case interchange g h' m =>
    obtain ⟨rfl, -, rfl⟩ := h
    intro y hy a ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    have hs : ∀ a, a ∈ g.src ∨ a ∈ g.tgt ∨ a ∈ m ∨ a ∈ h'.src ∨ a ∈ h'.tgt →
        a.1 ∈ ((⟨[], g, m ++ h'.src⟩ : Slice κ Coupon).src ++
          (⟨g.tgt ++ m, h', []⟩ : Slice κ Coupon).tgt).map Prod.fst := fun a ha =>
      List.mem_map_of_mem (f := Prod.fst) (by simp [Slice.src, Slice.tgt]; tauto)
    refine hs a ?_
    rcases hy with rfl | rfl | rfl | rfl <;>
    · simp only [Slice.tgt, List.nil_append, List.append_nil, List.mem_append] at ha
      tauto
  all_goals
    simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
      List.cons_append, List.append_nil, TangleEnd.flip_flip] at h
    obtain ⟨rfl, h⟩ := h
    simp only [true_and] at h
    subst h
    intro y hy a ha
    simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy <;>
    · (try rcases hy with rfl | hy) <;> (try rcases hy with rfl | hy) <;>
        (try rcases hy with rfl | hy) <;> (try rcases hy with rfl | hy) <;> (try subst hy) <;>
      · simp only [Slice.tgt, Generator.tgt, List.cons_append, List.nil_append, List.append_nil,
          TangleEnd.flip_flip, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [TangleEnd.flip]

/-- In each coupon move every strand has the colour of an end of the two boundary lines. -/
theorem coloursFrom_of_couponMove {w w' : List (Slice κ Coupon)} (m : CouponRule w w')
    (h : IsPath s w t) : ColoursFrom s t (w ++ w') := by
  obtain ⟨σ, τ, box, x, o, rfl, rfl⟩ | ⟨σ, τ, box, rfl, rfl⟩ := m
  · have hp : IsPath (x :: σ) (⟨[x], .coupon box, []⟩ :: passRight x o τ) (τ ++ [x]) :=
      ⟨by simp [Slice.src, Generator.src], by
        simpa [Slice.tgt, Generator.tgt] using isPath_passRight (Coupon := Coupon) x o τ⟩
    obtain rfl : x :: σ = s := hp.1.symm.trans h.1
    obtain rfl := hp.tgt_unique h
    intro y hy a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
      List.map_nil]
    rcases hy with (rfl | hy) | hy | rfl
    · simp only [Slice.tgt, Generator.tgt, List.cons_append, List.nil_append, List.append_nil,
        List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · rcases List.mem_cons.1 (mem_tgt_passRight x o hy a ha) with rfl | ha
      · simp
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · rcases List.mem_cons.1 (mem_tgt_passRight x o hy a ha) with rfl | ha
      · simp
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · simp only [Slice.tgt, Generator.tgt, List.nil_append, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · simp
  · have hp : IsPath (dualEnds τ)
        ((cupsWord σ).map (Slice.whisker · (dualEnds τ) []) ++
          ⟨dualEnds τ, .coupon box, dualEnds σ⟩ ::
            (capsWord (dualEnds τ)).map (Slice.whisker · [] (dualEnds σ))) (dualEnds σ) := by
      refine IsPath.append (t := dualEnds τ ++ (σ ++ dualEnds σ)) ?_ ⟨?_, ?_⟩
      · simpa using (isPath_cupsWord (Coupon := Coupon) σ).whisker (dualEnds τ) []
      · simp [Slice.src, Generator.src]
      · simpa [Slice.tgt, Generator.tgt, dualEnds_dualEnds] using
          (isPath_capsWord (Coupon := Coupon) (dualEnds τ)).whisker [] (dualEnds σ)
    have hne : ((cupsWord σ).map (Slice.whisker · (dualEnds τ) []) ++
        ⟨dualEnds τ, .coupon box, dualEnds σ⟩ ::
          (capsWord (dualEnds τ)).map (Slice.whisker · [] (dualEnds σ))) ≠ [] := by simp
    obtain rfl : dualEnds τ = s := by
      cases hc : (cupsWord σ).map (Slice.whisker · (dualEnds τ) []) with
      | nil => rw [hc] at hp h; exact hp.1.symm.trans h.1
      | cons z l => rw [hc] at hp h; exact hp.1.symm.trans h.1
    obtain rfl := hp.tgt_unique h
    clear h hp hne
    have hσ : ∀ c ∈ σ.map Prod.fst, c ∈ (dualEnds τ ++ dualEnds σ).map Prod.fst := fun c hc => by
      rw [List.map_append, List.mem_append]; exact Or.inr (fst_mem_dualEnds hc)
    have hτ : ∀ c ∈ τ.map Prod.fst, c ∈ (dualEnds τ ++ dualEnds σ).map Prod.fst := fun c hc => by
      rw [List.map_append, List.mem_append]; exact Or.inl (fst_mem_dualEnds hc)
    have hσ' : ∀ a ∈ dualEnds σ, a.1 ∈ (dualEnds τ ++ dualEnds σ).map Prod.fst := fun a ha =>
      hσ _ (mem_dualEnds_fst ha)
    have hτ' : ∀ a ∈ dualEnds τ, a.1 ∈ (dualEnds τ ++ dualEnds σ).map Prod.fst := fun a ha =>
      hτ _ (mem_dualEnds_fst ha)
    intro y hy a ha
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hy
    rcases hy with (⟨y, hy, rfl⟩ | rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ | rfl | ⟨y, hy, rfl⟩
    · simp only [Slice.tgt_whisker, List.append_nil, List.mem_append] at ha
      exact ha.elim (hτ' a) fun ha => hσ _ (mem_tgt_cupsWord hy a ha)
    · simp only [Slice.tgt, Generator.tgt, List.mem_append] at ha
      rcases ha with ha | ha | ha
      · exact hτ' a ha
      · exact hτ _ (List.mem_map.2 ⟨a, ha, rfl⟩)
      · exact hσ' a ha
    · simp only [Slice.tgt_whisker, List.nil_append, List.mem_append] at ha
      refine ha.elim (fun ha => ?_) (hσ' a)
      obtain ⟨b, hb, e⟩ := List.mem_map.1 (mem_tgt_capsWord hy a ha)
      exact e ▸ hτ' b hb
    · simp only [Slice.tgt_whisker, List.nil_append, List.mem_append] at ha
      refine ha.elim (fun ha => ?_) (hτ' a)
      obtain ⟨b, hb, e⟩ := List.mem_map.1 (mem_tgt_cupsWord hy a ha)
      exact e ▸ hσ' b hb
    · simp only [Slice.tgt, Generator.tgt, List.mem_append] at ha
      rcases ha with ha | ha | ha
      · exact hσ' a ha
      · exact hτ _ (List.mem_map.2 ⟨a, ha, rfl⟩)
      · exact hτ' a ha
    · simp only [Slice.tgt_whisker, List.append_nil, List.mem_append] at ha
      exact ha.elim (hσ' a) fun ha => hτ _ (mem_tgt_capsWord hy a ha)

/-- In each move every strand has the colour of an end of the two boundary lines. -/
theorem coloursFrom_of_isotopyMove {w w' : List (Slice κ Coupon)} (m : IsotopyMove w w')
    (h : IsPath s w t) : ColoursFrom s t (w ++ w') :=
  m.elim (fun m => coloursFrom_of_move m h) (fun m => coloursFrom_of_couponMove m h)

end SlicedTangle

end Canon
