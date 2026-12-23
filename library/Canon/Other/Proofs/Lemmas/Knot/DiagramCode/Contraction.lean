import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Contracting the circles of two involutions

Two involutions without fixed points cut a finite set into circles. When some of the points are
kept and the runs through the others are contracted to single steps, every circle that meets a
kept point survives, and the others are counted apart. This is how the circles of a diagram
change when crossings are erased.
-/

namespace Canon

variable {α β : Type*} {f g h : α → α} {ι : β → α}

theorem generatedSetoid_map {γ : Type*} {f' g' : γ → γ} (φ : α → γ)
    (hf : ∀ x, generatedSetoid f' g' (φ x) (φ (f x)))
    (hg : ∀ x, generatedSetoid f' g' (φ x) (φ (g x))) {x y : α}
    (hxy : generatedSetoid f g x y) : generatedSetoid f' g' (φ x) (φ y) := by
  have : generatedSetoid f g ≤ (generatedSetoid f' g').comap φ := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    exacts [hf a, hg a]
  exact this hxy

/-- `h` agrees with `g` away from the kept points and stays put on them. -/
structure IsStopAt (g h : α → α) (ι : β → α) : Prop where
  kept : ∀ y, h (ι y) = ι y
  other : ∀ x, x ∉ Set.range ι → h x = g x
  map_kept : ∀ y, g (ι y) ∈ Set.range ι

namespace IsStopAt

theorem not_mem (H : IsStopAt g h ι) (hg : g.Involutive) {x : α} (hx : x ∉ Set.range ι) :
    g x ∉ Set.range ι := fun ⟨y, hy⟩ => hx (by have := H.map_kept y; rwa [hy, hg] at this)

theorem involutive (H : IsStopAt g h ι) (hg : g.Involutive) : h.Involutive := by
  intro x
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨y, rfl⟩ := hx
    rw [H.kept, H.kept]
  · rw [H.other x hx, H.other _ (H.not_mem hg hx), hg]

theorem le (H : IsStopAt g h ι) : generatedSetoid f h ≤ generatedSetoid f g := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact .rel _ _ (Or.inl rfl)
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨z, rfl⟩ := hx
      rw [H.kept]
    · rw [H.other x hx]
      exact .rel _ _ (Or.inr rfl)

/-- Two kept points lie on one circle exactly when they do so after contraction, as soon as each
run joins a kept point only to its image under `f'`. -/
theorem rel_iff_of_exit (H : IsStopAt g h ι) {f' g' : β → β}
    (hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y)))
    (two : ∀ y z, generatedSetoid f h (ι y) (ι z) → z = y ∨ z = f' y)
    (hg' : ∀ y, ι (g' y) = g (ι y)) (x y : β) :
    generatedSetoid f g (ι x) (ι y) ↔ generatedSetoid f' g' x y := by
  set R' := generatedSetoid f' g'
  let P : α → β → Prop := fun a w => ∃ u, generatedSetoid f h a (ι u) ∧ R' u w
  have P_h : ∀ {a b w}, generatedSetoid f h a b → P b w → P a w :=
    fun hab ⟨u, hu, hw⟩ => ⟨u, .trans _ _ _ hab hu, hw⟩
  have P_kept : ∀ u w, P (ι u) w ↔ R' u w := by
    refine fun u w => ⟨fun ⟨v, hv, hw⟩ => ?_, fun hw => ⟨u, .refl _, hw⟩⟩
    rcases two u v hv with rfl | rfl
    exacts [hw, .trans _ _ _ (.rel _ _ (Or.inl rfl)) hw]
  have inv : ∀ a b, generatedSetoid f g a b → ∀ w, P a w ↔ P b w := by
    intro a b hab
    induction hab with
    | rel a b r =>
      intro w
      rcases r with rfl | rfl
      · exact ⟨P_h (.symm _ _ (.rel _ _ (Or.inl rfl))), P_h (.rel _ _ (Or.inl rfl))⟩
      · by_cases ha : a ∈ Set.range ι
        · obtain ⟨u, rfl⟩ := ha
          rw [← hg', P_kept, P_kept]
          exact ⟨fun h => .trans _ _ _ (.symm _ _ (.rel _ _ (Or.inr rfl))) h,
            fun h => .trans _ _ _ (.rel _ _ (Or.inr rfl)) h⟩
        · have : generatedSetoid f h a (g a) := .rel _ _ (Or.inr (H.other a ha))
          exact ⟨P_h (.symm _ _ this), P_h this⟩
    | refl a => exact fun _ => Iff.rfl
    | symm a b _ ih => exact fun w => (ih w).symm
    | trans a b c _ _ ih1 ih2 => exact fun w => (ih1 w).trans (ih2 w)
  refine ⟨fun hxy => (P_kept x y).1 ((inv _ _ hxy y).2 ((P_kept y y).2 (.refl _))), fun hxy => ?_⟩
  exact generatedSetoid_map ι (fun u => H.le (hf' u)) (fun u => hg' u ▸ .rel _ _ (Or.inr rfl)) hxy

/-- When the steps `h` stay put exactly on the kept points, a run from a kept point reaches no
kept point but that and one other. -/
theorem eq_or_eq_of_run [Finite α] (hι : ι.Injective) (hf : f.Involutive) (hf₀ : ∀ x, f x ≠ x)
    (hh : h.Involutive) (hfix : ∀ x, h x = x ↔ x ∈ Set.range ι) {f' : β → β}
    (hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y))) (hne : ∀ y, f' y ≠ y) (y z : β)
    (hyz : generatedSetoid f h (ι y) (ι z)) : z = y ∨ z = f' y :=
  or_iff_not_imp_left.2 fun hzy => hι <|
    (Gluing.existsUnique_end hf hh (fun x hx => absurd hx (hf₀ x)) (x := ι y)
      (.inr ((hfix _).2 ⟨y, rfl⟩))).unique
        ⟨hι.ne hzy, .inr ((hfix _).2 ⟨z, rfl⟩), hyz⟩
        ⟨hι.ne (hne y), .inr ((hfix _).2 ⟨_, rfl⟩), hf' y⟩

variable [Finite α]

/-- A run that starts at a kept point ends at exactly one other kept point. -/
theorem existsUnique_exit (H : IsStopAt g h ι) (hι : ι.Injective) (hf : f.Involutive)
    (hf' : ∀ x, f x ≠ x) (hg : g.Involutive) (hg' : ∀ x, g x ≠ x) (y : β) :
    ∃! z, z ≠ y ∧ generatedSetoid f h (ι y) (ι z) := by
  classical
  set p : α → α := g ∘ f with hp
  have hpb : p.Injective := hg.injective.comp hf.injective
  have hex : ∃ n, f (p^[n] (ι y)) ∈ Set.range ι := by
    obtain ⟨m, hm, hm'⟩ := (Function.Injective.mem_periodicPts hpb (ι y))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm)
    refine ⟨k, ?_⟩
    have : g (f (p^[k] (ι y))) = ι y := by
      rw [← show p (p^[k] (ι y)) = g (f (p^[k] (ι y))) from rfl,
        ← Function.iterate_succ_apply' p k]
      exact hm'
    have h2 : f (p^[k] (ι y)) = g (ι y) := (hg _).symm.trans (congrArg g this)
    rw [h2]
    exact H.map_kept y
  let n := Nat.find hex
  have hn : f (p^[n] (ι y)) ∈ Set.range ι := Nat.find_spec hex
  have hmin : ∀ i < n, f (p^[i] (ι y)) ∉ Set.range ι := fun i hi => Nat.find_min hex hi
  have hsucc : ∀ i, p^[i + 1] (ι y) = g (f (p^[i] (ι y))) := fun i =>
    Function.iterate_succ_apply' p i _
  have hout : ∀ i, i < n → p^[i + 1] (ι y) ∉ Set.range ι := fun i hi => by
    rw [hsucc]; exact H.not_mem hg (hmin i hi)
  -- the whole run
  let C : Set α := {x | ∃ i ≤ n, x = p^[i] (ι y) ∨ x = f (p^[i] (ι y))}
  have hCf : ∀ x ∈ C, f x ∈ C := by
    rintro x ⟨i, hi, rfl | rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
    · exact ⟨i, hi, Or.inl (hf _)⟩
  have hCh : ∀ x ∈ C, h x ∈ C := by
    rintro x ⟨i, hi, rfl | rfl⟩
    · match i with
      | 0 => exact ⟨0, hi, Or.inl (H.kept y)⟩
      | i + 1 =>
        refine ⟨i, by omega, Or.inr ?_⟩
        rw [H.other _ (hout i hi), hsucc, hg]
    · rcases hi.lt_or_eq with hlt | rfl
      · exact ⟨i + 1, hlt, Or.inl (by rw [H.other _ (hmin i hlt), hsucc])⟩
      · obtain ⟨z, hz⟩ := hn
        exact ⟨n, le_rfl, Or.inr (by rw [← hz, H.kept])⟩
  have hclass : ∀ a b, generatedSetoid f h a b → (a ∈ C ↔ b ∈ C) := by
    intro a b hab
    induction hab with
    | rel a b r =>
      rcases r with rfl | rfl
      · exact ⟨hCf a, fun hb => hf a ▸ hCf _ hb⟩
      · exact ⟨hCh a, fun hb => H.involutive hg a ▸ hCh _ hb⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hstart : ι y ∈ C := ⟨0, n.zero_le, Or.inl rfl⟩
  have hend : ∀ x ∈ C, x ∈ Set.range ι → x = ι y ∨ x = f (p^[n] (ι y)) := by
    rintro x ⟨i, hi, rfl | rfl⟩ hx
    · match i with
      | 0 => exact Or.inl rfl
      | i + 1 => exact absurd hx (hout i hi)
    · rcases hi.lt_or_eq with hlt | rfl
      exacts [absurd hx (hmin i hlt), Or.inr rfl]
  have hreach : ∀ i ≤ n, generatedSetoid f h (ι y) (f (p^[i] (ι y))) := by
    intro i
    induction i with
    | zero => exact fun _ => .rel _ _ (Or.inl rfl)
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : generatedSetoid f h (f (p^[i] (ι y))) (p^[i + 1] (ι y)) :=
        .rel _ _ (Or.inr (by rw [H.other _ (hmin i hi), hsucc]))
      exact .trans _ _ _ h1 (.trans _ _ _ h2 (.rel _ _ (Or.inl rfl)))
  obtain ⟨z, hz⟩ := hn
  refine ⟨z, ⟨fun hzy => ?_, hz ▸ hreach n le_rfl⟩, fun w ⟨hwy, hw⟩ => hι ?_⟩
  · -- a run that came back to its start would turn round in the middle
    subst hzy
    have pal : ∀ i ≤ n, f (p^[n - i] (ι z)) = p^[i] (ι z) := by
      intro i
      induction i with
      | zero => intro _; simpa using hz.symm
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
        rw [show n - (i + 1) = j by omega, hsucc i]
        rw [hj, hsucc j] at h1
        rw [← h1, hf, hg]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have := pal m (by omega)
      rw [show n - m = m by omega] at this
      exact hf' _ this
    · have := pal (m + 1) (by omega)
      rw [show n - (m + 1) = m by omega, hsucc m] at this
      exact hg' _ this.symm
  · rcases hend _ ((hclass _ _ hw).1 hstart) ⟨w, rfl⟩ with h1 | h1
    exacts [absurd (hι h1) hwy, h1.trans hz.symm]

/-- Two kept points lie on one circle exactly when they do so after contraction. -/
theorem rel_iff (H : IsStopAt g h ι) (hι : ι.Injective) (hf : f.Involutive)
    (hf₀ : ∀ x, f x ≠ x) (hg : g.Involutive) (hg₀ : ∀ x, g x ≠ x) {f' g' : β → β}
    (hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y))) (hne : ∀ y, f' y ≠ y)
    (hg' : ∀ y, ι (g' y) = g (ι y)) (x y : β) :
    generatedSetoid f g (ι x) (ι y) ↔ generatedSetoid f' g' x y :=
  H.rel_iff_of_exit hf' (fun y _ hyz => or_iff_not_imp_left.2 fun hzy =>
    (H.existsUnique_exit hι hf hf₀ hg hg₀ y).unique ⟨hzy, hyz⟩ ⟨hne y, hf' y⟩) hg' x y

/-- A colouring that changes along every step gives the two ends of a run different colours. -/
theorem colour_exit (H : IsStopAt g h ι) (hι : ι.Injective) (hf : f.Involutive)
    (hf₀ : ∀ x, f x ≠ x) (hg : g.Involutive) (hg₀ : ∀ x, g x ≠ x) {col : α → Bool}
    (hcf : ∀ x, col (f x) = !col x) (hcg : ∀ x, col (g x) = !col x) {y z : β} (hne : z ≠ y)
    (hyz : generatedSetoid f h (ι y) (ι z)) : col (ι z) = !col (ι y) := by
  classical
  have := Fintype.ofFinite α
  let w : α → ℤ := fun x => if col x then 1 else -1
  let C : Finset α := Finset.univ.filter fun x => generatedSetoid f h (ι y) x
  have hC : ∀ x, x ∈ C ↔ generatedSetoid f h (ι y) x := fun x => by simp [C]
  have hall : ∑ x ∈ C, w x = 0 :=
    Finset.sum_involution (fun x _ => f x) (fun x _ => by simp only [w, hcf]; cases col x <;> rfl)
      (fun x _ _ => hf₀ x)
      (fun x hx => (hC _).2 (.trans _ _ _ ((hC x).1 hx) (.rel _ _ (Or.inl rfl))))
      (fun x _ => hf x)
  let I := (C.erase (ι z)).erase (ι y)
  have hmem : ∀ x, x ∈ I ↔ generatedSetoid f h (ι y) x ∧ x ∉ Set.range ι := by
    intro x
    simp only [I, Finset.mem_erase, hC]
    refine ⟨fun ⟨hy, hz, hx⟩ => ⟨hx, ?_⟩,
      fun ⟨hx, hr⟩ => ⟨fun h => hr ⟨y, h.symm⟩, fun h => hr ⟨z, h.symm⟩, hx⟩⟩
    rintro ⟨u, rfl⟩
    by_cases huy : u = y
    · exact hy (by rw [huy])
    · exact hz (congrArg ι ((H.existsUnique_exit hι hf hf₀ hg hg₀ y).unique ⟨huy, hx⟩ ⟨hne, hyz⟩))
  have hinner : ∑ x ∈ I, w x = 0 :=
    Finset.sum_involution (fun x _ => g x) (fun x _ => by simp only [w, hcg]; cases col x <;> rfl)
      (fun x _ _ => hg₀ x)
      (fun x hx => by
        obtain ⟨h1, h2⟩ := (hmem x).1 hx
        exact (hmem _).2 ⟨.trans _ _ _ h1 (.rel _ _ (Or.inr (H.other x h2))), H.not_mem hg h2⟩)
      (fun x _ => hg x)
  rw [← Finset.add_sum_erase _ _ ((hC _).2 hyz),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨fun he => hne (hι he).symm, (hC _).2 (.refl _)⟩),
    hinner] at hall
  simp only [w] at hall
  revert hall
  cases col (ι z) <;> cases col (ι y) <;> decide

/-- The circles that meet no kept point. -/
noncomputable def numLost (_H : IsStopAt g h ι) (f : α → α) : ℕ :=
  Nat.card {q : Quotient (generatedSetoid f h) // ∀ y, q ≠ Quotient.mk _ (ι y)}

/-- Contracting the runs between kept points to the steps `f'` loses exactly the circles that
meet no kept point, as soon as each run joins a kept point only to its image under `f'`. -/
theorem card_quotient_eq_of_exit (H : IsStopAt g h ι) (hι : ι.Injective) {f' g' : β → β}
    (hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y)))
    (two : ∀ y z, generatedSetoid f h (ι y) (ι z) → z = y ∨ z = f' y)
    (hg' : ∀ y, ι (g' y) = g (ι y)) :
    Nat.card (Quotient (generatedSetoid f g)) =
      Nat.card (Quotient (generatedSetoid f' g')) + H.numLost f := by
  classical
  have : Finite β := Finite.of_injective ι hι
  have up : ∀ a b, generatedSetoid f' g' a b → generatedSetoid f g (ι a) (ι b) := fun a b hab =>
    generatedSetoid_map ι (fun y => H.le (hf' y)) (fun y => hg' y ▸ .rel _ _ (Or.inr rfl)) hab
  let L := {q : Quotient (generatedSetoid f h) // ∀ y, q ≠ Quotient.mk _ (ι y)}
  let Φ : Quotient (generatedSetoid f' g') ⊕ L → Quotient (generatedSetoid f g) :=
    Sum.elim (Quotient.map' ι up) fun q => Quotient.map' id (fun _ _ hab => H.le hab) q.1
  let G : α → Quotient (generatedSetoid f' g') ⊕ L := fun x =>
    if hx : ∃ y, generatedSetoid f h x (ι y) then Sum.inl (Quotient.mk _ hx.choose)
    else Sum.inr ⟨Quotient.mk _ x, fun y hy => hx ⟨y, Quotient.exact hy⟩⟩
  have G_kept : ∀ x y, generatedSetoid f h x (ι y) → G x = Sum.inl (Quotient.mk _ y) := by
    intro x y hxy
    have hx : ∃ y, generatedSetoid f h x (ι y) := ⟨y, hxy⟩
    simp only [G, dif_pos hx]
    rcases two y hx.choose (.trans _ _ _ (.symm _ _ hxy) hx.choose_spec) with h1 | h1
    · rw [h1]
    · rw [h1]
      exact congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))
  have G_h : ∀ a b, generatedSetoid f h a b → G a = G b := by
    intro a b hab
    by_cases ha : ∃ y, generatedSetoid f h a (ι y)
    · obtain ⟨y, hy⟩ := ha
      rw [G_kept a y hy, G_kept b y (.trans _ _ _ (.symm _ _ hab) hy)]
    · have hb : ¬ ∃ y, generatedSetoid f h b (ι y) := fun ⟨y, hy⟩ =>
        ha ⟨y, .trans _ _ _ hab hy⟩
      simp only [G, dif_neg ha, dif_neg hb]
      exact congrArg Sum.inr (Subtype.ext (Quotient.sound hab))
  have G_step : ∀ a b, generatedSetoid f g a b → G a = G b := by
    intro a b hab
    induction hab with
    | rel a b r =>
      rcases r with rfl | rfl
      · exact G_h _ _ (.rel _ _ (Or.inl rfl))
      · by_cases ha : a ∈ Set.range ι
        · obtain ⟨y, rfl⟩ := ha
          rw [G_kept _ y (.refl _), ← hg', G_kept _ (g' y) (.refl _)]
          exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inr rfl)))
        · exact G_h _ _ (.rel _ _ (Or.inr (H.other a ha)))
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  let e : Quotient (generatedSetoid f' g') ⊕ L ≃ Quotient (generatedSetoid f g) :=
    { toFun := Φ
      invFun := Quotient.lift G G_step
      left_inv := by
        rintro (q | ⟨q, hq⟩)
        · induction q using Quotient.inductionOn with | _ y => ?_
          exact G_kept (ι y) y (.refl _)
        · induction q using Quotient.inductionOn with | _ x => ?_
          exact dif_neg fun ⟨y, hy⟩ => hq y (Quotient.sound hy)
      right_inv := by
        intro q
        induction q using Quotient.inductionOn with | _ x => ?_
        show Φ (G x) = _
        by_cases hx : ∃ y, generatedSetoid f h x (ι y)
        · obtain ⟨y, hy⟩ := hx
          rw [G_kept x y hy]
          exact Quotient.sound (.symm _ _ (H.le hy))
        · simp only [G, dif_neg hx]
          rfl }
  rw [← Nat.card_congr e, Nat.card_sum]
  rfl

/-- Contracting the runs between kept points to the steps `f'` loses exactly the circles that
meet no kept point. -/
theorem card_quotient_eq (H : IsStopAt g h ι) (hι : ι.Injective) (hf : f.Involutive)
    (hf₀ : ∀ x, f x ≠ x) (hg : g.Involutive) (hg₀ : ∀ x, g x ≠ x) {f' g' : β → β}
    (hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y))) (hne : ∀ y, f' y ≠ y)
    (hg' : ∀ y, ι (g' y) = g (ι y)) :
    Nat.card (Quotient (generatedSetoid f g)) =
      Nat.card (Quotient (generatedSetoid f' g')) + H.numLost f :=
  H.card_quotient_eq_of_exit hι hf' (fun y _ hyz => or_iff_not_imp_left.2 fun hzy =>
    (H.existsUnique_exit hι hf hf₀ hg hg₀ y).unique ⟨hzy, hyz⟩ ⟨hne y, hf' y⟩) hg'

end IsStopAt

end Canon
