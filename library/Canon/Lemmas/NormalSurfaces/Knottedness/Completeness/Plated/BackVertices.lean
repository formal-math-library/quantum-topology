/-
The vertices of a complex over those of the complex with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackDarts

/-!
# The vertices over those of a complex with plates

Round a vertex of the lakes one meets, between hidden darts, either only heads, and these lie over
the darts round one vertex of the complex with plates, or just the two darts of an inner vertex of
a path. So the vertices of a colour are those of the complex with plates, those inside paths and
those inside faces.

## Main definitions

* `PatternedComplex.CollapseSetting.Refinements.IsInside`.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.sameCycle_below_iff`,
  `PatternedComplex.CollapseSetting.Refinements.exists_pair_of_not_isHead`,
  `PatternedComplex.CollapseSetting.Refinements.two_mul_card_vertices`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D}

namespace Refinements

variable (R : S.Refinements)

/-- Neighbours on a path are among its pairs of neighbours. -/
theorem mem_zip_tail_of_append {α : Type*} (l₁ : List α) (y y' : α) (l₂ : List α) :
    (y, y') ∈ (l₁ ++ y :: y' :: l₂).zip (l₁ ++ y :: y' :: l₂).tail := by
  induction l₁ with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons z l => simp_all

/-- In a list without repetition a place has one successor. -/
theorem eq_of_append_eq {α : Type*} {l₁ l₂ m₁ m₂ : List α} {y y' z : α}
    (hl : (l₁ ++ y :: y' :: l₂).Nodup) (h : l₁ ++ y :: y' :: l₂ = m₁ ++ y :: z :: m₂) :
    y' = z := by
  induction l₁ generalizing m₁ with
  | nil => cases m₁ <;> simp_all
  | cons x l ih =>
    cases m₁ with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj (by simpa using h)
      simp at hl
    | cons u m => exact ih (List.nodup_cons.1 hl).2 (List.cons.inj h).2

/-- The turn at a hidden dart is that of its part. -/
theorem turn_hidden {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x)
    (hr : ¬ (S.part k).IsRim (R.cell k) (R.path k) x) :
    C.turn (S.emb k x) = S.emb k ((S.part k).turn x) ∧
      (S.part k).IsOffChain (S.out k) ((S.part k).turn x) := by
  obtain ⟨ho, e, -⟩ := R.boundaryMate_of_isHidden hx hr
  refine ⟨by rw [turn_apply, turn_apply, e, ← S.emb_next], ?_⟩
  rw [turn_apply]
  exact ⟨by rw [next_apply, (S.part k).kind_next, ho.1],
    fun hq => ho.2 ((S.shape k).chain.next_mem_quadDarts_iff.1 hq)⟩

/-- A step along the rim of a part is a turn through hidden darts. -/
theorem exists_turn_of_isRimStep {k : Fin S.count} {y y' : Fin (S.part k).size}
    (hy : (S.part k).IsOffChain (S.out k) y)
    (hs : (S.part k).IsRimStep ((S.part k).IsRim (R.cell k) (R.path k)) y y') :
    ∃ n, (⇑C.turn)^[n] (C.next (S.emb k y)) = S.emb k y' ∧
      (S.part k).IsOffChain (S.out k) y' ∧
      ∀ m < n, R.IsHidden ((⇑C.turn)^[m] (C.next (S.emb k y))) := by
  obtain ⟨n, rfl, -, hlt⟩ := hs
  have key : ∀ m ≤ n, (⇑C.turn)^[m] (C.next (S.emb k y)) =
      S.emb k ((⇑(S.part k).turn)^[m] ((S.part k).next y)) ∧
      (S.part k).IsOffChain (S.out k) ((⇑(S.part k).turn)^[m] ((S.part k).next y)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨(S.emb_next k y).symm, by rw [Function.iterate_zero, id, next_apply,
        (S.part k).kind_next, hy.1],
        fun hq => hy.2 ((S.shape k).chain.next_mem_quadDarts_iff.1 hq)⟩
    | succ m ih =>
      obtain ⟨e, ho⟩ := ih (by omega)
      obtain ⟨e', ho'⟩ := R.turn_hidden ho (hlt m (by omega))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      exact ⟨e', ho'⟩
  exact ⟨n, (key n le_rfl).1, (key n le_rfl).2, fun m hm =>
    ⟨k, _, (key m hm.le).2, hlt m hm, (key m hm.le).1.symm⟩⟩

/-- A visible lake is a head. -/
theorem isHead_of_isVisible {d : Fin C.size} (hd : C.kind d = .lake) (hv : S.IsVisible d) :
    R.IsHead d := by
  rcases hv.2 with hk | ⟨k, x, hx, rfl⟩
  · exact ⟨hd, .inl hk⟩
  · obtain ⟨hc, hp⟩ := R.path_exitImage hx
    exact ⟨hd, .inr ⟨k, _, hc, x, by simp [hp], rfl⟩⟩

/-- The two darts at an inner vertex of a path: the mate of a dart and the one after it. -/
def IsInside (d f : Fin C.size) : Prop :=
  ∃ k a, R.cell k a ∧ ∃ (l₁ l₂ : List (Fin (S.part k).size)) (y y' : Fin (S.part k).size),
    R.path k a = l₁ ++ y :: y' :: l₂ ∧
    d = S.emb k ((S.part k).boundaryMate y) ∧ f = S.emb k y'

/-- The pair at an inner vertex from the other side. -/
theorem IsInside.symm {d f : Fin C.size} (h : R.IsInside d f) : R.IsInside f d := by
  obtain ⟨k, a, ha, l₁, l₂, y, y', hp, rfl, rfl⟩ := h
  refine ⟨k, _, ((R.isRefinement k).cell_flip a).2 ha,
    l₂.reverse.map (S.part k).boundaryMate, l₁.reverse.map (S.part k).boundaryMate,
    (S.part k).boundaryMate y', (S.part k).boundaryMate y, ?_,
    by rw [boundaryMate_boundaryMate], rfl⟩
  rw [(R.isRefinement k).path_flip a ha, hp]
  simp

/-- The second of a pair at an inner vertex is no head. -/
theorem IsInside.not_isHead {d f : Fin C.size} (h : R.IsInside d f) : ¬ R.IsHead f := by
  obtain ⟨k, a, ha, l₁, l₂, y, y', hp, -, rfl⟩ := h
  rintro ⟨-, hk | ⟨l, b, hb, x, hx, e⟩⟩
  · exact S.emb_notMem k y' hk
  obtain rfl := S.eq_of_emb_eq _ _ _ _ e
  obtain rfl := S.emb_injective _ e
  obtain rfl := (R.isRefinement l).eq_of_mem_path b a hb ha x (List.mem_of_mem_head? hx)
    (by simp [hp])
  have hn := (R.isRefinement l).nodup_path b hb
  rw [hp] at hx hn
  cases l₁ <;> simp_all

/-- An inner vertex has one pair. -/
theorem IsInside.unique {d f g : Fin C.size} (h : R.IsInside d f) (h' : R.IsInside d g) :
    f = g := by
  obtain ⟨k, a, ha, l₁, l₂, y, y', hp, e, rfl⟩ := h
  obtain ⟨l, b, hb, m₁, m₂, z, z', hq, e', rfl⟩ := h'
  rw [e] at e'
  obtain rfl := S.eq_of_emb_eq _ _ _ _ e'
  obtain rfl := (S.part k).boundaryMate.injective (S.emb_injective _ e')
  obtain rfl := (R.isRefinement k).eq_of_mem_path a b ha hb y (by simp [hp]) (by simp [hq])
  have hn := (R.isRefinement k).nodup_path a ha
  rw [hp] at hn hq
  rw [eq_of_append_eq hn hq]

variable (hsep : C.HasSeparateCaps)
include hsep

/-- **The first dart not hidden after one round its tail**: the next head, over the next dart
round the vertex below, or the other dart of an inner vertex of a path. -/
theorem exists_return {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    ∃ n f, (⇑C.turn)^[n + 1] d = f ∧ C.kind f = .lake ∧ ¬ R.IsHidden f ∧
      (∀ m < n, R.IsHidden ((⇑C.turn)^[m + 1] d)) ∧
      ((R.IsHead d ∧ R.IsHead f ∧ R.below f = (C.plated D).turn (R.below d)) ∨
        R.IsInside d f) := by
  have he := hsep d hd
  obtain ⟨heh, hbe⟩ := R.below_boundaryMate hd hh
  have hiter : ∀ m, (⇑C.turn)^[m + 1] d = (⇑C.turn)^[m] (C.next (C.boundaryMate d)) := fun m => by
    rw [Function.iterate_succ_apply, turn_apply]
  have hmm : C.boundaryMate (C.boundaryMate d) = d := boundaryMate_boundaryMate d
  have hvis : S.IsVisible (C.boundaryMate d) → R.IsHead d := fun hv =>
    R.isHead_of_isVisible hd (hmm ▸ (S.boundaryMate_outside hv).1)
  simp only [hiter, turn_apply (C := C.plated D), ← hbe]
  generalize C.boundaryMate d = e at he heh hmm hvis ⊢
  rcases lake_cases S he with hk | ⟨k, y, hy, rfl⟩
  · -- beside a kept dart
    have hlake : C.kind (C.next e) = .lake := by rw [next_apply, C.kind_next, he]
    refine ⟨0, _, rfl, hlake, R.not_isHidden_of_mem (D.next_mem hk), by simp, .inl
      ⟨hvis ⟨by rw [he]; decide, .inl hk⟩, ⟨hlake, .inl (D.next_mem hk)⟩, ?_⟩⟩
    simp only [Function.iterate_zero, id, R.below_of_mem (D.next_mem hk), R.below_of_mem hk,
      S.next_old hk]
  -- beside a dart of a path
  have hr := R.isRefinement k
  obtain ⟨a, ha, hya⟩ : (S.part k).IsRim (R.cell k) (R.path k) y :=
    by_contra fun hn => heh ⟨k, y, hy, hn, rfl⟩
  obtain ⟨l₁, l₂, hp⟩ := List.append_of_mem hya
  have hmate : (S.part k).boundaryMate y ∉ (S.part k).quadDarts (S.out k) →
      d = S.emb k ((S.part k).boundaryMate y) := fun hq => by
    rw [← S.boundaryMate_emb hy.2 (by rw [hy.1]; decide) hq, hmm]
  cases l₂ with
  | nil =>
    -- the path ends
    obtain ⟨y', hy'⟩ : ∃ y', (R.path k ((C.plated D).next a)).head? = some y' :=
      ⟨_, List.head?_eq_some_head (hr.path_ne_nil _ ((hr.cell_next a).2 ha))⟩
    obtain ⟨n, hn, ho, hlt⟩ := R.exists_turn_of_isRimStep hy
      (hr.step_next a ha y (by simp [hp]) y' hy')
    have hb := (hr.cell_next a).2 ha
    have hmem := List.mem_of_mem_head? hy'
    have hlake : C.kind (S.emb k y') = .lake := S.kind_emb_of_isOffChain ho
    refine ⟨n, _, hn, hlake, R.not_isHidden_emb ⟨_, hb, hmem⟩, hlt, .inl ⟨?_,
      ⟨hlake, .inr ⟨k, _, hb, y', hy', rfl⟩⟩, ?_⟩⟩
    · by_cases hq : (S.part k).boundaryMate y ∈ (S.part k).quadDarts (S.out k)
      · exact hvis ⟨by rw [he]; decide, .inr ⟨k, y, ⟨hy, hq⟩, rfl⟩⟩
      · refine ⟨hd, .inr ⟨k, _, (hr.cell_flip a).2 ha, _, ?_, (hmate hq).symm⟩⟩
        rw [hr.path_flip a ha, hp]
        simp
    · rw [R.below_emb hb hmem, R.below_emb ha hya]
  | cons y' l₂ =>
    obtain ⟨n, hn, ho, hlt⟩ := R.exists_turn_of_isRimStep hy
      (hr.step a ha (y, y') (by rw [hp]; exact mem_zip_tail_of_append _ _ _ _))
    refine ⟨n, _, hn, S.kind_emb_of_isOffChain ho,
      R.not_isHidden_emb ⟨a, ha, by simp [hp]⟩, hlt,
      .inr ⟨k, a, ha, l₁, l₂, y, y', hp, hmate fun hq => ?_, rfl⟩⟩
    obtain ⟨hc, hs⟩ := R.path_exitImage ⟨hy, hq⟩
    obtain rfl := hr.eq_of_mem_path a _ ha hc y hya (by simp [hs])
    rw [hs] at hp
    cases l₁ <;> simp at hp

/-- Round a vertex at a head the darts not hidden are heads of one vertex below. -/
theorem isHead_iterate {d : Fin C.size} (hd : R.IsHead d) (n : ℕ)
    (hn : ¬ R.IsHidden ((⇑C.turn)^[n] d)) : R.IsHead ((⇑C.turn)^[n] d) ∧
      (C.plated D).turn.SameCycle (R.below d) (R.below ((⇑C.turn)^[n] d)) := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨hd, Perm.SameCycle.refl _ _⟩
    obtain ⟨t, f, hf, -, -, hlt, h⟩ := R.exists_return hsep hd.1 (hd.not_isHidden R)
    have ht : t + 1 ≤ n := by
      by_contra hc
      have := hlt (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      exact hn this
    rcases h with ⟨-, hfh, hb⟩ | h
    swap
    · exact absurd hd (h.symm R).not_isHead
    have e : (⇑C.turn)^[n] d = (⇑C.turn)^[n - (t + 1)] f := by
      rw [← hf, ← Function.iterate_add_apply, show n - (t + 1) + (t + 1) = n by omega]
    rw [e] at hn ⊢
    obtain ⟨h₁, h₂⟩ := ih _ (by omega) hfh hn
    exact ⟨h₁, (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)).trans (hb ▸ h₂)⟩

/-- Round an inner vertex of a path there are two darts not hidden. -/
theorem eq_or_eq_iterate {d f : Fin C.size} (h : R.IsInside d f) (hd : C.kind d = .lake)
    (hh : ¬ R.IsHidden d) (n : ℕ) (hn : ¬ R.IsHidden ((⇑C.turn)^[n] d)) :
    (⇑C.turn)^[n] d = d ∨ (⇑C.turn)^[n] d = f := by
  induction n using Nat.strong_induction_on generalizing d f with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact .inl rfl
    obtain ⟨t, g, hg, hgl, hgh, hlt, hcase⟩ := R.exists_return hsep hd hh
    have ht : t + 1 ≤ n := by
      by_contra hc
      have := hlt (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      exact hn this
    have hins := hcase.resolve_left fun hc => (h.symm R).not_isHead R hc.1
    obtain rfl := h.unique R hins
    have e : (⇑C.turn)^[n] d = (⇑C.turn)^[n - (t + 1)] f := by
      rw [← hg, ← Function.iterate_add_apply, show n - (t + 1) + (t + 1) = n by omega]
    rw [e] at hn ⊢
    exact (ih _ (by omega) (h.symm R) hgl hgh hn).symm

/-- **Heads are at one vertex exactly when they lie over darts at one vertex.** -/
theorem sameCycle_below_iff {d e : Fin C.size} (hd : R.IsHead d) (he : R.IsHead e) :
    C.turn.SameCycle d e ↔ (C.plated D).turn.SameCycle (R.below d) (R.below e) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    subst hn
    exact (R.isHead_iterate hsep hd n he.not_isHidden).2
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have key : ∀ m, ∃ f, R.IsHead f ∧ C.turn.SameCycle d f ∧
        R.below f = ((C.plated D).turn ^ m) (R.below d) := fun m => by
      induction m with
      | zero => exact ⟨d, hd, Perm.SameCycle.refl _ _, rfl⟩
      | succ m ih =>
        obtain ⟨f, hf, hc, hb⟩ := ih
        obtain ⟨t, g, hg, -, -, -, h⟩ := R.exists_return hsep hf.1 (hf.not_isHidden R)
        obtain ⟨-, hgh, hgb⟩ := h.resolve_right fun hi => (hi.symm R).not_isHead R hf
        refine ⟨g, hgh, hc.trans ⟨(t + 1 : ℕ), ?_⟩, ?_⟩
        · rw [zpow_natCast, Perm.coe_pow, hg]
        · rw [hgb, hb, pow_succ', Perm.mul_apply]
    obtain ⟨f, hf, hc, hb⟩ := key n
    rwa [hf.eq_of_below R he (hb.trans hn)] at hc

/-- At the vertex of a head every dart not hidden is a head. -/
theorem IsHead.of_sameCycle {d e : Fin C.size} (hd : R.IsHead d) (h : C.turn.SameCycle d e)
    (he : ¬ R.IsHidden e) : R.IsHead e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow] at he ⊢
  exact (R.isHead_iterate hsep hd n he).1

/-- **A dart neither hidden nor a head shares its vertex with one other such dart.** -/
theorem exists_pair_of_not_isHead {d : Fin C.size} (hd : C.kind d = .lake)
    (hh : ¬ R.IsHidden d) (hn : ¬ R.IsHead d) :
    ∃ f, f ≠ d ∧ C.kind f = .lake ∧ ¬ R.IsHidden f ∧ ¬ R.IsHead f ∧ R.IsInside d f ∧
      C.turn.SameCycle d f ∧
      ∀ x, C.turn.SameCycle d x → ¬ R.IsHidden x → x = d ∨ x = f := by
  obtain ⟨t, f, hf, hfl, hfh, -, h⟩ := R.exists_return hsep hd hh
  have hi := h.resolve_left fun hc => hn hc.1
  refine ⟨f, fun e => ?_, hfl, hfh, hi.not_isHead R, hi, ⟨(t + 1 : ℕ), ?_⟩, fun x hx hxh => ?_⟩
  · obtain ⟨k, a, ha, l₁, l₂, y, y', hp, rfl, rfl⟩ := hi
    have hm := S.emb_injective k e
    have hflip : (S.part k).boundaryMate y ∈ R.path k ((C.plated D).flip a) := by
      rw [(R.isRefinement k).path_flip a ha, List.mem_map]
      exact ⟨y, by simp [hp], rfl⟩
    exact (C.plated D).flip_ne a ((R.isRefinement k).eq_of_mem_path _ _
      (((R.isRefinement k).cell_flip a).2 ha) ha _ hflip (by rw [← hm, hp]; simp))
  · rw [zpow_natCast, Perm.coe_pow, hf]
  · obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
    rw [Perm.coe_pow] at hxh ⊢
    exact R.eq_or_eq_iterate hsep hi hd hh n hxh

/-- The cycles with a head are the cycles below the heads. -/
private theorem card_head_cycles {c : Fin C.size → Bool} :
    Nat.card {q : Quotient ((Perm.SameCycle.setoid C.turn).comap
        (Subtype.val : {e // C.kind e = .lake ∧ c e = true} → Fin C.size)) //
          ∃ e, Quotient.mk _ e = q ∧ R.IsHead e.1} =
      Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).turn).comap (Subtype.val :
        {a // ∃ d, R.IsHead d ∧ R.below d = a ∧ c d = true} → Fin (C.plated D).size))) := by
  set L := {e // C.kind e = .lake ∧ c e = true}
  set rL : Setoid L := (Perm.SameCycle.setoid C.turn).comap (Subtype.val : L → Fin C.size)
  let P₁ : Quotient rL → Prop := fun q => ∃ e : L, Quotient.mk rL e = q ∧ R.IsHead e.1
  refine (Nat.card_eq_of_bijective (Quotient.lift (fun a => (⟨Quotient.mk rL
    ⟨a.2.choose, a.2.choose_spec.1.1, a.2.choose_spec.2.2⟩, _, rfl,
      a.2.choose_spec.1⟩ : {q // P₁ q})) fun a b hab => ?_) ⟨?_, ?_⟩).symm
  · refine Subtype.ext (Quotient.sound ?_)
    show C.turn.SameCycle a.2.choose b.2.choose
    rw [R.sameCycle_below_iff hsep a.2.choose_spec.1 b.2.choose_spec.1,
      a.2.choose_spec.2.1, b.2.choose_spec.2.1]
    exact hab
  · rintro ⟨a⟩ ⟨b⟩ hab
    refine Quotient.sound ?_
    have h := Quotient.exact (congrArg Subtype.val hab)
    show (C.plated D).turn.SameCycle a.1 b.1
    rw [← a.2.choose_spec.2.1, ← b.2.choose_spec.2.1,
      ← R.sameCycle_below_iff hsep a.2.choose_spec.1 b.2.choose_spec.1]
    exact h
  · rintro ⟨_, ⟨e, he⟩, rfl, hh⟩
    refine ⟨Quotient.mk _ ⟨R.below e, e, hh, rfl, he.2⟩, Subtype.ext (Quotient.sound ?_)⟩
    have h : ∃ d, R.IsHead d ∧ R.below d = R.below e ∧ c d = true := ⟨e, hh, rfl, he.2⟩
    show C.turn.SameCycle h.choose e
    rw [h.choose_spec.1.eq_of_below R hh h.choose_spec.2.1]

open Classical in
/-- **The vertices of a colour**: those of heads, those inside paths and those inside faces. -/
theorem two_mul_card_vertices {c : Fin C.size → Bool}
    (hc : ∀ d, C.kind d = .lake → c (C.turn d) = c d) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // C.kind e = .lake ∧ c e = true} → Fin C.size))) =
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).turn).comap (Subtype.val :
          {a // ∃ d, R.IsHead d ∧ R.below d = a ∧ c d = true} → Fin (C.plated D).size))) +
        Nat.card {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ ¬ R.IsHead e ∧ c e = true} +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // C.kind e = .lake ∧ c e = true ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] e)} →
          Fin C.size))) := by
  have hcyc : ∀ {d e}, C.kind d = .lake → C.turn.SameCycle d e →
      C.kind e = .lake ∧ c d = c e := fun {d e} hd h => by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact ⟨hd, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ⟨?_, ih.2.trans (hc _ ih.1).symm⟩
      rw [turn_apply, next_apply, C.kind_next, hsep _ ih.1]
  set L := {e // C.kind e = .lake ∧ c e = true}
  set rL : Setoid L := (Perm.SameCycle.setoid C.turn).comap (Subtype.val : L → Fin C.size)
  let P₁ : Quotient rL → Prop := fun q => ∃ e : L, Quotient.mk rL e = q ∧ R.IsHead e.1
  let P₂ : Quotient rL → Prop := fun q =>
    ∃ e : L, Quotient.mk rL e = q ∧ ¬ R.IsHidden e.1 ∧ ¬ R.IsHead e.1
  let P₃ : Quotient rL → Prop := fun q =>
    ∀ e : L, Quotient.mk rL e = q → R.IsHidden e.1
  have hsum : Nat.card (Quotient rL) =
      Nat.card {q // P₁ q} + Nat.card {q // P₂ q} + Nat.card {q // P₃ q} := by
    have h₁₂ : ∀ q, P₁ q → ¬ P₂ q := by
      rintro q ⟨e, rfl, he⟩ ⟨e', he', hh, hn⟩
      exact hn (he.of_sameCycle R hsep (Quotient.exact he').symm hh)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, Finset.card_filter, Finset.card_filter,
      Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : P₁ q
    · obtain ⟨e, he, hh⟩ := id h1
      have h3 : ¬ P₃ q := fun h3 => hh.not_isHidden R (h3 e he)
      simp [h1, h₁₂ q h1, h3]
    by_cases h2 : P₂ q
    · obtain ⟨e, he, hh, -⟩ := id h2
      simp [h1, h2, show ¬ P₃ q from fun h3 => hh (h3 e he)]
    have h3 : P₃ q := fun e he => by_contra fun hh =>
      h2 ⟨e, he, hh, fun hd => h1 ⟨e, he, hd⟩⟩
    simp [h1, h2, h3]
  rw [hsum]
  have e₁ : Nat.card {q // P₁ q} = _ := R.card_head_cycles hsep (c := c)
  have e₂ : 2 * Nat.card {q // P₂ q} =
      Nat.card {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ ¬ R.IsHead e ∧ c e = true} := by
    let f : {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ ¬ R.IsHead e ∧ c e = true} →
        {q // P₂ q} := fun e => ⟨Quotient.mk rL ⟨e.1, e.2.1, e.2.2.2.2⟩, _, rfl,
          e.2.2.1, e.2.2.2.1⟩
    have hfib : ∀ q : {q // P₂ q}, (Finset.univ.filter fun e => f e = q).card = 2 := by
      rintro ⟨_, ⟨e, he⟩, rfl, hh, hn⟩
      obtain ⟨g, hne, hgl, hgh, hgn, -, hcy, hall⟩ :=
        R.exists_pair_of_not_isHead hsep he.1 hh hn
      rw [Finset.card_eq_two]
      refine ⟨⟨e, he.1, hh, hn, he.2⟩, ⟨g, hgl, hgh, hgn, (hcyc he.1 hcy).2.symm.trans he.2⟩,
        fun h => hne (congrArg Subtype.val h).symm, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, Subtype.ext_iff]
      refine ⟨fun h => hall _ (Quotient.exact h).symm x.2.2.1, fun h => Quotient.sound ?_⟩
      rcases h with h | h
      · show C.turn.SameCycle x.1 e
        rw [h]
      · show C.turn.SameCycle x.1 e
        rw [h]
        exact hcy.symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f)
        (fun _ _ => Finset.mem_univ _), Finset.sum_congr rfl fun q _ => hfib q,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have e₃ : Nat.card {q // P₃ q} = Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap
      (Subtype.val : {e // C.kind e = .lake ∧ c e = true ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] e)} →
        Fin C.size))) := by
    refine (Nat.card_eq_of_bijective (Quotient.lift (fun a => (⟨Quotient.mk rL
      ⟨a.1, a.2.1, a.2.2.1⟩, fun e he => ?_⟩ : {q // P₃ q})) fun a b hab => ?_) ⟨?_, ?_⟩).symm
    · obtain ⟨n, hn⟩ := (Quotient.exact he).symm.exists_nat_pow_eq
      rw [← hn, Perm.coe_pow]
      exact a.2.2.2 n
    · exact Subtype.ext (Quotient.sound hab)
    · rintro ⟨a⟩ ⟨b⟩ hab
      have h := Quotient.exact (congrArg Subtype.val hab)
      exact Quotient.sound h
    · rintro ⟨q, hq⟩
      obtain ⟨⟨e, he⟩, rfl⟩ := Quotient.exists_rep q
      refine ⟨Quotient.mk _ ⟨e, he.1, he.2, fun n => ?_⟩, rfl⟩
      have hcy : C.turn.SameCycle e ((⇑C.turn)^[n] e) :=
        ⟨(n : ℕ), by rw [zpow_natCast, Perm.coe_pow]⟩
      obtain ⟨hk, hce⟩ := hcyc he.1 hcy
      exact hq ⟨_, hk, hce.symm.trans he.2⟩ (Quotient.sound hcy.symm)
  rw [← e₁, ← e₂, ← e₃]
  ring

end Refinements

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
