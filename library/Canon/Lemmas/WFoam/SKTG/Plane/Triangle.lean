import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.SKTG.Plane.Moves

/-!
# The third Reidemeister move keeps the planar diagrams

Three crossings whose pieces form a triangle are moved past each other. A flow on the result is one
on the diagram with other values on the three pieces of the triangle, and so are the heights.

## Main results

* `WFoamB.SKTG.IsDiagram.moveR3`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*} {d d' : Diagram Bool}

/-- Values changed on the three pieces between three crossings. -/
def reset₃ (ι : α → α) (a b c : ℕ) (T M B : Bool) (t m n : α) (F : Mark → Bool → α)
    : Mark → Bool → α :=
  reset ι (Mark.under b, B) (Mark.under c, !B) n (reset ι (Mark.under a, M) (Mark.over c, !M) m
    (reset ι (Mark.over a, T) (Mark.over b, !T) t F))

theorem reset₃_apply {ι : α → α} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (T M B : Bool)
    (t m n : α) (F : Mark → Bool → α) :
    (reset₃ ι a b c T M B t m n F (Mark.over a) T = t ∧
      reset₃ ι a b c T M B t m n F (Mark.over a) (!T) = F (Mark.over a) !T) ∧
    (reset₃ ι a b c T M B t m n F (Mark.over b) (!T) = ι t ∧
      reset₃ ι a b c T M B t m n F (Mark.over b) T = F (Mark.over b) T) ∧
    (reset₃ ι a b c T M B t m n F (Mark.under a) M = m ∧
      reset₃ ι a b c T M B t m n F (Mark.under a) (!M) = F (Mark.under a) !M) ∧
    (reset₃ ι a b c T M B t m n F (Mark.over c) (!M) = ι m ∧
      reset₃ ι a b c T M B t m n F (Mark.over c) M = F (Mark.over c) M) ∧
    (reset₃ ι a b c T M B t m n F (Mark.under b) B = n ∧
      reset₃ ι a b c T M B t m n F (Mark.under b) (!B) = F (Mark.under b) !B) ∧
    (reset₃ ι a b c T M B t m n F (Mark.under c) (!B) = ι n ∧
      reset₃ ι a b c T M B t m n F (Mark.under c) B = F (Mark.under c) B) := by
  have ho : ∀ k l, Mark.over k = Mark.over l ↔ k = l := fun k l => ⟨over_inj, congrArg _⟩
  have hu : ∀ k l, Mark.under k = Mark.under l ↔ k = l := fun k l => ⟨under_inj, congrArg _⟩
  have hou : ∀ k l, Mark.over k = Mark.under l ↔ False := fun k l => iff_false_intro (over_ne k l)
  have huo : ∀ k l, Mark.under k = Mark.over l ↔ False := fun k l =>
    iff_false_intro (over_ne l k).symm
  simp only [reset₃, reset, Prod.mk.injEq, ho, hu, hou, huo, hab, hbc, hac,
    hab.symm, hbc.symm, hac.symm,
    false_and, true_and, if_false, if_true, Bool.not_eq_self, Bool.eq_not_self, and_self]

theorem reset₃_of_ne {ι : α → α} {a b c k : ℕ} (ha : k ≠ a) (hb : k ≠ b) (hc : k ≠ c) (T M B : Bool)
    (t m n : α) (F : Mark → Bool → α) :
    reset₃ ι a b c T M B t m n F (Mark.over k) = F (Mark.over k) ∧
      reset₃ ι a b c T M B t m n F (Mark.under k) = F (Mark.under k) := by
  unfold reset₃
  have ho : ∀ {l}, k ≠ l → Mark.over k ≠ Mark.over l := fun h e => h (over_inj e)
  have hu : ∀ {l}, k ≠ l → Mark.under k ≠ Mark.under l := fun h e => h (under_inj e)
  rw [reset_of_ne (over_ne k b) (over_ne k c), reset_of_ne (over_ne k a) (ho hc),
    reset_of_ne (ho ha) (ho hb), reset_of_ne (hu hb) (hu hc),
      reset_of_ne (hu ha) (over_ne c k).symm,
    reset_of_ne (over_ne a k).symm (over_ne b k).symm]
  exact ⟨rfl, rfl⟩

/-- The third move keeps the planar diagrams. -/
theorem IsDiagram.moveR3 (h : IsDiagram d) (hm : MoveR3 d d') : IsDiagram d' := by
  obtain ⟨a, ha, b, hb, c, hc, hac, hT, hM, hB, h1, h2, rfl⟩ := hm
  have hab : a ≠ b := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hT (congrArg Mark.over e)
  have hbc : b ≠ c := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hB (congrArg Mark.under e)
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  have hc := List.mem_range.1 hc
  have hJT := joined_of_adjacent hT
  have hJM := joined_of_adjacent hM
  have hJB := joined_of_adjacent hB
  have ho : ∀ k l, Mark.over k = Mark.over l ↔ k = l := fun k l => ⟨over_inj, congrArg _⟩
  have hu : ∀ k l, Mark.under k = Mark.under l ↔ k = l := fun k l => ⟨under_inj, congrArg _⟩
  have hou : ∀ k l, Mark.over k = Mark.under l ↔ False := fun k l => iff_false_intro (over_ne k l)
  have huo : ∀ k l, Mark.under k = Mark.over l ↔ False := fun k l =>
    iff_false_intro (over_ne l k).symm
  have hp := h.isPlain.swapMarks (h.isPlain.mem_marks ha).1 (h.isPlain.mem_marks hb).1
  have hp := hp.swapMarks (hp.mem_marks ha).2 (hp.mem_marks hc).1
  have hp := hp.swapMarks (hp.mem_marks hb).2 (hp.mem_marks hc).2
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2
    fun F E hF => ?_)
  set T := decide (Before (Mark.over a) (Mark.over b) d) with hTd
  set M := decide (Before (Mark.under a) (Mark.over c) d) with hMd
  set B := decide (Before (Mark.under b) (Mark.under c) d) with hBd
  have hκ : (((!T) == sgn d b) = B ↔ ¬ (T == sgn d a) = M) ∧
      (((!M) == sgn d c) = !B ↔ (T == sgn d a) = M) := by
    have : ∀ T M B sa sb sc : Bool, (sa = sb ↔ (M = true ↔ B = true)) →
        (sb = sc ↔ (T = true ↔ M = true)) →
        ((((!T) == sb) = B ↔ ¬ (T == sa) = M) ∧ (((!M) == sc) = !B ↔ (T == sa) = M)) := by decide
    exact this T M B _ _ _ (by simpa [hMd, hBd] using h1) (by simpa [hTd, hMd] using h2)
  let g : Mark → Mark → Mark → Mark := fun x y z => if z = x then y else if z = y then x else z
  let f : Mark → Mark := fun z =>
    g (Mark.under b) (Mark.under c)
      (g (Mark.under a) (Mark.over c) (g (Mark.over a) (Mark.over b) z))
  have hf : f (Mark.over a) = Mark.over b ∧ f (Mark.over b) = Mark.over a ∧
      f (Mark.under a) = Mark.over c ∧ f (Mark.over c) = Mark.under a ∧
      f (Mark.under b) = Mark.under c ∧ f (Mark.under c) = Mark.under b := by
    simp [f, g, ho, hu, hou, huo, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
  have hfx : ∀ k, k ≠ a → k ≠ b → k ≠ c → f (Mark.over k) = Mark.over k ∧
      f (Mark.under k) = Mark.under k := fun k h1 h2 h3 => by
    simp [f, g, ho, hu, hou, huo, h1, h2, h3]
  have hFd : Follows flowRule.opp (fun x => F (f x)) E E d :=
    (follows_mapMarks (f := g (Mark.over a) (Mark.over b))).1
      ((follows_mapMarks (f := g (Mark.under a) (Mark.over c))).1
        ((follows_mapMarks (f := g (Mark.under b) (Mark.under c))).1 hF.follows))
  set F₀ : Mark → Bool → ℚ := fun x => F (f x) with hF₀
  have hFa := (flowRule_crossing_iff _ T M _ _).1 (hF.crossing a ha)
  have hFb := (flowRule_crossing_iff _ T B _ _).1 (hF.crossing b hb)
  have hFc := (flowRule_crossing_iff _ M B _ _).1 (hF.crossing c hc)
  have hlink := And.intro (hFd.joined neg_involutive hJT)
    (And.intro (hFd.joined neg_involutive hJM) (hFd.joined neg_involutive hJB))
  simp only [hF₀, hf, flowRule] at hlink
  set t : ℚ := F₀ (Mark.over a) !T
  set m : ℚ := -(F₀ (Mark.over a) !T) - F₀ (Mark.under a) !M with hm
  set n : ℚ := -F₀ (Mark.over b) T - F₀ (Mark.under b) !B with hn
  have hO : Follows flowRule.opp (reset₃ flowRule.opp a b c T M B 0 m n F₀) E E d :=
    ((hFd.reset h.1 h.2.2.1 neg_involutive hJT 0).reset h.1 h.2.2.1 neg_involutive hJM m).reset
      h.1 h.2.2.1 neg_involutive hJB n
  have hv := reset₃_apply (ι := flowRule.opp) hab hac hbc T M B 0 m n F₀
  have hx : ∀ k, k ≠ a → k ≠ b → k ≠ c → _ := fun k h1 h2 h3 =>
    reset₃_of_ne (ι := flowRule.opp) h1 h2 h3 T M B 0 m n F₀
  set F₁ := reset₃ flowRule.opp a b c T M B 0 m n F₀
  have hO' : Obeys flowRule F₁ E d := ⟨hO, fun k hk => by
    by_cases hka : k = a
    · subst hka
      rw [flowRule_crossing_iff _ T M, hv.1.1, hv.1.2, hv.2.2.1.1, hv.2.2.1.2]
      linarith
    · by_cases hkb : k = b
      · subst hkb
        rw [flowRule_crossing_iff _ T B, hv.2.1.1, hv.2.1.2, hv.2.2.2.2.1.1, hv.2.2.2.2.1.2]
        simp only [flowRule]
        linarith
      · by_cases hkc : k = c
        · subst hkc
          rw [flowRule_crossing_iff _ M B, hv.2.2.2.1.1, hv.2.2.2.1.2,
            hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
          simp only [flowRule, hm, hn, hF₀, hf]
          linarith
        · rw [(hx k hka hkb hkc).1, (hx k hka hkb hkc).2]
          have := hF.crossing k hk
          rwa [← (hfx k hka hkb hkc).1, ← (hfx k hka hkb hkc).2] at this, hF.vertex⟩
  obtain ⟨G, K, hL⟩ := (planar_iff_exists_isLift h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h.2.2.2.2 _ _ hO'
  let pT : ℚ × ℚ := if (T == sgn d a) = M then
    ((G (Mark.over c) M).2 - F (Mark.over a) !T, (G (Mark.over c) M).2) else
    ((G (Mark.over c) M).1, (G (Mark.over c) M).1 + F (Mark.over a) !T)
  let pM : ℚ × ℚ := if (T == sgn d a) = M then
    ((G (Mark.over b) T).1, (G (Mark.over b) T).1 + F (Mark.under a) !M) else
    ((G (Mark.over b) T).2 - F (Mark.under a) !M, (G (Mark.over b) T).2)
  let pB : ℚ × ℚ := if (T == sgn d a) = M then
    ((G (Mark.over a) !T).2 - F (Mark.under b) !B, (G (Mark.over a) !T).2) else
    ((G (Mark.over a) !T).1, (G (Mark.over a) !T).1 + F (Mark.under b) !B)
  have hJ : Follows sideRule.opp (reset₃ sideRule.opp a b c T M B pT pM pB G) K K d :=
    ((hL.follows.reset h.1 h.2.2.1 Prod.swap_swap hJT pT).reset h.1 h.2.2.1
      Prod.swap_swap hJM pM).reset
      h.1 h.2.2.1 Prod.swap_swap hJB pB
  have hw := reset₃_apply (ι := sideRule.opp) hab hac hbc T M B pT pM pB G
  have hy : ∀ k, k ≠ a → k ≠ b → k ≠ c → _ := fun k h1 h2 h3 =>
    reset₃_of_ne (ι := sideRule.opp) h1 h2 h3 T M B pT pM pB G
  set J := reset₃ sideRule.opp a b c T M B pT pM pB G
  have la := (sideRule_crossing_iff _ T M _ _).1 (hL.crossing a ha)
  have lb := (sideRule_crossing_iff _ (!T) B _ _).1 (hL.crossing b hb)
  have lc := (sideRule_crossing_iff _ (!M) (!B) _ _).1 (hL.crossing c hc)
  rw [if_congr hκ.1 rfl rfl] at lb
  rw [if_congr hκ.2 rfl rfl] at lc
  have iT := hL.follows.joined Prod.swap_swap hJT
  have iM := hL.follows.joined Prod.swap_swap hJM
  have iB := hL.follows.joined Prod.swap_swap hJB
  have ga := fun j => hL.mark a ha j
  have gb := fun j => hL.mark b hb j
  have gc := fun j => hL.mark c hc j
  obtain ⟨⟨wa, wa'⟩, ⟨wb, wb'⟩, ⟨wua, wua'⟩, ⟨woc, woc'⟩, ⟨wub, wub'⟩, ⟨wuc, wuc'⟩⟩ := hw
  obtain ⟨⟨va, va'⟩, ⟨vb, vb'⟩, ⟨vua, vua'⟩, ⟨voc, voc'⟩, ⟨vub, vub'⟩, ⟨vuc, vuc'⟩⟩ := hv
  have oT := (ga T).1
  have oT' := (ga !T).1
  have uM := (ga M).2
  have uM' := (ga !M).2
  have obT := (gb T).1
  have obT' := (gb !T).1
  have ubB := (gb B).2
  have ubB' := (gb !B).2
  have ocM := (gc M).1
  have ocM' := (gc !M).1
  have ucB := (gc B).2
  have ucB' := (gc !B).2
  rw [va] at oT
  rw [va'] at oT'
  rw [vua] at uM
  rw [vua'] at uM'
  rw [vb'] at obT
  rw [vb] at obT'
  rw [vub] at ubB
  rw [vub'] at ubB'
  rw [voc'] at ocM
  rw [voc] at ocM'
  rw [vuc'] at ucB
  rw [vuc] at ucB'
  simp only [flowRule, hF₀, hf] at oT oT' uM uM' obT obT' ubB ubB' ocM ocM' ucB ucB'
  have key : ∀ k < d.chords.length, sideRule.crossing (sgn d k) (J (f (Mark.over k)))
    (J (f (Mark.under k))) ∧
      (∀ j, (J (f (Mark.over k)) j).1 - (J (f (Mark.over k)) j).2 = F (Mark.over k) j) ∧
        ∀ j, (J (f (Mark.under k)) j).1 - (J (f (Mark.under k)) j).2 = F (Mark.under k) j := by
    have hall : (sideRule.crossing (sgn d a) (J (Mark.over b)) (J (Mark.over c)) ∧
        (∀ j, (J (Mark.over b) j).1 - (J (Mark.over b) j).2 = F (Mark.over a) j) ∧
        ∀ j, (J (Mark.over c) j).1 - (J (Mark.over c) j).2 = F (Mark.under a) j) ∧
        (sideRule.crossing (sgn d b) (J (Mark.over a)) (J (Mark.under c)) ∧
        (∀ j, (J (Mark.over a) j).1 - (J (Mark.over a) j).2 = F (Mark.over b) j) ∧
        ∀ j, (J (Mark.under c) j).1 - (J (Mark.under c) j).2 = F (Mark.under b) j) ∧
        (sideRule.crossing (sgn d c) (J (Mark.under a)) (J (Mark.under b)) ∧
        (∀ j, (J (Mark.under a) j).1 - (J (Mark.under a) j).2 = F (Mark.over c) j) ∧
        ∀ j, (J (Mark.under b) j).1 - (J (Mark.under b) j).2 = F (Mark.under c) j) := by
      rw [sideRule_crossing_iff _ T M, sideRule_crossing_iff _ (!T) B,
        sideRule_crossing_iff _ (!M) (!B), if_congr hκ.1 rfl rfl, if_congr hκ.2 rfl rfl]
      simp only [Bool.not_not] at la lb lc ⊢
      clear_value J
      by_cases hk : (T == sgn d a) = M
      all_goals
        simp only [hk, if_true, if_false, not_true, not_false_eq_true, Turns,
          sideRule, pT, pM, pB] at *
        obtain ⟨la1, la2, la3, la4⟩ := la
        obtain ⟨lb1, lb2, lb3, lb4⟩ := lb
        obtain ⟨lc1, lc2, lc3, lc4⟩ := lc
        have iT1 := congrArg Prod.fst iT
        have iT2 := congrArg Prod.snd iT
        have iM1 := congrArg Prod.fst iM
        have iM2 := congrArg Prod.snd iM
        have iB1 := congrArg Prod.fst iB
        have iB2 := congrArg Prod.snd iB
        simp only [Prod.fst_swap, Prod.snd_swap] at iT1 iT2 iM1 iM2 iB1 iB2
        refine ⟨⟨?_, (Bool.forall_bool' T).2 ?_, (Bool.forall_bool' M).2 ?_⟩,
          ⟨?_, (Bool.forall_bool' T).2 ?_, (Bool.forall_bool' B).2 ?_⟩,
          ⟨?_, (Bool.forall_bool' M).2 ?_, (Bool.forall_bool' B).2 ?_⟩⟩
        all_goals
          simp only [wa, wa', wb, wb', wua, wua', woc, woc', wub, wub', wuc, wuc',
            Prod.fst_swap, Prod.snd_swap]
          and_intros <;> first
            | exact trivial
            | linarith only [la1, la2, la3, la4, lb1, lb2, lb3, lb4, lc1, lc2, lc3, lc4,
              iT1, iT2, iM1, iM2, iB1,
                iB2, oT', uM', obT, ubB', ocM, ucB, hlink.1, hlink.2.1, hlink.2.2, hFa, hFb, hFc]
    intro k hk
    by_cases hka : k = a
    · rw [hka, hf.1, hf.2.2.1]
      exact hall.1
    by_cases hkb : k = b
    · rw [hkb, hf.2.1, hf.2.2.2.2.1]
      exact hall.2.1
    by_cases hkc : k = c
    · rw [hkc, hf.2.2.2.1, hf.2.2.2.2.2]
      exact hall.2.2
    have hm := hL.mark k hk
    rw [(hfx k hka hkb hkc).1, (hfx k hka hkb hkc).2, (hy k hka hkb hkc).1, (hy k hka hkb hkc).2]
    simp only [(hx k hka hkb hkc).1, (hx k hka hkb hkc).2, hF₀, (hfx k hka hkb hkc).1,
      (hfx k hka hkb hkc).2] at hm
    exact ⟨hL.crossing k hk, fun j => (hm j).1, fun j => (hm j).2⟩
  have hff : ∀ x, f (f x) = x := by
    have hk : ∀ k, f (f (Mark.over k)) = Mark.over k ∧
        f (f (Mark.under k)) = Mark.under k := fun k => by
      by_cases hka : k = a
      · rw [hka, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
        exact ⟨rfl, rfl⟩
      by_cases hkb : k = b
      · rw [hkb, hf.2.1, hf.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
        exact ⟨rfl, rfl⟩
      by_cases hkc : k = c
      · rw [hkc, hf.2.2.2.1, hf.2.2.1, hf.2.2.2.2.2, hf.2.2.2.2.1]
        exact ⟨rfl, rfl⟩
      rw [(hfx k hka hkb hkc).1, (hfx k hka hkb hkc).2]
      exact ⟨(hfx k hka hkb hkc).1, (hfx k hka hkb hkc).2⟩
    rintro ((k | k) | ⟨⟩)
    exacts [(hk k).1, (hk k).2, rfl]
  refine ⟨fun x => J (f x), K, ⟨⟨(follows_mapMarks (f := g (Mark.under b) (Mark.under c))).2
    ((follows_mapMarks (f := g (Mark.under a) (Mark.over c))).2
      ((follows_mapMarks (f := g (Mark.over a) (Mark.over b))).2 ?_)),
        fun k hk => (key k hk).1, hL.vertex⟩,
      fun k hk j => ⟨(key k hk).2.1 j, (key k hk).2.2 j⟩, hL.leg, hL.tangle, hL.ends⟩⟩
  show Follows sideRule.opp (fun x => J (f (f x))) K K d
  simp only [hff]
  exact hJ

end WFoamB.SKTG
