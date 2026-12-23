import Canon.Lemmas.WFoam.SKTG.Plane.Kept
import Canon.Lemmas.WFoam.Symbol.Relabel

/-!
# Reidemeister moves keep the planar diagrams

The diagrams in the plane stay planar when they are written differently, when their crossings are
renumbered, when a kink is turned over, and when two crossings are removed by the second move.

## Main results

* `WFoamB.SKTG.IsDiagram.same`, `WFoamB.SKTG.IsDiagram.relisted`,
  `WFoamB.SKTG.IsDiagram.renumber`.
* `WFoamB.SKTG.IsDiagram.moveR1s`, `WFoamB.SKTG.IsDiagram.moveR2`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {d d' : Diagram Bool} {x y : Mark}

/-- Exchanging two marks. -/
theorem IsPlain.swapMarks (h : IsPlain d) (hx : x ∈ d.marks) (hy : y ∈ d.marks) :
    IsPlain (d.swapMarks x y) := by
  have hf : Involutive fun z => if z = x then y else if z = y then x else z := fun z => by
    simp only
    split_ifs <;> simp_all
  have hm : (d.swapMarks x y).marks.Perm d.marks := by
    have hn := h.marks_perm.nodup_iff.2 (nodup_allMarks _)
    unfold Diagram.swapMarks
    rw [marks_mapMarks]
    refine (List.perm_ext_iff_of_nodup (hn.map hf.injective) hn).2 fun z => ?_
    rw [← hf z, List.mem_map_of_injective hf.injective]
    simp only
    split_ifs <;> simp_all
  refine ⟨⟨?_, (hasChords_congr hm rfl).2 h.valid.2⟩, h.caps,
    fun hw => h.wen (hm.mem_iff.1 hw), h.ends⟩
  unfold Diagram.swapMarks
  rw [strandEnds_mapMarks]
  exact h.valid.1

/-- Writing a diagram differently, with its closed components in any order, keeps it planar. -/
theorem IsDiagram.same (h : IsDiagram d) (hs : Same d d') : IsDiagram d' := by
  have hv : d'.Valid := by
    refine ⟨?_, (hasChords_congr hs.marks_perm (congrArg List.length hs.2.2.2.1)).2 h.1.2⟩
    rw [show d'.skeletonEnds = d.skeletonEnds by
      rw [Diagram.skeletonEnds, Diagram.skeletonEnds, hs.1, hs.2.1, hs.2.2.1]]
    exact (List.Perm.flatMap_right _ hs.2.2.2.2.1).trans h.1.1
  have hp : IsPlain d' := ⟨hv, hs.2.2.1.trans h.2.1, fun hw => h.2.2.1 (hs.marks_perm.mem_iff.1 hw),
    hs.1 ▸ h.2.2.2.1⟩
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2
    fun F E hF => ?_)
  have hg : ∀ c, sgn d' c = sgn d c := fun c => congrArg (List.getD · c true) hs.2.2.2.1
  have hc : d'.chords.length = d.chords.length := congrArg List.length hs.2.2.2.1
  have hve : d'.vertices.length = d.vertices.length := congrArg List.length hs.2.1
  obtain ⟨G, K, hL⟩ := (planar_iff_exists_isLift h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h.2.2.2.2 F E
    ⟨(follows_same neg_involutive hs).2 hF.follows, fun c h => hg c ▸ hF.crossing c (hc ▸ h),
      fun v h => hF.vertex v (hve ▸ h)⟩
  exact ⟨G, K, ⟨(follows_same Prod.swap_swap hs).1 hL.follows,
    fun c h => hg c ▸ hL.crossing c (hc ▸ h),
    fun v h => hL.vertex v (hve ▸ h)⟩, fun c h => hL.mark c (hc ▸ h), fun v h => hL.leg v (hve ▸ h),
    fun i h => hL.tangle i (hs.1 ▸ h), fun h => hL.ends (hs.1 ▸ h)⟩

/-- Writing a diagram differently keeps it planar. -/
theorem IsDiagram.relisted (h : IsDiagram d) (hr : Relisted d d') : IsDiagram d' :=
  h.same (ChordRel.same_of_relisted hr)

/-- Renumbering the crossings keeps the planar diagrams. -/
theorem IsDiagram.renumber (h : IsDiagram d) (hm : Renumber d d') : IsDiagram d' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  set π : ℕ → ℕ := fun c => if c = a then b else if c = b then a else c with hπ
  have hππ : ∀ c, π (π c) = c := fun c => by
    simp only [hπ]
    split_ifs <;> simp_all
  have hlt : ∀ c < d.chords.length, π c < d.chords.length := fun c hc => by
    simp only [hπ]
    split_ifs <;> assumption
  have hlen : (d.swapChords a b).chords.length = d.chords.length := length_filterMap_swap ha hb
  have hg : ∀ c, sgn (d.swapChords a b) c = sgn d (π c) := fun c => by
    simp only [sgn, List.getD_eq_getElem?_getD]
    exact congrArg (Option.getD · true) (getElem?_filterMap_swap ha hb c)
  have hM : ∀ x, Mark.map π (Mark.map π x) = x := by
    rintro ((c | c) | ⟨⟩)
    exacts [congrArg Mark.over (hππ c), congrArg Mark.under (hππ c), rfl]
  have hw : Mark.wen ∉ (d.swapChords a b).marks := fun hw => h.2.2.1 <| by
    obtain ⟨x, hx, e⟩ := List.mem_map.1 ((congrArg (Mark.wen ∈ ·) (marks_mapMarks _ _)).mp hw)
    rwa [← hM x, show Mark.map π x = Mark.wen from e] at hx
  have hp : IsPlain (d.swapChords a b) := ⟨h.1.swapChords ha hb, h.2.1, hw, h.2.2.2.1⟩
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2
    fun F E hF => ?_)
  have hO : Obeys flowRule (fun x => F (Mark.map π x)) E d :=
    ⟨follows_mapMarks.1 hF.follows, fun c hc => by
      have := hF.crossing _ (hlen.symm ▸ hlt _ hc)
      rw [hg, hππ] at this
      exact this, hF.vertex⟩
  obtain ⟨G, K, hL⟩ := (planar_iff_exists_isLift h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h.2.2.2.2 _ _ hO
  refine ⟨fun x => G (Mark.map π x), K, ⟨⟨follows_mapMarks.2 ?_, fun c hc => ?_, hL.vertex⟩,
    fun c hc => ?_, hL.leg, hL.tangle, hL.ends⟩⟩
  · show Follows _ (fun x => G (Mark.map π (Mark.map π x))) K K d
    simp only [hM]
    exact hL.follows
  · rw [hg]
    exact hL.crossing _ (hlt _ (hlen ▸ hc))
  · have := hL.mark _ (hlt _ (hlen ▸ hc))
    rw [show Mark.map π (Mark.over (π c)) = _ from hM (Mark.over c),
      show Mark.map π (Mark.under (π c)) = _ from hM (Mark.under c)] at this
    exact this

/-- The spun first move keeps the planar diagrams. -/
theorem IsDiagram.moveR1s (h : IsDiagram d) (hm : MoveR1s d d') : IsDiagram d' := by
  obtain ⟨c, hc, hadj, rfl⟩ := hm
  have hc := List.mem_range.1 hc
  have hp := h.isPlain.swapMarks (h.isPlain.mem_marks hc).1 (h.isPlain.mem_marks hc).2
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2
    fun F E hF => ?_)
  have ha := joined_of_adjacent hadj
  set i := decide (Before (Mark.over c) (Mark.under c) d)
  set f : Mark → Mark := fun z =>
    if z = Mark.over c then Mark.under c else if z = Mark.under c then Mark.over c else z with hf
  have hfo : f (Mark.over c) = Mark.under c := if_pos rfl
  have hfu : f (Mark.under c) = Mark.over c := (if_neg (over_ne c c).symm).trans (if_pos rfl)
  have hfx : ∀ k ≠ c, f (Mark.over k) = Mark.over k ∧ f (Mark.under k) = Mark.under k := fun k hk =>
    ⟨(if_neg fun e => hk (over_inj e)).trans (if_neg (over_ne k c)),
      (if_neg (over_ne c k).symm).trans (if_neg fun e => hk (under_inj e))⟩
  have hff : ∀ x, f (f x) = x := fun x => by
    simp only [hf]
    split_ifs <;> simp_all
  have hO : Obeys flowRule (fun x => F (f x)) E d := ⟨follows_mapMarks.1 hF.follows, fun k hk => by
    have := hF.crossing k hk
    by_cases hkc : k = c
    · subst hkc
      simp only [hfo, hfu]
      simp only [flowRule] at this ⊢
      linarith
    · rw [(hfx k hkc).1, (hfx k hkc).2]
      exact this, hF.vertex⟩
  obtain ⟨G, K, hL⟩ := (planar_iff_exists_isLift h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h.2.2.2.2 _ _ hO
  let p : ℚ × ℚ := if sgn d c
    then ((G (Mark.over c) !i).1, (G (Mark.over c) !i).1 - F (Mark.under c) i)
    else ((G (Mark.over c) !i).2 + F (Mark.under c) i, (G (Mark.over c) !i).2)
  have hG : Follows Prod.swap _ K K d := hL.follows.reset h.1 h.2.2.1 Prod.swap_swap ha p
  have hi := hL.follows.joined Prod.swap_swap ha
  have key : ∀ k < d.chords.length, sideRule.crossing (sgn d k)
      (reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f (Mark.over k)))
      (reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f (Mark.under k))) ∧
      ∀ j, (reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f (Mark.over k)) j).1 -
        (reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f (Mark.over k)) j).2 =
          F (Mark.over k) j ∧
        (reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f (Mark.under k)) j).1 -
        (reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f (Mark.under k)) j).2 =
          F (Mark.under k) j := fun k hk => by
    have h1 := hL.crossing k hk
    have h2 := hL.mark k hk
    by_cases hkc : k = c
    · subst hkc
      simp only [hfo, hfu]
      rcases i <;> rcases hs : sgn d k <;>
        simp [hs, sideRule, p, hfo, hfu, reset, over_ne, (over_ne _ _).symm,
          Prod.ext_iff] at h1 h2 hi ⊢
      all_goals
        cases_type* And
        and_intros <;> linarith
    · simp only [(hfx k hkc).1, (hfx k hkc).2] at h2 ⊢
      rw [reset_of_ne (fun e => hkc (over_inj e)) (over_ne k c),
        reset_of_ne (over_ne c k).symm fun e => hkc (under_inj e)]
      exact ⟨h1, h2⟩
  exact ⟨fun x => reset Prod.swap (Mark.over c, i) (Mark.under c, !i) p G (f x), K,
    ⟨⟨follows_mapMarks.2 (by
      show Follows _ (fun x => reset _ _ _ _ _ (f (f x))) K K d
      simp only [hff]
      exact hG), fun k hk => (key k hk).1, hL.vertex⟩,
      fun k hk => (key k hk).2, hL.leg, hL.tangle, hL.ends⟩⟩

/-- Leaving out crossings keeps the diagrams of long trivalent graphs, planar or not. -/
theorem IsPlain.kept (h : IsPlain d) (S : Finset ℕ) : IsPlain (d.kept S) :=
  ⟨h.valid.kept S, h.caps, WenFree.kept h.wen S, h.ends⟩

/-- A diagram without some of its crossings is planar when the heights for the flows that pass
straight through these crossings can be changed so that they do so too. -/
theorem IsDiagram.kept (h : IsDiagram d) {S : Finset ℕ} (hS : ∀ c ∈ S, c < d.chords.length)
    (H : ∀ F E G K, Obeys flowRule F E d → IsLift F E G K d →
      (∀ c ∉ S, (∀ i, F (Mark.over c) (!i) = -F (Mark.over c) i ∧
        F (Mark.under c) (!i) = -F (Mark.under c) i)) →
      ∃ J, Follows Prod.swap J K K d ∧ (∀ c ∈ S, J (Mark.over c) = G (Mark.over c) ∧
        J (Mark.under c) = G (Mark.under c)) ∧ ∀ c < d.chords.length, c ∉ S →
          J (Mark.over c) true = (J (Mark.over c) false).swap ∧
            J (Mark.under c) true = (J (Mark.under c) false).swap) : IsDiagram (d.kept S) := by
  have hp := h.isPlain.kept S
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2
    fun F E hF => ?_)
  obtain ⟨F₁, hF₁, hFS⟩ := hF.follows.exists_of_kept neg_involutive
    (h.isPlain.marks_perm.nodup_iff.2 (nodup_allMarks _))
  have hlen : (d.kept S).chords.length = rank S d.chords.length := length_keptAttrs S d.chords
  have hsg : ∀ c ∈ S, sgn (d.kept S) (rank S c) = sgn d c := fun c hc => by
    simp [sgn, List.getD_eq_getElem?_getD, chords_kept, getElem?_keptAttrs hc (hS c hc)]
  have hin : ∀ c ∈ S, F₁ (Mark.over c) = F (Mark.over (rank S c)) ∧
      F₁ (Mark.under c) = F (Mark.under (rank S c)) := fun c hc => by
    have h1 := hFS (Mark.over c)
    have h2 := hFS (Mark.under c)
    rw [if_pos (by simpa using hc)] at h1 h2
    exact ⟨h1, h2⟩
  have hout : ∀ c ∉ S, ∀ i, F₁ (Mark.over c) (!i) = -F₁ (Mark.over c) i ∧
      F₁ (Mark.under c) (!i) = -F₁ (Mark.under c) i := fun c hc i => by
    have h1 := hFS (Mark.over c)
    have h2 := hFS (Mark.under c)
    rw [if_neg (by simpa using hc)] at h1 h2
    cases i <;> simp [h1, h2]
  have hO : Obeys flowRule F₁ E d := ⟨hF₁, fun c hc => by
    by_cases hcS : c ∈ S
    · rw [(hin c hcS).1, (hin c hcS).2]
      exact hF.crossing _ (hlen ▸ rank_lt_rank hcS hc)
    · have h1 := hout c hcS false
      simp only [flowRule, ← Bool.not_false, h1.1, h1.2]
      ring, hF.vertex⟩
  obtain ⟨G, K, hL⟩ := (planar_iff_exists_isLift h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h.2.2.2.2 _ _ hO
  obtain ⟨J, hJ, hJS, hJn⟩ := H F₁ E G K hO hL hout
  set ρ := invFunOn (rank S) ↑S
  have hρ : ∀ c ∈ S, ρ (rank S c) = c := fun c hc => (rank_injOn S).leftInvOn_invFunOn hc
  have hex : ∀ k < (d.kept S).chords.length, ∃ c ∈ S, rank S c = k := fun k hk => by
    rw [hlen, rank_eq_card hS, ← Finset.mem_range, ← image_rank_eq_range S, Finset.mem_image] at hk
    exact hk
  refine ⟨fun y => J (y.map ρ), K,
    ⟨⟨hJ.kept Prod.swap_swap fun x hx => ?_, fun k hk => ?_, hL.vertex⟩,
    fun k hk => ?_, hL.leg, hL.tangle, hL.ends⟩⟩
  · split_ifs with hw
    · rcases x with (c | c) | ⟨⟩
      · exact congrArg (fun k => J (Mark.over k)) (hρ c (of_decide_eq_true hw))
      · exact congrArg (fun k => J (Mark.under k)) (hρ c (of_decide_eq_true hw))
      · rfl
    · rcases h.1.mark_lt hx with rfl | ⟨c, hc, rfl | rfl⟩
      · exact absurd rfl hw
      · exact (hJn c hc (by simpa using hw)).1
      · exact (hJn c hc (by simpa using hw)).2
  · obtain ⟨c, hc, rfl⟩ := hex k hk
    rw [hsg c hc]
    show sideRule.crossing _ (J (Mark.over (ρ (rank S c)))) (J (Mark.under (ρ (rank S c))))
    rw [hρ c hc, (hJS c hc).1, (hJS c hc).2]
    exact hL.crossing c (hS c hc)
  · obtain ⟨c, hc, rfl⟩ := hex k hk
    show ∀ i, (J (Mark.over (ρ (rank S c))) i).1 - (J (Mark.over (ρ (rank S c))) i).2 = _ ∧
      (J (Mark.under (ρ (rank S c))) i).1 - (J (Mark.under (ρ (rank S c))) i).2 = _
    rw [hρ c hc, (hJS c hc).1, (hJS c hc).2, ← (hin c hc).1, ← (hin c hc).2]
    exact hL.mark c (hS c hc)

/-- The second move keeps the planar diagrams. -/
theorem IsDiagram.moveR2 (h : IsDiagram d) (hm : MoveR2 d d') : IsDiagram d' := by
  obtain ⟨a, ha, b, hb, hs, hT, hU, rfl⟩ := hm
  rw [removeChords_eq_kept h.1]
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  have hab : a ≠ b := fun e => hs (congrArg _ e)
  refine h.kept (fun c hc => Finset.mem_range.1 (Finset.mem_filter.1 hc).1)
    fun F E G K hF hL hp => ?_
  have hJT := joined_of_adjacent hT
  have hJU := joined_of_adjacent hU
  set T := decide (Before (Mark.over a) (Mark.over b) d)
  set U := decide (Before (Mark.under a) (Mark.under b) d)
  have hJ : Follows Prod.swap _ K K d := ((hL.follows.reset h.1 h.2.2.1 Prod.swap_swap hJT
    (G (Mark.over a) !T).swap).reset h.1 h.2.2.1 Prod.swap_swap hJU (G (Mark.under a) !U).swap)
  have hne : ∀ {c k : ℕ}, c ≠ k → Mark.over c ≠ Mark.over k ∧
    Mark.under c ≠ Mark.under k := fun h =>
    ⟨fun e => h (over_inj e), fun e => h (under_inj e)⟩
  refine ⟨_, hJ, fun c hc => ?_, fun c hc hcS => ?_⟩
  · have hc : ¬ (c = a ∨ c = b) := by simpa using (Finset.mem_filter.1 hc).2
    rw [not_or] at hc
    rw [reset_of_ne (over_ne c a) (over_ne c b), reset_of_ne (hne hc.1).1 (hne hc.2).1,
      reset_of_ne (hne hc.1).2 (hne hc.2).2, reset_of_ne (over_ne a c).symm (over_ne b c).symm]
    exact ⟨rfl, rfl⟩
  · have hc : c = a ∨ c = b := by
      by_contra hc'
      exact hcS (Finset.mem_filter.2 ⟨Finset.mem_range.2 hc, by simpa using hc'⟩)
    have hswap : ∀ {p : Bool → ℚ × ℚ} (i : Bool), p (!i) = (p i).swap → p true = (p false).swap :=
      fun {p} i hi => by
        cases i
        · exact hi
        · exact (Prod.swap_swap _).symm.trans (congrArg Prod.swap hi.symm)
    have hR : G (Mark.over b) T = (G (Mark.over a) !T).swap ∧
        G (Mark.under b) U = (G (Mark.under a) !U).swap := by
      have la := (sideRule_crossing_iff _ T U _ _).1 (hL.crossing a ha)
      have lb := (sideRule_crossing_iff _ (!T) (!U) _ _).1 (hL.crossing b hb)
      have hκ : ((!T) == sgn d b) = (!U) ↔ ¬ (T == sgn d a) = U := by
        have : ∀ T U sa sb : Bool, sa ≠ sb → (((!T) == sb) = (!U) ↔ ¬ (T == sa) = U) := by decide
        exact this T U _ _ hs
      rw [if_congr hκ rfl rfl] at lb
      have pa := hp a (fun h => by simpa using (Finset.mem_filter.1 h).2)
      have pb := hp b (fun h => by simpa using (Finset.mem_filter.1 h).2)
      have iT := hL.follows.joined Prod.swap_swap hJT
      have iU := hL.follows.joined Prod.swap_swap hJU
      have iT1 := congrArg Prod.fst iT
      have iT2 := congrArg Prod.snd iT
      have iU1 := congrArg Prod.fst iU
      have iU2 := congrArg Prod.snd iU
      simp only [sideRule, Prod.fst_swap, Prod.snd_swap, Bool.not_not] at iT1 iT2 iU1 iU2 la lb
      have m1 := hL.mark a ha T
      have m2 := hL.mark a ha (!T)
      have m3 := hL.mark b hb T
      have m4 := hL.mark b hb (!T)
      have m5 := hL.mark a ha U
      have m6 := hL.mark a ha (!U)
      have m7 := hL.mark b hb U
      have m8 := hL.mark b hb (!U)
      by_cases hk : (T == sgn d a) = U
      · simp only [hk, if_true, not_true, if_false, Turns] at la lb
        refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only [Prod.fst_swap, Prod.snd_swap] <;>
          linarith [(pa T).1, (pa U).2, (pb T).1, (pb U).2]
      · simp only [hk, if_true, if_false, not_false_eq_true, Turns] at la lb
        refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only [Prod.fst_swap, Prod.snd_swap] <;>
          linarith [(pa T).1, (pa U).2, (pb T).1, (pb U).2]
    have ho : ∀ k l, Mark.over k = Mark.over l ↔ k = l := fun k l => ⟨over_inj, congrArg _⟩
    have hu : ∀ k l, Mark.under k = Mark.under l ↔ k = l := fun k l => ⟨under_inj, congrArg _⟩
    have hou : ∀ k l, Mark.over k = Mark.under l ↔ False := fun k l => iff_false_intro (over_ne k l)
    have huo : ∀ k l, Mark.under k = Mark.over l ↔ False := fun k l =>
      iff_false_intro (over_ne l k).symm
    rcases hc with rfl | rfl
    · exact ⟨hswap (!T) (by simp [reset, ho, hou, hab]), hswap (!U) (by simp [reset, hu, huo, hab])⟩
    · exact ⟨hswap (!T) (by simp [reset, ho, hou, hab.symm, hR, sideRule]),
        hswap (!U) (by simp [reset, hu, huo, hab.symm, hR, sideRule])⟩

end WFoamB.SKTG
