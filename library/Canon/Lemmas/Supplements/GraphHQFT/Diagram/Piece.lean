/-
Every strand of a diagram belongs to a run.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Run

/-!
# The strands of a diagram

All strands of a diagram belong to the arcs of the graph, and every arc ends at coupons.  So every
strand leads to a coupon.

## Main results

* `Supplements.GraphHQFT.exists_turn`: an arc that turns.
* `Supplements.GraphHQFT.exists_piece`: every strand belongs to a piece of an arc.
* `Supplements.GraphHQFT.exists_run`: every strand leads to a coupon.
* `Supplements.GraphHQFT.slot_induction`: induction along the strands.
-/

open Set
open Braid (strandPerm)
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnAngle drawnArc)
open FieldTheoryResults.SurgeryHQFT.Exact (drawnPoint_re_mem drawnPoint_add_int_mul drawnPoint_of_abs_le)

universe v'

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : SurgeryPresentation P}

/-- Every end of an arc of `Ω̄` is on a coupon. -/
theorem exists_leg (r : Fin Q.stabilised.graph.arcs) (e : Bool) :
    ∃ c top, (r, e) ∈ Q.stabilised.graph.legs (Q.coupon c) top := by
  obtain ⟨c, h⟩ := DiagramPicture.exists_mem_legs_stabilised r e
  exact ⟨Q.coupon.symm c, by rwa [Equiv.apply_symm_apply]⟩

variable (D : ClosedBraidDiagram Q)

/-- The boxes lie in front of the strands at a quarter turn. -/
theorem place_drawnBox_ne (c : P.Box Q.components) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin D.slots) :
    place Q (drawnBox D.boxes c D.slots (boxWidth P) (s, t, 0)) ≠
      place Q (strandPoint D.word i (Real.pi / 2)) := fun h => by
  have hpi := Real.pi_pos
  obtain ⟨a, ha, θ, hθ, hb⟩ := DiagramPicture.exists_drawnBox_eq D c hs ht
  rw [hb, DiagramPicture.lifted_zero] at h
  obtain ⟨-, j, hj⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq (by simpa using ha.le)
    ((drawnPoint_re_mem D.word i (Real.pi / 2)).2.trans_lt (by linarith))
    ((isEmbedding_place Q).injective h)
  obtain ⟨h₀, h₁⟩ := abs_le.1 hθ
  have h₀ : (-1 : ℝ) < j := by nlinarith
  have h₁ : (j : ℝ) < 0 := by nlinarith
  have h₀ : -1 < j := by exact_mod_cast h₀
  have h₁ : j < 0 := by exact_mod_cast h₁
  omega

/-- **A turning arc** follows the strands to the edge of the box of its turn, which it reaches at
two times `τ`, and between them it is in the box. -/
theorem exists_turn (a : P.graph.Turn) : ∃ τ : Bool → ℝ, (∀ e, τ e ∈ Icc (0 : ℝ) 1) ∧
    τ false < τ true ∧
    (∀ e, ∀ t ∈ uIcc (level e) (τ e), ∃ k θ,
      arcPoint Q (Q.arc (.inl a.1.1)) t = place Q (strandPoint D.word k θ)) ∧
    (∀ t ∈ Icc (τ false) (τ true), ∀ i,
      arcPoint Q (Q.arc (.inl a.1.1)) t ≠ place Q (strandPoint D.word i (Real.pi / 2))) ∧
    (∀ e, ∃ i : Fin D.slots, Takes D (!a.1.2) (.inl (.inr a)) i ∧
      arcPoint Q (Q.arc (.inl a.1.1)) (τ e) =
        place Q (spacePoint D.slots (i : ℕ) (edgeAngle !a.1.2))) ∧
    ∀ top i, Takes D top (.inl (.inr a)) i → ∃ e, arcPoint Q (Q.arc (.inl a.1.1)) (τ e) =
      place Q (spacePoint D.slots (i : ℕ) (edgeAngle top)) := by
  obtain ⟨i, hi⟩ := DiagramPicture.exists_standsIn_turn D a
  obtain ⟨τ, hlt, h⟩ := D.turn_eq a i hi
  obtain ⟨τ, hτ, rfl⟩ : ∃ (τ' : Bool → ℝ) (h : ∀ e, τ' e ∈ Icc (0 : ℝ) 1), τ = fun e => ⟨_, h e⟩ :=
    ⟨fun e => τ e, fun e => (τ e).2, rfl⟩
  replace hlt : τ false < τ true := hlt
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsub (e : Bool) : uIcc (level e) (τ e) ⊆ Icc 0 1 :=
    uIcc_subset_Icc (RibbonGraph.level_mem e) (hτ e)
  have hbox := mem_boxes D (.inl (.inr a))
  have hstr (e : Bool) (t : ℝ) (ht : t ∈ uIcc (level e) (τ e)) : ∃ k θ,
      arcPoint Q (Q.arc (.inl a.1.1)) t = place Q (strandPoint D.word k θ) := by
    obtain ⟨p, hp, hs, -⟩ := h t (hsub e ht)
    obtain ⟨θ, rfl⟩ := hs e ht
    refine ⟨i e, θ, (hp 0 hz).trans ?_⟩
    simp [place, strandPoint]
  have hend (e : Bool) : ∃ i : Fin D.slots, Takes D (!a.1.2) (.inl (.inr a)) i ∧
      arcPoint Q (Q.arc (.inl a.1.1)) (τ e) =
        place Q (spacePoint D.slots (i : ℕ) (edgeAngle !a.1.2)) := by
    have he : τ e ∈ Icc (τ false) (τ true) := by
      cases e
      exacts [⟨le_rfl, hlt.le⟩, ⟨hlt.le, le_rfl⟩]
    obtain ⟨p, hp, hθ, hf⟩ := h (τ e) (hτ e)
    obtain ⟨θ, hθ⟩ := hθ e right_mem_uIcc
    obtain ⟨s, hs, u, -, hu, rfl⟩ := hf he
    obtain rfl := hu e rfl
    have hp := hp 0 hz
    have hθ := congrFun hθ 0
    simp only [drawnBox_near (!a.1.2) s 0 (u := level !a.1.2) (by simp)] at hp hθ
    simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_zero] at hp hθ
    obtain ⟨hk, j, hj⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq
      ((drawnPoint_re_mem D.word (i e) θ).2.trans (by linarith))
      (by simpa [D.sum_width] using DiagramPicture.boxEdge_lt (boxWidth P _) hbox hs) hθ.symm
    rw [hj, drawnPoint_add_int_mul] at hk
    replace hk := (drawnPoint_of_abs_le D.word _ (abs_edgeAngle_le (!a.1.2))).symm.trans hk
    have hk : boxEdge (boxWidth P !a.1.2) D.boxes (.inl (.inr a)) s =
        ((strandPerm D.word ^ j) (i e) : ℕ) := by exact_mod_cast hk.symm
    refine ⟨(strandPerm D.word ^ j) (i e), exists_slot_of_boxEdge hbox hs hk, hp.trans ?_⟩
    rw [hk]
    rfl
  refine ⟨τ, hτ, hlt, hstr, fun t ht k => ?_, hend, fun top k hk => ?_⟩
  · obtain ⟨p, hp, -, hf⟩ := h t ⟨(hτ false).1.trans ht.1, ht.2.trans (hτ true).2⟩
    obtain ⟨s, hs, u, hu, -, rfl⟩ := hf ht
    exact fun h => place_drawnBox_ne D _ hs hu k ((hp 0 hz).symm.trans h)
  · -- both slots of the turn are reached
    obtain ⟨j, hj, hk⟩ := hk
    obtain rfl : top = !a.1.2 := by
      by_contra hne
      have : a.1.2 = top := by cases h : a.1.2 <;> cases top <;> simp_all
      simp [boxWidth, this] at hj
    choose i' hi' he' using hend
    choose l hl hil using hi'
    have hne : l false ≠ l true := fun hne => by
      have h : i' false = i' true := Fin.ext (by rw [hil, hil, hne])
      exact hlt.ne (injOn_arcPoint Q _ (hτ false) (hτ true)
        ((he' false).trans (h ▸ (he' true).symm)))
    have hw : boxWidth P (!a.1.2) (.inl (.inr a) : P.Box Q.components) = 2 := by
      cases h : a.1.2 <;> simp [boxWidth, h]
    have h₀ := hl false
    have h₁ := hl true
    rw [hw] at hj h₀ h₁
    obtain h | h : j = l false ∨ j = l true := by omega
    · exact ⟨false, (he' false).trans (by rw [hil, hk, h])⟩
    · exact ⟨true, (he' true).trans (by rw [hil, hk, h])⟩

/-- An end of an arc of `P` is on a coupon of `P`. -/
theorem exists_leg_of_leg {r : Fin P.graph.arcs} {e top : Bool}
    {c : Fin P.graph.coupons ⊕ Fin Q.components}
    (h : (Q.arc (.inl r), e) ∈ Q.stabilised.graph.legs (Q.coupon c) top) :
    ∃ c, (r, e) ∈ P.graph.legs c top := by
  rcases c with c | i
  · rw [Q.legs_eq] at h
    obtain ⟨⟨r', e'⟩, hr, he⟩ := List.mem_map.1 h
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 he
    obtain rfl : r' = r := Sum.inl_injective (Q.arc.injective h₁)
    exact ⟨c, hr⟩
  · rw [Q.legs_link, List.mem_singleton] at h
    exact (Sum.inl_ne_inr (Q.arc.injective (Prod.ext_iff.1 h).1)).elim

/-- An end of an arc is on one base only. -/
theorem base_unique {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {l : Fin Γ.arcs × Bool}
    {c c' : Fin Γ.coupons} {top top' : Bool} (h : l ∈ Γ.legs c top) (h' : l ∈ Γ.legs c' top') :
    top = top' := by
  obtain ⟨i, hi⟩ := List.get_of_mem h
  obtain ⟨j, hj⟩ := List.get_of_mem h'
  exact (Γ.leg_unique (hi.trans hj.symm)).2.1

/-- Turns of one arc are one turn. -/
theorem turn_ext {a a' : P.graph.Turn} (h : a.1.1 = a'.1.1) : a = a' := by
  obtain ⟨c, hc⟩ := a.2 true
  obtain ⟨c', hc'⟩ := a'.2 true
  exact Subtype.ext (Prod.ext h (base_unique _ hc (h ▸ hc')))

/-- The middle of an arc that follows a strand. -/
theorem drawnArc_middle {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (m : ℕ) (t : ℝ) :
    drawnArc w k m (1 / 2, t, 0) = strandPoint w k (drawnAngle m (1 - t)) := by
  simp [drawnArc, strandPoint]

/-- A map that tells the two ends apart keeps or exchanges them. -/
theorem eq_or_eq_not {b : Bool → Bool} (h : b false ≠ b true) :
    (∀ e, b e = e) ∨ ∀ e, b e = !e := by
  simp only [Bool.forall_bool, Bool.not_false, Bool.not_true]
  cases h₀ : b false <;> cases h₁ : b true <;> simp_all

/-- An arc between two opposite bases follows a strand. -/
theorem exists_strandPoint {r : Fin P.graph.arcs ⊕ Fin Q.components}
    {c : Bool → Fin P.graph.coupons ⊕ Fin Q.components} {b : Bool → Bool}
    (hl : ∀ e, (Q.arc r, e) ∈ Q.stabilised.graph.legs (Q.coupon (c e)) (b e))
    (hb : b false ≠ b true) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k θ, arcPoint Q (Q.arc r) t = place Q (strandPoint D.word k θ) := by
  by_cases h : ∀ r', r = .inl r' → ∀ e, ∃ c, (r', e) ∈ P.graph.legs c !e
  · obtain ⟨i, m, h⟩ := DiagramPicture.exists_drawnArc D h
    exact ⟨i, _, (h _ (mem_box_line ht)).trans (congrArg (place Q) (drawnArc_middle _ i m t))⟩
  · push Not at h
    obtain ⟨r, rfl, e, h⟩ := h
    have hbe : ∀ e, b e = e := (eq_or_eq_not hb).resolve_right fun hb => by
      obtain ⟨c, hc⟩ := exists_leg_of_leg (hl e)
      exact h c (hb e ▸ hc)
    obtain ⟨i, m, h⟩ := DiagramPicture.exists_drawnArc_up D (r := r) fun e => by
      simpa only [hbe] using exists_leg_of_leg (hl e)
    have h := h (1 / 2, 1 - t, 0) (mem_box_line ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ⟨i, _, Eq.trans ?_ (h.trans (congrArg (place Q) (drawnArc_middle _ i m (1 - t))))⟩
    norm_num

/-- **Every strand belongs to a piece of an arc.** -/
theorem exists_piece (i : Fin D.slots) : ∃ r t, IsPiece D r t ∧ ∃ s ∈ uIcc (t false) (t true),
    arcPoint Q r s = place Q (strandPoint D.word i (Real.pi / 2)) := by
  have hpi := Real.pi_pos
  have hi := D.strand_mem i
  have hs : spacePoint D.slots (i : ℕ) (Real.pi / 2) = strandPoint D.word i (Real.pi / 2) :=
    (strandPoint_of_abs_le _ _ (by rw [abs_of_pos (by linarith)])).symm
  rw [hs] at hi
  rcases hi with hi | hi <;> simp only [mem_iUnion, mem_image] at hi
  · -- the coupons are elsewhere
    obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := hi
    obtain ⟨c, rfl⟩ := Q.coupon.surjective c
    exact (place_drawnBox_ne D _ hs ht i
      ((D.coupon_eq c _ ⟨hs, ht, by norm_num⟩).symm.trans h)).elim
  obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := hi
  obtain ⟨r, rfl⟩ := Q.arc.surjective r
  choose τ hτ hlt hstr hflat hend hedge using exists_turn D
  choose c b hl using exists_leg (Q.arc r)
  -- an arc meets the edges of boxes only in its ends and at its turn
  have hfree {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {top : Bool} {c : P.Box Q.components}
      {i : Fin D.slots} (hT : Takes D top c i)
      (h : arcPoint Q (Q.arc r) s = place Q (spacePoint D.slots (i : ℕ) (edgeAngle top))) :
      ∃ a e, r = .inl a.1.1 ∧ s = τ a e := by
    have key (c' : Fin P.graph.coupons ⊕ Fin Q.components)
        (hT : Takes D top (c'.map .inl id) i) : False :=
      arcPoint_ne_coupon hs hT (RibbonGraph.level_mem top) (by simp) h
    rcases c with (c | a) | j
    · exact (key (.inl c) hT).elim
    · obtain ⟨e, he⟩ := hedge a top i hT
      have h := h.trans he.symm
      have hr : Q.arc r = Q.arc (.inl a.1.1) := by
        by_contra hne
        exact (Q.stabilised.graph.arc_disjoint _ _ hne).ne_of_mem
          (mem_image_of_mem _ (mem_box_line (Ioo_subset_Icc_self hs)))
          (mem_image_of_mem _ (mem_box_line (hτ a e))) h
      obtain rfl := Q.arc.injective hr
      exact ⟨a, e, rfl, injOn_arcPoint Q _ (Ioo_subset_Icc_self hs) (hτ a e) h⟩
    · exact (key (.inr j) hT).elim
  by_cases hb : b false = b true
  · -- the arc turns
    obtain ⟨a, rfl, ha⟩ : ∃ a : P.graph.Turn, r = .inl a.1.1 ∧ ∀ e, b e = a.1.2 := by
      have hb (e) : b e = b true := by cases e <;> simp [hb]
      rcases r with r | j
      · exact ⟨⟨(r, b true), fun e => hb e ▸ exists_leg_of_leg (hl e)⟩, rfl, hb⟩
      · have hj (e : Bool) : b e = !e := base_unique _ (hl e)
          (by rw [Q.legs_link, Bool.not_not]; exact List.mem_singleton_self _ :
            (Q.arc (.inr j), e) ∈ Q.stabilised.graph.legs (Q.coupon (.inr j)) (!e))
        simp [hj] at hb
    obtain ⟨e, he⟩ : ∃ e, t ∈ uIcc (level e) (τ a e) := by
      by_contra! h'
      have h₀ := h' false
      have h₁ := h' true
      rw [uIcc_of_le (by simpa [level] using (hτ a false).1)] at h₀
      rw [uIcc_of_ge (by simpa [level] using (hτ a true).2)] at h₁
      refine hflat a t ⟨?_, ?_⟩ i h
      · by_contra! hlt
        exact h₀ ⟨by simpa [level] using ht.1, hlt.le⟩
      · by_contra! hlt
        exact h₁ ⟨hlt.le, by simpa [level] using ht.2⟩
    let T : Bool → ℝ := fun top => if top = a.1.2 then level e else τ a e
    have hT : uIcc (T false) (T true) = uIcc (level e) (τ a e) ∧
        uIoo (T false) (T true) = uIoo (level e) (τ a e) := by
      cases h : a.1.2
      · simp [T, h]
      · simp [T, h, uIcc_comm, uIoo_comm]
    have h₀ : 0 ≤ τ a false := (hτ a false).1
    have h₁ : τ a true ≤ 1 := (hτ a true).2
    refine ⟨Q.arc (.inl a.1.1), T, ⟨fun top => ?_, hT.1 ▸ hstr a e, fun top => ?_,
      ⟨a.1.2, c e, e, if_pos rfl, ha e ▸ hl e⟩, fun s hs top c i hi he => ?_⟩, t, hT.1 ▸ he, h⟩
    · simp only [T]
      split_ifs
      exacts [RibbonGraph.level_mem e, hτ a e]
    · simp only [T]
      split_ifs with htop
      · obtain ⟨i, hi, h⟩ := exists_slot_of_leg D (ha e ▸ hl e)
        exact htop ▸ ⟨_, i, hi, h⟩
      · obtain rfl : top = !a.1.2 := by cases top <;> cases h : a.1.2 <;> simp_all
        exact ⟨_, hend a e⟩
    · rw [hT.2] at hs
      have hlt := hlt a
      have hs' : s ∈ Ioo (0 : ℝ) 1 := by
        cases e
        · rw [uIoo_of_le (by simpa [level] using h₀)] at hs
          exact ⟨by simpa [level] using hs.1, by linarith [hs.2]⟩
        · rw [uIoo_of_ge (by simpa [level] using h₁)] at hs
          exact ⟨by linarith [hs.1], by simpa [level] using hs.2⟩
      obtain ⟨a', e', ha', rfl⟩ := hfree hs' hi he
      obtain rfl := turn_ext (Sum.inl_injective ha')
      cases e
      · rw [uIoo_of_le (by simpa [level] using h₀)] at hs
        cases e'
        exacts [hs.2.false, (hs.2.trans hlt).false]
      · rw [uIoo_of_ge (by simpa [level] using h₁)] at hs
        cases e'
        exacts [(hs.1.trans hlt).false, hs.1.false]
  · -- the arc runs through
    have hbb (e : Bool) : b (b e) = e := by
      rcases eq_or_eq_not hb with h | h <;> simp [h]
    have hT : uIcc (level (b false)) (level (b true)) = Icc 0 1 ∧
        uIoo (level (b false)) (level (b true)) = Ioo 0 1 := by
      rcases eq_or_eq_not hb with h | h <;> simp [h, level]
    refine ⟨Q.arc r, fun top => level (b top), ⟨fun top => RibbonGraph.level_mem _,
      hT.1 ▸ fun s hs => exists_strandPoint D hl hb hs, fun top => ?_,
      ⟨true, c (b true), b true, rfl, by simpa only [hbb] using hl (b true)⟩,
      hT.2 ▸ fun s hs top c i hi he => ?_⟩, t, hT.1 ▸ ht, h⟩
    · obtain ⟨i, hi, h⟩ := exists_slot_of_leg D (hl (b top))
      rw [hbb] at hi h
      exact ⟨_, i, hi, h⟩
    · obtain ⟨a, e, rfl, -⟩ := hfree hs hi he
      refine hb ?_
      have ha (e : Bool) : b e = a.1.2 := by
        obtain ⟨c, hc⟩ := a.2 e
        obtain ⟨c', hc'⟩ := exists_leg_of_leg (hl e)
        exact base_unique _ hc' hc
      rw [ha, ha]

variable {D}

/-- **Every strand leads to a coupon**: each slot is on a run, and an arc covers the run. -/
theorem exists_run (i : Fin D.slots) :
    ∃ k m j, IsRun D k m ∧ j < m ∧ (strandPerm D.word ^ j) k = i ∧
      ∃ r, ∀ θ ∈ Icc (Real.pi / 4) (m * (2 * Real.pi) - Real.pi / 4), ∃ s ∈ Icc (0 : ℝ) 1,
        arcPoint Q r s = place Q (strandPoint D.word k θ) := by
  have hpi := Real.pi_pos
  obtain ⟨r, t, hp, s, hs, h⟩ := exists_piece D i
  obtain ⟨k, m, hk, H, H'⟩ := hp.exists_run
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, hθ⟩ := H s hs
  obtain ⟨j, rfl, hj⟩ := (strandPoint_eq_iff D.word).1
    ((isEmbedding_place Q).injective (hθ.symm.trans h))
  have h₀ : (-1 : ℝ) < j := by nlinarith
  have h₁ : (j : ℝ) < m := by nlinarith
  have h₀ : 0 ≤ j := Int.lt_iff_add_one_le.1 (by exact_mod_cast h₀)
  lift j to ℕ using h₀
  exact ⟨k, m, j, hk, by exact_mod_cast h₁, by exact_mod_cast hj, r, fun θ hθ =>
    (H' θ hθ).imp fun s hs => ⟨uIcc_subset_Icc (hp.mem false) (hp.mem true) hs.1, hs.2⟩⟩

/-- **Induction along the strands.**  What holds at the slots of the coupons, passes along the
strands and passes the page between the boxes holds at all slots. -/
theorem slot_induction {low up : Fin D.slots → Prop}
    (hword : ∀ i, low i ↔ up (strandPerm D.word i))
    (hfree : ∀ i : Fin D.slots, (∀ c, ¬ Takes D false c i) → (low i ↔ up i))
    (hlow : ∀ (c : Fin P.graph.coupons ⊕ Fin Q.components) (i : Fin D.slots),
      Takes D false (c.map .inl id) i → low i)
    (hup : ∀ (c : Fin P.graph.coupons ⊕ Fin Q.components) (i : Fin D.slots),
      Takes D true (c.map .inl id) i → up i) (i : Fin D.slots) : low i := by
  have hstep (k : Fin D.slots) (j : ℕ) :
      (strandPerm D.word) ((strandPerm D.word ^ j) k) = (strandPerm D.word ^ (j + 1)) k := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨k, m, j, hk, hj, rfl, -⟩ := exists_run i
  obtain ⟨c, hc | hc⟩ := hk.exists_coupon
  · induction j with
    | zero => exact hlow c _ hc
    | succ j ih =>
      refine (hfree _ (hk.free (j + 1) j.succ_pos hj false)).2 ?_
      rw [← hstep]
      exact (hword _).1 (ih (by omega))
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hj
    induction l generalizing j with
    | zero =>
      rw [hword, hstep]
      obtain rfl : m = j + 1 := by omega
      exact hup c _ hc
    | succ l ih =>
      rw [hword, hstep, ← hfree _ (hk.free (j + 1) j.succ_pos (by omega) false)]
      exact ih (j + 1) (by omega) (by omega)

end Supplements.GraphHQFT

end
