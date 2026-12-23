import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.Cable.Timing

/-!
# The cable of a diagram is the projection of the parallels

The parallels of a link with its blackboard framing, taken at a small distance, project to the
blackboard cable of the diagram of the link, with as many parallels of each component.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The visit of the cable at one of the two strands through one of its crossings. -/
def cableVisitAt (D : LinkDiagram) (j : D.Component → ℕ)
    (x : Fin (D.cable j).numCrossings × Bool) : D.CableVisit j :=
  D.cableVisitEquiv j ((D.cableNumbering j).symm x.1, x.2)

/-- The visit of the diagram under a strand of a cable crossing. -/
lemma cableVisitAt_fst (j : D.Component → ℕ) (x : Fin (D.cable j).numCrossings × Bool) :
    (D.cableVisitAt j x).1 = (((D.cableNumbering j).symm x.1).1, x.2) :=
  cableVisitEquiv_apply_fst _

/-- The other strand at a crossing of the cable. -/
lemma cableMate_cableVisitAt (j : D.Component → ℕ) (x : Fin (D.cable j).numCrossings × Bool) :
    cableMate (D.cableVisitAt j x) = D.cableVisitAt j (x.1, !x.2) := by
  simp [cableMate, cableVisitAt]

/-- Every visit of the cable is at one of its crossings. -/
lemma cableVisitAt_surjective (j : D.Component → ℕ) :
    Function.Surjective (D.cableVisitAt j) := fun a =>
  ⟨(D.cableNumbering j ((D.cableVisitEquiv j).symm a).1, ((D.cableVisitEquiv j).symm a).2),
    by
      simp only [cableVisitAt, Equiv.symm_apply_apply]
      exact (D.cableVisitEquiv j).apply_symm_apply a⟩

/-- Different strands of cable crossings give different visits. -/
lemma cableVisitAt_injective (j : D.Component → ℕ) :
    Function.Injective (D.cableVisitAt j) := fun x y h => by
  have := (D.cableVisitEquiv j).injective h
  simp only [Prod.mk.injEq] at this
  exact Prod.ext ((D.cableNumbering j).symm.injective this.1) this.2

/-- An edge of the cable leads from a visit to its successor. -/
lemma cable_edge_outSlot (j : D.Component → ℕ) (x : Fin (D.cable j).numCrossings × Bool) :
    ∃ y, (D.cable j).edge (x.1, (D.cable j).outSlot x.1 x.2) = (y.1, (D.cable j).inSlot y.1 y.2) ∧
      D.cableVisitAt j y = D.cableSuccessor j (D.cableVisitAt j x) := by
  set pos := fun x => D.isPositive ((D.cableNumbering j).symm x).1
  have h1 : slotEquiv pos (x.1, (D.cable j).outSlot x.1 x.2) = ((x.1, x.2), true) := by
    obtain ⟨c, b⟩ := x
    show ((c, _), _) = ((c, b), true)
    cases b <;> cases hp : pos c <;> simp [outSlot, cable, ofSuccessor, pos] at hp ⊢ <;> simp [hp]
  obtain ⟨y, hy⟩ := cableVisitAt_surjective j (D.cableSuccessor j (D.cableVisitAt j x))
  refine ⟨y, ?_, hy⟩
  show (slotEquiv pos).symm (endSwap _ (slotEquiv pos (x.1, (D.cable j).outSlot x.1 x.2))) = _
  rw [h1]
  refine (slotEquiv pos).symm_apply_eq.2 ?_
  have h2 : slotEquiv pos (y.1, (D.cable j).inSlot y.1 y.2) = ((y.1, y.2), false) := by
    obtain ⟨c, b⟩ := y
    show ((c, _), _) = ((c, b), false)
    cases b <;> cases hp : pos c <;> simp [inSlot, cable, ofSuccessor, pos] at hp ⊢ <;> simp [hp]
  refine Eq.trans ?_ h2.symm
  refine Prod.ext ?_ rfl
  simp only [endSwap, Equiv.coe_fn_mk, if_true]
  have h3 : ((D.cableNumbering j).symm y.1, y.2) = (D.cableVisitEquiv j).symm
      (D.cableSuccessor j (D.cableVisitAt j x)) := (D.cableVisitEquiv j).eq_symm_apply.2 hy
  show (D.cableNumbering j ((D.cableVisitEquiv j).symm
      (D.cableSuccessor j (D.cableVisitAt j x))).1,
    ((D.cableVisitEquiv j).symm (D.cableSuccessor j (D.cableVisitAt j x))).2) = y
  rw [← h3]
  exact Prod.ext ((D.cableNumbering j).apply_symm_apply y.1) rfl

/-- The number of free circles of a cable is the number of parallels that cross nothing. -/
lemma Drawing.card_parallels_free (W : D.Drawing L) (j : D.Component → ℕ) :
    Nat.card {p : W.Parallels j //
      ∀ v, D.componentAt v = W.componentEquiv.symm p.1 → D.crossedCopies j v = 0} =
    ∑ i ∈ Finset.univ.filter (fun i => ∀ v, D.componentAt v = i → D.crossedCopies j v = 0),
      j i := by
  classical
  let P : Fin L.numComponents → Prop := fun i =>
    ∀ v, D.componentAt v = W.componentEquiv.symm i → D.crossedCopies j v = 0
  have hset : (Finset.univ.filter fun p : W.Parallels j => P p.1) =
      (Finset.univ.filter P).sigma fun _ => Finset.univ := by
    ext p; simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_sigma]
  refine Finset.sum_equiv W.componentEquiv.symm (fun i => by simp [P]) fun i _ => ?_
  simp

variable {j : D.Component → ℕ} {ε : ℝ} {τ : D.CableVisit j → ℝ}

namespace Drawing.IsCableTiming

variable {W : D.Drawing L} {o : Fin L.numComponents → ℝ}

/-- Visits on one parallel at times differing by a whole number are equal. -/
theorem eq_of_time (h : W.IsCableTiming ε τ o) {a b : D.CableVisit j}
    (hp : W.parallelOf a = W.parallelOf b) {m : ℤ} (hm : τ a + m = τ b) : a = b ∧ m = 0 := by
  have hIco : ∀ x, (W.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((W.mem_range _).1 ⟨x, rfl⟩).1
  have hm3 : |m| ≤ 3 := by
    have h1 := abs_lt.1 (h.near a)
    have h2 := abs_lt.1 (h.near b)
    have : |(m : ℝ)| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith [(hIco a.1).1, (hIco a.1).2, (hIco b.1).1, (hIco b.1).2]
    exact_mod_cast this
  rcases lt_trichotomy ((W.strand a.1).2 + m) (W.strand b.1).2 with hlt | heq | hgt
  · exact absurd hm (h.order a b m hm3 hlt).ne
  · have hlt : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [(hIco a.1).1, (hIco a.1).2, (hIco b.1).1, (hIco b.1).2]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simp only [Int.cast_zero, add_zero] at heq hm
    have hv : a.1 = b.1 := W.injective (Prod.ext (congrArg Sigma.fst hp :) heq)
    have hk : (a.2.1 : ℕ) = b.2.1 :=
      congrArg (fun p : W.Parallels j => (p.2 : ℕ)) hp
    refine ⟨D.cableVisit_ext j hv hk ?_, rfl⟩
    rcases lt_trichotomy (a.2.2 : ℕ) b.2.2 with h' | h' | h'
    · exact absurd hm (h.place a b hv hk h').ne
    · exact h'
    · exact absurd hm.symm (h.place b a hv.symm hk.symm h').ne
  · have := h.order b a (-m) (by rwa [abs_neg]) (by push_cast; linarith)
    push_cast at this
    exact absurd hm (by linarith)

/-- Parallels meeting as the cable records project to the cable. -/
theorem exists_visits (h : W.IsCableTiming ε τ o) {M : Link}
    (e : W.Parallels j ≃ Fin M.numComponents)
    (hM : ∀ p, M.curve (e p) =
      fun t => L.curve p.1 t + W.shift ε p o • blackboardField (L.curve p.1) t) :
    ∃ V : (D.cable j).Visits M, (∀ x, (V.strand x).1 = e (W.parallelOf (D.cableVisitAt j x))) ∧
      ∀ x, (V.strand x).2 = Int.fract (τ (D.cableVisitAt j x)) := by
  classical
  have hsh : ∀ p, M.shadow (e p) = L.shiftedShadow p.1 (W.shift ε p o) := fun p => by
    funext t
    simp [Link.shadow, hM, blackboardField, Link.shiftedShadow, Link.shadowNormal,
      L.deriv_shadow]
  have hz : ∀ p t, M.curve (e p) t 2 = L.curve p.1 t 2 := fun p t => by
    simp [hM, blackboardField]
  have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hfr : ∀ i t, M.shadow i (Int.fract t) = M.shadow i t := fun i t => by
    conv_rhs => rw [← Int.fract_add_floor t, M.shadow_add_int]
  have hdfr : ∀ i t, deriv (M.shadow i) (Int.fract t) = deriv (M.shadow i) t := fun i t => by
    conv_rhs => rw [← Int.fract_add_floor t, M.deriv_shadow_add_int]
  have heqIco : ∀ {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → ∀ k : ℤ, x = y + k →
      x = y := by
    intro x y hx hy k hk
    have hlt : |(k : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simpa using hk
  have hmate : ∀ a, M.shadow (e (W.parallelOf a)) (τ a) =
      M.shadow (e (W.parallelOf (cableMate a))) (τ (cableMate a)) := fun a => by
    rw [hsh, hsh]; exact h.meet a
  have hall : ∀ P Q s t, M.shadow P s = M.shadow Q t →
      (P = Q ∧ ∃ k : ℤ, t = s + k) ∨ ∃ (a : D.CableVisit j) (m n : ℤ),
        P = e (W.parallelOf a) ∧ Q = e (W.parallelOf (cableMate a)) ∧ s = τ a + m ∧
          t = τ (cableMate a) + n := by
    intro P Q s t hst
    obtain ⟨p, rfl⟩ := e.surjective P
    obtain ⟨q, rfl⟩ := e.surjective Q
    rw [hsh, hsh] at hst
    rcases h.all_meets p q s t hst with ⟨rfl, hk⟩ | ⟨a, m, n, rfl, rfl, hs, ht⟩
    · exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr ⟨a, m, n, rfl, rfl, hs, ht⟩
  have hne : ∀ a : D.CableVisit j, cableMate a ≠ a := fun a ha => by
    simpa using congrArg Prod.snd ((cableMate_fst a).symm.trans (congrArg Sigma.fst ha))
  have hdouble : ∀ a, M.IsDoublePoint (e (W.parallelOf a), τ a) := fun a => by
    refine ⟨(e (W.parallelOf (cableMate a)), Int.fract (τ (cableMate a))), hI _, ?_, ?_⟩
    · rintro ⟨he, k, hk⟩
      refine hne a (h.eq_of_time (e.injective he)
        (m := k - ⌊τ (cableMate a)⌋) ?_).1
      push_cast
      linarith [Int.fract_add_floor (τ (cableMate a)), show τ a = Int.fract (τ (cableMate a)) + k
        from hk]
    · simp only [hfr]; exact (hmate a).symm
  have hpar : ∀ a b : D.CableVisit j, ∀ m n : ℤ, e (W.parallelOf a) = e (W.parallelOf b) →
      τ a + m = τ b + n → a = b := fun a b m n hp he =>
    (h.eq_of_time (e.injective hp) (m := m - n) (by push_cast; linarith)).1
  set A := D.cableVisitAt j with hA
  have hmateA : ∀ g, cableMate (A (g, true)) = A (g, false) := fun g =>
    cableMate_cableVisitAt j (g, true)
  have hApos : ∀ x, (D.cable j).isPositive x = D.isPositive ((A (x, true)).1.1) := fun x => by
    rw [hA, cableVisitAt_fst]; rfl
  refine ⟨{
    generic := ⟨fun P t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hpq h₁ => ?_⟩
    strand := fun x => (e (W.parallelOf (A x)), Int.fract (τ (A x)))
    injective := fun x y hxy => ?_
    mem_range := fun p => ?_
    meets := fun g => ?_
    higher := fun g => ?_
    positive := fun g => ?_
    next := fun g b => ?_
    free := ?_ }, fun x => rfl, fun x => rfl⟩
  · obtain ⟨p, rfl⟩ := e.surjective P
    rw [hsh]; exact h.immersed p t
  · rcases hall p.1 q.1 p.2 q.2 h₁ with ⟨he, k, hk⟩ | ⟨a, m, n, ha1, ha2, ha3, ha4⟩
    · exact Or.inl (Prod.ext he (heqIco hq hp k hk).symm)
    rcases hall p.1 r.1 p.2 r.2 h₂ with ⟨he, k, hk⟩ | ⟨b, m', n', hb1, hb2, hb3, hb4⟩
    · exact Or.inr (Or.inl (Prod.ext he (heqIco hr hp k hk).symm))
    · obtain rfl := hpar a b m m' (ha1.symm.trans hb1) (ha3.symm.trans hb3)
      exact Or.inr (Or.inr (Prod.ext (ha2.trans hb2.symm)
        (heqIco hq hr (n - n') (by push_cast; linarith))))
  · rcases hall p.1 q.1 p.2 q.2 h₁ with ⟨he, k, hk⟩ | ⟨a, m, n, ha1, ha2, ha3, ha4⟩
    · exact absurd (Prod.ext he (heqIco hq hp k hk).symm) hpq
    rw [ha1, ha2, ha3, ha4, M.deriv_shadow_add_int, M.deriv_shadow_add_int, hsh, hsh]
    cases hb : a.1.2
    · have h' := (h.positive (cableMate a) (by rw [cableMate_fst, hb]; rfl)).1
      rw [cableMate_cableMate] at h'
      intro h0
      refine h' ?_
      simp only [Link.planeCross] at h0 ⊢
      linarith
    · exact (h.positive a hb).1
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h2
    exact cableVisitAt_injective j (hpar _ _ 0 k h1 (by push_cast; linarith))
  · constructor
    · rintro ⟨x, rfl⟩
      refine ⟨hI _, ?_⟩
      show M.IsDoublePoint (_, Int.fract (τ (A x)))
      rw [← M.isDoublePoint_iff_of_eq_add_int _ _ ⌊τ (A x)⌋, Int.fract_add_floor]
      exact hdouble _
    · rintro ⟨hp, q, hq, hnot, hpq⟩
      rcases hall p.1 q.1 p.2 q.2 hpq.symm with ⟨he, k, hk⟩ | ⟨a, m, n, ha1, ha2, ha3, ha4⟩
      · exact absurd ⟨he.symm, -k, by push_cast; linarith⟩ hnot
      · obtain ⟨x, rfl⟩ := cableVisitAt_surjective j a
        exact ⟨x, Prod.ext ha1.symm (heqIco (hI _) hp (-m - ⌊τ (A x)⌋)
          (by push_cast; linarith [Int.fract_add_floor (τ (A x)), hA]))⟩
  · simp only [hfr]
    have := hmate (A (g, true))
    rwa [hmateA] at this
  · simp only
    have hfz : ∀ i t, M.curve i (Int.fract t) = M.curve i t := fun i t => by
      conv_rhs => rw [← Int.fract_add_floor t, M.curve_add_int]
    rw [hfz, hfz, hz, hz]
    have := h.higher (A (g, true)) (by rw [hA, cableVisitAt_fst])
    rwa [hmateA] at this
  · simp only [hdfr]
    simp only [hsh, hApos]
    have := (h.positive (A (g, true)) (by rw [hA, cableVisitAt_fst])).2
    rwa [hmateA] at this
  · obtain ⟨⟨g', b'⟩, hedge, hsucc⟩ := cable_edge_outSlot j (g, b)
    refine ⟨g', b', hedge, ?_⟩
    set a := A (g, b) with ha
    set a' := A (g', b') with ha'
    simp only
    have hIcoW : ∀ x, (W.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x =>
      ((W.mem_range _).1 ⟨x, rfl⟩).1
    suffices key : W.parallelOf a' = W.parallelOf a ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∃ k : ℤ, τ a + δ = τ a' + k) ∧ ∀ (c : D.CableVisit j) (m : ℤ),
          W.parallelOf c = W.parallelOf a → τ c + m ∉ Ioo (τ a) (τ a + δ) by
      obtain ⟨hp, δ, hδ, hδ1, ⟨k, hk⟩, hgap⟩ := key
      refine ⟨congrArg e hp, δ, hδ, hδ1, ⟨k - ⌊τ a⌋ + ⌊τ a'⌋, ?_⟩, fun u hu hd => ?_⟩
      · push_cast; linarith [Int.fract_add_floor (τ a), Int.fract_add_floor (τ a')]
      · obtain ⟨q, hq, hnot, hpq⟩ := hd
        rcases hall _ _ _ _ hpq with ⟨he, k', hk'⟩ | ⟨c, m, n, hc1, hc2, hc3, hc4⟩
        · exact hnot ⟨he, k', hk'⟩
        · refine hgap (cableMate c) (n + ⌊τ a⌋) (e.injective hc2).symm ?_
          simp only at hc4
          push_cast
          constructor <;> linarith [hu.1, hu.2, Int.fract_add_floor (τ a)]
    have ha_eq : a' = D.cableSuccessor j a := hsucc
    have h3 : ∀ (c : D.CableVisit j) (m : ℤ) (lo hi : ℝ), τ c + m ∈ Ioo lo hi → -1 / 4 ≤ lo →
        hi ≤ 9 / 4 → |m| ≤ 3 := fun c m lo hi hm hlo hhi => by
      have h1 := abs_lt.1 (h.near c)
      have : |(m : ℝ)| ≤ 3 := by
        rw [abs_le]
        constructor <;> linarith [(hIcoW c.1).1, (hIcoW c.1).2, hm.1, hm.2]
      exact_mod_cast this
    have hna := abs_lt.1 (h.near a)
    have hna' := abs_lt.1 (h.near a')
    by_cases hlast : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
    · have hval : a' = ⟨a.1, a.2.1, ⟨a.2.2 + 1, hlast⟩⟩ := by
        rw [ha_eq]; exact dif_pos hlast
      have hv : a'.1 = a.1 := by rw [hval]
      have hk : (a'.2.1 : ℕ) = a.2.1 := by rw [hval]
      have hp : (a'.2.2 : ℕ) = a.2.2 + 1 := by rw [hval]
      refine ⟨parallels_ext (congrArg (fun v => (W.strand v).1) hv) hk, τ a' - τ a,
        sub_pos.2 (h.place a a' hv.symm hk.symm (by omega)), ?_, ⟨0, by push_cast; ring⟩,
        fun c m hc hmem => ?_⟩
      · rw [hv] at hna'; linarith
      · rw [add_sub_cancel] at hmem
        have hm3 := h3 c m _ _ hmem (by linarith [(hIcoW a.1).1])
          (by linarith [(hIcoW a'.1).2])
        rcases lt_trichotomy ((W.strand c.1).2 + m) (W.strand a.1).2 with hlt | heq | hgt
        · linarith [h.order c a m hm3 hlt, hmem.1]
        · have hci : (W.strand c.1).1 = (W.strand a.1).1 := congrArg Sigma.fst hc
          have hmz : m = 0 := Int.abs_lt_one_iff.1 (by
            have : |(m : ℝ)| < 1 := by
              rw [abs_lt]; constructor <;>
                linarith [(hIcoW c.1).1, (hIcoW c.1).2, (hIcoW a.1).1, (hIcoW a.1).2]
            exact_mod_cast this)
          subst hmz
          simp only [Int.cast_zero, add_zero] at heq hmem
          have hcv : c.1 = a.1 := W.injective (Prod.ext hci heq)
          have hck : (c.2.1 : ℕ) = a.2.1 := congrArg (fun p : W.Parallels j => (p.2 : ℕ)) hc
          rcases Nat.lt_or_ge (c.2.2 : ℕ) (a.2.2 + 1) with hl | hl
          · rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with h' | h'
            · linarith [h.place c a hcv hck h', hmem.1]
            · rw [D.cableVisit_ext j hcv hck h'] at hmem; exact lt_irrefl _ hmem.1
          · rcases hl.lt_or_eq with h' | h'
            · linarith [h.place a' c (hv.trans hcv.symm) (hk.trans hck.symm) (by omega), hmem.2]
            · rw [D.cableVisit_ext j (hcv.trans hv.symm) (hck.trans hk.symm) (by omega)] at hmem
              exact lt_irrefl _ hmem.2
        · have hgt' : (W.strand a'.1).2 + ((-m : ℤ) : ℝ) < (W.strand c.1).2 := by
            rw [hv]; push_cast; linarith
          have := h.order a' c (-m) (by rwa [abs_neg]) hgt'
          push_cast at this
          linarith [hmem.2]
    · have hval : a' = ⟨(D.nextCrossed j ⟨a.1, a.2.2.pos⟩).1,
          Fin.cast (D.strandCopies_nextCrossed j _).symm a.2.1,
          ⟨0, (D.nextCrossed j ⟨a.1, a.2.2.pos⟩).2⟩⟩ := by
        rw [ha_eq]; exact dif_neg hlast
      obtain ⟨hi, δ, hδ, hδ1, ⟨k, hk⟩, hgap⟩ := W.toVisits.firstReturn_spec
        (fun v => 0 < D.crossedCopies j v) ⟨a.1, a.2.2.pos⟩
      have hv : a'.1 = (firstReturn D.nextVisit (fun v => 0 < D.crossedCopies j v)
          ⟨a.1, a.2.2.pos⟩).1 := by rw [hval]; rfl
      rw [← hv] at hi hk
      simp only at hi hk hgap hδ1
      have hkk : (a'.2.1 : ℕ) = a.2.1 := by rw [hval]; rfl
      have hp : (a'.2.2 : ℕ) = 0 := by rw [hval]
      have hk3 : |k| ≤ 3 := by
        have : |(k : ℝ)| ≤ 3 := by
          rw [abs_le]
          constructor <;>
            linarith [(hIcoW a.1).1, (hIcoW a.1).2, (hIcoW a'.1).1, (hIcoW a'.1).2]
        exact_mod_cast this
      have hpos : τ a < τ a' + k := by
        have := h.order a a' (-k) (by rwa [abs_neg]) (by push_cast; linarith)
        push_cast at this
        linarith
      have hle : τ a' + k ≤ τ a + 1 := by
        rcases hδ1.lt_or_eq with hlt | heq
        · have h4 : |k - 1| ≤ 3 := by
            have : |((k - 1 : ℤ) : ℝ)| ≤ 3 := by
              rw [abs_le]; push_cast
              constructor <;>
                linarith [(hIcoW a.1).1, (hIcoW a.1).2, (hIcoW a'.1).1, (hIcoW a'.1).2]
            exact_mod_cast this
          have := h.order a' a (k - 1) h4 (by push_cast; linarith)
          push_cast at this
          linarith
        · have hk1 : k = 1 := by
            have : |((k - 1 : ℤ) : ℝ)| < 1 := by
              rw [abs_lt]; push_cast
              constructor <;>
                linarith [(hIcoW a.1).1, (hIcoW a.1).2, (hIcoW a'.1).1, (hIcoW a'.1).2]
            have := Int.abs_lt_one_iff.1 (by exact_mod_cast this : |k - 1| < 1)
            omega
          subst hk1
          push_cast at hk ⊢
          have hvv : a'.1 = a.1 := W.injective (Prod.ext hi (by linarith))
          rcases Nat.eq_zero_or_pos (a.2.2 : ℕ) with h0 | h0
          · rw [D.cableVisit_ext j hvv hkk (by omega)]
          · linarith [h.place a' a hvv hkk (by omega)]
      refine ⟨parallels_ext hi hkk, τ a' + k - τ a, by linarith, by linarith,
        ⟨k, by ring⟩, fun c m hc hmem => ?_⟩
      rw [add_sub_cancel] at hmem
      have hci : (W.strand c.1).1 = (W.strand a.1).1 := congrArg Sigma.fst hc
      have hck : (c.2.1 : ℕ) = a.2.1 := congrArg (fun p : W.Parallels j => (p.2 : ℕ)) hc
      have hm3 := h3 c m _ _ hmem (by linarith [(hIcoW a.1).1]) (by linarith [(hIcoW a.1).2])
      rcases lt_trichotomy ((W.strand c.1).2 + m) (W.strand a.1).2 with hlt | heq | hgt
      · linarith [h.order c a m hm3 hlt, hmem.1]
      · have hmz : m = 0 := Int.abs_lt_one_iff.1 (by
          have : |(m : ℝ)| < 1 := by
            rw [abs_lt]; constructor <;>
              linarith [(hIcoW c.1).1, (hIcoW c.1).2, (hIcoW a.1).1, (hIcoW a.1).2]
          exact_mod_cast this)
        subst hmz
        simp only [Int.cast_zero, add_zero] at heq hmem
        have hcv : c.1 = a.1 := W.injective (Prod.ext hci heq)
        have hcl : (c.2.2 : ℕ) ≤ a.2.2 := by
          have := c.2.2.isLt
          simp only [hcv] at this
          omega
        rcases hcl.lt_or_eq with h' | h'
        · linarith [h.place c a hcv hck h', hmem.1]
        · rw [D.cableVisit_ext j hcv hck h'] at hmem; exact lt_irrefl _ hmem.1
      · rcases lt_trichotomy ((W.strand c.1).2 + m) ((W.strand a.1).2 + δ) with hlt | heq | hgt2
        · exact hgap c.1 m c.2.2.pos hci ⟨hgt, hlt⟩
        · have hmk : m = k := by
            have : |((m - k : ℤ) : ℝ)| < 1 := by
              rw [abs_lt]; push_cast
              constructor <;>
                linarith [(hIcoW c.1).1, (hIcoW c.1).2, (hIcoW a'.1).1, (hIcoW a'.1).2]
            have := Int.abs_lt_one_iff.1 (by exact_mod_cast this : |m - k| < 1)
            omega
          subst hmk
          have hcv : c.1 = a'.1 := W.injective (Prod.ext (hci.trans hi.symm) (by linarith))
          rcases Nat.eq_zero_or_pos (c.2.2 : ℕ) with h0 | h0
          · rw [D.cableVisit_ext j hcv (hck.trans hkk.symm) (by omega)] at hmem
            exact lt_irrefl _ hmem.2
          · linarith [h.place a' c hcv.symm (hkk.trans hck.symm) (by omega), hmem.2]
        · have h4 : |k - m| ≤ 3 := by
            have hc1 := hIcoW c.1
            have hnc := abs_lt.1 (h.near c)
            have : |((k - m : ℤ) : ℝ)| ≤ 3 := by
              rw [abs_le]; push_cast
              constructor <;> linarith [hc1.1, hc1.2, (hIcoW a'.1).1, (hIcoW a'.1).2, hmem.1,
                hmem.2, (hIcoW a.1).1, (hIcoW a.1).2]
            exact_mod_cast this
          have := h.order a' c (k - m) h4 (by push_cast; linarith)
          push_cast at this
          linarith [hmem.2]
  · show ∑ i ∈ Finset.univ.filter (fun i => ∀ v, D.componentAt v = i → D.crossedCopies j v = 0),
      j i = _
    rw [← W.card_parallels_free j]
    refine Nat.card_congr (e.subtypeEquiv fun p => ?_)
    constructor
    · intro hp x hx
      have hpar := e.injective hx
      have h0 := hp (A x).1 (by rw [W.componentAt_eq, ← hpar]; rfl)
      exact absurd (A x).2.2.pos (by omega)
    · intro hp v hv
      by_contra h0
      have hsc : D.strandCopies j v = j (W.componentEquiv.symm p.1) := by rw [strandCopies, hv]
      obtain ⟨x, hx⟩ := cableVisitAt_surjective j
        ⟨v, Fin.cast hsc.symm p.2, ⟨0, Nat.pos_of_ne_zero h0⟩⟩
      refine hp x (congrArg e ?_)
      rw [hA, hx]
      refine parallels_ext ?_ rfl
      show (W.strand v).1 = p.1
      rw [← W.componentEquiv_componentAt, hv, Equiv.apply_symm_apply]

end Drawing.IsCableTiming

/-- For small distances the blackboard cable is the projection of the parallels of a drawn link,
each strand on the parallel that the cable names. -/
theorem Drawing.eventually_exists_visits (W : D.Drawing L) (j : D.Component → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (M : Link) (e : W.Parallels j ≃ Fin M.numComponents),
      (∀ p, M.curve (e p) = parallelCurve L.curve (fun i => blackboardField (L.curve i)) ε p) →
      ∃ V : (D.cable j).Visits M,
        ∀ x, (V.strand x).1 = e (W.parallelOf (D.cableVisitAt j x)) :=
  (W.eventually_exists_cableTiming j).mono fun _ ⟨_, h⟩ _ e hM => by
    obtain ⟨V, hV, -⟩ := h.exists_visits e fun p => by
      rw [hM p]
      funext t
      simp [parallelCurve, Drawing.shift]
    exact ⟨V, hV⟩

/-- For small distances the blackboard cable is the projection of parallels of which `o` places
the first of each component, the further ones lying to its right, its visits as near as desired
to those of the diagram. -/
theorem Drawing.eventually_exists_visits_placed (W : D.Drawing L) (j : D.Component → ℕ)
    (o : Fin L.numComponents → ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (M : Link) (e : W.Parallels j ≃ Fin M.numComponents),
      (∀ p, M.curve (e p) =
        fun t => L.curve p.1 t + W.shift ε p o • blackboardField (L.curve p.1) t) →
      ∃ V : (D.cable j).Visits M,
        (∀ x, (V.strand x).1 = e (W.parallelOf (D.cableVisitAt j x))) ∧
        ∀ x, ∃ m : ℤ, |(V.strand x).2 + m - (W.strand (D.cableVisitAt j x).1).2| < η :=
  (W.eventually_exists_cableTiming_near j hη o).mono fun _ ⟨τ, h, hnear⟩ _ e hM => by
    obtain ⟨V, hV, ht⟩ := h.exists_visits e hM
    exact ⟨V, hV, fun x => ⟨⌊τ (D.cableVisitAt j x)⌋, by rw [ht, Int.fract_add_floor]; exact hnear _⟩⟩

end Canon.LinkDiagram
