/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates
import Canon.Lemmas.NormalSurfaces.Shrink.Full

/-!
# Closed open states with arcs of links only

When the number of arcs at a corner is the same in all faces there, every curve cuts off one
corner.  Then the points of a component that stays at no corner are those of the middle segments:
these are of one colour, lie on every edge and make one region in each face.

## Main results

* `NormalSurfaces.State.isLinkLike_of_arcCount`: such a state is link-like.
-/

open NormalSurface StateCircles

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N} {t : τ} {p q : Fin 4}
  {x y : Point N}

/-- The switches on either side of a place make up all. -/
theorem switchesBefore_add_reverse (hpq : p ≠ q) (hx : x.OnEdge p q) :
    Q.switchesBefore t q p (x.1 p) + Q.switchesBefore t p q (x.1 q) = Q.switchCount t p q := by
  classical
  have hsum := hx.add_eq hpq
  have h := count_reverse (P := Q.IsSwitch t p q) (P' := Q.IsSwitch t q p) (M := N + 1)
    (fun j hj => (Q.isSwitch_reverse hpq (by omega)).trans (by simp)) (x.1 p) (x.le_succ p)
  rw [show N + 1 - x.1 p = x.1 q by omega] at h
  exact h

/-- Neighbours on an edge differ by a switch exactly when their colours differ. -/
theorem switchesBefore_of_adj (hx : x.OnEdge p q) (hy : y.OnEdge p q) (hpq : p ≠ q)
    (h : x.1 q + 1 = y.1 q) :
    Q.switchesBefore t p q (y.1 q) = Q.switchesBefore t p q (x.1 q) +
      (open Classical in if (x ∈ Q.pts t ↔ y ∈ Q.pts t) then 0 else 1) := by
  classical
  unfold switchesBefore
  rw [← h, Nat.count_succ]
  congr 1
  have hiff : Q.IsSwitch t p q (x.1 q) ↔ ¬(x ∈ Q.pts t ↔ y ∈ Q.pts t) := by
    refine ⟨?_, fun hne => ⟨x, y, hx, hy, rfl, h.symm, hne⟩⟩
    rintro ⟨x', y', hx', hy', hxj, hyj, hne⟩
    rwa [Point.eq_of_edge hpq hx' hx hxj, Point.eq_of_edge hpq hy' hy (hyj.trans h)] at hne
  by_cases hs : x ∈ Q.pts t ↔ y ∈ Q.pts t
  · rw [if_neg fun e => hiff.1 e hs, if_pos hs]
  · rw [if_pos (hiff.2 hs), if_neg hs]

/-- What passes between neighbours of one colour is constant between two switches. -/
theorem iff_of_switchesBefore_eq (hpq : p ≠ q) {S : Point N → Prop}
    (hS : ∀ u w : Point N, u.OnEdge p q → w.OnEdge p q → u.Adj w →
      (u ∈ Q.pts t ↔ w ∈ Q.pts t) → S u → S w)
    (hx : x.OnEdge p q) (hy : y.OnEdge p q)
    (h : Q.switchesBefore t p q (x.1 q) = Q.switchesBefore t p q (y.1 q)) (hSx : S x) : S y := by
  classical
  have mono : ∀ {i j}, i ≤ j → Q.switchesBefore t p q i ≤ Q.switchesBefore t p q j :=
    fun h => Nat.count_monotone _ h
  have up : ∀ n, ∀ u w : Point N, u.OnEdge p q → w.OnEdge p q → w.1 q = u.1 q + n →
      Q.switchesBefore t p q (u.1 q) = Q.switchesBefore t p q (w.1 q) → (S u ↔ S w) := by
    intro n
    induction n with
    | zero => exact fun u w hu hw e _ => by rw [Point.eq_of_edge hpq hu hw (by omega)]
    | succ n ih =>
      intro u w hu hw e hc
      obtain ⟨v, huv, hv, hvq⟩ := Point.exists_adj_of_lt hpq hu (by have := w.le_succ q; omega)
      have hcol : u ∈ Q.pts t ↔ v ∈ Q.pts t := by
        by_contra hne
        have h₁ := switchesBefore_of_adj (Q := Q) (t := t) hu hv hpq hvq.symm
        have h₂ := mono (show v.1 q ≤ w.1 q by omega)
        rw [if_neg hne] at h₁
        omega
      have h₁ := switchesBefore_of_adj (Q := Q) (t := t) hu hv hpq hvq.symm
      rw [if_pos hcol] at h₁
      exact Iff.trans ⟨hS u v hu hv huv hcol, hS v u hv hu huv.symm hcol.symm⟩
        (ih v w hv hw (by omega) (by omega))
  rcases le_total (x.1 q) (y.1 q) with hle | hle
  · exact (up (y.1 q - x.1 q) x y hx hy (by omega) h).1 hSx
  · exact (up (x.1 q - y.1 q) y x hy hx (by omega) h.symm).2 hSx

variable (hc : Q.IsClosed) (ho : Q.IsOpen) {T : τ → Fin 4 → ℕ}
  (hT : ∀ t a b, a ≠ b → Q.arcCount t a b = T t b)

include hc ho hT

/-- An edge has the arcs at its two ends. -/
theorem switchCount_eq_of_arcCount (hpq : p ≠ q) :
    Q.switchCount t p q = T t p + T t q := by
  obtain ⟨h₁, h₂⟩ := thirdCorner_ne p q
  rw [(hasNoReturn_of_isClosed_of_isOpen hc ho).switchCount_eq hpq h₁ h₂, hT t _ p h₁, hT t _ q h₂]

/-- The crossings with one number on the edges at a corner lie on one curve. -/
theorem sameCurve_of_cornerIndex {φ ψ : Q.Crossing} {b c c' : Fin 4} {j : ℕ}
    (hj : j < T φ.tetrahedron b) (ht : ψ.tetrahedron = φ.tetrahedron) (hφ : φ.OnEdge b c)
    (hψ : ψ.OnEdge b c') (hi : φ.switchIndex b c = j) (hi' : ψ.switchIndex b c' = j) :
    circleSetoid Q.endPerm Q.sidePerm φ ψ := by
  have hn := hasNoReturn_of_isClosed_of_isOpen hc ho
  by_cases hcc : c' = c
  · subst hcc
    exact hφ.sameCurve hψ ht (hi.trans hi'.symm)
  obtain ⟨a, ha₁, ha₂, ha₃⟩ :=
    (by decide : ∀ b c c' : Fin 4, ∃ a, a ≠ b ∧ a ≠ c ∧ a ≠ c') b c c'
  obtain ⟨φ', hφ't, hφ'f, hφ'e, hφ'i⟩ := Q.exists_crossing φ.tetrahedron (a := a) hφ.1 ha₁ ha₂
    (i := j) (by rw [switchCount_eq_of_arcCount hc ho hT hφ.1]; omega)
  obtain ⟨ψ', hψ't, hψ'f, hψ'e, hψ'i⟩ := Q.exists_crossing φ.tetrahedron (a := a) hψ.1 ha₁ ha₃
    (i := j) (by rw [switchCount_eq_of_arcCount hc ho hT hψ.1]; omega)
  refine Setoid.trans' _ (hφ.sameCurve hφ'e hφ't (hi.trans hφ'i.symm))
    (Setoid.trans' _ (Crossing.IsArcEnd.sameCurve hn ⟨hφ'e, ?_⟩ ⟨hψ'e, ?_⟩
      (hψ't.trans hφ't.symm) (hψ'f.trans hφ'f.symm) (hψ'i.trans hφ'i.symm))
      (hψ'e.sameCurve hψ (ht.trans hψ't.symm) (hψ'i.trans hi'.symm)))
  · rw [hφ'i, hφ't, hφ'f, hT _ _ _ ha₁]
    exact hj
  · rw [hψ'i, hψ't, hψ'f, hT _ _ _ ha₁]
    exact hj

/-- A curve that cuts off a corner meets only the edges there, with one number. -/
theorem cornerIndex_of_sameCurve {φ ψ : Q.Crossing} {b c p q : Fin 4} {j : ℕ}
    (hj : j < T φ.tetrahedron b) (hφ : φ.OnEdge b c) (hi : φ.switchIndex b c = j)
    (h : circleSetoid Q.endPerm Q.sidePerm φ ψ) (hψ : ψ.OnEdge p q) :
    p = b ∧ ψ.switchIndex p q = j ∨ q = b ∧ ψ.switchIndex q p = j := by
  have ht : ψ.tetrahedron = φ.tetrahedron := (conn_of_sameCurve h).1
  have once : ∀ {q}, ψ.OnEdge b q → ψ.switchIndex b q = j := by
    intro q hψ
    obtain ⟨a, ha₁, ha₂⟩ := (by decide : ∀ b q : Fin 4, ∃ a, a ≠ b ∧ a ≠ q) b q
    obtain ⟨χ, hχt, -, hχe, hχi⟩ := Q.exists_crossing φ.tetrahedron (a := a) hψ.1 ha₁ ha₂
      (i := j) (by rw [switchCount_eq_of_arcCount hc ho hT hψ.1]; omega)
    rw [switchIndex_eq_of_sameCurve hc ho (Setoid.trans' _ (Setoid.symm' _ h)
      (sameCurve_of_cornerIndex hc ho hT hj hχt hφ hχe hi hχi)) hψ hχe, hχi]
  -- else the curve would be that of another corner too
  have other : ∀ {p q}, ψ.OnEdge p q → p ≠ b →
      ¬ ψ.switchIndex p q < T φ.tetrahedron p := by
    intro p q hψ hpb hlt
    obtain ⟨a, ha₁, ha₂⟩ := (by decide : ∀ p b : Fin 4, ∃ a, a ≠ p ∧ a ≠ b) p b
    obtain ⟨χ, hχt, -, hχe, hχi⟩ := Q.exists_crossing φ.tetrahedron (a := a) hpb ha₁ ha₂
      (i := ψ.switchIndex p q) (by rw [switchCount_eq_of_arcCount hc ho hT hpb]; omega)
    obtain ⟨χ', hχ't, -, hχ'e, hχ'i⟩ := Q.exists_crossing φ.tetrahedron (a := a) hpb.symm ha₂ ha₁
      (i := j) (by rw [switchCount_eq_of_arcCount hc ho hT hpb.symm]; omega)
    have h₁ := sameCurve_of_cornerIndex hc ho hT (ht.symm ▸ hlt) (hχt.trans ht.symm) hψ hχe rfl hχi
    have he := switchIndex_eq_of_sameCurve hc ho (Setoid.trans' _ (Setoid.symm' _
      (sameCurve_of_cornerIndex hc ho hT hj hχ't hφ hχ'e hi hχ'i)) (Setoid.trans' _ h h₁))
      hχ'e hχe.symm
    have hr := hχe.switchIndex_reverse
    rw [hχt, switchCount_eq_of_arcCount hc ho hT hpb] at hr
    omega
  rcases eq_or_ne p b with rfl | hp
  · exact Or.inl ⟨rfl, once hψ⟩
  rcases eq_or_ne q b with rfl | hq
  · exact Or.inr ⟨rfl, once hψ.symm⟩
  have hr := hψ.switchIndex_reverse
  rw [ht, switchCount_eq_of_arcCount hc ho hT hψ.1] at hr
  have := other hψ hp
  have := other hψ.symm hq
  omega

/-- **A side of an arc at a corner changes along an edge only at the switch of the curve.** -/
theorem side_ne_iff_of_cornerIndex {φ : Q.Crossing} {b c : Fin 4} {j : ℕ}
    (hj : j < T φ.tetrahedron b) (hφe : φ.OnEdge b c) (hφi : φ.switchIndex b c = j)
    {S : Point N → Bool} (hS : ∀ x y, Q.Conn φ.tetrahedron x y → S x = S y)
    (hS' : ∀ x y, Q.dual.Conn φ.tetrahedron x y → S x = S y)
    (hjump : ∀ u w : Point N, u.Adj w → u ∈ Q.pts φ.tetrahedron → w ∉ Q.pts φ.tetrahedron →
      (S u ≠ S w ↔ Q.Conn φ.tetrahedron u φ.near ∧ Q.dual.Conn φ.tetrahedron w φ.far))
    {p q : Fin 4} {u w : Point N} (hu : u.OnEdge p q) (hw : w.OnEdge p q) (hpq : p ≠ q)
    (huw : u.1 q + 1 = w.1 q) :
    S u ≠ S w ↔ ¬(u ∈ Q.pts φ.tetrahedron ↔ w ∈ Q.pts φ.tetrahedron) ∧
      (p = b ∧ Q.switchesBefore φ.tetrahedron p q (u.1 q) = j ∨
        q = b ∧ Q.switchesBefore φ.tetrahedron q p (w.1 p) = j) := by
  have h₁ := hu.add_eq hpq
  have h₂ := hw.add_eq hpq
  have hadj : u.Adj w :=
    ⟨p, q, hpq, fun c h h' => ⟨hu c h h', hw c h h'⟩, by omega, by omega⟩
  obtain ⟨a, ha, ha'⟩ := hadj.exists_onFace
  have key : ∀ {u' w' : Point N}, u'.OnEdge p q → w'.OnEdge p q → u'.Adj w' → u'.OnFace a →
      w'.OnFace a → min (u'.1 q) (w'.1 q) = u.1 q → min (u'.1 p) (w'.1 p) = w.1 p →
      u' ∈ Q.pts φ.tetrahedron → w' ∉ Q.pts φ.tetrahedron →
      (S u' ≠ S w' ↔ p = b ∧ Q.switchesBefore φ.tetrahedron p q (u.1 q) = j ∨
        q = b ∧ Q.switchesBefore φ.tetrahedron q p (w.1 p) = j) := by
    intro u' w' hu' hw' hadj' hua hwa e₁ e₂ hY hX
    let ψ : Q.Crossing := ⟨φ.tetrahedron, a, u', w', hua, hwa, hadj', hY, hX⟩
    have hψe : ψ.OnEdge p q := ⟨hpq, hu', hw'⟩
    have hsw : ψ.switchIndex p q = Q.switchesBefore φ.tetrahedron p q (u.1 q) :=
      congrArg (Q.switchesBefore φ.tetrahedron p q) e₁
    have hsw' : ψ.switchIndex q p = Q.switchesBefore φ.tetrahedron q p (w.1 p) :=
      congrArg (Q.switchesBefore φ.tetrahedron q p) e₂
    rw [hjump u' w' hadj' hY hX, ← hsw, ← hsw']
    have hcurve : (Q.Conn φ.tetrahedron u' φ.near ∧ Q.dual.Conn φ.tetrahedron w' φ.far) ↔
        circleSetoid Q.endPerm Q.sidePerm φ ψ :=
      ⟨fun h => sameCurve_iff.2 ⟨rfl, h.1.symm, h.2.symm⟩,
        fun h => ⟨(conn_of_sameCurve h).2.1.symm, (conn_of_sameCurve h).2.2.symm⟩⟩
    rw [hcurve]
    refine ⟨fun h => cornerIndex_of_sameCurve hc ho hT hj hφe hφi h hψe, ?_⟩
    rintro (⟨rfl, hi⟩ | ⟨rfl, hi⟩)
    · exact sameCurve_of_cornerIndex hc ho hT hj rfl hφe hψe hφi hi
    · exact sameCurve_of_cornerIndex hc ho hT hj rfl hφe hψe.symm hφi hi
  by_cases hu₀ : u ∈ Q.pts φ.tetrahedron <;> by_cases hw₀ : w ∈ Q.pts φ.tetrahedron
  · simp only [hu₀, hw₀, not_true_eq_false, false_and, iff_false, not_not]
    exact hS u w (Q.conn_of_adj hadj hu₀ hw₀)
  · rw [key hu hw hadj ha ha' (by omega) (by omega) hu₀ hw₀]
    simp [hu₀, hw₀]
  · rw [ne_comm, key hw hu hadj.symm ha' ha (by omega) (by omega) hw₀ hu₀]
    simp [hu₀, hw₀]
  · simp only [hu₀, hw₀, not_true_eq_false, false_and, iff_false, not_not]
    exact hS' u w (Q.dual.conn_of_adj hadj hu₀ hw₀)

/-- **The side of an arc at a corner**: constant on the components of both sides, it holds what
comes before that switch on the edges at the corner, and nothing else. -/
theorem exists_cornerSide (t : τ) {b : Fin 4} {j : ℕ} (hj : j < T t b) :
    ∃ s : Point N → Prop, (∀ x y, Q.Conn t x y → (s x ↔ s y)) ∧
      (∀ x y, Q.dual.Conn t x y → (s x ↔ s y)) ∧
      (∀ c x, c ≠ b → Point.OnEdge x b c → (s x ↔ Q.switchesBefore t b c (x.1 c) ≤ j)) ∧
      ∀ x : Point N, x.1 b = 0 → ¬ s x := by
  classical
  have hcount : ∀ {p q : Fin 4}, p ≠ q → Q.switchCount t p q = T t p + T t q :=
    fun h => switchCount_eq_of_arcCount hc ho hT h
  obtain ⟨a₀, c₀, hab₀, hac₀, hbc₀⟩ :=
    (by decide : ∀ b : Fin 4, ∃ a c, a ≠ b ∧ a ≠ c ∧ b ≠ c) b
  obtain ⟨φ, hφt, -, hφe, hφi⟩ := Q.exists_crossing t (a := a₀) hbc₀ hab₀ hac₀ (i := j)
    (by rw [hcount hbc₀]; omega)
  subst hφt
  obtain ⟨s₀, hs₀, hs₀', hjump⟩ := Q.exists_sides φ.near_mem φ.far_notMem φ.adj
  let s : Point N → Prop := fun x => s₀ x = s₀ (Point.corner N b)
  have step := fun {p q : Fin 4} {u w : Point N} =>
    side_ne_iff_of_cornerIndex hc ho hT hj hφe hφi hs₀ hs₀' hjump (p := p) (q := q) (u := u)
      (w := w)
  have walk : ∀ {p q : Fin 4}, q ≠ b → p ≠ q → ∀ n, ∀ u : Point N, u.OnEdge p q → u.1 q = n →
      (s u ↔ (s (Point.corner N p) ↔
        ¬(p = b ∧ j < Q.switchesBefore φ.tetrahedron p q n))) := by
    intro p q hq hpq n
    induction n with
    | zero =>
      intro u hu hn
      rw [Point.eq_of_edge (q := Point.corner N p) hpq hu (fun c h _ => by simp [Point.corner, h])
        (hn.trans (by simp [Point.corner, hpq.symm]))]
      simp [switchesBefore]
    | succ n ih =>
      intro u hu hn
      obtain ⟨v, hv, hvq⟩ := Point.exists_onEdge (N := N) hpq
        (show n ≤ N + 1 by have := u.le_succ q; omega)
      have h := step hv hu hpq (by omega)
      have hcnt := switchesBefore_of_adj (Q := Q) (t := φ.tetrahedron) hv hu hpq (by omega)
      rw [hvq, hn] at hcnt
      rw [hvq] at h
      have hflip : (s u ↔ ¬ s v) ↔ s₀ v ≠ s₀ u := by
        simp only [s]
        revert hq
        generalize s₀ u = A, s₀ v = B, s₀ (Point.corner N b) = C
        intro _
        revert A B C
        decide
      rw [h] at hflip
      simp only [hq, false_and, or_false] at hflip
      have hv' := ih v hv hvq
      by_cases hb : p = b
      · subst hb
        simp only [true_and] at hflip hv' ⊢
        by_cases hcol : v ∈ Q.pts φ.tetrahedron ↔ u ∈ Q.pts φ.tetrahedron
        · rw [if_pos hcol, add_zero] at hcnt
          rw [hcnt]
          simp only [hcol, not_true_eq_false, false_and, iff_false] at hflip
          tauto
        · rw [if_neg hcol] at hcnt
          rw [hcnt]
          simp only [hcol, not_false_eq_true, true_and] at hflip
          by_cases hn' : Q.switchesBefore φ.tetrahedron p q n = j
          · rw [hn'] at hflip hv' ⊢
            simp only [iff_true] at hflip
            simp only [lt_irrefl, not_false_eq_true, iff_true, Nat.lt_succ_self,
              not_true_eq_false, iff_false] at hv' ⊢
            tauto
          · simp only [hn', iff_false] at hflip
            rw [show j < Q.switchesBefore φ.tetrahedron p q n + 1 ↔
              j < Q.switchesBefore φ.tetrahedron p q n by omega]
            tauto
      · simp only [hb, false_and, not_false_eq_true, iff_true, iff_false, and_false] at hflip hv' ⊢
        tauto
  have hcorner : ∀ p, p ≠ b → ¬ s (Point.corner N p) := by
    intro p hp
    rw [walk hp hp.symm (N + 1) (Point.corner N p) (fun c _ h => by simp [Point.corner, h])
      (by simp [Point.corner])]
    have : s (Point.corner N b) := rfl
    have hl : j < Q.switchesBefore φ.tetrahedron b p (N + 1) := by
      show j < Q.switchCount φ.tetrahedron b p
      rw [hcount hp.symm]
      omega
    tauto
  refine ⟨s, fun x y h => by simp only [s, hs₀ x y h],
    fun x y h => by simp only [s, hs₀' x y h], fun c x hcb hx => ?_, fun x hxb => ?_⟩
  · rw [walk hcb hcb.symm (x.1 c) x hx rfl]
    have : s (Point.corner N b) := rfl
    simp only [this, true_iff, true_and, not_lt]
  · obtain ⟨u, v, h0⟩ := x.2.2
    obtain ⟨p, q, hpq, hpb, hqb, hx⟩ : ∃ p q, p ≠ q ∧ p ≠ b ∧ q ≠ b ∧ x.OnEdge p q := by
      have key : ∀ u v b : Fin 4, ∃ p q, p ≠ q ∧ p ≠ b ∧ q ≠ b ∧
          ∀ c, c ≠ p → c ≠ q → c = b ∨ c ≠ u ∧ c ≠ v := by decide
      obtain ⟨p, q, hpq, hpb, hqb, h⟩ := key u v b
      exact ⟨p, q, hpq, hpb, hqb, fun c hcp hcq =>
        (h c hcp hcq).elim (fun e => e ▸ hxb) fun e => h0 c e.1 e.2⟩
    rw [walk hqb hpq (x.1 q) x hx rfl]
    simp [hcorner p hpb, hpb]

omit hc ho hT in
/-- Points of an edge with as many switches before are in one region of each face there. -/
theorem rel_of_switchesBefore_eq {a : Fin 4} (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hx : x.OnEdge p q) (hy : y.OnEdge p q)
    (h : Q.switchesBefore t p q (x.1 q) = Q.switchesBefore t p q (y.1 q)) (hxY : x ∈ Q.pts t) :
    Q.rel (t, a) x y := by
  refine (iff_of_switchesBefore_eq hpq (S := fun u => Q.rel (t, a) x u)
    (fun u w hu hw huw hcol hru => ?_) hx hy h (Q.rel_refl (t, a) x (hx.onFace hap haq) hxY))
  exact Q.rel_trans _ _ _ _ hru (Q.rel_adj (t, a) u w (hu.onFace hap haq) (hw.onFace hap haq) huw
    (Q.rel_mem' hru).2.2.2 (hcol.1 (Q.rel_mem' hru).2.2.2))

/-- **The middle points of two edges at a corner are in one region of the face with both.** -/
theorem rel_of_middle {a r : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hap : a ≠ p)
    (haq : a ≠ q) (har : a ≠ r) (hx : x.OnEdge p q)
    (hxm : Q.switchesBefore t p q (x.1 q) = T t p) (hxY : x ∈ Q.pts t) (hy : y.OnEdge p r)
    (hym : Q.switchesBefore t p r (y.1 r) = T t p) : Q.rel (t, a) x y := by
  have hcount : ∀ {p q : Fin 4}, p ≠ q → Q.switchCount t p q = T t p + T t q :=
    fun h => switchCount_eq_of_arcCount hc ho hT h
  rcases Nat.eq_zero_or_pos (T t p) with h0 | hpos
  · -- both are joined to the corner
    have hc₁ : (Point.corner N p).OnEdge p q := fun c h _ => by simp [Point.corner, h]
    have hc₂ : (Point.corner N p).OnEdge p r := fun c h _ => by simp [Point.corner, h]
    have e₁ := rel_of_switchesBefore_eq (x := x) hpq hap haq hx hc₁ (by
      rw [hxm, h0]
      simp [Point.corner, hpq.symm, switchesBefore]) hxY
    exact Q.rel_trans _ _ _ _ e₁ (rel_of_switchesBefore_eq (y := y) hpr hap har hc₂ hy (by
      rw [hym, h0]
      simp [Point.corner, hpr.symm, switchesBefore]) (Q.rel_mem' e₁).2.2.2)
  obtain ⟨φ, hφt, hφf, hφe, hφi⟩ := Q.exists_crossing t (a := a) hpq hap haq (i := T t p - 1)
    (by rw [hcount hpq]; omega)
  obtain ⟨hψe, hψi⟩ := (hasNoReturn_of_isClosed_of_isOpen hc ho).endFlip_onEdge (d := r)
    (hφf ▸ har) hpr hqr hφe (by rw [hφi, hφt, hφf, hT t a p hap]; omega)
  obtain ⟨-, hψt, hψf, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  rw [hφt, hφf] at hrel hdual
  obtain ⟨s, hs, -, hedge, -⟩ := exists_cornerSide hc ho hT t
    (j := T t p - 1) (show T t p - 1 < T t p by omega)
  -- the ends of the arc towards the middle
  have ends : ∀ {χ : Q.Crossing} {c : Fin 4}, χ.OnEdge p c → χ.tetrahedron = t →
      χ.switchIndex p c = T t p - 1 →
      (¬ s χ.near → Q.switchesBefore t p c (χ.near.1 c) = T t p) ∧
        (s χ.near → Q.switchesBefore t p c (χ.far.1 c) = T t p) := by
    intro χ c hχ hχt hi
    rw [Crossing.switchIndex, hχt] at hi
    unfold Crossing.position at hi
    have hY : χ.near ∈ Q.pts t := hχt ▸ χ.near_mem
    have hX : χ.far ∉ Q.pts t := hχt ▸ χ.far_notMem
    rcases hχ.step with e | e
    · rw [min_eq_right (by omega)] at hi
      have h := switchesBefore_of_adj (Q := Q) (t := t) hχ.2.2 hχ.2.1 hχ.1 e.symm
      rw [if_neg fun e' => hX (e'.2 hY), hi] at h
      rw [hedge c _ hχ.1.symm hχ.2.1, h]
      omega
    · rw [min_eq_left (by omega)] at hi
      have h := switchesBefore_of_adj (Q := Q) (t := t) hχ.2.1 hχ.2.2 hχ.1 e.symm
      rw [if_neg fun e' => hX (e'.1 hY), hi] at h
      rw [hedge c _ hχ.1.symm hχ.2.1, h, hi]
      omega
  have hnear : ¬ s φ.near := by
    intro hsn
    have hmid := (ends hφe hφt hφi).2 hsn
    exact (hφt ▸ φ.far_notMem) ((iff_of_switchesBefore_eq hpq (S := fun u => u ∈ Q.pts t)
      (fun u w _ _ _ hcol hu => hcol.1 hu) hx hφe.2.2 (hxm.trans hmid.symm) hxY))
  have h₁ := rel_of_switchesBefore_eq (x := x) (y := φ.near) hpq hap haq hx hφe.2.1
    (hxm.trans ((ends hφe hφt hφi).1 hnear).symm) hxY
  have h₂ := (ends hψe (hψt.trans hφt) (hψi.trans hφi)).1
    fun e => hnear ((hs _ _ (Q.conn_of_rel hrel)).2 e)
  exact Q.rel_trans _ _ _ _ (Q.rel_trans _ _ _ _ h₁ hrel)
    (rel_of_switchesBefore_eq (x := φ.endFlip.near) (y := y) hpr hap har hψe.2.1 hy
      (h₂.trans hym.symm) (Q.rel_mem' hrel).2.2.2)

/-- Every edge has a point between the arcs at its two ends. -/
theorem exists_middle (hpq : p ≠ q) :
    ∃ x : Point N, x.OnEdge p q ∧ Q.switchesBefore t p q (x.1 q) = T t p := by
  have hcount := switchCount_eq_of_arcCount (t := t) hc ho hT hpq
  rcases (Nat.zero_le (T t q)).eq_or_lt with h | h
  · obtain ⟨x, hx, hxq⟩ := Point.exists_onEdge (N := N) hpq (le_refl (N + 1))
    refine ⟨x, hx, ?_⟩
    rw [hxq]
    show Q.switchCount t p q = T t p
    rw [hcount]
    omega
  · obtain ⟨j, hj, hjc⟩ := Q.exists_isSwitch t p q (i := T t p) (by rw [hcount]; omega)
    obtain ⟨x, y, hx, -, hxj, -, -⟩ := hj
    exact ⟨x, hx, by rw [hxj]; exact hjc⟩

/-- **A closed open state whose arcs are those of links is link-like.** -/
theorem isLinkLike_of_arcCount : Q.IsLinkLike := by
  intro t htc
  have hcount : ∀ {p q : Fin 4}, p ≠ q → Q.switchCount t p q = T t p + T t q :=
    fun h => switchCount_eq_of_arcCount hc ho hT h
  let Mid : Point N → Prop := fun x =>
    ∃ p q, p ≠ q ∧ x.OnEdge p q ∧ Q.switchesBefore t p q (x.1 q) = T t p
  have mid_symm : ∀ {x : Point N} {p q : Fin 4}, p ≠ q → Point.OnEdge x p q →
      Q.switchesBefore t p q (x.1 q) = T t p → Q.switchesBefore t q p (x.1 p) = T t q := by
    intro x p q hpq hx h
    have := switchesBefore_add_reverse (Q := Q) (t := t) hpq hx
    rw [hcount hpq] at this
    omega
  have hex := fun p q => exists_middle (t := t) (p := p) (q := q) hc ho hT
  -- central points are middle points
  have hcentral : ∀ x, Q.IsCentral t x → ∀ p q, p ≠ q → x.OnEdge p q →
      Q.switchesBefore t p q (x.1 q) = T t p := by
    intro x hx p q hpq hxe
    have ge : ∀ {p q : Fin 4}, p ≠ q → x.OnEdge p q → T t p ≤ Q.switchesBefore t p q (x.1 q) := by
      intro p q hpq hxe
      by_contra hlt
      push Not at hlt
      obtain ⟨s, hs, -, hedge, hoff⟩ := exists_cornerSide hc ho hT t
        (j := Q.switchesBefore t p q (x.1 q)) hlt
      obtain ⟨z, hz, hz0⟩ := hx.2 p
      exact hoff z hz0 ((hs x z hz).1 ((hedge q x hpq.symm hxe).2 le_rfl))
    have h₁ := ge hpq hxe
    have h₂ := ge hpq.symm hxe.symm
    have := switchesBefore_add_reverse (Q := Q) (t := t) hpq hxe
    rw [hcount hpq] at this
    omega
  have hmid : ∀ a p q u v x y, p ≠ q → u ≠ v → a ≠ p → a ≠ q → a ≠ u → a ≠ v →
      Point.OnEdge x p q → Q.switchesBefore t p q (x.1 q) = T t p → x ∈ Q.pts t →
      Point.OnEdge y u v → Q.switchesBefore t u v (y.1 v) = T t u → Q.rel (t, a) x y := by
    intro a p q u v x y hpq huv hap haq hau hav hx hxm hxY hy hym
    have hsx := mid_symm hpq hx hxm
    have hsy := mid_symm huv hy hym
    have key : ∀ a p q u v : Fin 4, p ≠ q → a ≠ p → a ≠ q → a ≠ u → a ≠ v → u ≠ v →
        p = u ∨ p = v ∨ q = u ∨ q = v := by decide
    rcases key a p q u v hpq hap haq hau hav huv with rfl | rfl | rfl | rfl
    · rcases eq_or_ne q v with rfl | h
      · exact rel_of_switchesBefore_eq (a := a) hpq hap haq hx hy (hxm.trans hym.symm) hxY
      · exact rel_of_middle hc ho hT (a := a) hpq huv h hap haq hav hx hxm hxY hy hym
    · rcases eq_or_ne q u with rfl | h
      · exact rel_of_switchesBefore_eq (a := a) hpq hap haq hx hy.symm (hxm.trans hsy.symm) hxY
      · exact rel_of_middle hc ho hT (a := a) hpq huv.symm h hap haq hau hx hxm hxY hy.symm hsy
    · rcases eq_or_ne p v with rfl | h
      · exact rel_of_switchesBefore_eq (a := a) hpq hap haq hx hy.symm (hxm.trans hsy.symm) hxY
      · exact rel_of_middle hc ho hT (a := a) hpq.symm huv h haq hap hav hx.symm hsx hxY hy hym
    · rcases eq_or_ne p u with rfl | h
      · exact rel_of_switchesBefore_eq (a := a) hpq hap haq hx hy (hxm.trans hym.symm) hxY
      · exact rel_of_middle hc ho hT (a := a) hpq.symm huv.symm h haq hap hau hx.symm hsx hxY
          hy.symm hsy
  -- joins across faces
  have hall : ∀ x y : Point N, x ∈ Q.pts t → Mid x → Mid y → Q.Conn t x y := by
    rintro x y hxY ⟨p, q, hpq, hx, hxm⟩ ⟨u, v, huv, hy, hym⟩
    by_cases hcom : ∃ a, a ≠ p ∧ a ≠ q ∧ a ≠ u ∧ a ≠ v
    · obtain ⟨a, h₁, h₂, h₃, h₄⟩ := hcom
      exact Q.conn_of_rel (hmid a p q u v x y hpq huv h₁ h₂ h₃ h₄ hx hxm hxY hy hym)
    · have hpu : p ≠ u := by
        rintro rfl
        exact hcom ((by decide : ∀ p q v : Fin 4, ∃ a, a ≠ p ∧ a ≠ q ∧ a ≠ p ∧ a ≠ v) p q v)
      obtain ⟨a, ha₁, ha₂, ha₃⟩ :=
        (by decide : ∀ p q u : Fin 4, ∃ a, a ≠ p ∧ a ≠ q ∧ a ≠ u) p q u
      obtain ⟨b, hb₁, hb₂, hb₃⟩ :=
        (by decide : ∀ p u v : Fin 4, ∃ b, b ≠ p ∧ b ≠ u ∧ b ≠ v) p u v
      obtain ⟨z, hz, hzm⟩ := hex p u hpu
      have h₁ := hmid a p q p u x z hpq hpu ha₁ ha₂ ha₁ ha₃ hx hxm hxY hz hzm
      exact (Q.conn_of_rel h₁).trans (Q.conn_of_rel
        (hmid b p u u v z y hpu huv hb₁ hb₂ hb₂ hb₃ hz hzm (Q.rel_mem' h₁).2.2.2 hy hym))
  have mid : ∀ z, Q.IsCentral t z → Mid z := by
    intro z hz
    obtain ⟨u, v, h0⟩ := z.2.2
    obtain ⟨p, q, hpq, h⟩ := (by decide : ∀ u v : Fin 4, ∃ p q, p ≠ q ∧
      ∀ c, c ≠ p → c ≠ q → c ≠ u ∧ c ≠ v) u v
    have hze : z.OnEdge p q := fun c h₁ h₂ => h0 c (h c h₁ h₂).1 (h c h₁ h₂).2
    exact ⟨p, q, hpq, hze, hcentral z hz p q hpq hze⟩
  obtain ⟨x₀, hx₀⟩ := htc
  have hmid₀ : Mid x₀ := mid x₀ hx₀
  refine ⟨fun a b hab => ?_, fun x y hx hy => ?_, fun a x y hxa hya hx hy => ?_⟩
  · obtain ⟨x, hxe, hxm⟩ := hex a b hab
    exact ⟨x, hx₀.of_conn (hall x₀ x hx₀.1 hmid₀ ⟨a, b, hab, hxe, hxm⟩), hxe⟩
  · exact hall x y hx.1 (mid x hx) (mid y hy)
  · have inFace : ∀ z : Point N, z.OnFace a → ∃ p q, p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ z.OnEdge p q := by
      intro z hza
      obtain ⟨u, v, h0⟩ := z.2.2
      obtain ⟨p, q, hpq, hap, haq, h⟩ := (by decide : ∀ a u v : Fin 4, ∃ p q, p ≠ q ∧ a ≠ p ∧
        a ≠ q ∧ ∀ c, c ≠ p → c ≠ q → c = a ∨ c ≠ u ∧ c ≠ v) a u v
      exact ⟨p, q, hpq, hap, haq, fun c h₁ h₂ =>
        (h c h₁ h₂).elim (fun e => e ▸ hza) fun e => h0 c e.1 e.2⟩
    obtain ⟨p, q, hpq, hap, haq, hxe⟩ := inFace x hxa
    obtain ⟨u, v, huv, hau, hav, hye⟩ := inFace y hya
    exact hmid a p q u v x y hpq huv hap haq hau hav hxe (hcentral x hx p q hpq hxe) hx.1 hye
      (hcentral y hy u v huv hye)

end NormalSurfaces.State
