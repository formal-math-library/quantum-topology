/-
A component of a diagram with one maximum and one minimum.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingPair

/-!
# The component of a ring

Let the two edges born at a maximum of a decomposed parenthesised diagram both end at one
minimum.  Then the component through the maximum consists of these two edges alone: its points
are those of the two paths from the maximum to the minimum.  So the component of a ring round a
pair has exactly the points of the ring.

* `SkeinStructure.LoopExpansion.componentOf_eq_iff_of_capEnd_of_cupEnd`: the component through
  a maximum whose edges end at one minimum.
* `SkeinStructure.LoopExpansion.componentOf_eq_iff_ringPair`: the component of a ring round a pair.
-/

open StrandChord (Plat.isUp Plat.partner)

namespace SkeinStructure.LoopExpansion

open Kontsevich Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- A path of strands through the levels stays on one edge. -/
theorem exists_edge_eq_of_thru (p : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b < D.levels.length)
    (hp : ∀ c (hc : c < b), a ≤ c →
      ¬ (D.levels[c]'(hc.trans hb)).IsCupEnd (p c) ∧
        (D.levels[c]'(hc.trans hb)).thru (p c) = p (c + 1))
    {s : D.Strand} (hs : s.1 = (a, p a)) :
    ∃ u : D.Strand, u.1 = (b, p b) ∧ D.edge u = D.edge s := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨s, hs, rfl⟩
  | succ b hab ih =>
    obtain ⟨u, hu, he⟩ := ih (by omega) fun c hc => hp c (by omega)
    have hj : b < D.levels.length := by omega
    obtain ⟨hne, hth⟩ := hp b (by omega) hab
    have hw : p b < Level.Shape.cutWidth D.levels b := by
      simpa [hu] using (D.mem_cutPoints_iff.1 u.2).2
    obtain ⟨-, hq, -⟩ := Level.Shape.simpleThrough_row (Level.Shape.cutWidth_eq hj ▸ hw) hne
    refine ⟨⟨(b + 1, p (b + 1)), D.mem_cutPoints_iff.2 ⟨hb, ?_⟩⟩, rfl, ?_⟩
    · rw [← hth]
      exact D.chained.below_eq hj ▸ hq
    · rw [← he]
      refine D.edge_thru (by rw [hu]; exact hj) ?_ (by simp [hu]) ?_
      · simpa [hu] using hne
      · simpa [hu] using hth.symm

/-- The directions at the two ends of one maximum are opposite. -/
theorem isUp_ne_of_isCapEnd {j p q : ℕ} (hj : j < D.levels.length)
    (hp : D.levels[j].IsCapEnd p) (hq : D.levels[j].IsCapEnd q) (hne : p ≠ q) :
    D.isUp (j + 1, q) = !D.isUp (j + 1, p) := by
  obtain ⟨-, -, -, hcap, -⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
  generalize hl : D.levels[j] = l at hp hq hcap
  cases l with
  | @cap t i hi =>
    have hfl := hcap t i _ rfl
    simp only [Level.Shape.IsCapEnd] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hne
    · exact hfl
    · show (D.dirs.getD (j + 1) []).getD _ false = !(D.dirs.getD (j + 1) []).getD _ false
      rw [hfl, Bool.not_not]
    · exact absurd rfl hne
  | crossing => exact hp.elim
  | cup => exact hp.elim
  | move => exact hp.elim

/-- The component through the upward end of a maximum whose two edges end at one minimum consists
of the two edges. -/
private theorem componentOf_eq_iff_aux {j j' : ℕ} (hj : j < D.levels.length)
    (hj' : j' < D.levels.length) {s s' t t' : D.Strand} (hs : s.1.1 = j + 1)
    (hs' : s'.1.1 = j + 1) (hcs : D.levels[j].IsCapEnd s.1.2)
    (hcs' : D.levels[j].IsCapEnd s'.1.2) (hu : D.isUp s.1 = true) (hd : D.isUp s'.1 = false)
    (ht : t.1.1 = j') (ht' : t'.1.1 = j') (hct : D.levels[j'].IsCupEnd t.1.2)
    (hct' : D.levels[j'].IsCupEnd t'.1.2) (het : D.edge t = D.edge s)
    (het' : D.edge t' = D.edge s') (z : D.Strand) :
    D.componentOf z = D.componentOf s ↔ D.edge z = D.edge s ∨ D.edge z = D.edge s' := by
  have hut : D.isUp t.1 = true := by rw [D.isUp_eq_isUp_edge, het, ← D.isUp_eq_isUp_edge, hu]
  have hdt : D.isUp t'.1 = false := by
    rw [D.isUp_eq_isUp_edge, het', ← D.isUp_eq_isUp_edge, hd]
  have hp : Plat.partner (D.edge s) = D.edge s' := by
    have e := D.edge_capEnd hs hj hcs
    have e' := D.edge_capEnd hs' hj hcs'
    rw [hu, if_pos rfl] at e
    rw [hd, if_neg Bool.false_ne_true] at e'
    have := (D.chained.count 0 hj.le).1
    unfold StrandChord.Plat.partner
    rw [if_pos (by omega)]
    exact Fin.ext (by rw [StrandChord.Plat.val_odd, StrandChord.Plat.val_slot]; omega)
  subst ht
  obtain ⟨⟨x, hx, hxe⟩, -⟩ := D.edge_cupEnd hj' hct
  obtain ⟨⟨x', hx', hxe'⟩, -⟩ := D.edge_cupEnd (s := t') (by omega) (by simpa [ht'] using hct')
  rw [hut, if_pos rfl] at hx
  rw [hdt, if_neg Bool.false_ne_true, ht'] at hx'
  have hq : Plat.partner x = x' := by
    unfold StrandChord.Plat.partner
    rw [if_pos (by omega)]
    exact Fin.ext (by rw [StrandChord.Plat.val_odd, StrandChord.Plat.val_slot]; omega)
  have hclosed : ∀ a b : D.Strand, D.Follows a b →
      (D.edge a = D.edge s ∨ D.edge a = D.edge s') →
      (D.edge b = D.edge s ∨ D.edge b = D.edge s') := by
    intro a b h ha
    rcases h with ⟨h1, -⟩ | ⟨-, -, -, h4, -⟩ | ⟨-, -, -, h4, -⟩
    · rwa [h1]
    · rcases ha with ha | ha
      · exact Or.inr (by rw [h4, ha, hp])
      · exact Or.inl (by rw [h4, ha, ← hp, StrandChord.Plat.partner_partner])
    · rcases ha with ha | ha
      · refine Or.inr ?_
        rw [h4, ha, ← het, hxe, Equiv.symm_apply_apply, hq, ← hxe', het']
      · refine Or.inl ?_
        rw [h4, ha, ← het', hxe', Equiv.symm_apply_apply, ← hq,
          StrandChord.Plat.partner_partner, ← hxe, het]
  constructor
  · intro h
    set c := D.componentOf s
    obtain ⟨i₀, hi₀, hsi⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff s c).2 rfl)
    have hall : ∀ n, D.edge ((D.strandsAlong c)[(i₀ + n) % (D.strandsAlong c).length]'(
          Nat.mod_lt _ (by omega))) = D.edge s ∨
        D.edge ((D.strandsAlong c)[(i₀ + n) % (D.strandsAlong c).length]'(
          Nat.mod_lt _ (by omega))) = D.edge s' := by
      intro n
      induction n with
      | zero => exact Or.inl (by simp [Nat.mod_eq_of_lt hi₀, hsi])
      | succ n ih =>
        have hf := hclosed _ _ (D.follows_strandsAlong c _ (Nat.mod_lt _ (by omega))) ih
        simpa [Nat.add_assoc] using hf
    obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem ((D.mem_strandsAlong_iff z c).2 h)
    have hm : (i₀ + (i + (D.strandsAlong c).length - i₀)) % (D.strandsAlong c).length = i := by
      rw [show i₀ + (i + (D.strandsAlong c).length - i₀) = i + (D.strandsAlong c).length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simpa only [hm, hzi] using hall (i + (D.strandsAlong c).length - i₀)
  · rintro (h | h)
    · exact D.componentOf_eq_of_edge_eq h
    · rw [D.componentOf_eq_of_edge_eq h]
      exact D.componentOf_partner hu hp.symm

/-- **The component through a maximum whose edges end at one minimum.**  If the paths `p` and `q`
lead from the two ends of a maximum to the two ends of a minimum, the component through the
maximum consists of the points of the two paths. -/
theorem componentOf_eq_iff_of_capEnd_of_cupEnd (p q : ℕ → ℕ) {j j' : ℕ} (hjj : j < j')
    (hj' : j' < D.levels.length) (hne : p (j + 1) ≠ q (j + 1))
    (hp : (D.levels[j]'(hjj.trans hj')).IsCapEnd (p (j + 1)))
    (hq : (D.levels[j]'(hjj.trans hj')).IsCapEnd (q (j + 1)))
    (hp' : D.levels[j'].IsCupEnd (p j')) (hq' : D.levels[j'].IsCupEnd (q j'))
    (hpc : ∀ c (hc : c < j'), j + 1 ≤ c →
      ¬ (D.levels[c]'(hc.trans hj')).IsCupEnd (p c) ∧
        (D.levels[c]'(hc.trans hj')).thru (p c) = p (c + 1))
    (hqc : ∀ c (hc : c < j'), j + 1 ≤ c →
      ¬ (D.levels[c]'(hc.trans hj')).IsCupEnd (q c) ∧
        (D.levels[c]'(hc.trans hj')).thru (q c) = q (c + 1))
    {s : D.Strand} (hs : s.1 = (j + 1, p (j + 1))) (z : D.Strand) :
    D.componentOf z = D.componentOf s ↔
      j < z.1.1 ∧ z.1.1 ≤ j' ∧ (z.1.2 = p z.1.1 ∨ z.1.2 = q z.1.1) := by
  have hj : j < D.levels.length := hjj.trans hj'
  have hw : q (j + 1) < Level.Shape.cutWidth D.levels (j + 1) := by
    rw [← D.chained.below_eq hj]
    generalize D.levels[j] = l at hq
    cases l with
    | @cap t i hi =>
      have hi' : i < t.length := hi
      obtain ⟨-, e2⟩ := Level.Shape.width_cap t i hi
      simp only [Level.Shape.IsCapEnd] at hq
      omega
    | crossing => exact hq.elim
    | cup => exact hq.elim
    | move => exact hq.elim
  obtain ⟨s', hs'⟩ : ∃ s' : D.Strand, s'.1 = (j + 1, q (j + 1)) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨show j + 1 < D.levels.length by omega, hw⟩⟩, rfl⟩
  have path : ∀ (r : ℕ → ℕ) (u : D.Strand), u.1 = (j + 1, r (j + 1)) →
      (∀ c (hc : c < j'), j + 1 ≤ c →
        ¬ (D.levels[c]'(hc.trans hj')).IsCupEnd (r c) ∧
          (D.levels[c]'(hc.trans hj')).thru (r c) = r (c + 1)) →
      ∀ c, j + 1 ≤ c → c ≤ j' → ∃ v : D.Strand, v.1 = (c, r c) ∧ D.edge v = D.edge u :=
    fun r u hu h c h1 h2 => exists_edge_eq_of_thru D r h1 (by omega)
      (fun d hd => h d (by omega)) hu
  obtain ⟨t, ht, het⟩ := path p s hs hpc j' hjj le_rfl
  obtain ⟨t', ht', het'⟩ := path q s' hs' hqc j' hjj le_rfl
  have hud := isUp_ne_of_isCapEnd D hj hp hq hne
  rw [← hs, ← hs'] at hud
  have hcs : D.levels[j].IsCapEnd s.1.2 := by simpa [hs] using hp
  have hcs' : D.levels[j].IsCapEnd s'.1.2 := by simpa [hs'] using hq
  have hct : D.levels[j'].IsCupEnd t.1.2 := by simpa [ht] using hp'
  have hct' : D.levels[j'].IsCupEnd t'.1.2 := by simpa [ht'] using hq'
  have hs1 : s.1.1 = j + 1 := by simp [hs]
  have hs1' : s'.1.1 = j + 1 := by simp [hs']
  have ht1 : t.1.1 = j' := by simp [ht]
  have ht1' : t'.1.1 = j' := by simp [ht']
  have key : D.componentOf z = D.componentOf s ↔ D.edge z = D.edge s ∨ D.edge z = D.edge s' := by
    cases hu : D.isUp s.1
    · rw [hu, Bool.not_false] at hud
      have aux := componentOf_eq_iff_aux D hj hj' hs1' hs1 hcs' hcs hud hu ht1' ht1 hct' hct
        het' het
      rw [show D.componentOf s = D.componentOf s' from (aux s).2 (Or.inr rfl), aux z, or_comm]
    · rw [hu, Bool.not_true] at hud
      exact componentOf_eq_iff_aux D hj hj' hs1 hs1' hcs hcs' hu hud ht1 ht1' hct hct' het het' z
  rw [key]
  constructor
  · intro he
    obtain ⟨r, u, hu, hr, hc, hcu, hu', hru⟩ : ∃ (r : ℕ → ℕ) (u : D.Strand),
        u.1 = (j + 1, r (j + 1)) ∧ D.edge z = D.edge u ∧
        (∀ c (hc : c < j'), j + 1 ≤ c →
          ¬ (D.levels[c]'(hc.trans hj')).IsCupEnd (r c) ∧
            (D.levels[c]'(hc.trans hj')).thru (r c) = r (c + 1)) ∧
        D.levels[j].IsCapEnd u.1.2 ∧ (D.levels[j'].IsCupEnd (r j')) ∧
        (∀ x, x = r z.1.1 → x = p z.1.1 ∨ x = q z.1.1) := by
      rcases he with he | he
      · exact ⟨p, s, hs, he, hpc, hcs, hp', fun x hx => Or.inl hx⟩
      · exact ⟨q, s', hs', he, hqc, hcs', hq', fun x hx => Or.inr hx⟩
    have hu1 : u.1.1 = j + 1 := by simp [hu]
    have h1 : j < z.1.1 := by
      refine D.lt_level_of_unborn hj.le z ?_
      rw [hr, D.edge_capEnd hu1 hj hcu]
      omega
    obtain ⟨v, hv, hev⟩ := path r u hu hc j' hjj le_rfl
    have h2 : z.1.1 ≤ j' := by
      have := (D.edge_cupEnd (s := v) (by simp [hv]; exact hj') (by simpa [hv] using hu')).2 z
        (by rw [hr, hev])
      simpa [hv] using this
    obtain ⟨w, hw, hew⟩ := path r u hu hc z.1.1 h1 h2
    have : z = w := D.edge_injective_level (by simp [hw]) (by rw [hr, hew])
    exact ⟨h1, h2, hru _ (by rw [this, hw])⟩
  · rintro ⟨h1, h2, h3⟩
    rcases h3 with h3 | h3
    · obtain ⟨w, hw, hew⟩ := path p s hs hpc z.1.1 h1 h2
      exact Or.inl (by rw [← hew, Subtype.ext (Prod.ext (by simp [hw]) (by simp [hw, h3]) :
        z.1 = w.1)])
    · obtain ⟨w, hw, hew⟩ := path q s' hs' hqc z.1.1 h1 h2
      exact Or.inr (by rw [← hew, Subtype.ext (Prod.ext (by simp [hw]) (by simp [hw, h3]) :
        z.1 = w.1)])

end SkeinStructure.LoopExpansion

open Kontsevich (Level)

namespace SkeinStructure.LoopExpansion

/-- The place of the left side of a ring round a pair, counted from the place of the pair, on the
cut `m` below its maximum. -/
def ringPairLeft (m : ℕ) : ℕ :=
  [2, 2, 2, 1, 1, 0, 0, 0, 1, 1, 2, 2, 2].getD (m - 1) 2

/-- The two sides of a ring go through its levels. -/
theorem thru_ringPairShapes (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    ∀ m (hm : m < (ringPairShapes t i hi).length), 0 < m → m < 13 →
      (¬ ((ringPairShapes t i hi)[m].IsCupEnd (i + ringPairLeft m)) ∧
        (ringPairShapes t i hi)[m].thru (i + ringPairLeft m) = i + ringPairLeft (m + 1)) ∧
      (¬ ((ringPairShapes t i hi)[m].IsCupEnd (i + 3)) ∧
        (ringPairShapes t i hi)[m].thru (i + 3) = i + 3) := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, hM, e⟩ := ringPairShapes_eq t i hi
  have mv : ∀ n p, (¬ (M n).IsCupEnd p) ∧ (M n).thru p = p := by
    intro n p
    obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
    rw [em]
    exact ⟨id, rfl⟩
  simp only [e]
  intro m hm h0 h13
  interval_cases m <;>
    first
      | (simp [ringPairLeft, mv]; done)
      | simp [ringPairLeft, Level.Shape.IsCupEnd, Level.Shape.thru]

variable {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k)

/-- **The component of a ring round a pair** has exactly the points of the ring. -/
theorem componentOf_eq_iff_ringPair {pre post : List Level.Shape} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels = pre ++ (ringPairShapes t i hi ++ post))
    {s : D.Strand} (hs : s.1 = (pre.length + 1, i + 2)) (z : D.Strand) :
    D.componentOf z = D.componentOf s ↔
      pre.length < z.1.1 ∧ z.1.1 ≤ pre.length + 13 ∧
        (z.1.2 = i + ringPairLeft (z.1.1 - pre.length) ∨ z.1.2 = i + 3) := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, -, e⟩ := ringPairShapes_eq t i hi
  have h14 : (ringPairShapes t i hi).length = 14 := by rw [e]; rfl
  have hlen : D.levels.length = pre.length + (14 + post.length) := by
    rw [hl, List.length_append, List.length_append, h14]
  have hget : ∀ m, m < 14 → ∀ h : pre.length + m < D.levels.length,
      ∃ h' : m < (ringPairShapes t i hi).length,
        D.levels[pre.length + m] = (ringPairShapes t i hi)[m] := by
    intro m hm h
    refine ⟨by omega, ?_⟩
    simp only [hl]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp
  refine componentOf_eq_iff_of_capEnd_of_cupEnd D
    (fun c => i + ringPairLeft (c - pre.length)) (fun _ => i + 3) (j := pre.length)
    (j' := pre.length + 13) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z
  · simp [ringPairLeft]
  · obtain ⟨_, h⟩ := hget 0 (by omega) (by omega)
    simp only [Nat.add_zero] at h
    simp [h, e, ringPairLeft, Level.Shape.IsCapEnd]
  · obtain ⟨_, h⟩ := hget 0 (by omega) (by omega)
    simp only [Nat.add_zero] at h
    simp [h, e, Level.Shape.IsCapEnd]
  · obtain ⟨_, h⟩ := hget 13 (by omega) (by omega)
    simp [h, e, ringPairLeft, Level.Shape.IsCupEnd]
  · obtain ⟨_, h⟩ := hget 13 (by omega) (by omega)
    simp [h, e, Level.Shape.IsCupEnd]
  · intro c hc hc1
    obtain ⟨m, rfl⟩ : ∃ m, c = pre.length + m := ⟨c - pre.length, by omega⟩
    obtain ⟨hm, h⟩ := hget m (by omega) (by omega)
    have := (thru_ringPairShapes t i hi m hm (by omega) (by omega)).1
    simpa [h, show pre.length + m + 1 - pre.length = m + 1 by omega] using this
  · intro c hc hc1
    obtain ⟨m, rfl⟩ : ∃ m, c = pre.length + m := ⟨c - pre.length, by omega⟩
    obtain ⟨hm, h⟩ := hget m (by omega) (by omega)
    simpa [h] using (thru_ringPairShapes t i hi m hm (by omega) (by omega)).2
  · simp [hs, ringPairLeft]

end SkeinStructure.LoopExpansion
