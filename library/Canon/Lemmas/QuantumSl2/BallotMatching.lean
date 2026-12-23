import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

/-!
# Ballot words and crossingless matchings

A word in the letters `0` (a step up) and `1` (a step down) is a ballot word when none of its
prefixes has more steps down than steps up. A ballot word of `2n` letters that returns to height
zero is the word of a crossingless matching of its `2n` positions: each `0` is joined to the `1`
at which the path first returns to the height it left.

* `QuantumSl2.Ballot.height`: the height of a word after its first `j` letters.
* `QuantumSl2.Ballot.IsArc`: two positions are the ends of an arc of the word.
* `QuantumSl2.Ballot.exists_crossinglessMatching`: a ballot word of height zero is the word of a
  crossingless matching.
-/

namespace QuantumSl2.Ballot

variable {m : ℕ}

/-- The step of a letter: `1` for `0` and `-1` for `1`. -/
def step (x : Fin 2) : ℤ := if x = 0 then 1 else -1

theorem step_zero : step 0 = 1 := rfl

theorem step_one : step 1 = -1 := rfl

/-- The height of the word `f` after its first `j` letters. -/
def height (f : Fin m → Fin 2) (j : ℕ) : ℤ := ∑ i : Fin m, if (i : ℕ) < j then step (f i) else 0

theorem height_zero (f : Fin m → Fin 2) : height f 0 = 0 := by
  simp [height]

theorem height_succ (f : Fin m → Fin 2) {j : ℕ} (hj : j < m) :
    height f (j + 1) = height f j + step (f ⟨j, hj⟩) := by
  classical
  have h : ∀ i : Fin m, (if (i : ℕ) < j + 1 then step (f i) else 0) =
      (if (i : ℕ) < j then step (f i) else 0) + if i = ⟨j, hj⟩ then step (f i) else 0 := by
    intro i
    by_cases h1 : (i : ℕ) < j
    · have h2 : i ≠ ⟨j, hj⟩ := fun e => ne_of_lt h1 (congrArg Fin.val e)
      rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1), if_neg h2, add_zero]
    · by_cases h2 : i = ⟨j, hj⟩
      · rw [if_neg h1, if_pos h2, if_pos (by rw [h2]; exact Nat.lt_succ_self j), zero_add]
      · have h3 : ¬ (i : ℕ) < j + 1 := fun h3 =>
          h2 (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h3) (not_lt.1 h1)))
        rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
  unfold height
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem height_of_le (f : Fin m → Fin 2) {j : ℕ} (hj : m ≤ j) : height f j = height f m := by
  unfold height
  exact Finset.sum_congr rfl fun i _ => by rw [if_pos (i.isLt.trans_le hj), if_pos i.isLt]

theorem height_snoc (f : Fin m → Fin 2) (x : Fin 2) (j : ℕ) :
    height (Fin.snoc f x : Fin (m + 1) → Fin 2) j = height f j + if m < j then step x else 0 := by
  unfold height
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

/-- The positions `i < j` are the two ends of an arc of the word `f`: a step up at `i`, a step
down at `j`, after which the path is back at the height it had before `i` for the first time. -/
def IsArc (f : Fin m → Fin 2) (i j : Fin m) : Prop :=
  i < j ∧ f i = 0 ∧ f j = 1 ∧ height f (j + 1) = height f i ∧
    ∀ t : ℕ, (i : ℕ) < t → t ≤ j → height f i < height f t

theorem IsArc.right_unique {f : Fin m → Fin 2} {i j j' : Fin m} (h : IsArc f i j)
    (h' : IsArc f i j') : j = j' := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  obtain ⟨h1', -, -, h4', h5'⟩ := h'
  rw [Fin.lt_def] at h1 h1'
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · rw [Fin.lt_def] at hlt
    have := h5' (j + 1) (by omega) (by omega)
    omega
  · exact heq
  · rw [Fin.lt_def] at hgt
    have := h5 (j' + 1) (by omega) (by omega)
    omega

theorem IsArc.left_unique {f : Fin m → Fin 2} {i i' j : Fin m} (h : IsArc f i j)
    (h' : IsArc f i' j) : i = i' := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  obtain ⟨h1', -, -, h4', h5'⟩ := h'
  rw [Fin.lt_def] at h1 h1'
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · rw [Fin.lt_def] at hlt
    have := h5 i' hlt (by omega)
    omega
  · exact heq
  · rw [Fin.lt_def] at hgt
    have := h5' i hgt (by omega)
    omega

/-- In a ballot word of height zero every step up is the left end of an arc. -/
theorem exists_isArc_of_eq_zero {f : Fin m → Fin 2} (hb : ∀ j, 0 ≤ height f j)
    (h0 : height f m = 0) {i : Fin m} (hi : f i = 0) : ∃ j, IsArc f i j := by
  classical
  have hi1 : height f (i + 1) = height f i + 1 := by
    rw [height_succ f i.isLt, Fin.eta, hi, step_zero]
  have hlt : (i : ℕ) + 1 < m := by
    by_contra hc
    have e : (i : ℕ) + 1 = m := by have := i.isLt; omega
    rw [e, h0] at hi1
    have := hb i
    omega
  have hlast : (i : ℕ) < m - 1 ∧ height f (m - 1 + 1) ≤ height f i :=
    ⟨by omega, by rw [Nat.sub_add_cancel (by omega), h0]; exact hb i⟩
  have hex : ∃ t, (i : ℕ) < t ∧ height f (t + 1) ≤ height f i := ⟨m - 1, hlast⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hjm : Nat.find hex < m := by
    have := Nat.find_min' hex hlast
    omega
  have hall : ∀ t : ℕ, (i : ℕ) < t → t ≤ Nat.find hex → height f i < height f t := by
    intro t ht1 ht2
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ht1) with e | e
    · rw [← e, Nat.succ_eq_add_one, hi1]
      omega
    · have hmin := Nat.find_min hex (m := t - 1) (by omega)
      rw [not_and, Nat.sub_add_cancel (by omega)] at hmin
      exact not_le.1 (hmin (by omega))
  have hstep := height_succ f hjm
  have htop := hall _ h1 le_rfl
  have hj : f ⟨Nat.find hex, hjm⟩ = 1 := by
    rcases Fin.exists_fin_two.1 ⟨f ⟨Nat.find hex, hjm⟩, rfl⟩ with e | e
    · rw [e, step_zero] at hstep
      omega
    · exact e
  rw [hj, step_one] at hstep
  exact ⟨⟨Nat.find hex, hjm⟩, h1, hi, hj, by simp only; omega, hall⟩

/-- In a ballot word every step down is the right end of an arc. -/
theorem exists_isArc_of_eq_one {f : Fin m → Fin 2} (hb : ∀ j, 0 ≤ height f j) {j : Fin m}
    (hj : f j = 1) : ∃ i, IsArc f i j := by
  classical
  have hj1 : height f (j + 1) = height f j - 1 := by
    rw [height_succ f j.isLt, Fin.eta, hj, step_one]
    ring
  have hQ0 : height f 0 ≤ height f (j + 1) := by
    rw [height_zero]
    exact hb _
  have hspec : height f (Nat.findGreatest (fun t => height f t ≤ height f (j + 1)) j) ≤
      height f (j + 1) :=
    Nat.findGreatest_spec (P := fun t => height f t ≤ height f (j + 1)) (Nat.zero_le _) hQ0
  have hle : Nat.findGreatest (fun t => height f t ≤ height f (j + 1)) j ≤ j :=
    Nat.findGreatest_le _
  have hgreat : ∀ t : ℕ, Nat.findGreatest (fun t => height f t ≤ height f (j + 1)) j < t → t ≤ j →
      height f (j + 1) < height f t := fun t ht1 ht2 =>
    not_le.1 (Nat.findGreatest_is_greatest ht1 ht2)
  generalize Nat.findGreatest (fun t => height f t ≤ height f (j + 1)) j = i₀ at hspec hle hgreat
  have hne : i₀ ≠ j := fun e => by
    rw [e] at hspec
    omega
  have hlt : i₀ < (j : ℕ) := lt_of_le_of_ne hle hne
  have him : i₀ < m := hlt.trans j.isLt
  have hstep := height_succ f him
  have hnext := hgreat (i₀ + 1) (Nat.lt_succ_self _) hlt
  have hi : f ⟨i₀, him⟩ = 0 := by
    rcases Fin.exists_fin_two.1 ⟨f ⟨i₀, him⟩, rfl⟩ with e | e
    · exact e
    · rw [e, step_one] at hstep
      omega
  rw [hi, step_zero] at hstep
  have heq : height f (j + 1) = height f i₀ := by omega
  exact ⟨⟨i₀, him⟩, hlt, hi, hj, heq, fun t ht1 ht2 => by
    have := hgreat t ht1 ht2
    simp only
    omega⟩

/-- A ballot word of `2n` letters and of height zero is the word of a crossingless matching: the
left ends of its arcs are the positions of the letter `0`. -/
theorem exists_crossinglessMatching {n : ℕ} {f : Fin (2 * n) → Fin 2}
    (hb : ∀ j, 0 ≤ height f j) (h0 : height f (2 * n) = 0) :
    ∃ a : CrossinglessMatching n, ∀ i, i < a.pair i ↔ f i = 0 := by
  classical
  have hex : ∀ i, ∃ j, (f i = 0 ∧ IsArc f i j) ∨ (f i = 1 ∧ IsArc f j i) := by
    intro i
    rcases Fin.exists_fin_two.1 ⟨f i, rfl⟩ with h | h
    · obtain ⟨j, hj⟩ := exists_isArc_of_eq_zero hb h0 h
      exact ⟨j, Or.inl ⟨h, hj⟩⟩
    · obtain ⟨j, hj⟩ := exists_isArc_of_eq_one hb h
      exact ⟨j, Or.inr ⟨h, hj⟩⟩
  choose p hp using hex
  have hp0 : ∀ i, f i = 0 → IsArc f i (p i) := fun i h =>
    (hp i).elim (fun h' => h'.2) fun h' => absurd (h.symm.trans h'.1) (by decide)
  have hp1 : ∀ i, f i = 1 → IsArc f (p i) i := fun i h =>
    (hp i).elim (fun h' => absurd (h.symm.trans h'.1) (by decide)) fun h' => h'.2
  have hcases : ∀ i, f i = 0 ∨ f i = 1 := fun i => Fin.exists_fin_two.1 ⟨f i, rfl⟩
  have hinv : Function.Involutive p := by
    intro i
    rcases hcases i with h | h
    · have h1 := hp0 i h
      exact (hp1 (p i) h1.2.2.1).left_unique h1
    · have h1 := hp1 i h
      exact (hp0 (p i) h1.2.1).right_unique h1
  have hzero : ∀ i, i < p i → f i = 0 := fun i hi => by
    rcases hcases i with h | h
    · exact h
    · exact absurd (hp1 i h).1 (lt_asymm hi)
  refine ⟨⟨p, hinv, fun i e => ?_, fun i j hij hj hpp => ?_⟩,
    fun i => ⟨hzero i, fun h => (hp0 i h).1⟩⟩
  · rcases hcases i with h | h
    · exact (ne_of_lt (hp0 i h).1) e.symm
    · exact (ne_of_lt (hp1 i h).1) e
  · have h1 := hp0 i (hzero i (hij.trans hj))
    have h2 := hp0 j (hzero j (hj.trans hpp))
    have a := h1.2.2.2.2 j hij (le_of_lt hj)
    have b := h2.2.2.2.2 (p i + 1) (Nat.lt_succ_of_lt hj) (Nat.succ_le_of_lt hpp)
    rw [h1.2.2.2.1] at b
    exact lt_asymm a b

end QuantumSl2.Ballot
