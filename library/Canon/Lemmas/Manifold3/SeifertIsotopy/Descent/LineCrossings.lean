/-
A periodic line read at its crossings with the sides of the strips.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelIn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineSteps

/-!
# The crossings of a line

A periodic line that changes sides at each of its finitely many crossings with the lines
`re = k / 2` in a period, and comes back to none of them between the same two spots, is cut by
them into steps across strips of the two parts in turn. If their word lies in the orbit of
`x ^ A * y ^ B` beside a residue that is no unit, the line keeps one level in the other part.

## Main results

* `Manifold3.SeifertIsotopy.exists_levelIn_of_word`
-/

open Set Function Complex
open FreeGroup (of)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The part of a strip moved by periods. -/
theorem stripPart_add_two_mul (k m : ℤ) : stripPart (k + 2 * m) = stripPart k := by
  simp [stripPart, Int.even_add]

/-- **A line with a word in the orbit is level.** -/
theorem exists_levelIn_of_word {α β : Fin 3 → ℤ} {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (hβi : 2 ≤ β i) (hai : IsCoprime (α i) (β i)) (hβj : 2 ≤ β j)
    (haj : IsCoprime (α j) (β j)) (hres : ¬β j ∣ α j - 1) (hres' : ¬β j ∣ α j + 1)
    {P Q : ℤ} (hP : 2 ≤ P) {c : ℝ → ℂ} (hc : Continuous c)
    (hper : ∀ t, c (t + 1) = c t + (P + Q * I)) (hoff : ∀ t, c t ∉ spots)
    (h0 : ∃ k : ℤ, (c 0).re = k / 2)
    (hfin : {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (c t).re = k / 2}.Finite)
    (hside : ∀ (x : ℝ) (m : ℤ), (c x).re = m / 2 → ∃ κ > 0, ∀ u₁ ∈ Ico (x - κ) x,
      ∀ u₂ ∈ Ioc x (x + κ), ((c u₁).re - m / 2) * ((c u₂).re - m / 2) < 0)
    (hret : ∀ (k : ℤ) (s t : ℝ), s < t → (c s).re = k / 2 → (c t).re = k / 2 →
      (∀ u ∈ Ioo s t, |(c u).re - k / 2| ∈ Ioo (0 : ℝ) (1 / 2)) → ⌊(c s).im⌋ ≠ ⌊(c t).im⌋)
    (hword : ∀ (n : ℕ) (ν : ℕ → ℝ) (κ m f : ℕ → ℤ), ν 0 = 0 → ν n = 1 →
      (∀ p < n, ν p ≤ ν (p + 1)) → (∀ p ≤ n, (c (ν p)).re = m p / 2 ∧ ⌊(c (ν p)).im⌋ = f p) →
      (∀ p < n, (m p = κ p ∨ m p = κ p + 1) ∧ (m (p + 1) = κ p ∨ m (p + 1) = κ p + 1) ∧
        MapsTo c (Icc (ν p) (ν (p + 1))) (spotStrip (κ p))) →
      ∃ (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ), IsConj ((List.range n).map fun p =>
        stepLetter α β i (κ p) (m (p + 1) - m p) (f (p + 1) - f p)).prod
          (φ (of 0 ^ A * of 1 ^ B))) :
    ∃ d, |α i + β i * d| = 1 ∧ (∀ k, stripPart k = i → IsLevelIn d k c) ∧
      ∃ k, stripPart k = i ∧ ∃ a b : ℝ, a < b ∧
        ((c a).re = (k : ℝ) / 2 ∧ (c b).re = ((k : ℝ) + 1) / 2 ∨
          (c a).re = ((k : ℝ) + 1) / 2 ∧ (c b).re = (k : ℝ) / 2) ∧
        ∀ u ∈ Ioo a b, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
  -- the crossings
  set S : Set ℝ := {r | ∃ k : ℤ, r = k / 2} with hS
  set e : ℝ → ℝ := fun t => Int.fract (c t).re with he
  have heS : ∀ t, e t ∈ S ↔ ∃ k : ℤ, (c t).re = k / 2 := fun t => by
    simp only [he, hS, mem_setOf_eq, Int.fract]
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k + 2 * ⌊(c t).re⌋, by push_cast; linarith⟩
    · exact ⟨k - 2 * ⌊(c t).re⌋, by push_cast; linarith⟩
  have hep : Periodic e 1 := fun t => by simp [he, hper]
  obtain ⟨n, ν, hn, hν, hνn, hν0, hνlt, -, hνS, hνoff⟩ :=
    exists_cut_times (e := e) hep (S := S)
      (hfin.subset fun t ht => ⟨ht.1, (heS t).1 ht.2⟩) ⟨0, (heS 0).2 h0⟩
  have hcr : ∀ q, ∀ t ∈ Ioo (ν q) (ν (q + 1)), ¬∃ k : ℤ, (c t).re = k / 2 := fun q t ht h =>
    hνoff q t ht ((heS t).2 h)
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hzero : ν 0 = 0 := by
    refine (hν0.1.eq_or_lt).elim Eq.symm fun hlt => absurd ?_ (hcr n 1 ⟨(hνlt n (by omega)).2, ?_⟩)
    · obtain ⟨k, hk⟩ := h0
      exact ⟨k + 2 * P, by rw [show (1 : ℝ) = 0 + 1 by ring, hper]; simp [hk]; ring⟩
    · have := hνn 0
      rw [zero_add] at this
      linarith
  choose m hm using fun q => (heS (ν q)).1 (hνS q)
  set μ : ℕ → ℝ := fun q => (ν q + ν (q + 1)) / 2 with hμ
  have hμin : ∀ q, μ q ∈ Ioo (ν q) (ν (q + 1)) := fun q => by
    have := hν (Nat.lt_succ_self q)
    constructor <;> simp only [hμ] <;> linarith
  set κ : ℕ → ℤ := fun q => ⌊2 * (c (μ q)).re⌋ with hκ
  set f : ℕ → ℤ := fun q => ⌊(c (ν q)).im⌋ with hf
  -- the strip of a step
  have hopen : ∀ q, ∀ t ∈ Ioo (ν q) (ν (q + 1)),
      (c t).re ∈ Ioo ((κ q : ℝ) / 2) ((κ q + 1) / 2) := by
    intro q t ht
    have h1 := Int.floor_le (2 * (c (μ q)).re)
    have h2 := Int.lt_floor_add_one (2 * (c (μ q)).re)
    have key : ∀ k : ℤ, ((k : ℝ) / 2 - (c t).re) * ((k : ℝ) / 2 - (c (μ q)).re) ≤ 0 → False := by
      intro k hk
      obtain ⟨w, hw, hwe⟩ : ∃ w ∈ uIcc t (μ q), (c w).re = k / 2 :=
        intermediate_value_uIcc (a := t) (b := μ q) (f := fun w => (c w).re)
          (continuous_re.comp hc).continuousOn (by
            rcases mul_nonpos_iff.1 hk with ⟨a, b⟩ | ⟨a, b⟩
            · exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
            · exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩)
      exact hcr q w (ordConnected_Ioo.uIcc_subset ht (hμin q) hw) ⟨k, hwe⟩
    have h1' : (κ q : ℝ) / 2 ≤ (c (μ q)).re := by simp only [hκ]; linarith
    have h2' : (c (μ q)).re < ((κ q : ℝ) + 1) / 2 := by simp only [hκ]; linarith
    constructor <;> by_contra h <;> rw [not_lt] at h
    · exact key (κ q) (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · exact key (κ q + 1) (mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith)
        (by push_cast; linarith))
  have hmaps : ∀ q, MapsTo c (Icc (ν q) (ν (q + 1))) (spotStrip (κ q)) := fun q => by
    rw [← closure_Ioo (hν (Nat.lt_succ_self q)).ne]
    refine (MapsTo.closure (fun t ht => ?_) hc).mono_right (isClosed_spotStrip _).closure_subset
    exact Ioo_subset_Icc_self (hopen q t ht)
  have hmem : ∀ q, (m q = κ q ∨ m q = κ q + 1) ∧ (m (q + 1) = κ q ∨ m (q + 1) = κ q + 1) := by
    have hone : ∀ {m k : ℤ} {z : ℂ}, z.re = m / 2 → z ∈ spotStrip k → m = k ∨ m = k + 1 := by
      intro m k z hz h
      obtain ⟨h1, h2⟩ := h
      rw [hz] at h1 h2
      have e1 : (k : ℝ) ≤ m := by linarith
      have e2 : (m : ℝ) ≤ (k + 1 : ℤ) := by push_cast; linarith
      norm_cast at e1 e2
      omega
    exact fun q =>
      ⟨hone (hm q) (hmaps q (left_mem_Icc.2 (hν (Nat.lt_succ_self q)).le)),
        hone (hm (q + 1)) (hmaps q (right_mem_Icc.2 (hν (Nat.lt_succ_self q)).le))⟩
  have hnext : ∀ q, κ (q + 1) ≠ κ q := by
    intro q hκe
    obtain ⟨ρ, hρ, hneg⟩ := hside _ _ (hm (q + 1))
    obtain ⟨u₁, h1, h1'⟩ := exists_between
      (max_lt (show ν (q + 1) - ρ < ν (q + 1) by linarith) (hν (Nat.lt_succ_self q)))
    obtain ⟨u₂, h2, h2'⟩ := exists_between
      (lt_min (show ν (q + 1) < ν (q + 1) + ρ by linarith) (hν (Nat.lt_succ_self (q + 1))))
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2'
    have a := hopen q u₁ ⟨h1.2, h1'⟩
    have b := hopen (q + 1) u₂ ⟨h2, h2'.2⟩
    rw [hκe] at b
    have := hneg u₁ ⟨h1.1.le, h1'⟩ u₂ ⟨h2, h2'.1.le⟩
    rcases (hmem q).2 with h | h <;> rw [h] at this <;> push_cast at this <;>
      nlinarith [a.1, a.2, b.1, b.2]
  have hnull : ∀ q, m (q + 1) = m q → f (q + 1) ≠ f q := by
    intro q hme
    refine (hret (m q) _ _ (hν (Nat.lt_succ_self q)) (hm q) (hme ▸ hm (q + 1)) fun u hu => ?_).symm
    have := hopen q u hu
    obtain ⟨h1, h2⟩ := this
    rcases (hmem q).1 with h | h <;> rw [h] <;> push_cast
    · rw [abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hshift : ∀ q, κ (q + (n + 1)) = κ q + 2 * P ∧ m (q + (n + 1)) = m q + 2 * P ∧
      f (q + (n + 1)) = f q + Q := by
    intro q
    refine ⟨?_, ?_, by simp [hf, hνn, hper]⟩
    · simp only [hκ, hμ]
      rw [show q + (n + 1) + 1 = q + 1 + (n + 1) by ring, hνn, hνn,
        show (ν q + 1 + (ν (q + 1) + 1)) / 2 = (ν q + ν (q + 1)) / 2 + 1 by ring, hper,
        ← Int.floor_add_intCast]
      congr 1
      simp
      ring
    · have h1 := hm (q + (n + 1))
      rw [hνn, hper] at h1
      simp [hm q] at h1
      exact_mod_cast (show (m (q + (n + 1)) : ℝ) = m q + 2 * P by linarith)
  -- the level
  obtain ⟨φ, A, B, hconj⟩ := hword (n + 1) ν κ m f hzero (by simpa [hzero] using hνn 0)
    (fun p _ => (hν (Nat.lt_succ_self p)).le) (fun p _ => ⟨hm p, rfl⟩)
    fun p _ => ⟨(hmem p).1, (hmem p).2, hmaps p⟩
  obtain ⟨d, hd, hall⟩ := exists_shift_of_sides φ A B hi hj hij hβi hai hβj haj hres hres' hP
    hshift hmem hnext hnull hconj
  have hforward : ∀ k s t, stripPart k = i → 0 ≤ s → s < t → c s ∈ stripSides k →
      c t ∈ stripSides k → (∀ u ∈ Ioo s t, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
      sideLevel d k (c s) = sideLevel d k (c t) := by
    intro k s t hk hs hst hcs hct hin
    have hint : ∀ {k : ℤ} {z : ℂ}, z ∈ stripSides k → ∃ l : ℤ, z.re = l / 2 := fun {k z} h =>
      h.elim (fun h => ⟨k, h⟩) fun h => ⟨k + 1, by simpa using h⟩
    have hex : ∃ q, s < ν (q + 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt s
      refine ⟨N * (n + 1), lt_of_lt_of_le hN ?_⟩
      refine le_trans ?_ (hν.monotone (Nat.le_succ _))
      suffices ∀ N : ℕ, ν (N * (n + 1)) = N by rw [this]
      intro N
      induction N with
      | zero => simpa using hzero
      | succ N ih => rw [Nat.succ_mul, hνn, ih]; push_cast; ring
    classical
    obtain ⟨q, hsq, hle⟩ : ∃ q, s < ν (q + 1) ∧ ν q ≤ s := by
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, hzero]; exact hs
      · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
        rw [Nat.sub_add_cancel h, not_lt] at this
        exact this
    obtain rfl : s = ν q :=
      hle.eq_or_lt.elim Eq.symm fun h => absurd (hint hcs) (hcr q s ⟨h, hsq⟩)
    obtain rfl : t = ν (q + 1) := by
      rcases lt_trichotomy t (ν (q + 1)) with h | h | h
      · exact absurd (hint hct) (hcr q t ⟨hst, h⟩)
      · exact h
      · obtain ⟨h1, h2⟩ := hin _ ⟨hsq, h⟩
        rw [hm] at h1 h2
        have e1 : (k : ℝ) < m (q + 1) := by linarith
        have e2 : (m (q + 1) : ℝ) < (k + 1 : ℤ) := by push_cast; linarith
        norm_cast at e1 e2
        omega
    obtain rfl : k = κ q := by
      obtain ⟨a1, a2⟩ := hopen q _ (hμin q)
      obtain ⟨b1, b2⟩ := hin _ (hμin q)
      have e1 : (k : ℝ) < (κ q + 1 : ℤ) := by push_cast; linarith
      have e2 : (κ q : ℝ) < (k + 1 : ℤ) := by push_cast; linarith
      norm_cast at e1 e2
      omega
    obtain ⟨h1, h2, h3⟩ := hall q hk
    simp only [sideLevel, hm q, hm (q + 1), h1, h2]
    rw [show ⌊(c (ν (q + 1))).im⌋ = ⌊(c (ν q)).im⌋ + d from h3]
    push_cast
    ring
  refine ⟨d, hd, fun k hk => isLevelIn_of_passages hc hoff fun s t hst hs ht hin => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (-s)
    have hmove : ∀ x, c (x + N) = c x + (((N * P : ℤ) : ℂ) + ((N * Q : ℤ) : ℂ) * I) := fun x => by
      clear hN
      induction N with
      | zero => simp
      | succ N ih => rw [Nat.cast_succ, ← add_assoc, hper, ih]; push_cast; ring
    have := hforward (k + 2 * (N * P)) (s + N) (t + N)
      (by rw [stripPart_add_two_mul, hk]) (by linarith) (by linarith)
      (by rw [hmove]; exact (add_mem_stripSides_iff _ _ _ _).2 hs)
      (by rw [hmove]; exact (add_mem_stripSides_iff _ _ _ _).2 ht) fun u hu => by
        obtain ⟨h1, h2⟩ := hin (u - N) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [show u = u - N + N by ring, hmove]
        simp
        constructor <;> linarith
    rwa [hmove, hmove, sideLevel_add, sideLevel_add, add_left_inj] at this
  · obtain ⟨q, hq⟩ : ∃ q, stripPart (κ q) = i := by
      have h1 := (hmem 0).2
      have h2 := (hmem 1).1
      have h3 := hnext 0
      rw [zero_add] at h1 h3
      by_cases h : stripPart (κ 0) = i
      · exact ⟨0, h⟩
      · refine ⟨1, ?_⟩
        rcases (show κ 1 = κ 0 + 1 ∨ κ 1 = κ 0 - 1 by omega) with e | e <;> rw [e] <;>
          revert h <;> unfold stripPart <;> fin_cases i <;>
            simp [Int.even_add_one, parity_simps] at hi ⊢
    obtain ⟨h1, h2, -⟩ := hall q hq
    refine ⟨κ q, hq, ν q, ν (q + 1), hν (Nat.lt_succ_self q), Or.inl ⟨?_, ?_⟩, hopen q⟩
    · rw [hm q, h1]
    · rw [hm (q + 1), h2]
      push_cast
      rfl

end Manifold3.SeifertIsotopy

end
