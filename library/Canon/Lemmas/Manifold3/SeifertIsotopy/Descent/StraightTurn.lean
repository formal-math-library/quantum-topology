/-
The closure of a straight return as a straight line.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BankTurn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightLine

/-!
# The closure of a straight return

A return to the translate of its spot by `p + q I` is straight if it passes the sides between in
turn. Closed by either arc of the bottom circle it is homotopic in the level to a straight line
whose heights on these sides have the integral parts of those of the return, and that at the
spot the height of the spot or one less, as the arc chosen passes above or below it.

## Main definitions

* `Manifold3.SeifertIsotopy.IsStraightReturn`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_straight_closures`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_crossing_closure`,
  `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_straight_closure`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The curve `c` runs from the side `re = k / 2` at `a` to `re = k / 2 + p` at `b` and is on the
sides between in turn at the times `s 1`, …, `s (2 p - 1)`. -/
structure IsStraightReturn (c : ℝ → ℂ) (a b : ℝ) (k p : ℤ) (s : ℤ → ℝ) : Prop where
  /-- The first time is the start. -/
  first : s 0 = a
  /-- The last time is the end. -/
  last : s (2 * p) = b
  /-- The times increase. -/
  lt_succ : ∀ j, 0 ≤ j → j < 2 * p → s j < s (j + 1)
  /-- At its time the curve is on the side. -/
  re_eq : ∀ j, 0 ≤ j → j ≤ 2 * p → (c (s j)).re = (k + j : ℤ) / 2
  /-- Between two times it is in the open strip. -/
  re_mem : ∀ j, 0 ≤ j → j < 2 * p → ∀ t ∈ Ioo (s j) (s (j + 1)),
    (c t).re ∈ Ioo (((k + j : ℤ) : ℝ) / 2) (((k + j : ℤ) + 1) / 2)

namespace IsStraightReturn

variable {c : ℝ → ℂ} {a b : ℝ} {k p : ℤ} {s : ℤ → ℝ}

theorem lt_of_lt (h : IsStraightReturn c a b k p s) {i j : ℤ} (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 2 * p) : s i < s j := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + 1 + n := ⟨(j - i - 1).toNat, by omega⟩
  clear hij
  induction n with
  | zero => simpa using h.lt_succ i hi (by push_cast at hj; omega)
  | succ n ih =>
    push_cast at hj ⊢
    rw [show i + 1 + ((n : ℤ) + 1) = i + 1 + n + 1 by ring]
    exact (ih (by omega)).trans (h.lt_succ _ (by omega) (by omega))

theorem le_of_le (h : IsStraightReturn c a b k p s) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j)
    (hj : j ≤ 2 * p) : s i ≤ s j :=
  hij.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => (h.lt_of_lt hi e hj).le

/-- A time between the ends is one of the times or in one of the open intervals. -/
theorem exists_index (h : IsStraightReturn c a b k p s) (hp : 0 < p) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ j, 0 ≤ j ∧ j < 2 * p ∧ t ∈ Ico (s j) (s (j + 1)) := by
  have key : ∀ n : ℕ, (n : ℤ) ≤ 2 * p → t < s n → ∃ j : ℤ, 0 ≤ j ∧ j < n ∧ t ∈ Ico (s j) (s (j + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _ h0
      rw [Nat.cast_zero, h.first] at h0
      exact absurd ht.1 (not_le.2 h0)
    | succ n ih =>
      intro hn hts
      push_cast at hn hts ⊢
      by_cases hle : t < s n
      · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) hle
        exact ⟨j, h1, by omega, h3⟩
      · exact ⟨n, by omega, by omega, not_lt.1 hle, hts⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 2 * p := ⟨(2 * p).toNat, by omega⟩
  rw [← hN]
  exact key N hN.le (by rw [hN, h.last]; exact ht.2)

/-- Past the first side the curve stays beside or right of it. -/
theorem le_re (h : IsStraightReturn c a b k p s) (hp : 0 < p) {j : ℤ} (hj : 0 ≤ j)
    (hj' : j ≤ 2 * p) {t : ℝ} (ht : t ∈ Icc (s j) b) : ((k + j : ℤ) : ℝ) / 2 ≤ (c t).re := by
  rcases ht.2.eq_or_lt with rfl | hb
  · rw [← h.last, h.re_eq _ (by omega) le_rfl]
    push_cast
    have : (j : ℝ) ≤ 2 * p := by exact_mod_cast hj'
    linarith
  obtain ⟨i, h0, h1, hi⟩ := h.exists_index hp
    ⟨(h.first.ge.trans (h.le_of_le le_rfl hj hj')).trans ht.1, hb⟩
  have hij : j ≤ i := by
    by_contra hlt
    have := h.le_of_le (i := i + 1) (by omega) (show i + 1 ≤ j by omega) hj'
    linarith [hi.2, ht.1]
  have hc : ((k + j : ℤ) : ℝ) ≤ ((k + i : ℤ) : ℝ) := by exact_mod_cast (by omega : k + j ≤ k + i)
  rcases hi.1.eq_or_lt with e | e
  · rw [← e, h.re_eq i h0 h1.le]
    linarith
  · linarith [(h.re_mem i h0 h1 t ⟨e, hi.2⟩).1]

/-- Before a side the curve stays beside or left of it. -/
theorem re_le (h : IsStraightReturn c a b k p s) (hp : 0 < p) {j : ℤ} (hj : 0 ≤ j)
    (hj' : j ≤ 2 * p) {t : ℝ} (ht : t ∈ Icc a (s j)) : (c t).re ≤ ((k + j : ℤ) : ℝ) / 2 := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [h.re_eq j hj hj']
  obtain ⟨i, h0, h1, hi⟩ := h.exists_index hp
    ⟨ht.1, hlt.trans_le ((h.le_of_le hj hj' le_rfl).trans_eq h.last)⟩
  have hij : i < j := by
    by_contra hle
    have := h.le_of_le hj (show j ≤ i by omega) h1.le
    linarith [hi.1]
  have hc : ((k + i : ℤ) : ℝ) + 1 ≤ ((k + j : ℤ) : ℝ) := by
    exact_mod_cast (by omega : k + i + 1 ≤ k + j)
  rcases hi.1.eq_or_lt with e | e
  · rw [← e, h.re_eq i h0 h1.le]
    linarith
  · linarith [(h.re_mem i h0 h1 t ⟨e, hi.2⟩).2]

end IsStraightReturn

/-- Values on one period, increasing over it and into the next, extend to times. -/
theorem exists_periodic_times {n : ℤ} (hn : 0 < n) (k : ℤ) (f : ℤ → ℝ)
    (hlt : ∀ j, 0 ≤ j → j + 1 < n → f j < f (j + 1)) (hwrap : f (n - 1) < f 0 + 1) :
    ∃ τ : ℤ → ℝ, StrictMono τ ∧ (∀ m, τ (m + n) = τ m + 1) ∧
      ∀ j, 0 ≤ j → j < n → τ (k + j) = f j := by
  set τ : ℤ → ℝ := fun m => f ((m - k) % n) + ((m - k) / n : ℤ)
  have heq : ∀ j l : ℤ, 0 ≤ j → j < n → τ (k + j + l * n) = f j + l := fun j l h0 h1 => by
    simp only [τ]
    rw [show k + j + l * n - k = j + l * n by ring, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt h0 h1, Int.add_mul_ediv_right _ _ hn.ne', Int.ediv_eq_zero_of_lt h0 h1,
      zero_add]
  have hsplit : ∀ m : ℤ, ∃ j l : ℤ, 0 ≤ j ∧ j < n ∧ m = k + j + l * n := fun m =>
    ⟨(m - k) % n, (m - k) / n, Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, by
      linarith [Int.emod_add_mul_ediv (m - k) n, mul_comm ((m - k) / n) n]⟩
  refine ⟨τ, strictMono_int_of_lt_succ fun m => ?_, fun m => ?_, fun j h0 h1 => ?_⟩
  · obtain ⟨j, l, h0, h1, rfl⟩ := hsplit m
    rw [heq j l h0 h1]
    rcases eq_or_ne (j + 1) n with e | e
    · rw [show k + j + l * n + 1 = k + 0 + (l + 1) * n by rw [← e]; ring, heq 0 _ le_rfl hn,
        show j = n - 1 by omega]
      push_cast
      linarith
    · rw [show k + j + l * n + 1 = k + (j + 1) + l * n by ring, heq _ l (by omega) (by omega)]
      linarith [hlt j h0 (by omega)]
  · obtain ⟨j, l, h0, h1, rfl⟩ := hsplit m
    rw [show k + j + l * n + n = k + j + (l + 1) * n by ring, heq _ _ h0 h1, heq _ _ h0 h1]
    push_cast
    ring
  · simpa using heq j 0 h0 h1

/-- One period of sides suffices for crossing times. -/
theorem IsCrossingTimes.of_period {P Q : ℤ} {g : ℝ → ℂ} {τ : ℤ → ℝ} (hP : 0 < P) (k : ℤ)
    (hper : ∀ t, g (t + 1) = g t + (P + Q * I)) (hmono : StrictMono τ)
    (hadd : ∀ m, τ (m + 2 * P) = τ m + 1)
    (hre : ∀ m, k ≤ m → m < k + 2 * P → (g (τ m)).re = m / 2)
    (hmem : ∀ m, k ≤ m → m < k + 2 * P → ∀ t ∈ Ioo (τ m) (τ (m + 1)),
      (g t).re ∈ Ioo ((m : ℝ) / 2) ((m + 1) / 2)) :
    IsCrossingTimes P g τ := by
  have hshift : ∀ m l : ℤ, τ (m + l * (2 * P)) = τ m + l := fun m l => by
    induction l using Int.induction_on with
    | zero => simp
    | succ l ih =>
      rw [show m + ((l : ℤ) + 1) * (2 * P) = m + l * (2 * P) + 2 * P by ring, hadd, ih]
      push_cast; ring
    | pred l ih =>
      have h := hadd (m + (-(l : ℤ) - 1) * (2 * P))
      rw [show m + (-(l : ℤ) - 1) * (2 * P) + 2 * P = m + -(l : ℤ) * (2 * P) by ring, ih] at h
      push_cast at h ⊢
      linarith
  have hsplit : ∀ m : ℤ, ∃ m₀ l : ℤ, k ≤ m₀ ∧ m₀ < k + 2 * P ∧ m = m₀ + l * (2 * P) := fun m =>
    ⟨k + (m - k) % (2 * P), (m - k) / (2 * P),
      by linarith [Int.emod_nonneg (m - k) (show (2 * P) ≠ 0 by omega)],
      by linarith [Int.emod_lt_of_pos (m - k) (show 0 < 2 * P by omega)],
      by linarith [Int.emod_add_mul_ediv (m - k) (2 * P), mul_comm ((m - k) / (2 * P)) (2 * P)]⟩
  refine ⟨hmono, hadd, fun m => ?_, fun m t ht => ?_⟩
  · obtain ⟨m₀, l, h0, h1, rfl⟩ := hsplit m
    rw [hshift, line_add_intCast hper]
    simp [hre m₀ h0 h1]
    ring
  · obtain ⟨m₀, l, h0, h1, rfl⟩ := hsplit m
    rw [show m₀ + l * (2 * P) + 1 = m₀ + 1 + l * (2 * P) by ring, hshift, hshift] at ht
    obtain ⟨y, rfl⟩ : ∃ y, t = y + (l : ℤ) := ⟨t - l, by ring⟩
    have := hmem m₀ h0 h1 y ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [line_add_intCast hper]
    simp at this ⊢
    constructor <;> linarith [this.1, this.2]

/-- On the way from an angle left of the side to one right of it, above or below the spot, the
cosine changes its sign once. -/
private theorem exists_side_angle {φ ψ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2))
    (hψ : ψ ∈ Ioo (π / 2) (3 * π / 2)) (below : Bool) :
    ∃ φ' ρ : ℝ, φ' = φ + cond below (2 * π) 0 ∧ φ' ≠ ψ ∧ |φ' - ψ| < 2 * π ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      Real.cos (ψ + ρ * (φ' - ψ)) = 0 ∧ Real.sin (ψ + ρ * (φ' - ψ)) = cond below (-1) 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (u < ρ → Real.cos (ψ + u * (φ' - ψ)) < 0) ∧
        (ρ < u → 0 < Real.cos (ψ + u * (φ' - ψ))) := by
  obtain ⟨h1, h2⟩ := hφ
  obtain ⟨h3, h4⟩ := hψ
  cases below
  · set ρ := (π / 2 - ψ) / (φ - ψ)
    have e : ψ + ρ * (φ - ψ) = π / 2 := by
      simp only [ρ]; rw [div_mul_cancel₀ _ (by linarith)]; ring
    refine ⟨φ, ρ, (add_zero φ).symm, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩,
      ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩,
      by rw [e, Real.cos_pi_div_two], by rw [e, Real.sin_pi_div_two, cond_false],
      fun u hu => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith [hu.1])
    · exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hu.2], by nlinarith⟩
  · set ρ := (3 * π / 2 - ψ) / (φ + 2 * π - ψ)
    have e : ψ + ρ * (φ + 2 * π - ψ) = π / 2 + π := by
      simp only [ρ]; rw [div_mul_cancel₀ _ (by linarith)]; ring
    refine ⟨φ + 2 * π, ρ, rfl, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩,
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
      by rw [e, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero],
      by rw [e, Real.sin_add_pi, Real.sin_pi_div_two, cond_true],
      fun u hu => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hu.1]) (by nlinarith)
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [hu.2]⟩

/-- The turn line of a straight trimmed segment passes the sides in turn. -/
theorem IsStraightReturn.exists_crossingTimes {p q k : ℤ} {P : ℂ} {r : ℝ} {c : ℝ → ℂ}
    {a b t₁ t₂ : ℝ} {s : ℤ → ℝ} (hs : IsStraightReturn c a b k p s)
    (htrim : IsTrimmedSegment p q P r c t₁ t₂) (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hP : c a = P) (hp : 0 < p) :
    ∃ (φf : Bool → ℝ) (ψ : ℝ), φf true = φf false + 2 * π ∧
      turnPoint (P + (p + q * I)) 1 r ψ = c t₂ ∧ ∀ below, φf below ≠ ψ ∧
      |φf below - ψ| < 2 * π ∧ turnPoint P 1 r (φf below) = c t₁ ∧
      ∃ τ : ℤ → ℝ, IsCrossingTimes p (turnLine c t₁ t₂ P (p + q * I) 1 r (φf below) ψ) τ ∧
        (∀ j, 0 < j → j < 2 * p →
          (turnLine c t₁ t₂ P (p + q * I) 1 r (φf below) ψ (τ (k + j))).im = (c (s j)).im) ∧
        ⌊(turnLine c t₁ t₂ P (p + q * I) 1 r (φf below) ψ (τ (k + 2 * p))).im⌋ =
          ⌊P.im⌋ + q - cond below 1 0 := by
  have hr := htrim.pos
  have hr4 := htrim.small
  have hPre : P.re = (k : ℝ) / 2 := by
    rw [← hP, ← hs.first, hs.re_eq 0 le_rfl (by omega), add_zero]
  have hside : IsSpotSide P k 1 := ⟨htrim.mem, Or.inl ⟨rfl, hPre⟩⟩
  have hQ : IsSpotSide (P + (p + q * I)) (k + 2 * p) 1 := hside.add_lattice p q
  have hQre : (P + (p + q * I)).re = (k : ℝ) / 2 + p := by simp [hPre]
  -- the trimming is before the first side and after the last
  have hfirst : t₁ < s 1 := by
    by_contra hle
    have h1 := hs.le_re hp (j := 1) zero_le_one (by omega) ⟨not_lt.1 hle, ht₁.2.le⟩
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq htrim.left)).2
    rw [sub_re, hPre] at h2
    push_cast at h1
    linarith
  have hlast : s (2 * p - 1) < t₂ := by
    by_contra hle
    have h1 := hs.re_le hp (j := 2 * p - 1) (by omega) (by omega) ⟨ht₂.1.le, not_lt.1 hle⟩
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq htrim.right)).1
    rw [sub_re, hQre] at h2
    push_cast at h1
    linarith
  have hstrip : ∀ j, 0 ≤ j → j < 2 * p → ∀ t, s j < t → t < s (j + 1) →
      (c t).re ∈ Ioo (((k : ℝ) + j) / 2) (((k : ℝ) + j + 1) / 2) := fun j h0 h1 t h h' => by
    simpa using hs.re_mem j h0 h1 t ⟨h, h'⟩
  have hin1 : ∀ t ∈ Icc t₁ t₂, t < s 1 → (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) :=
    fun t ht h1 => by
      simpa using hstrip 0 le_rfl (by omega) t (hs.first.trans_lt (ht₁.1.trans_le ht.1))
        (by simpa using h1)
  have hin2 : ∀ t ∈ Icc t₁ t₂, s (2 * p - 1) < t →
      (c t).re ∈ Ioo ((k : ℝ) / 2 + p - 1 / 2) ((k : ℝ) / 2 + p) := fun t ht h1 => by
    have := hstrip (2 * p - 1) (by omega) (by omega) t h1 (by
      simpa [hs.last] using ht.2.trans_lt ht₂.2)
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  -- the angles
  obtain ⟨φ₀, hφ₀, ⟨-, hφI⟩ | ⟨hφn, -⟩⟩ := hside.exists_angle hr hr4 htrim.left
  swap
  · exact absurd (hin1 t₁ (left_mem_Icc.2 htrim.lt.le) hfirst) hφn
  obtain ⟨ψ, hψ, ⟨hψi, -⟩ | ⟨-, hψI⟩⟩ := hQ.exists_angle hr hr4 htrim.right
  · have h2 := (hin2 t₂ (right_mem_Icc.2 htrim.lt.le) hlast).2
    have h1 := hψi.1
    push_cast at h1
    linarith
  have hψI' : ψ ∈ Ioo (π / 2) (3 * π / 2) := by
    have h2 := (hin2 t₂ (right_mem_Icc.2 htrim.lt.le) hlast).2
    rw [← hψ, turnPoint_re, hQre] at h2
    refine ⟨lt_of_le_of_ne hψI.1 fun e => ?_, lt_of_le_of_ne hψI.2 fun e => ?_⟩
    · rw [← e, Real.cos_pi_div_two] at h2; simp at h2
    · rw [e, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two] at h2
      simp at h2
  refine ⟨fun below => φ₀ + cond below (2 * π) 0, ψ, by simp, hψ, fun below => ?_⟩
  obtain ⟨φ, ρ, hφeq, hne, hlt, hρ, hcos0, hsin, hcos⟩ := exists_side_angle hφI hψI' below
  have hφ : turnPoint P 1 r φ = c t₁ := by
    rw [hφeq]
    cases below
    exacts [(congrArg _ (add_zero φ₀)).trans hφ₀, (turnPoint_add_two_pi _ _ _ _).trans hφ₀]
  simp only [← hφeq]
  refine ⟨hne, hlt, hφ, ?_⟩
  have hseg : ∀ {y}, y ∈ Icc (0 : ℝ) (1 / 2) →
      turnLine c t₁ t₂ P (p + q * I) 1 r φ ψ y = c (t₁ + 2 * y * (t₂ - t₁)) :=
    turnLine_of_mem_segment c t₁ t₂ P _ 1 r φ ψ
  have harc : ∀ {y}, y ∈ Icc (1 / 2 : ℝ) 1 → turnLine c t₁ t₂ P (p + q * I) 1 r φ ψ y =
      turnPoint (P + (p + q * I)) 1 r (ψ + (2 * y - 1) * (φ - ψ)) :=
    turnLine_of_mem_arc hφ hψ
  have hper : ∀ t, turnLine c t₁ t₂ P (p + q * I) 1 r φ ψ (t + 1) =
      turnLine c t₁ t₂ P (p + q * I) 1 r φ ψ t + (p + q * I) := fun t => by
    simpa using turnLine_add_int c t₁ t₂ P (p + q * I) 1 r φ ψ t 1
  -- the times
  have hΔ : 0 < 2 * (t₂ - t₁) := by linarith [htrim.lt]
  set x : ℤ → ℝ := fun j => (s j - t₁) / (2 * (t₂ - t₁))
  have hxt : ∀ j, t₁ + 2 * x j * (t₂ - t₁) = s j := fun j => by
    have := div_mul_cancel₀ (s j - t₁) hΔ.ne'
    simp only [x]
    linarith
  have hsin' : ∀ j, 0 < j → j < 2 * p → s j ∈ Ioo t₁ t₂ := fun j h0 h1 =>
    ⟨hfirst.trans_le (hs.le_of_le zero_le_one h0 h1.le),
      (hs.le_of_le h0.le (by omega) (by omega)).trans_lt hlast⟩
  have hx : ∀ j, 0 < j → j < 2 * p → x j ∈ Ioo (0 : ℝ) (1 / 2) := fun j h0 h1 =>
    ⟨div_pos (by linarith [(hsin' j h0 h1).1]) hΔ,
      (div_lt_iff₀ hΔ).2 (by linarith [(hsin' j h0 h1).2])⟩
  set f : ℤ → ℝ := fun j => if j + 1 = 2 * p then (1 + ρ) / 2 else x (j + 1)
  have hf : ∀ j, j + 1 < 2 * p → f j = x (j + 1) := fun j h1 => if_neg h1.ne
  have hf' : f (2 * p - 1) = (1 + ρ) / 2 := if_pos (by ring)
  have hlast1 : f (2 * p - 1) < f 0 + 1 := by
    rw [hf', hf 0 (by omega), zero_add]
    obtain ⟨h1, -⟩ := hx 1 one_pos (by omega)
    obtain ⟨-, h2⟩ := hρ
    linarith only [h1, h2]
  obtain ⟨τ, hmono, hadd, hτ⟩ :=
    exists_periodic_times (show 0 < 2 * p by omega) (k + 1) f (fun j h0 h1 => by
      rw [hf j h1]
      rcases eq_or_ne (j + 1 + 1) (2 * p) with e | e
      · rw [show f (j + 1) = (1 + ρ) / 2 from if_pos e]
        linarith [hρ.1, (hx (j + 1) (by omega) (by omega)).2]
      · rw [hf _ (by omega)]
        have := hs.lt_of_lt (i := j + 1) (j := j + 1 + 1) (by omega) (by omega) (by omega)
        simp only [x]
        gcongr) hlast1
  have hτ' : ∀ j, 0 < j → j < 2 * p → τ (k + j) = x j := fun j h0 h1 => by
    rw [show k + j = k + 1 + (j - 1) by ring, hτ _ (by omega) (by omega), hf _ (by omega),
      sub_add_cancel]
  have hτend : τ (k + 2 * p) = (1 + ρ) / 2 := by
    rw [show k + 2 * p = k + 1 + (2 * p - 1) by ring, hτ _ (by omega) (by omega), hf']
  have hhalf : ∀ {y : ℝ}, y ∈ Icc (1 / 2 : ℝ) 1 → 2 * y - 1 ∈ Icc (0 : ℝ) 1 := fun hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hρI : (1 + ρ) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  refine ⟨τ, .of_period hp (k + 1) hper hmono hadd (fun m h0 h1 => ?_) (fun m h0 h1 t ht => ?_),
    fun j h0 h1 => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by ring⟩
    rcases eq_or_ne j (2 * p) with rfl | e
    · rw [hτend, harc hρI, show 2 * ((1 + ρ) / 2) - 1 = ρ by ring, turnPoint_re, hcos0, hQre]
      push_cast
      ring
    · rw [hτ' j (by omega) (by omega), hseg ⟨(hx j (by omega) (by omega)).1.le,
        (hx j (by omega) (by omega)).2.le⟩, hxt, hs.re_eq j (by omega) (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by ring⟩
    rcases eq_or_ne j (2 * p) with rfl | hj
    · -- past the spot
      have hj1 : τ (k + 2 * p + 1) = x 1 + 1 := by
        rw [show k + 2 * p + 1 = k + 1 + 2 * p by ring, hadd, hτ' 1 one_pos (by omega)]
      rw [hτend, hj1] at ht
      have hx1 := hx 1 one_pos (by omega)
      rcases le_or_gt t 1 with h | h
      · have hI : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1, hρ.1], h⟩
        have h3 := (hcos _ (hhalf hI)).2 (by linarith [ht.1])
        rw [harc hI, turnPoint_re, hQre]
        push_cast
        constructor <;>
          nlinarith [Real.cos_le_one (ψ + (2 * t - 1) * (φ - ψ)), mul_pos hr h3]
      · obtain ⟨y, rfl⟩ : ∃ y, t = y + 1 := ⟨t - 1, by ring⟩
        have hy : y ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [ht.2, hx1.2]⟩
        have hu : t₁ + 2 * y * (t₂ - t₁) < s 1 := by
          rw [← hxt 1]; nlinarith [ht.2]
        have := hin1 _ ⟨by nlinarith [hy.1], by linarith [(hsin' 1 one_pos (by omega)).2]⟩ hu
        rw [hper, hseg hy]
        simp
        constructor <;> linarith [this.1, this.2]
    rw [hτ' j (by omega) (by omega)] at ht
    have hxj := hx j (by omega) (by omega)
    rcases eq_or_ne (j + 1) (2 * p) with e | e
    · -- up to the spot
      rw [show k + j + 1 = k + 2 * p by omega, hτend] at ht
      have hjr : (j : ℝ) = 2 * p - 1 := by exact_mod_cast (show j = 2 * p - 1 by omega)
      rcases le_or_gt t (1 / 2) with h | h
      · have hy : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hxj.1, ht.1], h⟩
        have hlo : s j < t₁ + 2 * t * (t₂ - t₁) := by rw [← hxt j]; nlinarith [ht.1]
        have := hin2 (t₁ + 2 * t * (t₂ - t₁))
          ⟨by linarith [(hsin' j (by omega) (by omega)).1], by nlinarith [hy.2]⟩
          (by rwa [show 2 * p - 1 = j by omega])
        rw [hseg hy]
        push_cast
        constructor <;> linarith [this.1, this.2]
      · have hI : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨h.le, by linarith [ht.2, hρ.2]⟩
        have h3 := (hcos _ (hhalf hI)).1 (by linarith [ht.2])
        rw [harc hI, turnPoint_re, hQre]
        push_cast
        constructor <;>
          nlinarith [Real.neg_one_le_cos (ψ + (2 * t - 1) * (φ - ψ)),
            mul_neg_of_pos_of_neg hr h3]
    rw [add_assoc, hτ' (j + 1) (by omega) (by omega)] at ht
    have hxj' := hx (j + 1) (by omega) (by omega)
    have := hstrip j (by omega) (by omega) (t₁ + 2 * t * (t₂ - t₁))
      (by rw [← hxt j]; nlinarith [ht.1]) (by rw [← hxt (j + 1)]; nlinarith [ht.2])
    rw [hseg ⟨by linarith [hxj.1, ht.1], by linarith [hxj'.2, ht.2]⟩]
    push_cast
    exact this
  · rw [hτ' j h0 h1, hseg ⟨(hx j h0 h1).1.le, (hx j h0 h1).2.le⟩, hxt]
  · rw [hτend, harc hρI, show 2 * ((1 + ρ) / 2) - 1 = ρ by ring, turnPoint_im, hsin]
    obtain ⟨-, n, -, hn⟩ := id htrim.mem
    rw [show (P + ((p : ℂ) + q * I)).im = ((n + q : ℤ) : ℝ) by simp [hn], hn, Int.floor_intCast]
    cases below <;> rw [Int.floor_eq_iff] <;> simp <;> constructor <;> linarith

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {e : ℝ → L} {a b : ℝ} {c : ℝ → ℂ}

/-- What is said of the closure of a straight return that passes beside the spot on the side
`below`: it has the property `R` and passes the sides in turn at the heights of the return. -/
private def CrossingRule (c : ℝ → ℂ) (b : ℝ) (k p q : ℤ) (s : ℤ → ℝ) (R : (ℝ → ℂ) → Prop)
    (below : Bool) (g : ℝ → ℂ) : Prop :=
  ∃ τ : ℤ → ℝ, R g ∧ Continuous g ∧ (∀ t, g (t + 1) = g t + (p + q * I)) ∧
    (∀ t, g t ∉ spots) ∧
    IsCrossingTimes p g τ ∧ (∀ j, 0 < j → j < 2 * p → (g (τ (k + j))).im = (c (s j)).im) ∧
    ⌊(g (τ (k + 2 * p))).im⌋ = ⌊(c b).im⌋ - cond below 1 0

/-- **The two closures of a straight return** by the bottom circle are homotopic in the level to
lines that pass the sides in turn at the heights of the return, with a property `R` of such turn
lines: one passes below the spot, the other above, and their arcs of the bottom circle have no
inner point in common. -/
theorem IsReturn.exists_crossing_closures (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) {k p q : ℤ} {s : ℤ → ℝ} (hs : IsStraightReturn c a b k p s)
    (hv : c b = c a + (p + q * I)) (hp : 2 ≤ p) {R : (ℝ → ℂ) → Prop}
    (hR : ∀ r t₁ t₂ φ ψ, IsTrimmedSegment p q (c a) r c t₁ t₂ → t₁ ∈ Ioo a b → t₂ ∈ Ioo a b →
      φ ≠ ψ → |φ - ψ| < 2 * π → turnPoint (c a) 1 r φ = c t₁ →
      turnPoint (c a + (p + q * I)) 1 r ψ = c t₂ → IsSpotSide (c a) k 1 →
      R (turnLine c t₁ t₂ (c a) (p + q * I) 1 r φ ψ)) :
    ∃ (g : Bool → ℝ → ℂ) (τ : Bool → ℤ → ℝ) (θ : Bool → ℝ → L) (u w : Bool → ℝ),
      (∀ below, R (g below) ∧ Continuous (g below) ∧
        (∀ t, g below (t + 1) = g below t + (p + q * I)) ∧
        (∀ t, g below t ∉ spots) ∧
        IsCrossingTimes p (g below) (τ below) ∧
        (∀ j, 0 < j → j < 2 * p → (g below (τ below (k + j))).im = (c (s j)).im) ∧
        ⌊(g below (τ below (k + 2 * p))).im⌋ = ⌊(c b).im⌋ - cond below 1 0 ∧
        Continuous (θ below) ∧ Periodic (θ below) 1 ∧ InjOn (θ below) (Ico 0 1) ∧
        range (θ below) = {x : L | (x : M) ∈ D} ∧ u below < w below ∧ w below < u below + 1 ∧
        θ below (u below) = e a ∧ θ below (w below) = e b ∧
        ∃ hmem : ∀ t, F.chart (g below t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ below (w below + (2 * Int.fract t - 1) * (u below - w below)))
          (fun t => ⟨F.chart (g below t), hmem t⟩)) ∧
      Disjoint (θ false '' Ioo (u false) (w false)) (θ true '' Ioo (u true) (w true)) := by
  obtain ⟨g, θ, u, w, hall, hdisj⟩ := h.exists_closures hS he heD heD' hne hv
    (le_abs.2 (Or.inl hp)) (R := CrossingRule c b k p q s R)
    fun r t₁ t₂ htrim ht₁ ht₂ => by
      obtain ⟨φ, ψ, hturn, hψ, hall⟩ := hs.exists_crossingTimes htrim ht₁ ht₂ rfl (by omega)
      have hside : IsSpotSide (c a) k 1 :=
        ⟨h.mem_start, Or.inl ⟨rfl, by rw [← hs.first, hs.re_eq 0 le_rfl (by omega), add_zero]⟩⟩
      refine ⟨1, φ, ψ, Or.inl rfl, hturn, hψ, fun below => ?_⟩
      obtain ⟨hne', hlt, hφ, τ, hτ, hfl, hflb⟩ := hall below
      refine ⟨hlt, hφ, htrim.turnLine_notMem hside hφ hψ, τ,
        hR r t₁ t₂ (φ below) ψ htrim ht₁ ht₂ hne' hlt hφ hψ hside,
        continuous_turnLine htrim.lt.le htrim.continuousOn hφ hψ, fun t => ?_,
        htrim.turnLine_notMem hside hφ hψ, hτ, hfl, ?_⟩
      · have := turnLine_add_int c t₁ t₂ (c a) (p + q * I) 1 r (φ below) ψ t 1
        simpa using this
      · rw [hflb, hv]
        simp
  choose hrule hrest using hall
  choose τ hτ using hrule
  exact ⟨g, τ, θ, u, w, fun below =>
    let ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hτ below
    ⟨h0, h1, h2, h3, h4, h5, h6, hrest below⟩, hdisj⟩

/-- A straight return closed by the bottom circle is homotopic in the level to a line that
passes the sides in turn at the heights of the return, with a property `R` of such turn lines. -/
theorem IsReturn.exists_crossing_closure (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) {k p q : ℤ} {s : ℤ → ℝ} (hs : IsStraightReturn c a b k p s)
    (hv : c b = c a + (p + q * I)) (hp : 2 ≤ p) (below : Bool) {R : (ℝ → ℂ) → Prop}
    (hR : ∀ r t₁ t₂ φ ψ, IsTrimmedSegment p q (c a) r c t₁ t₂ → t₁ ∈ Ioo a b → t₂ ∈ Ioo a b →
      φ ≠ ψ → |φ - ψ| < 2 * π → turnPoint (c a) 1 r φ = c t₁ →
      turnPoint (c a + (p + q * I)) 1 r ψ = c t₂ → IsSpotSide (c a) k 1 →
      R (turnLine c t₁ t₂ (c a) (p + q * I) 1 r φ ψ)) :
    ∃ (g : ℝ → ℂ) (τ : ℤ → ℝ), R g ∧ Continuous g ∧ (∀ t, g (t + 1) = g t + (p + q * I)) ∧
      (∀ t, g t ∉ spots) ∧
      IsCrossingTimes p g τ ∧ (∀ j, 0 < j → j < 2 * p → (g (τ (k + j))).im = (c (s j)).im) ∧
      ⌊(g (τ (k + 2 * p))).im⌋ = ⌊(c b).im⌋ - cond below 1 0 ∧
      ∃ (θ : ℝ → L) (u w : ℝ), Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
        range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧ θ u = e a ∧ θ w = e b ∧
        ∃ hmem : ∀ t, F.chart (g t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ (w + (2 * Int.fract t - 1) * (u - w)))
          (fun t => ⟨F.chart (g t), hmem t⟩) := by
  obtain ⟨g, τ, θ, u, w, hall, -⟩ :=
    h.exists_crossing_closures hS he heD heD' hne hs hv hp hR
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hrest⟩ := hall below
  exact ⟨g below, τ below, h0, h1, h2, h3, h4, h5, h6, θ below, u below, w below, hrest⟩

/-- **The two closures of a straight return** are homotopic in the level to straight lines with
the heights of the return on the sides between: one passes below the spot, the other above, and
their arcs of the bottom circle have no inner point in common. -/
theorem IsReturn.exists_straight_closures (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) (hinj : InjOn e (Ioo a b)) {k p q : ℤ} {s : ℤ → ℝ}
    (hs : IsStraightReturn c a b k p s) (hv : c b = c a + (p + q * I)) (hp : 2 ≤ p) :
    ∃ (g : Bool → ℝ → ℂ) (τ : Bool → ℤ → ℝ) (θ : Bool → ℝ → L) (u w : Bool → ℝ),
      (∀ below, Continuous (g below) ∧ (∀ t, g below (t + 1) = g below t + (p + q * I)) ∧
        (∀ t, g below t ∉ spots) ∧
        (∀ s t, ∀ m n : ℤ, g below t = g below s + (m + n * I) → ∃ j : ℤ, t = s + j) ∧
        IsCrossingTimes p (g below) (τ below) ∧
        (∀ j, 0 < j → j < 2 * p → (g below (τ below (k + j))).im = (c (s j)).im) ∧
        ⌊(g below (τ below (k + 2 * p))).im⌋ = ⌊(c b).im⌋ - cond below 1 0 ∧
        Continuous (θ below) ∧ Periodic (θ below) 1 ∧ InjOn (θ below) (Ico 0 1) ∧
        range (θ below) = {x : L | (x : M) ∈ D} ∧ u below < w below ∧ w below < u below + 1 ∧
        θ below (u below) = e a ∧ θ below (w below) = e b ∧
        ∃ hmem : ∀ t, F.chart (g below t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ below (w below + (2 * Int.fract t - 1) * (u below - w below)))
          (fun t => ⟨F.chart (g below t), hmem t⟩)) ∧
      Disjoint (θ false '' Ioo (u false) (w false)) (θ true '' Ioo (u true) (w true)) := by
  have hnone : IsLevelThrough 0 0 c a b := fun k _ _ hk => by
    unfold stripPart at hk
    split_ifs at hk <;> exact absurd hk (by decide)
  obtain ⟨g, τ, θ, u, w, hall, hdisj⟩ := h.exists_crossing_closures hS he heD heD' hne hs hv hp
    (R := fun g => ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j)
    fun r t₁ t₂ φ ψ htrim ht₁ ht₂ hne' hlt hφ hψ hside =>
      (h.isTrimmed_of_segment hinj hnone htrim ht₁ ht₂).turnLine_simple hside hne' hlt hφ hψ
  exact ⟨g, τ, θ, u, w, fun below =>
    let ⟨h0, h1, h2, h3, hrest⟩ := hall below
    ⟨h1, h2, h3, h0, hrest⟩, hdisj⟩

/-- **The closure of a straight return** is homotopic in the level to a straight line with the
heights of the return on the sides between, and either height beside the spot. -/
theorem IsReturn.exists_straight_closure (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) (hinj : InjOn e (Ioo a b)) {k p q : ℤ} {s : ℤ → ℝ}
    (hs : IsStraightReturn c a b k p s) (hv : c b = c a + (p + q * I)) (hp : 2 ≤ p)
    (below : Bool) :
    ∃ (g : ℝ → ℂ) (τ : ℤ → ℝ), Continuous g ∧ (∀ t, g (t + 1) = g t + (p + q * I)) ∧
      (∀ t, g t ∉ spots) ∧
      (∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j) ∧
      IsCrossingTimes p g τ ∧ (∀ j, 0 < j → j < 2 * p → (g (τ (k + j))).im = (c (s j)).im) ∧
      ⌊(g (τ (k + 2 * p))).im⌋ = ⌊(c b).im⌋ - cond below 1 0 ∧
      ∃ (θ : ℝ → L) (u w : ℝ), Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
        range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧ θ u = e a ∧ θ w = e b ∧
        ∃ hmem : ∀ t, F.chart (g t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ (w + (2 * Int.fract t - 1) * (u - w)))
          (fun t => ⟨F.chart (g t), hmem t⟩) := by
  obtain ⟨g, τ, θ, u, w, hall, -⟩ := h.exists_straight_closures hS he heD heD' hne hinj hs hv hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hrest⟩ := hall below
  exact ⟨g below, τ below, h1, h2, h3, h4, h5, h6, h7, θ below, u below, w below, hrest⟩

end LevelFrame

end Manifold3.SeifertIsotopy

end
