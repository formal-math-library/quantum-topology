/-
A plane made of half planes around an axis.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The plane across an edge

Around an edge there are `n` tetrahedra in a cycle, each seen across the edge as a half plane with
coordinates `(m, σ)`, `σ ≥ 0`, the ray `m ≤ 0` of each glued to the ray `m ≥ 0` of the next.  The
first and the last half plane are sheared to the two sides of the ray of their common triangle,
where the first coordinate is the one along that triangle; the others fill the cone between, the
first coordinate being minus their size `max |m| σ`.

## Main definitions

* `EquivariantSphere.edgePlane`: the maps of the half planes.

## Main results

* `EquivariantSphere.exists_edgePlane_eq`: they cover the plane.
* `EquivariantSphere.edgePlane_glue`, `EquivariantSphere.eq_of_edgePlane_eq`: they meet just as
  the half planes are glued.
-/

noncomputable section

namespace EquivariantSphere

/-- The position between `-N` and `N` along the upper half of the square of size
`N = max |m| σ`. -/
def squarePos (m σ : ℝ) : ℝ :=
  m - max (-σ) (min σ m) / 2

variable {m σ m' σ' : ℝ}

/-- The position is at most the size. -/
theorem abs_squarePos_le (hσ : 0 ≤ σ) : |squarePos m σ| ≤ max |m| σ := by
  rw [squarePos, abs_le]
  rcases le_total σ |m| with h | h <;>
    rcases le_total 0 m with h0 | h0 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h0] at h ⊢ <;>
    rcases le_total σ m with h1 | h1 <;>
    rcases le_total (-σ) m with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h1, h2, neg_le_self hσ] <;>
    constructor <;> linarith

/-- The two ends of the upper half of the square. -/
theorem eq_of_abs_squarePos_eq (hσ : 0 ≤ σ) (h : |squarePos m σ| = max |m| σ) :
    σ = 0 ∧ squarePos m σ = m := by
  rcases le_total σ |m| with h' | h' <;> rcases le_total 0 m with h0 | h0
  · rw [abs_of_nonneg h0] at h' h
    have e : squarePos m σ = m - σ / 2 := by
      simp [squarePos, min_eq_left h', neg_le_self hσ]
    rw [e, max_eq_left h', abs_of_nonneg (by linarith)] at h
    exact ⟨by linarith, by rw [e]; linarith⟩
  · rw [abs_of_nonpos h0] at h' h
    have e : squarePos m σ = m + σ / 2 := by
      rw [squarePos, min_eq_right (by linarith : m ≤ σ), max_eq_left (by linarith : m ≤ -σ)]
      ring
    rw [e, max_eq_left h', abs_of_nonpos (by linarith)] at h
    exact ⟨by linarith, by rw [e]; linarith⟩
  all_goals
    have h1 : m ≤ σ := (le_abs_self m).trans h'
    have h2 : -σ ≤ m := by linarith [neg_abs_le m]
    have e : squarePos m σ = m / 2 := by
      rw [squarePos, min_eq_right h1, max_eq_right h2]
      ring
    rw [e, max_eq_right h', abs_div, abs_two] at h
    have : σ = 0 := by linarith [abs_nonneg m]
    refine ⟨this, ?_⟩
    rw [e]
    linarith

/-- Size and position determine the point of the half plane. -/
theorem eq_of_squarePos_eq (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (hN : max |m| σ = max |m'| σ')
    (hu : squarePos m σ = squarePos m' σ') : m = m' ∧ σ = σ' := by
  have key : ∀ {m σ : ℝ}, 0 ≤ σ → let N := max |m| σ; let u := squarePos m σ
      m = max (-N) (min N (2 * u)) ∧ σ = min N (2 * (N - |u|)) := by
    intro m σ hσ
    dsimp only
    rcases le_total σ |m| with h | h <;> rcases le_total 0 m with h0 | h0
    · rw [abs_of_nonneg h0] at h ⊢
      have e : squarePos m σ = m - σ / 2 := by
        simp [squarePos, min_eq_left h, neg_le_self hσ]
      rw [e, max_eq_left h, abs_of_nonneg (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith), min_eq_right (by linarith)]
      constructor <;> ring
    · rw [abs_of_nonpos h0] at h ⊢
      have e : squarePos m σ = m + σ / 2 := by
        rw [squarePos, min_eq_right (by linarith : m ≤ σ), max_eq_left (by linarith : m ≤ -σ)]
        ring
      rw [e, max_eq_left h, abs_of_nonpos (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith), min_eq_right (by linarith)]
      constructor <;> ring
    all_goals
      have h1 : m ≤ σ := (le_abs_self m).trans h
      have h2 : -σ ≤ m := by linarith [neg_abs_le m]
      have e : squarePos m σ = m / 2 := by
        rw [squarePos, min_eq_right h1, max_eq_right h2]
        ring
      rw [e, max_eq_right h, abs_div, abs_two, min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_left (by linarith)]
      constructor <;> ring
  obtain ⟨a, b⟩ := key (m := m) hσ
  obtain ⟨c, d⟩ := key (m := m') hσ'
  rw [hN, hu] at a b
  exact ⟨a.trans c.symm, b.trans d.symm⟩

/-- Every position is taken. -/
theorem exists_squarePos_eq {N u : ℝ} (hu : |u| ≤ N) :
    ∃ m σ, 0 ≤ σ ∧ max |m| σ = N ∧ squarePos m σ = u := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  rcases le_total (2 * u) (-N) with h | h
  · refine ⟨-N, 2 * (N + u), by linarith, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    · rw [squarePos, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  rcases le_total (2 * u) N with h' | h'
  · refine ⟨2 * u, N, by linarith, max_eq_right (abs_le.2 ⟨by linarith, h'⟩), ?_⟩
    rw [squarePos, min_eq_right h', max_eq_right (by linarith)]
    ring
  · refine ⟨N, 2 * (N - u), by linarith, ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    · rw [squarePos, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring

/-- The map of the half plane with the number `i` of `n` into the plane. -/
def edgePlane (n i : ℕ) (m σ : ℝ) : ℝ × ℝ :=
  if i = 0 then (m, σ + max 0 (-m))
  else if i + 1 = n then (-m, -(σ + max 0 m))
  else (-max |m| σ,
    (max |m| σ * ((n : ℝ) - 1 - 2 * i) + squarePos m σ) / ((n : ℝ) - 2))

variable {n i j : ℕ}

/-- The maps are continuous. -/
theorem continuous_edgePlane (n i : ℕ) :
    Continuous fun p : ℝ × ℝ => edgePlane n i p.1 p.2 := by
  unfold edgePlane squarePos
  split_ifs <;> fun_prop

/-- The first half plane. -/
theorem edgePlane_zero (n : ℕ) (m σ : ℝ) : edgePlane n 0 m σ = (m, σ + max 0 (-m)) := by
  simp [edgePlane]

/-- The last half plane. -/
theorem edgePlane_last (hn : 2 ≤ n) (hi : i + 1 = n) (m σ : ℝ) :
    edgePlane n i m σ = (-m, -(σ + max 0 m)) := by
  simp [edgePlane, hi, show i ≠ 0 by omega]

/-- The half planes between. -/
theorem edgePlane_middle (h0 : i ≠ 0) (hi : i + 1 ≠ n) (m σ : ℝ) :
    edgePlane n i m σ = (-max |m| σ,
      (max |m| σ * ((n : ℝ) - 1 - 2 * i) + squarePos m σ) / ((n : ℝ) - 2)) := by
  simp [edgePlane, h0, hi]

/-- On the half planes between, the second coordinate is at most the size. -/
theorem abs_edgePlane_snd_le (hn : 3 ≤ n) (hi : i < n) (h0 : i ≠ 0) (hl : i + 1 ≠ n)
    (hσ : 0 ≤ σ) : |(edgePlane n i m σ).2| ≤ max |m| σ := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have h2 : (i : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i + 2 ≤ n)
  obtain ⟨hu1, hu2⟩ := abs_le.1 (abs_squarePos_le (m := m) hσ)
  have hN : 0 ≤ max |m| σ := (abs_nonneg m).trans (le_max_left _ _)
  rw [edgePlane_middle h0 hl, abs_le]
  constructor
  · rw [le_div_iff₀ hn']
    nlinarith
  · rw [div_le_iff₀ hn']
    nlinarith

/-- A point with image near the origin is near the origin. -/
theorem lt_of_abs_edgePlane_lt (hn : 3 ≤ n) {r : ℝ}
    (hk : |(edgePlane n i m σ).1| < r) (hz : |(edgePlane n i m σ).2| < r) :
    |m| < r ∧ σ < r := by
  by_cases h0 : i = 0
  · subst h0
    rw [edgePlane_zero] at hk hz
    exact ⟨hk, by linarith [le_abs_self (σ + max 0 (-m)), le_max_left 0 (-m)]⟩
  by_cases hl : i + 1 = n
  · rw [edgePlane_last (by omega) hl] at hk hz
    simp only [abs_neg] at hk hz
    exact ⟨hk, by linarith [le_abs_self (σ + max 0 m), le_max_left 0 m]⟩
  rw [edgePlane_middle h0 hl, abs_neg] at hk
  have := le_abs_self (max |m| σ)
  exact ⟨by linarith [le_max_left |m| σ], by linarith [le_max_right |m| σ]⟩

/-- A point near the origin has image near the origin. -/
theorem abs_edgePlane_le (hn : 3 ≤ n) (hi : i < n) (hσ : 0 ≤ σ) :
    |(edgePlane n i m σ).1| ≤ |m| + σ ∧ |(edgePlane n i m σ).2| ≤ |m| + σ := by
  by_cases h0 : i = 0
  · subst h0
    rw [edgePlane_zero]
    exact ⟨by linarith, by
      rw [abs_of_nonneg (by linarith [le_max_left 0 (-m)])]
      linarith [max_le (abs_nonneg m) (neg_le_abs m)]⟩
  by_cases hl : i + 1 = n
  · rw [edgePlane_last (by omega) hl]
    simp only [abs_neg]
    exact ⟨by linarith, by
      rw [abs_of_nonneg (by linarith [le_max_left 0 m])]
      linarith [max_le (abs_nonneg m) (le_abs_self m)]⟩
  have hmax : max |m| σ ≤ |m| + σ := max_le (by linarith) (by linarith [abs_nonneg m])
  refine ⟨?_, (abs_edgePlane_snd_le hn hi h0 hl hσ).trans hmax⟩
  rw [edgePlane_middle h0 hl, abs_neg, abs_of_nonneg ((abs_nonneg m).trans (le_max_left _ _))]
  exact hmax

/-- All the half planes send the origin to the origin. -/
theorem edgePlane_origin (n i : ℕ) : edgePlane n i 0 0 = 0 := by
  simp [edgePlane, squarePos]

/-- Consecutive half planes agree on their common ray. -/
theorem edgePlane_glue (hn : 3 ≤ n) (hi : i < n) {w : ℝ} (hw : 0 ≤ w) :
    edgePlane n i (-w) 0 = edgePlane n (if i + 1 = n then 0 else i + 1) w 0 := by
  have hn' : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases hl : i + 1 = n
  · rw [if_pos hl, edgePlane_last (by omega) hl, edgePlane_zero]
    simp [hw]
  rw [if_neg hl]
  by_cases hl' : i + 1 + 1 = n
  · rw [edgePlane_last (by omega) hl', edgePlane_middle (by omega) hl]
    have : (n : ℝ) = i + 2 := by exact_mod_cast hl'.symm
    have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [squarePos, hw, abs_of_nonneg hw, this, Prod.ext_iff]
    field_simp
    ring
  by_cases h0 : i = 0
  · subst h0
    rw [edgePlane_zero, edgePlane_middle (by omega) hl']
    simp [squarePos, hw, abs_of_nonneg hw, Prod.ext_iff]
    field_simp
    ring
  rw [edgePlane_middle h0 hl, edgePlane_middle (by omega) hl']
  simp [squarePos, hw, abs_of_nonneg hw]
  ring

/-- The images of two half planes meet only on the rays where they are glued. -/
theorem eq_of_edgePlane_eq (hn : 3 ≤ n) (hij : i < j) (hj : j < n) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (h : edgePlane n i m σ = edgePlane n j m' σ') :
    σ = 0 ∧ σ' = 0 ∧ ((m = 0 ∧ m' = 0) ∨ (i + 1 = j ∧ m ≤ 0 ∧ m' = -m) ∨
      (i = 0 ∧ j + 1 = n ∧ m' ≤ 0 ∧ m = -m')) := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hj0 : j ≠ 0 := by omega
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hjl : j + 1 = n
    · rw [edgePlane_zero, edgePlane_last (by omega) hjl, Prod.ext_iff] at h
      obtain ⟨hk, hz⟩ := h
      simp only at hk hz
      have a := le_max_left (0 : ℝ) (-m)
      have b := le_max_left (0 : ℝ) m'
      exact ⟨by linarith, by linarith,
        Or.inr (Or.inr ⟨rfl, hjl, by linarith [le_max_right (0 : ℝ) m'], hk⟩)⟩
    rw [edgePlane_zero, edgePlane_middle hj0 hjl, Prod.ext_iff] at h
    obtain ⟨hk, hz⟩ := h
    simp only at hk hz
    set N := max |m'| σ'
    have hN : 0 ≤ N := (abs_nonneg m').trans (le_max_left _ _)
    have hu := abs_squarePos_le (m := m') hσ'
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ -m), hk, neg_neg, eq_div_iff hn'.ne'] at hz
    have hu2 := (le_abs_self _).trans hu
    rcases hN.eq_or_lt with hN0 | hNpos
    · have hm : |m'| = 0 := le_antisymm ((le_max_left _ _).trans hN0.ge) (abs_nonneg _)
      have hs : σ' = 0 := le_antisymm ((le_max_right _ _).trans hN0.ge) hσ'
      refine ⟨le_antisymm ?_ hσ, hs, Or.inl ⟨by rw [hk, ← hN0, neg_zero], abs_eq_zero.1 hm⟩⟩
      nlinarith
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
    have hσ0 : σ = 0 := le_antisymm (by nlinarith) hσ
    have hj1 : j = 1 := by
      by_contra hne
      have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      nlinarith
    subst hj1
    obtain ⟨hs, hm⟩ := eq_of_abs_squarePos_eq hσ' (le_antisymm hu
      (le_trans (by push_cast at hz; nlinarith) (le_abs_self (squarePos m' σ'))))
    exact ⟨hσ0, hs, Or.inr (Or.inl ⟨rfl, by linarith, by
      rw [hk, neg_neg]; push_cast at hz; rw [hσ0, hm] at hz; linarith⟩)⟩
  have hil : i + 1 ≠ n := by omega
  set N := max |m| σ with hNdef
  have hN : 0 ≤ N := (abs_nonneg m).trans (le_max_left _ _)
  have hu := abs_squarePos_le (m := m) hσ
  rw [edgePlane_middle hi0 hil] at h
  by_cases hjl : j + 1 = n
  · rw [edgePlane_last (by omega) hjl, Prod.ext_iff] at h
    obtain ⟨hk, hz⟩ := h
    simp only at hk hz
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ m'), ← neg_inj.1 hk, div_eq_iff hn'.ne'] at hz
    have h2 : (i : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i + 2 ≤ n)
    have hu1 := (neg_le_neg hu).trans (neg_abs_le _)
    rcases hN.eq_or_lt with hN0 | hNpos
    · have hm : |m| = 0 := le_antisymm ((le_max_left _ _).trans hN0.ge) (abs_nonneg _)
      have hs : σ = 0 := le_antisymm ((le_max_right _ _).trans hN0.ge) hσ
      refine ⟨hs, le_antisymm ?_ hσ', Or.inl ⟨abs_eq_zero.1 hm, by linarith⟩⟩
      nlinarith
    have hσ0 : σ' = 0 := le_antisymm (by nlinarith) hσ'
    have hin : i + 2 = n := by
      by_contra hne
      have : (i : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : i + 3 ≤ n)
      nlinarith
    have hin' : (n : ℝ) = i + 2 := by exact_mod_cast hin.symm
    obtain ⟨hs, hm⟩ := eq_of_abs_squarePos_eq hσ (le_antisymm hu
      (le_trans (by nlinarith) (neg_le_abs (squarePos m σ))))
    have hmN : m = -N := by rw [hm, hσ0, hin'] at hz; nlinarith
    exact ⟨hs, hσ0, Or.inr (Or.inl ⟨by omega, by linarith, by linarith⟩)⟩
  rw [edgePlane_middle hj0 hjl, Prod.ext_iff] at h
  obtain ⟨hk, hz⟩ := h
  simp only [neg_inj] at hk hz
  have hu' := abs_squarePos_le (m := m') hσ'
  rw [← hk] at hu' hz
  rw [div_eq_div_iff hn'.ne' hn'.ne', mul_left_inj' hn'.ne'] at hz
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hu1', hu2'⟩ := abs_le.1 hu'
  rcases hN.eq_or_lt with hN0 | hNpos
  · have hm : |m| = 0 := le_antisymm ((le_max_left _ _).trans hN0.ge) (abs_nonneg _)
    have hs : σ = 0 := le_antisymm ((le_max_right _ _).trans hN0.ge) hσ
    have hm' : |m'| = 0 := le_antisymm ((le_max_left _ _).trans (hk.symm.trans hN0.symm).le)
      (abs_nonneg _)
    exact ⟨hs, le_antisymm ((le_max_right _ _).trans (hk.symm.trans hN0.symm).le) hσ',
      Or.inl ⟨abs_eq_zero.1 hm, abs_eq_zero.1 hm'⟩⟩
  have hji : j = i + 1 := by
    by_contra hne
    have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
    nlinarith
  subst hji
  push_cast at hz
  obtain ⟨hs, hm⟩ := eq_of_abs_squarePos_eq hσ
    (le_antisymm hu (le_trans (by nlinarith) (neg_le_abs (squarePos m σ))))
  obtain ⟨hs', hm'⟩ := eq_of_abs_squarePos_eq hσ'
    (le_antisymm (hu'.trans hk.le) (le_trans (by nlinarith) (le_abs_self (squarePos m' σ'))))
  exact ⟨hs, hs', Or.inr (Or.inl ⟨rfl, by nlinarith, by nlinarith⟩)⟩

/-- Each map is injective on its half plane. -/
theorem edgePlane_injOn (hn : 3 ≤ n) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (h : edgePlane n i m σ = edgePlane n i m' σ') : m = m' ∧ σ = σ' := by
  by_cases h0 : i = 0
  · subst h0
    rw [edgePlane_zero, edgePlane_zero, Prod.ext_iff] at h
    obtain ⟨rfl, hz⟩ := h
    exact ⟨rfl, by simpa using hz⟩
  by_cases hl : i + 1 = n
  · rw [edgePlane_last (by omega) hl, edgePlane_last (by omega) hl, Prod.ext_iff] at h
    obtain ⟨hk, hz⟩ := h
    obtain rfl := neg_inj.1 hk
    exact ⟨rfl, by simpa using hz⟩
  rw [edgePlane_middle h0 hl, edgePlane_middle h0 hl, Prod.ext_iff] at h
  obtain ⟨hk, hz⟩ := h
  simp only [neg_inj] at hk hz
  have hn' : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hk, div_left_inj' hn', add_right_inj] at hz
  exact eq_of_squarePos_eq hσ hσ' hk hz

/-- **The half planes cover the plane.** -/
theorem exists_edgePlane_eq (hn : 3 ≤ n) (q : ℝ × ℝ) :
    ∃ i < n, ∃ m σ, 0 ≤ σ ∧ edgePlane n i m σ = q := by
  obtain ⟨k, z⟩ := q
  by_cases hp : 0 ≤ z ∧ -k ≤ z
  · exact ⟨0, by omega, k, z - max 0 (-k), by linarith [max_le hp.1 hp.2],
      by rw [edgePlane_zero]; simp⟩
  by_cases hq : z ≤ 0 ∧ -k ≤ -z
  · refine ⟨n - 1, by omega, -k, -z - max 0 (-k), ?_,
      by rw [edgePlane_last (by omega) (by omega)]; simp⟩
    linarith [max_le (neg_nonneg.2 hq.1) hq.2]
  -- the cone between
  have hk : 0 < -k := by
    by_contra hk
    rcases le_total 0 z with hz | hz
    · exact hp ⟨hz, by linarith⟩
    · exact hq ⟨hz, by linarith⟩
  have hzk : |z| ≤ -k := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact hq ⟨by linarith, by linarith⟩
    · by_contra hlt
      exact hp ⟨by linarith, by linarith⟩
  obtain ⟨hz1, hz2⟩ := abs_le.1 hzk
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := ((n : ℝ) - 2) * (-k - z) / (2 * -k) with hr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hr1 : r ≤ (n : ℝ) - 2 := by
    rw [hr, div_le_iff₀ (by linarith)]
    nlinarith
  set j := max 1 ⌈r⌉₊
  have hjn : j ≤ n - 2 := max_le (by omega) (Nat.ceil_le.2 (by
    rw [Nat.cast_sub (by omega)]
    exact_mod_cast hr1))
  have hj1 : r ≤ j := (Nat.le_ceil r).trans (by exact_mod_cast le_max_right _ _)
  have hj2 : (j : ℝ) - 1 ≤ r := by
    rcases le_total ⌈r⌉₊ 1 with h | h
    · simp [j, max_eq_left h, hr0]
    · simp only [j, max_eq_right h]
      linarith [Nat.ceil_lt_add_one hr0]
  rw [hr, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * -k)] at hj1
  rw [hr, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * -k)] at hj2
  obtain ⟨m, σ, hσ, hN, hu⟩ := exists_squarePos_eq (N := -k)
    (u := z * ((n : ℝ) - 2) - -k * ((n : ℝ) - 1 - 2 * j)) (abs_le.2 ⟨by linarith, by linarith⟩)
  have : 1 ≤ j := le_max_left _ _
  refine ⟨j, by omega, m, σ, hσ, ?_⟩
  rw [edgePlane_middle (by omega) (by omega), hN, hu, neg_neg, Prod.ext_iff]
  exact ⟨rfl, (div_eq_iff (by linarith : (n : ℝ) - 2 ≠ 0)).2 (by ring)⟩

end EquivariantSphere
