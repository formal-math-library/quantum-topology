/-
The trees of contours and their shrinking maps.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourLine
import Canon.Lemmas.Topology.ContourFixedPoint
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Shrinking maps of the trees of a contour

The circle of a cycle, cut open at a zero of the height, gives a tree at distance zero exactly for
identified points.  So a map of one circle which respects the identifications and shrinks the
arcs fixes a point of its tree, and two fixed points are identified.

* `Surface.Contour.lipschitzWith_height`: heights are Lipschitz.
* `Surface.Contour.IsShrinkingMap`: such maps.
* `Surface.Contour.IsShrinkingMap.exists_rel`, `Surface.Contour.IsShrinkingMap.rel_of_eq`: the
  fixed points.
-/

noncomputable section

open Set Function Classical

namespace Surface

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ}

namespace Contour

variable (c : Contour π ℓ)

/-- Within an arc heights change at most by the distance. -/
theorem abs_height_sub_le (d : D) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ d) :
    |c.height d b - c.height d a| ≤ b - a := by
  induction n : ((c.breaks d).filter fun x => a < x ∧ x < b).card using Nat.strong_induction_on
    generalizing a b
  next n ih =>
  subst n
  rcases ((c.breaks d).filter fun x => a < x ∧ x < b).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rcases c.slope d a b ha hab hb fun x hx => by
      by_contra! hcon
      exact Finset.notMem_empty x (h ▸ Finset.mem_filter.2 ⟨hx, hcon⟩) with e | e <;>
    · rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨hxB, hax, hxb⟩ := Finset.mem_filter.1 hx
    have h₁ := ih _ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨x, hx, ?_⟩))
      ha hax.le (hxb.le.trans hb) rfl
    have h₂ := ih _ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨x, hx, ?_⟩))
      (ha.trans hax.le) hxb.le hb rfl
    · have := abs_sub_le (c.height d b) (c.height d x) (c.height d a)
      linarith
    all_goals first
      | exact Finset.monotone_filter_right _ fun y _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      | simp

variable [Finite D]

/-- The length of the circle of a dart. -/
def circle (_c : Contour π ℓ) (d₀ : D) : ℝ :=
  arcSum π ℓ d₀ (minimalPeriod π d₀)

theorem minimalPeriod_pos' (_c : Contour π ℓ) (d₀ : D) : 0 < minimalPeriod π d₀ :=
  minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts d₀)

omit [Finite D] in
theorem pow_minimalPeriod (d₀ : D) (k : ℕ) : (π ^ (k * minimalPeriod π d₀)) d₀ = d₀ := by
  rw [Equiv.Perm.coe_pow]
  exact (isPeriodicPt_minimalPeriod π d₀).const_mul k

variable (hℓ : ∀ d, 0 < ℓ d) (d₀ : D)

omit [Finite D] in
include hℓ in
theorem arcSum_lt {m n : ℕ} (h : m < n) : arcSum π ℓ d₀ m < arcSum π ℓ d₀ n :=
  Finset.sum_lt_sum_of_subset (Finset.range_subset_range.2 h.le) (i := m) (by simpa using h)
    (by simp) (hℓ _) fun x _ _ => (hℓ _).le

include hℓ in
theorem circle_pos : 0 < c.circle d₀ := by
  simpa [circle] using arcSum_lt hℓ d₀ (minimalPeriod_pos' c d₀)

omit [Finite D] in
theorem arcSum_add_period (i k : ℕ) :
    arcSum π ℓ d₀ (k * minimalPeriod π d₀ + i) = k * c.circle d₀ + arcSum π ℓ d₀ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, show k * minimalPeriod π d₀ + minimalPeriod π d₀ + i =
      minimalPeriod π d₀ + (k * minimalPeriod π d₀ + i) by ring, arcSum_add,
      show (π ^ minimalPeriod π d₀) d₀ = d₀ by simpa using pow_minimalPeriod (π := π) d₀ 1, ih]
    simp only [circle]
    push_cast
    ring

omit [Finite D] in
theorem height_periodic : Periodic (c.height d₀) (c.circle d₀) := fun x => by
  have h := c.height_pow d₀ (minimalPeriod π d₀) x
  rw [show (π ^ minimalPeriod π d₀) d₀ = d₀ by simpa using pow_minimalPeriod (π := π) d₀ 1] at h
  rw [h, circle, add_comm]

include hℓ in
/-- **Heights are Lipschitz.** -/
theorem lipschitzWith_height : LipschitzWith 1 (c.height d₀) := by
  have hN : ∀ n : ℕ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ arcSum π ℓ d₀ n →
      |c.height d₀ y - c.height d₀ x| ≤ y - x := by
    intro n
    induction n with
    | zero =>
      intro x y hx hxy hy
      rw [arcSum_zero] at hy
      rw [show y = x by linarith]
      simp
    | succ n ih =>
      intro x y hx hxy hy
      set A := arcSum π ℓ d₀ n
      have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => (hℓ _).le
      have hd : ∀ u v, A ≤ u → u ≤ v → v ≤ arcSum π ℓ d₀ (n + 1) →
          |c.height d₀ v - c.height d₀ u| ≤ v - u := fun u v hu huv hv => by
        have h := c.abs_height_sub_le ((π ^ n) d₀) (a := u - A) (b := v - A) (by linarith)
          (by linarith) (by rw [arcSum_succ] at hv; linarith)
        rw [c.height_pow, c.height_pow] at h
        simpa [A] using h
      rcases le_total y A with h | h
      · exact ih x y hx hxy h
      rcases le_total A x with h' | h'
      · exact hd x y h' hxy hy
      · have := abs_sub_le (c.height d₀ y) (c.height d₀ A) (c.height d₀ x)
        linarith [hd A y le_rfl h hy, ih x A hx h' le_rfl]
  refine LipschitzWith.mk_one fun x y => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y x (le_of_not_ge hxy)
  obtain ⟨m, hm⟩ := Archimedean.arch (-x) (c.circle_pos hℓ d₀)
  obtain ⟨k, hk⟩ := Archimedean.arch (y + m * c.circle d₀) (c.circle_pos hℓ d₀)
  rw [nsmul_eq_mul] at hm hk
  have h := hN (k * minimalPeriod π d₀ + 0) (x + m * c.circle d₀) (y + m * c.circle d₀)
    (by linarith) (by linarith) (by rw [c.arcSum_add_period]; simpa using hk)
  rw [(c.height_periodic d₀).nat_mul m y, (c.height_periodic d₀).nat_mul m x] at h
  rw [dist_comm, Real.dist_eq, dist_comm, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ y - x)]
  linarith

/-- A map of the circle of `d₀` which respects the tree and shrinks the arcs by `R`. -/
structure IsShrinkingMap (c : Contour π ℓ) (d₀ : D) (T : D × ℝ → D × ℝ) (R : ℝ) : Prop where
  sameCycle : ∀ p, π.SameCycle d₀ p.1 → p.2 ∈ Icc 0 (ℓ p.1) → π.SameCycle d₀ (T p).1
  mem_Ico : ∀ p, π.SameCycle d₀ p.1 → p.2 ∈ Ico 0 (ℓ p.1) → (T p).2 ∈ Ico 0 (ℓ (T p).1)
  shrink : ∀ d, π.SameCycle d₀ d → ∀ s ∈ Icc 0 (ℓ d), ∀ t ∈ Icc 0 (ℓ d),
    (T (d, s)).1 = (T (d, t)).1 ∧ |(T (d, s)).2 - (T (d, t)).2| ≤ |s - t| / R
  map_rel : ∀ p q, π.SameCycle d₀ p.1 → π.SameCycle d₀ q.1 → p.2 ∈ Icc 0 (ℓ p.1) →
    q.2 ∈ Icc 0 (ℓ q.1) → c.Rel p q → c.Rel (T p) (T q)

/-! ### Positions on the line -/

/-- The place of a point of the circle of `d₀` on the line over it. -/
def pos (_c : Contour π ℓ) (d₀ : D) (p : D × ℝ) : ℝ :=
  if h : π.SameCycle d₀ p.1 then
    arcSum π ℓ d₀ (Equiv.Perm.SameCycle.exists_nat_pow_eq h).choose + p.2
  else 0

/-- A point in the period which starts at `a`. -/
def red (a x : ℝ) : ℝ :=
  toIcoMod (c.circle_pos hℓ d₀) a x

omit [Finite D] in
theorem sameCycle_pow (i : ℕ) : π.SameCycle d₀ ((π ^ i) d₀) :=
  ⟨i, by simp⟩

theorem red_add_mul (a x : ℝ) (k : ℕ) : c.red hℓ d₀ a (x + k * c.circle d₀) = c.red hℓ d₀ a x := by
  rw [red, red, ← nsmul_eq_mul, toIcoMod_add_nsmul]

/-- Places with equal darts are congruent. -/
theorem red_arcSum (a : ℝ) {i j : ℕ} (h : (π ^ i) d₀ = (π ^ j) d₀) (t : ℝ) :
    c.red hℓ d₀ a (arcSum π ℓ d₀ i + t) = c.red hℓ d₀ a (arcSum π ℓ d₀ j + t) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (le_of_not_ge hij)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hk : IsPeriodicPt π k d₀ := by
    rw [pow_add, Equiv.Perm.mul_apply] at h
    simpa [IsPeriodicPt, IsFixedPt, Equiv.Perm.coe_pow] using ((π ^ i).injective h).symm
  obtain ⟨q, rfl⟩ := hk.minimalPeriod_dvd
  rw [show i + minimalPeriod π d₀ * q = q * minimalPeriod π d₀ + i by ring, c.arcSum_add_period,
    add_assoc, add_comm (_ * c.circle d₀), c.red_add_mul hℓ]

theorem red_pos (a : ℝ) (i : ℕ) (t : ℝ) :
    c.red hℓ d₀ a (c.pos d₀ ((π ^ i) d₀, t)) = c.red hℓ d₀ a (arcSum π ℓ d₀ i + t) := by
  rw [pos, dif_pos (sameCycle_pow d₀ i)]
  exact c.red_arcSum hℓ d₀ a
    (Equiv.Perm.SameCycle.exists_nat_pow_eq (sameCycle_pow d₀ i)).choose_spec t

theorem height_red (a x : ℝ) : c.height d₀ (c.red hℓ d₀ a x) = c.height d₀ x := by
  rw [red, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  exact (c.height_periodic d₀).sub_int_mul_eq _

theorem height_pos {p : D × ℝ} (hp : π.SameCycle d₀ p.1) :
    c.height d₀ (c.pos d₀ p) = c.height p.1 p.2 := by
  obtain ⟨d, t⟩ := p
  rw [pos, dif_pos hp]
  conv_rhs => rw [← (Equiv.Perm.SameCycle.exists_nat_pow_eq hp).choose_spec]
  exact (c.height_pow _ _ _).symm

/-- Far enough along, a congruent place has an index. -/
theorem exists_index (a : ℝ) {p : D × ℝ} (hp : π.SameCycle d₀ p.1) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∃ i, (π ^ i) d₀ = p.1 ∧
      arcSum π ℓ d₀ i + p.2 = c.red hℓ d₀ a (c.pos d₀ p) + K * c.circle d₀ := by
  set m := toIcoDiv (c.circle_pos hℓ d₀) a (c.pos d₀ p) with hm
  refine ⟨m.natAbs, fun K hK => ?_⟩
  set i := (Equiv.Perm.SameCycle.exists_nat_pow_eq hp).choose with hi
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = K - m := ⟨(K - m : ℤ).toNat, by omega⟩
  refine ⟨q * minimalPeriod π d₀ + i, ?_, ?_⟩
  · rw [add_comm, pow_add, Equiv.Perm.mul_apply, pow_minimalPeriod]
    exact (Equiv.Perm.SameCycle.exists_nat_pow_eq hp).choose_spec
  · rw [c.arcSum_add_period, red, ← self_sub_toIcoDiv_zsmul, ← hm, zsmul_eq_mul, pos, dif_pos hp,
      ← hi]
    have : (q : ℝ) = K - m := by exact_mod_cast hq
    rw [this]
    ring

omit [Finite D] in
include hℓ in
theorem index_le {i j : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : t < ℓ ((π ^ j) d₀))
    (h : arcSum π ℓ d₀ i + s ≤ arcSum π ℓ d₀ j + t) : i ≤ j := by
  by_contra! hji
  have h₁ : arcSum π ℓ d₀ (j + 1) ≤ arcSum π ℓ d₀ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hji) fun x _ _ => (hℓ _).le
  rw [arcSum_succ] at h₁
  linarith

/-- Points of half open arcs with congruent places are equal. -/
theorem eq_of_red_eq (a : ℝ) {p q : D × ℝ} (hp : π.SameCycle d₀ p.1) (hq : π.SameCycle d₀ q.1)
    (hp' : p.2 ∈ Ico 0 (ℓ p.1)) (hq' : q.2 ∈ Ico 0 (ℓ q.1))
    (h : c.red hℓ d₀ a (c.pos d₀ p) = c.red hℓ d₀ a (c.pos d₀ q)) : p = q := by
  obtain ⟨K₁, h₁⟩ := c.exists_index hℓ d₀ a hp
  obtain ⟨K₂, h₂⟩ := c.exists_index hℓ d₀ a hq
  obtain ⟨i, hi, ei⟩ := h₁ (max K₁ K₂) (le_max_left _ _)
  obtain ⟨j, hj, ej⟩ := h₂ (max K₁ K₂) (le_max_right _ _)
  obtain rfl : i = j := le_antisymm (index_le hℓ d₀ hp'.1 (hj ▸ hq'.2) (by linarith))
    (index_le hℓ d₀ hq'.1 (hi ▸ hp'.2) (by linarith))
  exact Prod.ext (hi.symm.trans hj) (by linarith)

omit [Finite D] in
theorem treeDist_le_add (s u : ℝ) :
    treeDist (c.height d₀) s u ≤ c.height d₀ s + c.height d₀ u := by
  have : 0 ≤ sInf (c.height d₀ '' uIcc s u) :=
    Real.sInf_nonneg fun x ⟨y, _, hy⟩ => hy ▸ c.height_nonneg _ _
  simp only [treeDist]
  linarith

/-- Points at distance zero are identified. -/
theorem rel_of_treeDist_eq_zero {a : ℝ} {p q : D × ℝ} (hp : π.SameCycle d₀ p.1)
    (hq : π.SameCycle d₀ q.1) (hp' : p.2 ∈ Ico 0 (ℓ p.1)) (hq' : q.2 ∈ Ico 0 (ℓ q.1))
    (h : treeDist (c.height d₀) (c.red hℓ d₀ a (c.pos d₀ p)) (c.red hℓ d₀ a (c.pos d₀ q)) = 0) :
    c.Rel p q := by
  wlog hle : c.red hℓ d₀ a (c.pos d₀ p) ≤ c.red hℓ d₀ a (c.pos d₀ q) generalizing p q
  · exact (this hq hp hq' hp' (by rwa [treeDist_comm]) (le_of_not_ge hle)).symm
  obtain ⟨he, hmin⟩ := (treeDist_eq_zero_iff (c.lipschitzWith_height hℓ d₀)).1 h
  rw [uIcc_of_le hle] at hmin
  obtain ⟨K₁, h₁⟩ := c.exists_index hℓ d₀ a hp
  obtain ⟨K₂, h₂⟩ := c.exists_index hℓ d₀ a hq
  set K := max K₁ K₂
  obtain ⟨i, hi, ei⟩ := h₁ K (le_max_left _ _)
  obtain ⟨j, hj, ej⟩ := h₂ K (le_max_right _ _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le
    (index_le hℓ d₀ hp'.1 (hj ▸ hq'.2) (show arcSum π ℓ d₀ i + p.2 ≤ _ + q.2 by linarith))
  have hA := arcSum_add (π := π) (ℓ := ℓ) (d := d₀) i n
  rw [hi] at hA
  have hper : ∀ x, c.height d₀ (x + K * c.circle d₀) = c.height d₀ x :=
    (c.height_periodic d₀).nat_mul K
  refine Or.inl ⟨n, ?_, by linarith, ?_, fun u hu hu' => ?_⟩
  · rw [← hi, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, hj]
  · rw [← hi, ← hj, c.height_pow, c.height_pow, ei, ej, hper, hper, he]
  · rw [← hi, c.height_pow, c.height_pow, ei, hper]
    have := hmin (arcSum π ℓ d₀ i + u - K * c.circle d₀) ⟨by linarith, by linarith⟩
    rwa [← hper (_ - _), sub_add_cancel] at this

variable {a : ℝ} (ha : c.height d₀ a = 0)
include ha

omit [Finite D] in
theorem height_add_circle : c.height d₀ (a + c.circle d₀) = 0 :=
  (c.height_periodic d₀ a).trans ha

/-- Congruent places keep their distance, or are joined through a zero. -/
theorem red_cases {X Y : ℝ} (h : X ≤ Y) :
    (c.red hℓ d₀ a Y = c.red hℓ d₀ a X + (Y - X) ∧
      ∀ u, c.height d₀ (c.red hℓ d₀ a X + u) = c.height d₀ (X + u)) ∨
    ∃ z ∈ Icc X Y, c.height d₀ z = 0 := by
  have hL := c.circle_pos hℓ d₀
  have hr := toIcoMod_mem_Ico hL a X
  have hper : ∀ u, c.height d₀ (c.red hℓ d₀ a X + u) = c.height d₀ (X + u) := fun u => by
    rw [red, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sub_add_eq_add_sub]
    exact (c.height_periodic d₀).sub_int_mul_eq _
  rcases lt_or_ge (c.red hℓ d₀ a X + (Y - X)) (a + c.circle d₀) with hlt | hge
  · refine Or.inl ⟨?_, hper⟩
    have hnn : a ≤ c.red hℓ d₀ a X := hr.1
    rw [red, toIcoMod_eq_iff]
    refine ⟨⟨by linarith, hlt⟩, toIcoDiv hL a X, ?_⟩
    rw [red, ← self_sub_toIcoDiv_zsmul]
    ring
  · have hlt : c.red hℓ d₀ a X < a + c.circle d₀ := hr.2
    refine Or.inr ⟨X + (a + c.circle d₀ - c.red hℓ d₀ a X), ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hper, add_sub_cancel, c.height_add_circle d₀ ha]

theorem treeDist_red_le (X Y : ℝ) :
    treeDist (c.height d₀) (c.red hℓ d₀ a X) (c.red hℓ d₀ a Y) ≤ |X - Y| := by
  have hh := c.lipschitzWith_height hℓ d₀
  wlog h : X ≤ Y generalizing X Y
  · rw [treeDist_comm, abs_sub_comm]
    exact this Y X (le_of_not_ge h)
  rcases c.red_cases hℓ d₀ ha h with ⟨e, -⟩ | ⟨z, hz, hz0⟩
  · refine (treeDist_le_abs hh _ _).trans_eq ?_
    rw [e, sub_add_cancel_left, abs_neg, abs_sub_comm]
  · refine (c.treeDist_le_add d₀ _ _).trans ?_
    rw [c.height_red, c.height_red, abs_of_nonpos (by linarith [hz.1, hz.2])]
    have h₁ := hh.dist_le_mul X z
    have h₂ := hh.dist_le_mul Y z
    simp only [Real.dist_eq, hz0, sub_zero, NNReal.coe_one, one_mul,
      abs_of_nonneg (c.height_nonneg _ _), abs_of_nonpos (sub_nonpos.2 hz.1),
      abs_of_nonneg (sub_nonneg.2 hz.2)] at h₁ h₂
    linarith

theorem treeDist_red_eq_zero {X Y : ℝ} (h : X ≤ Y) (he : c.height d₀ X = c.height d₀ Y)
    (hmin : ∀ z ∈ Icc X Y, c.height d₀ X ≤ c.height d₀ z) :
    treeDist (c.height d₀) (c.red hℓ d₀ a X) (c.red hℓ d₀ a Y) = 0 := by
  have hh := c.lipschitzWith_height hℓ d₀
  rcases c.red_cases hℓ d₀ ha h with ⟨e, hper⟩ | ⟨z, hz, hz0⟩
  · rw [treeDist_eq_zero_iff hh, c.height_red, c.height_red, e, uIcc_of_le (by linarith)]
    refine ⟨he, fun x hx => ?_⟩
    have := hmin (X + (x - c.red hℓ d₀ a X)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [← hper, add_sub_cancel] at this
  · refine le_antisymm ((c.treeDist_le_add d₀ _ _).trans ?_) (treeDist_nonneg hh _ _)
    rw [c.height_red, c.height_red, ← he]
    linarith [hmin z hz]

/-- Identified points are at distance zero. -/
theorem treeDist_eq_zero_of_rel {p q : D × ℝ} (hp : π.SameCycle d₀ p.1) (h : c.Rel p q) :
    treeDist (c.height d₀) (c.red hℓ d₀ a (c.pos d₀ p)) (c.red hℓ d₀ a (c.pos d₀ q)) = 0 := by
  have key : ∀ {p q : D × ℝ}, π.SameCycle d₀ p.1 → c.Step p q →
      treeDist (c.height d₀) (c.red hℓ d₀ a (c.pos d₀ p)) (c.red hℓ d₀ a (c.pos d₀ q)) = 0 := by
    rintro ⟨d, s⟩ ⟨e, t⟩ hd ⟨n, hn, hle, he, hmin⟩
    obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hd
    simp only at hn hle he hmin
    have hn' : (π ^ (i + n)) d₀ = e := by rwa [add_comm, pow_add, Equiv.Perm.mul_apply]
    subst hn'
    rw [c.red_pos hℓ, c.red_pos hℓ]
    rw [c.height_pow, c.height_pow] at he
    have hA := arcSum_add (π := π) (ℓ := ℓ) (d := d₀) i n
    refine c.treeDist_red_eq_zero hℓ d₀ ha (by linarith) he.symm fun z hz => ?_
    have := hmin (z - arcSum π ℓ d₀ i) (by linarith [hz.1]) (by linarith [hz.2])
    rwa [c.height_pow, c.height_pow, add_sub_cancel] at this
  rcases h with h | h
  · exact key hp h
  · obtain ⟨n, hn, -⟩ := id h
    rw [treeDist_comm]
    refine key ?_ h
    exact hp.trans (Equiv.Perm.SameCycle.symm ⟨n, by simpa using hn⟩)

omit ha

/-- Every place has a point of a half open arc. -/
theorem exists_loc (x : ℝ) : ∃ p : D × ℝ, π.SameCycle d₀ p.1 ∧ p.2 ∈ Ico 0 (ℓ p.1) ∧
    ∀ a, c.red hℓ d₀ a (c.pos d₀ p) = c.red hℓ d₀ a x := by
  have hL := c.circle_pos hℓ d₀
  have hN : ∀ n, ∀ y, 0 ≤ y → y < arcSum π ℓ d₀ n →
      ∃ i, arcSum π ℓ d₀ i ≤ y ∧ y < arcSum π ℓ d₀ (i + 1) := by
    intro n
    induction n with
    | zero =>
      intro y h₁ h₂
      rw [arcSum_zero] at h₂
      linarith
    | succ n ih =>
      intro y h₁ h₂
      rcases lt_or_ge y (arcSum π ℓ d₀ n) with h | h
      exacts [ih y h₁ h, ⟨n, h, h₂⟩]
  have hy := toIcoMod_mem_Ico' hL x
  obtain ⟨i, hi, hi'⟩ := hN (minimalPeriod π d₀) _ hy.1 hy.2
  rw [arcSum_succ] at hi'
  refine ⟨((π ^ i) d₀, toIcoMod hL 0 x - arcSum π ℓ d₀ i), sameCycle_pow d₀ i,
    ⟨by linarith, by linarith⟩, fun a => ?_⟩
  rw [c.red_pos hℓ, add_sub_cancel, red, red, ← self_sub_toIcoDiv_zsmul hL 0 x,
    toIcoMod_sub_zsmul]

/-- A point over a place. -/
def loc (x : ℝ) : D × ℝ :=
  (c.exists_loc hℓ d₀ x).choose

namespace IsShrinkingMap

variable {c d₀} {T : D × ℝ → D × ℝ} {R : ℝ} (hT : c.IsShrinkingMap d₀ T R)
include hT hℓ

/-- The map of the cut tree. -/
theorem tree_map : ∃ (a b : ℝ) (B : Finset ℝ), a ≤ b ∧ b = a + c.circle d₀ ∧
    c.height d₀ a = 0 ∧
    (∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ z ∈ B, z ≤ x ∨ y ≤ z) →
      c.height d₀ y - c.height d₀ x = y - x ∨ c.height d₀ y - c.height d₀ x = x - y) ∧
    (∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ z ∈ B, z ≤ x ∨ y ≤ z) →
      treeDist (c.height d₀) (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ x))))
        (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ y)))) ≤ (y - x) / R) ∧
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → c.height d₀ x = c.height d₀ y →
      (∀ z ∈ Icc x y, c.height d₀ x ≤ c.height d₀ z) →
      treeDist (c.height d₀) (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ x))))
        (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ y)))) = 0 := by
  have hL := c.circle_pos hℓ d₀
  have hh := c.lipschitzWith_height hℓ d₀
  obtain ⟨z, hz⟩ := c.exists_height_eq_zero d₀
  set a := toIcoMod hL 0 z with hadef
  have ha : c.height d₀ a = 0 := (c.height_red hℓ d₀ 0 z).trans hz
  have ha' := toIcoMod_mem_Ico' hL z
  rw [← hadef] at ha'
  set N := minimalPeriod π d₀
  let B : Finset ℝ := (Finset.range (2 * N + 1)).biUnion fun i =>
    insert (arcSum π ℓ d₀ i) ((c.breaks ((π ^ i) d₀)).image (arcSum π ℓ d₀ i + ·))
  have hloc : ∀ x, π.SameCycle d₀ (c.loc hℓ d₀ x).1 ∧
      (c.loc hℓ d₀ x).2 ∈ Ico 0 (ℓ (c.loc hℓ d₀ x).1) ∧
      ∀ a, c.red hℓ d₀ a (c.pos d₀ (c.loc hℓ d₀ x)) = c.red hℓ d₀ a x :=
    fun x => (c.exists_loc hℓ d₀ x).choose_spec
  -- a step without a break lies in one arc
  have hpiece : ∀ x y, a ≤ x → x < y → y ≤ a + c.circle d₀ → (∀ z ∈ B, z ≤ x ∨ y ≤ z) →
      ∃ i, i < 2 * N ∧ arcSum π ℓ d₀ i ≤ x ∧ y ≤ arcSum π ℓ d₀ i + ℓ ((π ^ i) d₀) := by
    intro x y hx hxy hy hB
    have hx2 : x < arcSum π ℓ d₀ (2 * N + 0) := by
      rw [c.arcSum_add_period]
      simp only [Nat.cast_ofNat, arcSum_zero, add_zero]
      linarith [ha'.2]
    have hex : ∃ i, x < arcSum π ℓ d₀ i := ⟨_, hx2⟩
    have hs := Nat.find_spec hex
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun e => by
      rw [e, arcSum_zero] at hs
      linarith [ha'.1]
    have hle := Nat.find_min' hex hx2
    rw [hi] at hs hle
    have h₁ : arcSum π ℓ d₀ i ≤ x := not_lt.1 (Nat.find_min hex (by omega))
    refine ⟨i, by omega, h₁, ?_⟩
    rcases hB (arcSum π ℓ d₀ (i + 1)) (Finset.mem_biUnion.2 ⟨i + 1, Finset.mem_range.2 (by omega),
      Finset.mem_insert_self _ _⟩) with e | e
    · linarith
    · rwa [arcSum_succ] at e
  refine ⟨a, a + c.circle d₀, B, by linarith, rfl, ha, ?_, ?_, ?_⟩
  · intro x y hx hxy hy hB
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨i, hi, h₁, h₂⟩ := hpiece x y hx hlt hy hB
    have := c.slope ((π ^ i) d₀) (x - arcSum π ℓ d₀ i) (y - arcSum π ℓ d₀ i) (by linarith)
      (by linarith) (by linarith) fun z hz => by
        rcases hB (arcSum π ℓ d₀ i + z) (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)⟩) with e | e
        exacts [Or.inl (by linarith), Or.inr (by linarith)]
    simpa only [c.height_pow, add_sub_cancel, sub_sub_sub_cancel_right] using this
  · intro x y hx hxy hy hB
    rcases hxy.eq_or_lt with rfl | hlt
    · rw [(treeDist_eq_zero_iff hh).2 ⟨rfl, fun u hu => by simp [show u = _ by simpa using hu]⟩]
      simp
    obtain ⟨i, -, h₁, h₂⟩ := hpiece x y hx hlt hy hB
    set d := (π ^ i) d₀
    set A := arcSum π ℓ d₀ i
    have hd : π.SameCycle d₀ d := sameCycle_pow d₀ i
    -- in this arc the images are those of its points
    have hin : ∀ u, A ≤ u → u ≤ A + ℓ d → treeDist (c.height d₀)
        (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ u))))
        (c.red hℓ d₀ a (c.pos d₀ (T (d, u - A)))) = 0 := by
      intro u hu hu'
      rcases hu'.eq_or_lt with e | e
      · have heq : c.loc hℓ d₀ u = (π d, 0) := by
          refine c.eq_of_red_eq hℓ d₀ a (hloc u).1 (hd.trans ⟨1, by simp⟩) (hloc u).2.1
            ⟨le_rfl, hℓ _⟩ ?_
          rw [(hloc u).2.2 a, show π d = (π ^ (i + 1)) d₀ by
            rw [pow_succ', Equiv.Perm.mul_apply], c.red_pos hℓ, arcSum_succ, add_zero]
          exact congrArg _ e
        rw [heq, show u - A = ℓ d by linarith, treeDist_comm]
        refine c.treeDist_eq_zero_of_rel hℓ d₀ ha (hT.sameCycle _ hd ⟨(hℓ d).le, le_rfl⟩)
          (hT.map_rel _ _ hd (hd.trans ⟨1, by simp⟩) ⟨(hℓ d).le, le_rfl⟩ ⟨le_rfl, (hℓ _).le⟩ ?_)
        refine Or.inl ⟨1, by simp, by simp [arcSum], by simp [c.height_shift], fun v hv hv' => ?_⟩
        simp [arcSum] at hv'
        rw [le_antisymm hv' hv]
      · rw [show c.loc hℓ d₀ u = (d, u - A) from c.eq_of_red_eq hℓ d₀ a (hloc u).1 hd (hloc u).2.1
          ⟨by linarith, by linarith⟩ (by rw [(hloc u).2.2 a, c.red_pos hℓ, add_sub_cancel])]
        exact (treeDist_eq_zero_iff hh).2 ⟨rfl, fun v hv => by simp [show v = _ by simpa using hv]⟩
    obtain ⟨hfst, hsnd⟩ := hT.shrink d hd (x - A) ⟨by linarith, by linarith⟩ (y - A)
      ⟨by linarith, by linarith⟩
    have h₃ : treeDist (c.height d₀) (c.red hℓ d₀ a (c.pos d₀ (T (d, x - A))))
        (c.red hℓ d₀ a (c.pos d₀ (T (d, y - A)))) ≤ (y - x) / R := by
      obtain ⟨j, hj⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
        (hT.sameCycle (d, x - A) hd ⟨by linarith, by linarith⟩)
      rw [show T (d, x - A) = ((π ^ j) d₀, (T (d, x - A)).2) from Prod.ext hj.symm rfl,
        show T (d, y - A) = ((π ^ j) d₀, (T (d, y - A)).2) from
          Prod.ext (hfst ▸ hj.symm) rfl, c.red_pos hℓ, c.red_pos hℓ]
      refine (c.treeDist_red_le hℓ d₀ ha _ _).trans ?_
      rw [add_sub_add_left_eq_sub]
      refine hsnd.trans_eq ?_
      rw [abs_of_nonpos (by linarith)]
      ring
    have t₁ := treeDist_triangle hh (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ x))))
      (c.red hℓ d₀ a (c.pos d₀ (T (d, x - A)))) (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ y))))
    have t₂ := treeDist_triangle hh (c.red hℓ d₀ a (c.pos d₀ (T (d, x - A))))
      (c.red hℓ d₀ a (c.pos d₀ (T (d, y - A)))) (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ y))))
    have e₁ := hin x h₁ (by linarith)
    have e₂ := hin y (by linarith) h₂
    rw [treeDist_comm] at e₂
    linarith
  · intro x y hx hxy hy he hmin
    refine c.treeDist_eq_zero_of_rel hℓ d₀ ha (hT.sameCycle _ (hloc x).1
      (Ico_subset_Icc_self (hloc x).2.1)) (hT.map_rel _ _ (hloc x).1 (hloc y).1
      (Ico_subset_Icc_self (hloc x).2.1) (Ico_subset_Icc_self (hloc y).2.1) ?_)
    refine c.rel_of_treeDist_eq_zero hℓ d₀ (a := a) (hloc x).1 (hloc y).1 (hloc x).2.1 (hloc y).2.1
      ?_
    rw [(hloc x).2.2 a, (hloc y).2.2 a]
    exact c.treeDist_red_eq_zero hℓ d₀ ha hxy he hmin

/-- **A shrinking map fixes a point of the tree.** -/
theorem exists_rel (hR : 1 < R) :
    ∃ p, π.SameCycle d₀ p.1 ∧ p.2 ∈ Ico 0 (ℓ p.1) ∧ c.Rel p (T p) := by
  obtain ⟨a, b, B, hab, rfl, ha, hslope, hpiece, hzero⟩ := hT.tree_map hℓ
  have hh := c.lipschitzWith_height hℓ d₀
  obtain ⟨x, hx, h0⟩ := exists_treeDist_eq_zero hh hab B hslope
    (f := fun x => c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ x))))
    (fun x _ => Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _)) hR hpiece hzero
  obtain ⟨h₁, h₂, h₃⟩ : π.SameCycle d₀ (c.loc hℓ d₀ x).1 ∧
      (c.loc hℓ d₀ x).2 ∈ Ico 0 (ℓ (c.loc hℓ d₀ x).1) ∧
      ∀ a, c.red hℓ d₀ a (c.pos d₀ (c.loc hℓ d₀ x)) = c.red hℓ d₀ a x :=
    (c.exists_loc hℓ d₀ x).choose_spec
  refine ⟨_, h₁, h₂, c.rel_of_treeDist_eq_zero hℓ d₀ (a := a) h₁
    (hT.sameCycle _ h₁ (Ico_subset_Icc_self h₂)) h₂ (hT.mem_Ico _ h₁ h₂) ?_⟩
  rw [h₃ a]
  have hx' : treeDist (c.height d₀) (c.red hℓ d₀ a x) x = 0 := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · refine le_antisymm ((c.treeDist_le_add d₀ _ _).trans ?_) (treeDist_nonneg hh _ _)
      rw [c.height_red, c.height_add_circle d₀ ha, add_zero]
    · rw [show c.red hℓ d₀ a x = x from (toIcoMod_eq_self _).2 ⟨hx.1, hlt⟩]
      exact (treeDist_eq_zero_iff hh).2 ⟨rfl, fun u hu => by simp [show u = _ by simpa using hu]⟩
  have := treeDist_triangle hh (c.red hℓ d₀ a x) x
    (c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ x))))
  exact le_antisymm (by linarith) (treeDist_nonneg hh _ _)

/-- **Two fixed points are identified.** -/
theorem rel_of_eq (hR : 1 < R) {p q : D × ℝ} (hp : π.SameCycle d₀ p.1) (hq : π.SameCycle d₀ q.1)
    (hp' : p.2 ∈ Ico 0 (ℓ p.1)) (hq' : q.2 ∈ Ico 0 (ℓ q.1)) (hTp : T p = p) (hTq : T q = q) :
    c.Rel p q := by
  obtain ⟨a, b, B, hab, rfl, ha, hslope, hpiece, hzero⟩ := hT.tree_map hℓ
  have hh := c.lipschitzWith_height hℓ d₀
  have h := treeDist_le_div hh B hslope hpiece hzero
    (s := c.red hℓ d₀ a (c.pos d₀ p)) (u := c.red hℓ d₀ a (c.pos d₀ q))
    (Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _)) (Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _))
  have hfix : ∀ p : D × ℝ, π.SameCycle d₀ p.1 → p.2 ∈ Ico 0 (ℓ p.1) → T p = p →
      c.red hℓ d₀ a (c.pos d₀ (T (c.loc hℓ d₀ (c.red hℓ d₀ a (c.pos d₀ p))))) =
        c.red hℓ d₀ a (c.pos d₀ p) := by
    intro p hp hp' hTp
    obtain ⟨h₁, h₂, h₃⟩ : π.SameCycle d₀ (c.loc hℓ d₀ (c.red hℓ d₀ a (c.pos d₀ p))).1 ∧ _ :=
      (c.exists_loc hℓ d₀ (c.red hℓ d₀ a (c.pos d₀ p))).choose_spec
    rw [c.eq_of_red_eq hℓ d₀ a h₁ hp h₂ hp' ((h₃ a).trans (toIcoMod_toIcoMod _ _ _ _)), hTp]
  rw [hfix p hp hp' hTp, hfix q hq hq' hTq, le_div_iff₀ (by linarith)] at h
  exact c.rel_of_treeDist_eq_zero hℓ d₀ hp hq hp' hq' (le_antisymm
    (by nlinarith [treeDist_nonneg hh (c.red hℓ d₀ a (c.pos d₀ p)) (c.red hℓ d₀ a (c.pos d₀ q))])
    (treeDist_nonneg hh _ _))

end IsShrinkingMap

end Contour

end Surface

end
