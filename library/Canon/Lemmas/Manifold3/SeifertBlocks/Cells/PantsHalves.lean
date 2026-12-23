/-
The halves of the compact pants as squares.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Grid
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The halves of the compact pants

The compact pants are the disc of radius `2` less the discs of radius `1/4` about `3/4` and `0`.
The part above the real axis is carried to by the square: the half disc is a convex body, and
each of its vertical segments is pushed up to start on the lower edge of the upper half.

* `Manifold3.SeifertBlocks.OnEnd`: the boundary circles of the pants.
* `Manifold3.SeifertBlocks.gridCircle_apply`, `Manifold3.SeifertBlocks.exists_gridCircle_eq`:
  the grids on the circles.
* `Manifold3.SeifertBlocks.exists_faceMap`: the squares onto the halves.
-/

open Set Metric Real
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The centres of the boundary circles, in the order of the seams. -/
def endCentre : Fin 3 → ℝ := ![0, 3 / 4, 0]

/-- The signed radii of the boundary circles: the node `0` is at the centre plus this number. -/
def endRadius : Fin 3 → ℝ := ![-2, 1 / 4, 1 / 4]

/-- The senses of the boundary circles. -/
def endSense : Fin 3 → ℝ := ![1, -1, -1]

/-- A point is on the boundary circle `i`. -/
def OnEnd (i : Fin 3) (z : ℂ) : Prop :=
  ‖z - endCentre i‖ = |endRadius i|

/-- The square of the distance to a centre on the real line. -/
theorem sq_norm_sub_ofReal (z : ℂ) (c : ℝ) :
    ‖z - (c : ℂ)‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The grid on a boundary circle in centre, radius and sense. -/
theorem gridCircle_apply (N : ℕ) (i : Fin 3) (x : ℝ) :
    gridCircle N i x = (endCentre i : ℂ) + (endRadius i : ℂ) *
      Complex.exp (((endSense i * (2 * π * x / N) : ℝ) : ℂ) * Complex.I) := by
  rw [gridCircle]
  fin_cases i
  · simp only [endIndex, endShift, endCentre, endRadius, endSense, ring, Fin.zero_eta,
      Matrix.cons_val_zero, outerRadius_zero, one_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_add]
    push_cast
    ring
  · simp only [endIndex, endShift, endCentre, endRadius, endSense, ring, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, innerRadius_zero]
    push_cast
    ring_nf
  · simp only [endIndex, endShift, endCentre, endRadius, endSense, ring, Fin.reduceFinMk,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, innerRadius_zero]
    push_cast
    ring_nf

/-- The height of a point of a grid. -/
theorem im_gridCircle (N : ℕ) (i : Fin 3) (x : ℝ) :
    (gridCircle N i x).im = -(|endRadius i| * Real.sin (2 * π * x / N)) := by
  rw [gridCircle_apply, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  fin_cases i <;>
    simp [endRadius, endSense]

/-- The grids are on their circles. -/
theorem onEnd_gridCircle (N : ℕ) (i : Fin 3) (x : ℝ) : OnEnd i (gridCircle N i x) := by
  rw [OnEnd, gridCircle_apply, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The grids run over all of their circles. -/
theorem exists_gridCircle_eq {N : ℕ} (hN : N ≠ 0) {i : Fin 3} {z : ℂ} (h : OnEnd i z) :
    ∃ x, gridCircle N i x = z := by
  have hw : endRadius i ≠ 0 := by fin_cases i <;> norm_num [endRadius]
  have hs : endSense i * endSense i = 1 := by fin_cases i <;> norm_num [endSense]
  set u : ℂ := (z - endCentre i) / endRadius i
  have hu : ‖u‖ = 1 := by
    rw [norm_div, h, Complex.norm_real, Real.norm_eq_abs, div_self (abs_ne_zero.2 hw)]
  refine ⟨endSense i * u.arg * N / (2 * π), ?_⟩
  have e : endSense i * (2 * π * (endSense i * u.arg * N / (2 * π)) / N) = u.arg := by
    field_simp
    linear_combination u.arg * hs
  rw [gridCircle_apply, e]
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at this
  rw [this, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hw), add_sub_cancel]

/-- Equal points of a grid differ by whole turns. -/
theorem gridCircle_eq_iff {N : ℕ} (hN : N ≠ 0) {i : Fin 3} {x x' : ℝ} :
    gridCircle N i x = gridCircle N i x' ↔ ∃ k : ℤ, x - x' = k * N := by
  have hw : (endRadius i : ℂ) ≠ 0 := by fin_cases i <;> norm_num [endRadius]
  have hσ : endSense i = 1 ∨ endSense i = -1 := by fin_cases i <;> norm_num [endSense]
  rw [gridCircle_apply, gridCircle_apply, add_right_inj, mul_right_inj' hw,
    Complex.exp_eq_exp_iff_exists_int]
  have hc : ∀ k : ℤ, (((endSense i * (2 * π * x / N) : ℝ) : ℂ) * Complex.I =
      ((endSense i * (2 * π * x' / N) : ℝ) : ℂ) * Complex.I + k * (2 * π * Complex.I)) ↔
      endSense i * (x - x') = k * N := fun k => by
    rw [show ((endSense i * (2 * π * x' / N) : ℝ) : ℂ) * Complex.I + k * (2 * π * Complex.I) =
        ((endSense i * (2 * π * x' / N) + k * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj]
    field_simp
    constructor <;> intro h <;> linarith
  simp only [hc]
  rcases hσ with h | h <;> rw [h] <;> constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k, by linarith⟩
  · exact ⟨k, by linarith⟩
  · exact ⟨-k, by push_cast; linarith⟩
  · exact ⟨-k, by push_cast; linarith⟩

/-- The boundary circles are disjoint. -/
theorem OnEnd.eq {i j : Fin 3} {z : ℂ} (hi : OnEnd i z) (hj : OnEnd j z) : i = j := by
  have hsq : ∀ {k : Fin 3}, OnEnd k z →
      (z.re - endCentre k) ^ 2 + z.im ^ 2 = endRadius k ^ 2 := fun {k} h => by
    rw [← sq_norm_sub_ofReal, h, sq_abs]
  have h1 := hsq hi
  have h2 := hsq hj
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (norm_num [endCentre, endRadius, Matrix.cons_val] at h1 h2
       nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 3 / 8), sq_nonneg (z.re + 1)])

/-- The boundary circles lie in the pants. -/
theorem OnEnd.mem_holedPants {i : Fin 3} {z : ℂ} (h : OnEnd i z) : z ∈ holedPants := by
  have h0 := sq_norm_sub_ofReal z 0
  have h1 := sq_norm_sub_ofReal z (3 / 4)
  have hk := congrArg (· ^ 2) h
  simp only [sq_norm_sub_ofReal, sq_abs] at hk
  rw [Complex.ofReal_zero, sub_zero] at h0
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> norm_num [endCentre, endRadius, Matrix.cons_val] at hk <;>
    nlinarith [norm_nonneg z, norm_nonneg (z - ((3 / 4 : ℝ) : ℂ)), sq_nonneg z.im,
      sq_nonneg (z.re - 1), sq_nonneg (z.re - 1 / 2), sq_nonneg (z.re + 1)]

/-- The lower edge of the upper half over a real number. -/
def halfBottom (x : ℝ) : ℝ :=
  max √(1 / 16 - x ^ 2) √(1 / 16 - (x - 3 / 4) ^ 2)

/-- The vertical push of the half disc onto the upper half of the pants. -/
def halfPush (v : Fin 2 → ℝ) : ℂ :=
  ⟨v 0, v 1 + halfBottom (v 0) * (1 - v 1 / max 1 √(4 - v 0 ^ 2))⟩

/-- The half disc of radius `2`. -/
def halfDisc : Set (Fin 2 → ℝ) :=
  {v | 0 ≤ v 1 ∧ v 0 ^ 2 + v 1 ^ 2 ≤ 4}

/-- The lower edge is `0` or below the circle of radius `2`, and at most `1/4`. -/
theorem halfBottom_facts (x : ℝ) :
    0 ≤ halfBottom x ∧ halfBottom x ≤ 1 / 4 ∧ (halfBottom x ≠ 0 → x ^ 2 < 1) := by
  refine ⟨le_max_of_le_left (Real.sqrt_nonneg _), max_le ?_ ?_, fun h => ?_⟩
  · rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg x]
  · rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (x - 3 / 4)]
  · by_contra hx
    push Not at hx
    refine h ?_
    rw [halfBottom, Real.sqrt_eq_zero'.2 (by linarith), Real.sqrt_eq_zero'.2 ?_, max_self]
    rcases le_or_gt x 0 with hx' | hx' <;> nlinarith

/-- A number is at least the lower edge exactly if the point is off the small open discs. -/
theorem halfBottom_le_iff {x y : ℝ} (hy : 0 ≤ y) :
    halfBottom x ≤ y ↔ 1 / 16 ≤ x ^ 2 + y ^ 2 ∧ 1 / 16 ≤ (x - 3 / 4) ^ 2 + y ^ 2 := by
  rw [halfBottom, max_le_iff, Real.sqrt_le_left hy, Real.sqrt_le_left hy]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A point on the lower edge is real or on a small circle. -/
theorem eq_halfBottom_iff {x y : ℝ} (h : halfBottom x ≤ y) :
    y = halfBottom x ↔ y = 0 ∨ x ^ 2 + y ^ 2 = 1 / 16 ∨ (x - 3 / 4) ^ 2 + y ^ 2 = 1 / 16 := by
  have hb := halfBottom_facts x
  have hy : 0 ≤ y := hb.1.trans h
  obtain ⟨h1, h2⟩ := (halfBottom_le_iff hy).1 h
  constructor
  · rintro rfl
    by_contra hne
    push Not at hne
    obtain ⟨h0, h3, h4⟩ := hne
    rcases max_choice √(1 / 16 - x ^ 2) √(1 / 16 - (x - 3 / 4) ^ 2) with hm | hm
    · refine h3 ?_
      rw [← halfBottom] at hm
      rw [hm] at h0 ⊢
      rw [Real.sq_sqrt (le_of_not_ge fun hle => h0 (Real.sqrt_eq_zero'.2 hle))]
      ring
    · refine h4 ?_
      rw [← halfBottom] at hm
      rw [hm] at h0 ⊢
      rw [Real.sq_sqrt (le_of_not_ge fun hle => h0 (Real.sqrt_eq_zero'.2 hle))]
      ring
  · intro hc
    refine le_antisymm ?_ h
    rcases hc with rfl | hc | hc
    · exact hb.1
    · exact le_max_of_le_left (Real.le_sqrt_of_sq_le (by linarith))
    · exact le_max_of_le_right (Real.le_sqrt_of_sq_le (by linarith))

/-- The push is continuous. -/
theorem continuous_halfPush : Continuous halfPush := by
  have hc : Continuous fun v : Fin 2 → ℝ =>
      v 1 + halfBottom (v 0) * (1 - v 1 / max 1 √(4 - v 0 ^ 2)) := by
    unfold halfBottom
    exact (continuous_apply 1).add ((by fun_prop : Continuous fun v : Fin 2 → ℝ =>
        max √(1 / 16 - v 0 ^ 2) √(1 / 16 - (v 0 - 3 / 4) ^ 2)).mul
      (continuous_const.sub ((continuous_apply 1).div (by fun_prop) fun v =>
        (one_pos.trans_le (le_max_left _ _)).ne')))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_apply 0).prodMk hc)

/-- The factor of a vertical segment. -/
theorem halfPush_im (v : Fin 2 → ℝ) :
    0 < 1 - halfBottom (v 0) / max 1 √(4 - v 0 ^ 2) ∧
      (halfPush v).im = halfBottom (v 0) + v 1 * (1 - halfBottom (v 0) / max 1 √(4 - v 0 ^ 2)) := by
  refine ⟨?_, by simp only [halfPush]; ring⟩
  rw [sub_pos, div_lt_one (one_pos.trans_le (le_max_left _ _))]
  linarith [(halfBottom_facts (v 0)).2.1, le_max_left 1 √(4 - v 0 ^ 2)]

/-- The push of the half disc and what it does to the edge. -/
theorem halfPush_spec {v : Fin 2 → ℝ} (hv : v ∈ halfDisc) :
    halfPush v ∈ holedPants ∧ 0 ≤ (halfPush v).im ∧
      ((v 1 = 0 ∨ v 0 ^ 2 + v 1 ^ 2 = 4) ↔ (halfPush v).im = 0 ∨ ∃ i, OnEnd i (halfPush v)) := by
  obtain ⟨hk, him⟩ := halfPush_im v
  obtain ⟨hb0, hb4, hbx⟩ := halfBottom_facts (v 0)
  obtain ⟨hv0, hv4⟩ := hv
  set y := (halfPush v).im with hy
  set k := 1 - halfBottom (v 0) / max 1 √(4 - v 0 ^ 2) with hkd
  have hyb : halfBottom (v 0) ≤ y := by rw [him]; nlinarith
  obtain ⟨h1, h2⟩ := (halfBottom_le_iff (hb0.trans hyb)).1 hyb
  have hre : (halfPush v).re = v 0 := rfl
  have hn : ∀ c : ℝ, ‖halfPush v - (c : ℂ)‖ ^ 2 = (v 0 - c) ^ 2 + y ^ 2 := fun c => by
    rw [sq_norm_sub_ofReal, hre]
  -- the top of a segment stays on the circle of radius two
  have htop : v 0 ^ 2 + y ^ 2 ≤ 4 ∧ (v 0 ^ 2 + y ^ 2 = 4 ↔ v 0 ^ 2 + v 1 ^ 2 = 4) := by
    rcases eq_or_ne (halfBottom (v 0)) 0 with h0 | h0
    · have : y = v 1 := by rw [him, hkd, h0]; simp
      rw [this]
      exact ⟨hv4, Iff.rfl⟩
    · have hx := hbx h0
      set H := √(4 - v 0 ^ 2)
      have hH2 : H ^ 2 = 4 - v 0 ^ 2 := Real.sq_sqrt (by linarith)
      have hH1 : 1 ≤ H := Real.one_le_sqrt.2 (by linarith)
      have hvH : v 1 ≤ H := Real.le_sqrt_of_sq_le (by linarith)
      rw [max_eq_right hH1] at hkd
      have hyH : H - y = (H - v 1) * k := by
        rw [him, hkd]
        field_simp
        ring
      have hle : y ≤ H := by nlinarith
      refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩⟩
      · have : H = y := (sq_eq_sq₀ (by linarith) (hb0.trans hyb)).1 (by linarith)
        have : v 1 = H := by nlinarith
        rw [this]
        linarith
      · have : v 1 = H := (sq_eq_sq₀ hv0 (by linarith)).1 (by linarith)
        rw [this, sub_self, zero_mul, sub_eq_zero] at hyH
        rw [← hyH]
        linarith
  have hn0 : ‖halfPush v‖ ^ 2 = v 0 ^ 2 + y ^ 2 := by simpa using hn 0
  have hn3 : ‖halfPush v - ((3 / 4 : ℝ) : ℂ)‖ ^ 2 = (v 0 - 3 / 4) ^ 2 + y ^ 2 := hn _
  refine ⟨⟨?_, ?_, ?_⟩, hb0.trans hyb, ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 (by linarith [htop.1])
  · exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 (by linarith)
  · exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 (by linarith)
  have hend : ∀ i, OnEnd i (halfPush v) ↔
      (v 0 - endCentre i) ^ 2 + y ^ 2 = endRadius i ^ 2 := fun i => by
    rw [← hn, ← sq_abs (endRadius i), sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
    rfl
  have hbot : v 1 = 0 ↔ y = halfBottom (v 0) := by
    rw [him, add_eq_left, mul_eq_zero, or_iff_left hk.ne']
  rw [hbot, eq_halfBottom_iff hyb, ← htop.2]
  constructor
  · rintro ((h | h | h) | h)
    · exact .inl h
    · exact .inr ⟨2, (hend 2).2 (by simp [endCentre, endRadius]; linarith)⟩
    · exact .inr ⟨1, (hend 1).2 (by simp [endCentre, endRadius]; linarith)⟩
    · exact .inr ⟨0, (hend 0).2 (by simp [endCentre, endRadius]; linarith)⟩
  · rintro (h | ⟨i, hi⟩)
    · exact .inl (.inl h)
    · have := (hend i).1 hi
      fin_cases i <;> norm_num [endCentre, endRadius, Matrix.cons_val] at this
      · exact .inr this
      · exact .inl (.inr (.inr (by linarith)))
      · exact .inl (.inr (.inl (by linarith)))

/-- The push is injective. -/
theorem injOn_halfPush : InjOn halfPush halfDisc := fun v _ w _ e => by
  have h0 : v 0 = w 0 := congrArg Complex.re e
  have h1 := congrArg Complex.im e
  rw [(halfPush_im v).2, (halfPush_im w).2, h0] at h1
  have := mul_right_cancel₀ (halfPush_im w).1.ne' (add_left_cancel h1)
  funext i
  fin_cases i
  exacts [h0, this]

/-- Every point of the upper half is pushed to. -/
theorem exists_halfPush_eq {z : ℂ} (hz : z ∈ holedPants) (him : 0 ≤ z.im) :
    ∃ v ∈ halfDisc, halfPush v = z := by
  obtain ⟨h2, h1, h3⟩ := hz
  have e0 := sq_norm_sub_ofReal z 0
  have e3 := sq_norm_sub_ofReal z (3 / 4)
  rw [Complex.ofReal_zero, sub_zero, sub_zero] at e0
  have q0 : 1 / 16 ≤ z.re ^ 2 + z.im ^ 2 := by nlinarith
  have q3 : 1 / 16 ≤ (z.re - 3 / 4) ^ 2 + z.im ^ 2 := by nlinarith
  have q2 : z.re ^ 2 + z.im ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
  have hb : halfBottom z.re ≤ z.im := (halfBottom_le_iff him).2 ⟨q0, q3⟩
  obtain ⟨hb0, hb4, hbx⟩ := halfBottom_facts z.re
  set k := 1 - halfBottom z.re / max 1 √(4 - z.re ^ 2) with hkd
  have hk : 0 < k := (halfPush_im ![z.re, 0]).1
  set t := (z.im - halfBottom z.re) / k with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hb) hk.le
  refine ⟨![z.re, t], ⟨by simpa using ht0, ?_⟩, Complex.ext rfl ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases eq_or_ne (halfBottom z.re) 0 with h0 | h0
    · have : t = z.im := by rw [ht, hkd, h0]; simp
      rw [this]
      exact q2
    · set H := √(4 - z.re ^ 2)
      have hx := hbx h0
      have hH2 : H ^ 2 = 4 - z.re ^ 2 := Real.sq_sqrt (by linarith)
      have hH1 : 1 ≤ H := Real.one_le_sqrt.2 (by linarith)
      rw [max_eq_right hH1] at hkd
      have htH : t ≤ H := by
        rw [ht, div_le_iff₀ hk, hkd, mul_sub, mul_one, mul_div_cancel₀ _ (by linarith)]
        linarith [Real.le_sqrt_of_sq_le (show z.im ^ 2 ≤ 4 - z.re ^ 2 by linarith)]
      nlinarith
  · rw [(halfPush_im _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht, ← hkd, div_mul_cancel₀ _ hk.ne']
    ring

/-- The square as the half disc, the edge going to the edge. -/
theorem exists_homeomorph_halfDisc :
    ∃ h : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ), h '' closedBall 0 1 = halfDisc ∧
      ∀ v ∈ closedBall (0 : Fin 2 → ℝ) 1,
        v ∈ sphere (0 : Fin 2 → ℝ) 1 ↔ h v 1 = 0 ∨ h v 0 ^ 2 + h v 1 ^ 2 = 4 := by
  have hcl : IsClosed halfDisc :=
    (isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const)
  have hconv : Convex ℝ halfDisc := by
    rintro v ⟨h1, h2⟩ w ⟨h3, h4⟩ a b ha hb hab
    simp only [halfDisc, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by positivity, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (v 0 - w 0))
      (sq_nonneg (v 1 - w 1))), mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h4 hb]
  have hopen : IsOpen {v : Fin 2 → ℝ | 0 < v 1 ∧ v 0 ^ 2 + v 1 ^ 2 < 4} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const)
  have hint : interior halfDisc = {v : Fin 2 → ℝ | 0 < v 1 ∧ v 0 ^ 2 + v 1 ^ 2 < 4} := by
    refine Subset.antisymm (fun v hv => ?_)
      (interior_maximal (fun v hv => ⟨hv.1.le, hv.2.le⟩) hopen)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
    have hsub := fun w hw => interior_subset (hball (a := w) hw)
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne (interior_subset hv).1 fun h0 => ?_
      have hm : Function.update v 1 (-(ε / 2)) ∈ ball v ε := by
        rw [mem_ball, dist_pi_lt_iff hε]
        intro i
        rcases eq_or_ne i 1 with rfl | hi
        · rw [Function.update_self, ← h0, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith
        · rw [Function.update_of_ne hi, dist_self]
          exact hε
      have := (hsub _ hm).1
      rw [Function.update_self] at this
      linarith
    · refine lt_of_le_of_ne (interior_subset hv).2 fun h4 => ?_
      set δ := ε / (2 * (‖v‖ + 1))
      have hδ : 0 < δ := by positivity
      have hm : (1 + δ) • v ∈ ball v ε := by
        rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      have := (hsub _ hm).2
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add] at this
      rw [h4] at this
      nlinarith
  have hne : (interior halfDisc).Nonempty := by
    rw [hint]
    exact ⟨![0, 1], by norm_num⟩
  have hbdd : Bornology.IsBounded halfDisc := by
    refine isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2) |>.subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    rw [Real.norm_eq_abs, ← abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), ← sq_le_sq]
    have h4 := hv.2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  obtain ⟨g, h1, h2, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbdd
  refine ⟨g.symm, ?_, fun v hv => ?_⟩
  · rw [← h2, hcl.closure_eq, ← image_comp, g.symm_comp_self, image_id]
  · obtain ⟨w, hw, rfl⟩ := h2.symm ▸ hv
    rw [hcl.closure_eq] at hw
    rw [g.symm_apply_apply, ← closedBall_sdiff_ball, mem_sdiff, ← h1, g.injective.mem_set_image,
      hint]
    simp only [mem_ofPred_eq, hv, true_and, not_and_or, not_lt]
    constructor <;> rintro (h | h)
    · exact .inl (le_antisymm h hw.1)
    · exact .inr (le_antisymm hw.2 h)
    · exact .inl h.le
    · exact .inr h.ge

/-- The squares onto the halves: the upper one for `true`. -/
theorem exists_faceMap :
    ∃ φ : Bool → (Fin 2 → ℝ) → ℂ, ∀ b, Continuous (φ b) ∧ InjOn (φ b) (closedBall 0 1) ∧
      φ b '' closedBall 0 1 = {z ∈ holedPants | 0 ≤ (bif b then z.im else -z.im)} ∧
      φ b '' ball 0 1 =
        {z ∈ holedPants | 0 < (bif b then z.im else -z.im) ∧ ∀ i, ¬ OnEnd i z} := by
  obtain ⟨h, himg, hedge⟩ := exists_homeomorph_halfDisc
  have hm : MapsTo h (closedBall 0 1) halfDisc := fun v hv => himg ▸ mem_image_of_mem h hv
  set f := halfPush ∘ h
  have hcl : f '' closedBall 0 1 = {z ∈ holedPants | 0 ≤ z.im} := by
    rw [image_comp, himg]
    refine Subset.antisymm ?_ fun z hz => exists_halfPush_eq hz.1 hz.2
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(halfPush_spec hv).1, (halfPush_spec hv).2.1⟩
  have hop : f '' ball 0 1 = {z ∈ holedPants | 0 < z.im ∧ ∀ i, ¬ OnEnd i z} := by
    have key : ∀ v ∈ closedBall (0 : Fin 2 → ℝ) 1,
        v ∈ ball (0 : Fin 2 → ℝ) 1 ↔ 0 < (f v).im ∧ ∀ i, ¬ OnEnd i (f v) := fun v hv => by
      obtain ⟨-, h0, hiff⟩ := halfPush_spec (hm hv)
      have h' : v ∉ sphere (0 : Fin 2 → ℝ) 1 ↔
          ¬ ((f v).im = 0 ∨ ∃ i, OnEnd i (f v)) := by rw [hedge v hv, hiff]; rfl
      have hb : v ∈ ball (0 : Fin 2 → ℝ) 1 ↔ v ∉ sphere (0 : Fin 2 → ℝ) 1 :=
        ⟨fun hb hs => (mem_ball.1 hb).ne hs, fun hs => (mem_ball.2 (lt_of_le_of_ne hv hs))⟩
      rw [hb, h', not_or, not_exists]
      exact and_congr_left' ⟨fun hne => h0.lt_of_ne (Ne.symm hne), fun hpos => hpos.ne'⟩
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(halfPush_spec (hm (ball_subset_closedBall hv))).1,
        (key v (ball_subset_closedBall hv)).1 hv⟩
    · rintro ⟨hz, h1, h2⟩
      obtain ⟨v, hv, rfl⟩ := hcl.symm.subset (show z ∈ _ from ⟨hz, h1.le⟩)
      exact ⟨v, (key v hv).2 ⟨h1, h2⟩, rfl⟩
  have hfc : Continuous f := continuous_halfPush.comp h.continuous
  have hfi : InjOn f (closedBall 0 1) := injOn_halfPush.comp h.injective.injOn hm
  have hconj : ∀ z : ℂ, (conj z ∈ holedPants ↔ z ∈ holedPants) ∧
      ∀ i, (OnEnd i (conj z) ↔ OnEnd i z) := fun z => by
    have hn : ∀ c : ℝ, ‖conj z - (c : ℂ)‖ = ‖z - (c : ℂ)‖ := fun c => by
      rw [← Complex.norm_conj, map_sub, Complex.conj_conj, Complex.conj_ofReal]
    refine ⟨by simp only [holedPants, mem_ofPred_eq, hn, Complex.norm_conj], fun i => ?_⟩
    simp only [OnEnd, hn]
  refine ⟨fun b => bif b then f else conj ∘ f, Bool.rec ⟨Complex.continuous_conj.comp hfc,
    (starRingEnd ℂ).injective.comp_injOn hfi, ?_, ?_⟩ ⟨hfc, hfi, hcl, hop⟩⟩
  · simp only [cond_false, image_comp, hcl]
    ext z
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨conj z, ⟨(hconj z).1.2 h1, by simpa using h2⟩,
      Complex.conj_conj z⟩⟩
    rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨(hconj w).1.2 h1, by simpa using h2⟩
  · simp only [cond_false, image_comp, hop]
    ext z
    refine ⟨?_, fun ⟨h1, h2, h3⟩ => ⟨conj z,
      ⟨(hconj z).1.2 h1, by simpa using h2, fun i hi => h3 i (((hconj z).2 i).1 hi)⟩,
      Complex.conj_conj z⟩⟩
    rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(hconj w).1.2 h1, by simpa using h2, fun i hi => h3 i (((hconj w).2 i).1 hi)⟩

end Manifold3.SeifertBlocks
