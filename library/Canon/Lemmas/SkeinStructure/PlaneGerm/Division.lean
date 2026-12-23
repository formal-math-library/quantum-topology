/-
Weierstrass division in the ring of convergent power series in two variables.
-/
import Canon.Lemmas.PlaneCurve.Units

/-!
# Weierstrass division in `ℂ{x, y}`

Let `g ∈ ℂ{x, y}` be regular of order `d` in `y`: `g(0, y) = c y^d + ⋯` with `c ≠ 0`.  Every
convergent series is a multiple of `g` plus a convergent series of degree less than `d` in `y`.

The quotient solves `q u + A (q b) = A h`, where `g = y^d u + b`, `b` has degree less than `d` in
`y`, and `A` divides the terms of degree at least `d` by `y^d`.  As `b` is divisible by `x` the
equation is solved by a series of iterates, the `n`-th divisible by `x^n`; on a bidisc much
narrower in `x` than in `y` the iterates decrease geometrically.

## Main results

* `SkeinStructure.PlaneGerm.exists_division`: Weierstrass division.
-/

open MvPowerSeries Finset PlaneCurve

noncomputable section

namespace SkeinStructure.PlaneGerm

/-- The weight `r^i s^j` of the monomial `x^i y^j`. -/
def weight (r s : ℝ) (d : Fin 2 →₀ ℕ) : ℝ := r ^ d 0 * s ^ d 1

/-- Weights are multiplicative. -/
theorem weight_add (r s : ℝ) (d e : Fin 2 →₀ ℕ) :
    weight r s (d + e) = weight r s d * weight r s e := by
  simp only [weight, Finsupp.add_apply, pow_add]
  ring

/-- The weights for positive radii are positive. -/
theorem weight_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (d : Fin 2 →₀ ℕ) : 0 < weight r s d := by
  unfold weight
  positivity

/-- The weighted coefficients of `f` are at most `C`. -/
def BoundedBy (r s C : ℝ) (f : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ d, ‖coeff d f‖ * weight r s d ≤ C

/-- Every finite sum of weighted coefficients of `f` is at most `C`. -/
def SumBoundedBy (r s C : ℝ) (f : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ S : Finset (Fin 2 →₀ ℕ), ∑ d ∈ S, ‖coeff d f‖ * weight r s d ≤ C

/-- A bounded sum times a bounded series is bounded by the product of the bounds. -/
theorem BoundedBy.mul {r s K C : ℝ} {f g : MvPowerSeries (Fin 2) ℂ} (hr : 0 < r) (hs : 0 < s)
    (hC : 0 ≤ C) (hf : SumBoundedBy r s K f) (hg : BoundedBy r s C g) :
    BoundedBy r s (K * C) (f * g) := by
  classical
  intro d
  rw [coeff_mul]
  calc ‖∑ p ∈ antidiagonal d, coeff p.1 f * coeff p.2 g‖ * weight r s d
      ≤ ∑ p ∈ antidiagonal d, ‖coeff p.1 f * coeff p.2 g‖ * weight r s d := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (weight_pos hr hs d).le
    _ ≤ ∑ p ∈ antidiagonal d, ‖coeff p.1 f‖ * weight r s p.1 * C := sum_le_sum fun p hp => by
        rw [norm_mul, ← mem_antidiagonal.1 hp, weight_add, mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left (hg p.2)
          (mul_nonneg (norm_nonneg _) (weight_pos hr hs _).le)
    _ ≤ K * C := by
        have hinj : Set.InjOn Prod.fst
            (↑(antidiagonal d) : Set ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))) := by
          intro p hp q hq h
          rw [mem_coe, mem_antidiagonal] at hp hq
          exact Prod.ext h (add_left_cancel (a := p.1) (hp.trans (by rw [h, hq])))
        rw [← sum_mul, ← sum_image (f := fun e => ‖coeff e f‖ * weight r s e) hinj]
        exact mul_le_mul_of_nonneg_right (hf _) hC

/-- The sum of the products of the powers of two numbers in `[0, 1/2]` is at most `4`. -/
theorem sum_pow_mul_pow_le {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) (S : Finset (Fin 2 →₀ ℕ)) : ∑ d ∈ S, a ^ d 0 * b ^ d 1 ≤ 4 := by
  classical
  have hinj : Set.InjOn (fun d : Fin 2 →₀ ℕ => (d 0, d 1)) (↑S : Set (Fin 2 →₀ ℕ)) := by
    intro d _ e _ h
    rw [Prod.mk.injEq] at h
    exact Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2]
  obtain ⟨N, hN⟩ : ∃ N, S.image (fun d => (d 0, d 1)) ⊆ range N ×ˢ range N :=
    ⟨S.sup (fun d => d 0 + d 1) + 1, fun p hp => by
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
      have := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0 + d 1) hd
      simp only [mem_product, mem_range]
      omega⟩
  have hgeom : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 → ∑ i ∈ range N, q ^ i ≤ 2 := fun q h0 h1 => by
    refine ((summable_geometric_of_lt_one h0 (by linarith)).sum_le_tsum _
      fun i _ => pow_nonneg h0 _).trans ?_
    rw [tsum_geometric_of_lt_one h0 (by linarith), inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc ∑ d ∈ S, a ^ d 0 * b ^ d 1
      = ∑ p ∈ S.image (fun d => (d 0, d 1)), a ^ p.1 * b ^ p.2 :=
        (sum_image (f := fun p : ℕ × ℕ => a ^ p.1 * b ^ p.2) hinj).symm
    _ ≤ ∑ p ∈ range N ×ˢ range N, a ^ p.1 * b ^ p.2 :=
        sum_le_sum_of_subset_of_nonneg hN fun p _ _ => by positivity
    _ = (∑ i ∈ range N, a ^ i) * ∑ j ∈ range N, b ^ j := by rw [sum_product, ← sum_mul_sum]
    _ ≤ 2 * 2 := mul_le_mul (hgeom a ha ha') (hgeom b hb hb')
        (sum_nonneg fun j _ => pow_nonneg hb _) zero_le_two
    _ = 4 := by norm_num

/-- A series which converges on a bidisc has bounded sums on one of half the radii. -/
theorem sumBoundedBy_of_bound {R r s C : ℝ} {f : MvPowerSeries (Fin 2) ℂ} (hr : 0 < r)
    (hrR : r ≤ R / 2) (hs : 0 < s) (hsR : s ≤ R / 2)
    (h : ∀ d, ‖coeff d f‖ * R ^ (d 0 + d 1) ≤ C) : SumBoundedBy r s (4 * C) f := by
  have hR : 0 < R := by linarith
  have hC : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)).trans (h 0)
  intro S
  calc ∑ d ∈ S, ‖coeff d f‖ * weight r s d
      ≤ ∑ d ∈ S, C * ((r / R) ^ d 0 * (s / R) ^ d 1) := sum_le_sum fun d _ => by
        have he : ‖coeff d f‖ * weight r s d =
            ‖coeff d f‖ * R ^ (d 0 + d 1) * ((r / R) ^ d 0 * (s / R) ^ d 1) := by
          simp only [weight, div_pow, pow_add]
          field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (h d) (by positivity)
    _ ≤ C * 4 := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_pow_mul_pow_le ?_ ?_ ?_ ?_ S) hC
        · positivity
        · rw [div_le_iff₀ hR]; linarith
        · positivity
        · rw [div_le_iff₀ hR]; linarith
    _ = 4 * C := mul_comm _ _

/-- A series which converges on a bidisc and is divisible by `x` has small sums on a bidisc which
is narrow in `x`. -/
theorem sumBoundedBy_of_bound_of_dvd {R r s C : ℝ} {f : MvPowerSeries (Fin 2) ℂ} (hr : 0 < r)
    (hrR : r ≤ R / 2) (hs : 0 < s) (hsR : s ≤ R / 2)
    (h : ∀ d, ‖coeff d f‖ * R ^ (d 0 + d 1) ≤ C) (h0 : ∀ d, d 0 = 0 → coeff d f = 0) :
    SumBoundedBy r s (8 * C * r / R) f := by
  have hR : 0 < R := by linarith
  have hC : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)).trans (h 0)
  have hf := sumBoundedBy_of_bound (r := R / 2) (by linarith) le_rfl hs hsR h
  intro S
  calc ∑ d ∈ S, ‖coeff d f‖ * weight r s d
      ≤ ∑ d ∈ S, r / (R / 2) * (‖coeff d f‖ * weight (R / 2) s d) := sum_le_sum fun d _ => by
        rcases Nat.eq_zero_or_pos (d 0) with hd | hd
        · simp [h0 d hd]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
          have hpow : r ^ k ≤ (R / 2) ^ k := pow_le_pow_left₀ hr.le hrR k
          simp only [weight, hk, pow_succ]
          have he : r / (R / 2) * (‖coeff d f‖ * ((R / 2) ^ k * (R / 2) * s ^ d 1)) =
              ‖coeff d f‖ * ((R / 2) ^ k * r * s ^ d 1) := by field_simp
          rw [he]
          gcongr
    _ ≤ r / (R / 2) * (4 * C) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hf S) (by positivity)
    _ = 8 * C * r / R := by field_simp; ring

variable (n : ℕ)

/-- The terms of degree at least `n` in `y`, divided by `y^n`. -/
def divY : MvPowerSeries (Fin 2) ℂ →ₗ[ℂ] MvPowerSeries (Fin 2) ℂ where
  toFun f := fun d => coeff (d + Finsupp.single 1 n) f
  map_add' f g := MvPowerSeries.ext fun d => map_add (coeff (d + Finsupp.single 1 n)) f g
  map_smul' c f := MvPowerSeries.ext fun d => map_smul (coeff (d + Finsupp.single 1 n)) c f

/-- The coefficients of the shifted series. -/
theorem coeff_divY (f : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    coeff d (divY n f) = coeff (d + Finsupp.single 1 n) f := rfl

/-- The terms of degree less than `n` in `y`. -/
def lowY (f : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d => if d 1 < n then coeff d f else 0

/-- The coefficients of the low part. -/
theorem coeff_lowY (f : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    coeff d (lowY n f) = if d 1 < n then coeff d f else 0 := rfl

/-- A series is its low part plus `y^n` times the shifted series. -/
theorem lowY_add (f : MvPowerSeries (Fin 2) ℂ) :
    lowY n f + monomial (Finsupp.single (1 : Fin 2) n) (1 : ℂ) * divY n f = f := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [map_add, coeff_lowY, coeff_monomial_mul, coeff_divY, one_mul]
  by_cases hd : d 1 < n
  · rw [if_pos hd, if_neg (fun h => by simpa using (h 1).trans_lt hd), add_zero]
  · rw [if_neg hd, zero_add, if_pos (Finsupp.single_le_iff.2 (not_lt.1 hd)),
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (not_lt.1 hd))]

/-- Shifting back a multiple of `y^n`. -/
theorem divY_monomial_mul (f : MvPowerSeries (Fin 2) ℂ) :
    divY n (monomial (Finsupp.single (1 : Fin 2) n) (1 : ℂ) * f) = f := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [coeff_divY, coeff_monomial_mul, if_pos le_add_self, add_tsub_cancel_right, one_mul]

/-- The shift keeps convergence, on the same bidisc. -/
theorem bound_divY {R C : ℝ} {f : MvPowerSeries (Fin 2) ℂ} (hR : 0 < R)
    (h : ∀ d, ‖coeff d f‖ * R ^ (d 0 + d 1) ≤ C) (d : Fin 2 →₀ ℕ) :
    ‖coeff d (divY n f)‖ * R ^ (d 0 + d 1) ≤ C / R ^ n := by
  rw [coeff_divY, le_div_iff₀ (pow_pos hR n)]
  refine le_of_eq_of_le ?_ (h (d + Finsupp.single 1 n))
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, pow_add]
  ring

/-- The shift of a bounded series is bounded. -/
theorem BoundedBy.divY {r s C : ℝ} {f : MvPowerSeries (Fin 2) ℂ} (hs : 0 < s)
    (h : BoundedBy r s C f) : BoundedBy r s (C / s ^ n) (divY n f) := by
  intro d
  rw [coeff_divY, le_div_iff₀ (pow_pos hs n)]
  refine le_of_eq_of_le ?_ (h (d + Finsupp.single 1 n))
  simp only [weight, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, pow_add]
  ring

/-- A product with a series divisible by `x^k` sees only such terms. -/
theorem coeff_mul_eq_zero_of_lt {k l : ℕ} {f g : MvPowerSeries (Fin 2) ℂ}
    (hf : ∀ d, d 0 < k → coeff d f = 0) (hg : ∀ d, d 0 < l → coeff d g = 0)
    {d : Fin 2 →₀ ℕ} (hd : d 0 < k + l) : coeff d (f * g) = 0 := by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, Finsupp.add_apply] at hd
  rcases Nat.lt_or_ge (p.1 0) k with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- The shift keeps divisibility by `x^k`. -/
theorem coeff_divY_eq_zero {k : ℕ} {f : MvPowerSeries (Fin 2) ℂ}
    (hf : ∀ d, d 0 < k → coeff d f = 0) {d : Fin 2 →₀ ℕ} (hd : d 0 < k) :
    coeff d (divY n f) = 0 :=
  hf _ (by simpa using hd)

/-- The quotient: a bounded solution of the equation of the division. -/
theorem exists_solution {r s K L C : ℝ} (hr : 0 < r) (hs : 0 < s)
    {v b a : MvPowerSeries (Fin 2) ℂ} (hv : SumBoundedBy r s K v) (hb : SumBoundedBy r s L b)
    (hsmall : K * (L / s ^ n) ≤ 1 / 2) (ha : BoundedBy r s C a)
    (hb0 : ∀ d, d 0 = 0 → coeff d b = 0) :
    ∃ q : MvPowerSeries (Fin 2) ℂ, BoundedBy r s (2 * (K * C)) q ∧
      q = v * (a - divY n (b * q)) := by
  classical
  have hC : 0 ≤ C := (mul_nonneg (norm_nonneg _) (weight_pos hr hs 0).le).trans (ha 0)
  have hK : 0 ≤ K := le_trans (by simp) (hv ∅)
  have hL : 0 ≤ L := le_trans (by simp) (hb ∅)
  let p : ℕ → MvPowerSeries (Fin 2) ℂ := fun m =>
    Nat.rec (v * a) (fun _ t => -(v * divY n (b * t))) m
  have hp0 : p 0 = v * a := rfl
  have hps : ∀ m, p (m + 1) = -(v * divY n (b * p m)) := fun _ => rfl
  have hord : ∀ m d, d 0 < m → coeff d (p m) = 0 := by
    intro m
    induction m with
    | zero => intro d hd; omega
    | succ m ih =>
      intro d hd
      rw [hps, map_neg, coeff_mul_eq_zero_of_lt (k := 0) (l := m + 1) 
        (fun d h => absurd h (by omega))
        (fun e he => coeff_divY_eq_zero n (fun e' he' => coeff_mul_eq_zero_of_lt (k := 1) (l := m)
          (fun d h => hb0 d (by omega)) ih (by omega)) he) (by omega), neg_zero]
  have hbd : ∀ m, BoundedBy r s (K * C * (1 / 2) ^ m) (p m) := by
    intro m
    induction m with
    | zero => simpa [hp0] using BoundedBy.mul hr hs hC hv ha
    | succ m ih =>
      have h1 := BoundedBy.mul hr hs (by positivity) hv
        ((BoundedBy.mul hr hs (by positivity) hb ih).divY n hs)
      intro d
      rw [hps, map_neg, norm_neg]
      refine (h1 d).trans ?_
      calc K * (L * (K * C * (1 / 2) ^ m) / s ^ n)
          = K * (L / s ^ n) * (K * C * (1 / 2) ^ m) := by ring
        _ ≤ 1 / 2 * (K * C * (1 / 2) ^ m) := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = K * C * (1 / 2) ^ (m + 1) := by ring
  let part : ℕ → MvPowerSeries (Fin 2) ℂ := fun N => ∑ m ∈ range (N + 1), p m
  let q : MvPowerSeries (Fin 2) ℂ := fun d => coeff d (part (d 0))
  have hstab : ∀ N d, d 0 ≤ N → coeff d q = coeff d (part N) := by
    intro N d hd
    show coeff d (part (d 0)) = _
    simp only [part, map_sum]
    exact sum_subset (fun m hm => by simp only [mem_range] at hm ⊢; omega)
      fun m _ hm => hord m d (by simp only [mem_range] at hm; omega)
  refine ⟨q, fun d => ?_, MvPowerSeries.ext fun d => ?_⟩
  · calc ‖coeff d q‖ * weight r s d ≤ ∑ m ∈ range (d 0 + 1), K * C * (1 / 2) ^ m := by
          rw [hstab _ d le_rfl, map_sum]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (weight_pos hr hs d).le).trans ?_
          rw [sum_mul]
          exact sum_le_sum fun m _ => hbd m d
      _ ≤ K * C * 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = 2 * (K * C) := mul_comm _ _
  · have hrec : part (d 0) = v * (a - divY n (b * part (d 0))) + v * divY n (b * p (d 0)) := by
      have h1 : ∀ N, part (N + 1) = v * a - v * divY n (b * part N) := by
        intro N
        simp only [part]
        rw [sum_range_succ', hp0]
        simp only [hps, sum_neg_distrib, mul_sum, map_sum]
        abel
      have h2 : part (d 0 + 1) = part (d 0) + p (d 0 + 1) := sum_range_succ _ _
      rw [h1, hps] at h2
      rw [mul_sub, h2]
      abel
    have hlast : coeff d (v * divY n (b * p (d 0))) = 0 :=
      coeff_mul_eq_zero_of_lt (k := 0) (l := d 0 + 1) (fun d h => absurd h (by omega))
        (fun e he => coeff_divY_eq_zero n (fun e' he' => coeff_mul_eq_zero_of_lt (k := 1)
          (l := d 0) (fun d h => hb0 d (by omega)) (hord _) (by omega)) he) (by omega)
    rw [hstab _ d le_rfl, hrec, map_add, hlast, add_zero]
    have hdiff : ∀ e : Fin 2 →₀ ℕ, e 0 < d 0 + 1 → coeff e (part (d 0) - q) = 0 := fun e he => by
      rw [map_sub, hstab (d 0) e (by omega), sub_self]
    have hz : coeff d (v * divY n (b * (part (d 0) - q))) = 0 :=
      coeff_mul_eq_zero_of_lt (k := 0) (l := d 0 + 1) (fun d h => absurd h (by omega))
        (fun e he => coeff_divY_eq_zero n (fun e' he' => coeff_mul_eq_zero_of_lt (k := 0)
          (l := d 0 + 1) (fun d h => absurd h (by omega)) hdiff (by omega)) he) (by omega)
    rw [mul_sub b, map_sub (divY n), mul_sub, map_sub, sub_eq_zero] at hz
    rw [mul_sub, mul_sub, map_sub, map_sub, hz]

/-- **Weierstrass division.**  If `g(0, y)` has order `n`, every convergent series is a multiple
of `g` plus a convergent series of degree less than `n` in `y`. -/
theorem exists_division {g : convergentSeries}
    (hlow : ∀ j < n, coeff (Finsupp.single (1 : Fin 2) j) g.1 = 0)
    (hn : coeff (Finsupp.single (1 : Fin 2) n) g.1 ≠ 0) (h : convergentSeries) :
    ∃ q t : convergentSeries, h = q * g + t ∧ ∀ d, n ≤ d 1 → coeff d t.1 = 0 := by
  classical
  obtain ⟨R₁, hR₁, G, hG⟩ := g.2
  obtain ⟨R₂, hR₂, H, hH⟩ := h.2
  set b := lowY n g.1 with hbdef
  let u : convergentSeries := ⟨divY n g.1, R₁, hR₁, G / R₁ ^ n, bound_divY n hR₁ hG⟩
  have hu : IsUnit u := isUnit_of_constantCoeff_ne_zero (by
    show constantCoeff (divY n g.1) ≠ 0
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_divY, zero_add])
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have huv' : divY n g.1 * v.1 = 1 := congrArg Subtype.val huv
  obtain ⟨R₃, hR₃, V, hV⟩ := v.2
  have hbR : ∀ d, ‖coeff d b‖ * R₁ ^ (d 0 + d 1) ≤ G := fun d => by
    rw [hbdef, coeff_lowY]
    split_ifs
    · exact hG d
    · simpa using (mul_nonneg (norm_nonneg _) (pow_nonneg hR₁.le _)).trans (hG 0)
  have hb0 : ∀ d, d 0 = 0 → coeff d b = 0 := fun d hd => by
    rw [hbdef, coeff_lowY]
    split_ifs with hd1
    · have he : d = Finsupp.single 1 (d 1) := Finsupp.ext fun i => by fin_cases i <;> simp [hd]
      rw [he]
      exact hlow _ hd1
    · rfl
  set R := min R₁ (min R₂ R₃) with hRdef
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  have e₁ : R ≤ R₁ := min_le_left _ _
  have e₂ : R ≤ R₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e₃ : R ≤ R₃ := (min_le_right _ _).trans (min_le_right _ _)
  set s := R / 2 with hsdef
  have hs : 0 < s := by positivity
  have hG0 : 0 ≤ G := (mul_nonneg (norm_nonneg _) (pow_nonneg hR₁.le _)).trans (hG 0)
  have hV0 : 0 ≤ V := (mul_nonneg (norm_nonneg _) (pow_nonneg hR₃.le _)).trans (hV 0)
  set M := 4 * V * (8 * G / R₁ / s ^ n) with hMdef
  have hM : 0 ≤ M := by positivity
  set r := min s (1 / (2 * (M + 1))) with hrdef
  have hr : 0 < r := lt_min hs (by positivity)
  have hrs : r ≤ R / 2 := min_le_left _ _
  have hv' := sumBoundedBy_of_bound hr (R := R₃) (by linarith) hs (by linarith) hV
  have hb' := sumBoundedBy_of_bound_of_dvd hr (R := R₁) (by linarith) hs (by linarith) hbR hb0
  have hsmall : 4 * V * (8 * G * r / R₁ / s ^ n) ≤ 1 / 2 := by
    have he : 4 * V * (8 * G * r / R₁ / s ^ n) = M * r := by rw [hMdef]; ring
    rw [he]
    calc M * r ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
          linarith
  have ha : BoundedBy r s (4 * (H / R₂ ^ n)) (divY n h.1) := fun d => by
    simpa using sumBoundedBy_of_bound hr (R := R₂) (by linarith) hs (by linarith)
      (bound_divY n hR₂ hH) {d}
  obtain ⟨q, hq, hqe⟩ := exists_solution n hr hs hv' hb' hsmall ha hb0
  have hqconv : IsConvergent q := ⟨r, hr, 2 * (4 * V * (4 * (H / R₂ ^ n))), fun d => by
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hq d)
    rw [weight, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_left _ _) _)
      (pow_nonneg hr.le _)⟩
  refine ⟨⟨q, hqconv⟩, h - ⟨q, hqconv⟩ * g, by ring, fun d hd => ?_⟩
  have h0 : divY n (q * g.1) = divY n h.1 := by
    conv_lhs => rw [← lowY_add n g.1, ← hbdef, mul_add, map_add,
      mul_left_comm, divY_monomial_mul, mul_comm q b]
    have h3 : divY n g.1 * q = divY n h.1 - divY n (b * q) := by
      conv_lhs => rw [hqe, ← mul_assoc, huv', one_mul]
    rw [mul_comm q, h3]
    abel
  have hd' : d = (d - Finsupp.single 1 n) + Finsupp.single 1 n :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hd)).symm
  show coeff d (h.1 - q * g.1) = 0
  rw [hd', ← coeff_divY, map_sub, h0, sub_self, map_zero]

end SkeinStructure.PlaneGerm
