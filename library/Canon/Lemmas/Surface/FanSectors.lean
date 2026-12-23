/-
The sectors between the rays of a fan.
-/
import Canon.Lemmas.Surface.ArcGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sectors of a star

The rays in the directions of the `k`-th roots of unity, `k ≥ 2`, cut the plane into `k` convex
sectors. Near a point of a ray there are only the ray and the two sectors beside it.

## Main definitions

* `Surface.rayStep`: the root after `1`.
* `Surface.sector`: the sector after a root.

## Main results

* `Surface.exists_mem_sector`: every point off the star is in a sector.
* `Surface.eventually_mem_sector`: near a point of a ray.
-/

open Set Function Topology Filter

noncomputable section

namespace Surface

/-- The `k`-th root of unity after `1`. -/
def rayStep (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / k)

/-- The open sector between the ray of `u` and the next one. -/
def sector (k : ℕ) (u : ℂ) : Set ℂ :=
  {z | 0 < (z / u).im ∧ (z / (u * rayStep k)).im < 0}

theorem rayStep_pow {k : ℕ} (hk : k ≠ 0) : rayStep k ^ k = 1 :=
  (Complex.isPrimitiveRoot_exp k hk).pow_eq_one

theorem rayStep_ne_zero (k : ℕ) : rayStep k ≠ 0 :=
  Complex.exp_ne_zero _

theorem ne_zero_of_pow_eq_one {k : ℕ} {u : ℂ} (hk : k ≠ 0) (hu : u ^ k = 1) : u ≠ 0 := fun h => by
  rw [h, zero_pow hk] at hu
  exact zero_ne_one hu

/-- The next root is a different one. -/
theorem rayStep_ne_one {k : ℕ} (hk : 2 ≤ k) : rayStep k ≠ 1 :=
  (Complex.isPrimitiveRoot_exp k (by omega)).ne_one hk

theorem convex_sector (k : ℕ) (u : ℂ) : Convex ℝ (sector k u) := by
  refine Convex.inter (?_ : Convex ℝ {z : ℂ | 0 < (z / u).im}) ?_
  · exact convex_halfSpace_gt (f := fun z : ℂ => (z / u).im)
      ⟨fun x y => by simp [add_div], fun c x => by simp [mul_div_assoc]⟩ 0
  · exact convex_halfSpace_lt (f := fun z : ℂ => (z / (u * rayStep k)).im)
      ⟨fun x y => by simp [add_div], fun c x => by simp [mul_div_assoc]⟩ 0

theorem isOpen_sector (k : ℕ) (u : ℂ) : IsOpen (sector k u) :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.div_const u))).inter
    (isOpen_lt (Complex.continuous_im.comp (continuous_id.div_const _)) continuous_const)

/-- A positive multiple of a point of a sector is in the sector. -/
theorem smul_mem_sector {k : ℕ} {u z : ℂ} (hz : z ∈ sector k u) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * z ∈ sector k u := by
  simp only [sector, mem_ofPred_eq, mul_div_assoc, Complex.im_ofReal_mul] at hz ⊢
  exact ⟨mul_pos hr hz.1, mul_neg_of_pos_of_neg hr hz.2⟩

/-- The roots of unity as powers of the first one after `1`. -/
theorem exists_eq_rayStep_pow {k : ℕ} (hk : k ≠ 0) {v : ℂ} (hv : v ^ k = 1) :
    ∃ j < k, v = Complex.exp (((2 * Real.pi * j / k : ℝ) : ℂ) * Complex.I) := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨j, hj, rfl⟩ := (Complex.isPrimitiveRoot_exp k hk).eq_pow_of_pow_eq_one hv
  refine ⟨j, hj, ?_⟩
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The sector meets no ray. -/
theorem notMem_star_of_mem_sector {k : ℕ} (hk : 2 ≤ k) {u z : ℂ} (hu : u ^ k = 1)
    (hz : z ∈ sector k u) : z ∉ star k := by
  intro hs
  have hu0 := ne_zero_of_pow_eq_one (by omega : k ≠ 0) hu
  have hsu : z / u ∈ star k := by
    have : (z / u) ^ k = z ^ k := by rw [div_pow, hu, div_one]
    simpa [star, this] using hs
  obtain ⟨h1, h2⟩ := hz
  rw [← div_div] at h2
  obtain ⟨v, x, hv, -, hx, hzv⟩ := exists_ray hsu fun h => by simp [h] at h1
  obtain ⟨j, hj, rfl⟩ := exists_eq_rayStep_pow (by omega : k ≠ 0) hv
  rw [hzv, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  have hstep : ((x : ℂ) * Complex.exp (((2 * Real.pi * j / k : ℝ) : ℂ) * Complex.I)) / rayStep k =
      x * Complex.exp (((2 * Real.pi * (j - 1 : ℝ) / k : ℝ) : ℂ) * Complex.I) := by
    rw [rayStep, mul_div_assoc, ← Complex.exp_sub]
    push_cast
    ring_nf
  rw [hzv, hstep, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
  have hsin1 := pos_of_mul_pos_right h1 hx.le
  have hj0 : (0 : ℕ) < j := Nat.pos_of_ne_zero fun h => by simp [h] at hsin1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hpi : 2 * Real.pi * j / k < Real.pi := by
    by_contra hge
    have hle : 2 * Real.pi * j / k - 2 * Real.pi < 0 := by
      rw [sub_neg, div_lt_iff₀ hk0]
      gcongr
    have := Real.sin_neg_of_neg_of_neg_pi_lt hle
      (lt_of_le_of_ne (by linarith) fun h => ?_)
    · rw [Real.sin_sub_two_pi] at this
      linarith
    · rw [show 2 * Real.pi * j / k = Real.pi by linarith, Real.sin_pi] at hsin1
      exact hsin1.false
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hnn : 0 ≤ Real.sin (2 * Real.pi * (j - 1 : ℝ) / k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg (by positivity) (by linarith))
      hk0.le) (le_trans (by gcongr; linarith) hpi.le)
  linarith [mul_nonneg hx.le hnn]

/-- **Every point off the star lies in a sector.** -/
theorem exists_mem_sector {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : z ∉ star k) :
    ∃ u : ℂ, u ^ k = 1 ∧ z ∈ sector k u := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem_star (by omega))
  have hr : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz0
  set j : ℤ := ⌊Complex.arg z * k / (2 * Real.pi)⌋
  set θ : ℝ := Complex.arg z - 2 * Real.pi * j / k
  set u : ℂ := Complex.exp (((2 * Real.pi * j / k : ℝ) : ℂ) * Complex.I) with hu_def
  have hu : u ^ k = 1 := by
    rw [hu_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨j, ?_⟩
    push_cast
    have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  have hzu : z / u = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [eq_comm, eq_div_iff (Complex.exp_ne_zero _), mul_assoc, ← Complex.exp_add]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    simp only [θ]
    push_cast
    ring_nf
  have hfl := Int.floor_le (Complex.arg z * k / (2 * Real.pi))
  have hlt := Int.lt_floor_add_one (Complex.arg z * k / (2 * Real.pi))
  rw [le_div_iff₀ Real.two_pi_pos] at hfl
  rw [div_lt_iff₀ Real.two_pi_pos] at hlt
  have hθk : θ * k = Complex.arg z * k - 2 * Real.pi * j := by
    simp only [θ]
    field_simp
  have hθ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left (by rw [hθk]; linarith) hk0
  have hθ1 : θ < 2 * Real.pi / k := by
    rw [lt_div_iff₀ hk0, hθk]
    linarith
  have hθne : θ ≠ 0 := fun h => hz <| by
    have : z ^ k = ((‖z‖ ^ k : ℝ) : ℂ) := by
      rw [← div_one (z ^ k), ← hu, ← div_pow, hzu, h]
      simp
    rw [star, mem_ofPred_eq, this]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  have hhalf : 2 * Real.pi / k ≤ Real.pi := by
    rw [div_le_iff₀ hk0]
    nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk, Real.pi_pos]
  refine ⟨u, hu, ?_, ?_⟩
  · rw [hzu, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθne))
      (hθ1.trans_le hhalf))
  · rw [← div_div, hzu, rayStep, mul_div_assoc, ← Complex.exp_sub,
      show (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I / k =
        ((θ - 2 * Real.pi / k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_neg_of_pos_of_neg hr
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [lt_of_le_of_ne hθ0 (Ne.symm hθne)]))

/-- **Near a point of a ray** there are the star and the two sectors beside the ray only, each of
them on its own side of the ray. -/
theorem eventually_mem_sector {k : ℕ} (hk : 2 ≤ k) {u : ℂ} (hu : u ^ k = 1) {x : ℝ}
    (hx : 0 < x) :
    ∀ᶠ z in 𝓝 ((x : ℂ) * u), (0 < (z / u).im → z ∈ sector k u) ∧
      ((z / u).im < 0 → z ∈ sector k (u / rayStep k)) ∧ ((z / u).im = 0 → z ∈ star k) := by
  have hu0 := ne_zero_of_pow_eq_one (by omega : k ≠ 0) hu
  have hu1 : (x : ℂ) * u / u = x := mul_div_cancel_right₀ _ hu0
  have hre : ∀ᶠ z in 𝓝 ((x : ℂ) * u), 0 < (z / u).re :=
    ((Complex.continuous_re.comp (continuous_id.div_const u)).tendsto _).eventually
      (lt_mem_nhds (by simpa [hu1] using hx))
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  -- the first step turns by less than a half turn
  have hstep : k = 2 ∨ 0 < (rayStep k).im := by
    refine (eq_or_lt_of_le hk).imp Eq.symm fun h => ?_
    rw [rayStep, show 2 * (Real.pi : ℂ) * Complex.I / k = ((2 * Real.pi / k : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hk0).2 ?_)
    nlinarith [show (2 : ℝ) < k by exact_mod_cast h, Real.pi_pos]
  have htwo : k = 2 → rayStep k = -1 := by
    rintro rfl
    rw [rayStep, show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hnext : ∀ᶠ z in 𝓝 ((x : ℂ) * u),
      (0 < (z / u).im → (z / u / rayStep k).im < 0) ∧
        ((z / u).im < 0 → 0 < (z / u * rayStep k).im) := by
    rcases hstep with h | h
    · refine .of_forall fun z => ?_
      simp [htwo h, div_neg]
    have hinv : ((rayStep k)⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (Complex.normSq_pos.2 (rayStep_ne_zero k))
    have h1 : ∀ᶠ z in 𝓝 ((x : ℂ) * u), (z / u / rayStep k).im < 0 :=
      ((Complex.continuous_im.comp ((continuous_id.div_const u).div_const _)).tendsto _).eventually
        (gt_mem_nhds (by
          show ((x : ℂ) * u / u / rayStep k).im < 0
          rw [hu1, div_eq_mul_inv, Complex.im_ofReal_mul]
          exact mul_neg_of_pos_of_neg hx hinv))
    have h2 : ∀ᶠ z in 𝓝 ((x : ℂ) * u), 0 < (z / u * rayStep k).im :=
      ((Complex.continuous_im.comp ((continuous_id.div_const u).mul_const _)).tendsto _).eventually
        (lt_mem_nhds (by
          show 0 < ((x : ℂ) * u / u * rayStep k).im
          rw [hu1, Complex.im_ofReal_mul]
          exact mul_pos hx h))
    filter_upwards [h1, h2] with z a b using ⟨fun _ => a, fun _ => b⟩
  filter_upwards [hnext, hre] with z hz hr
  refine ⟨fun h => ⟨h, by rw [← div_div]; exact hz.1 h⟩, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [div_div_eq_mul_div, ← div_mul_eq_mul_div]
    exact hz.2 h
  · rw [div_mul_cancel₀ _ (rayStep_ne_zero k)]
    exact h
  · have hre' : z / u = ((z / u).re : ℂ) := Complex.ext (by simp) (by simp [h])
    have : z ^ k = ((z / u).re : ℂ) ^ k := by rw [← hre', div_pow, hu, div_one]
    rw [star, mem_ofPred_eq, this, ← Complex.ofReal_pow]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

/-- A point of a ray is in the closure of the sector after the ray. -/
theorem mem_closure_sector {k : ℕ} (hk : 2 ≤ k) {u : ℂ} (hu : u ^ k = 1) :
    u ∈ closure (sector k u) := by
  rw [mem_closure_iff_nhds]
  intro O hO
  have hu0 := ne_zero_of_pow_eq_one (by omega : k ≠ 0) hu
  have hev := eventually_mem_sector hk hu one_pos
  rw [Complex.ofReal_one, one_mul] at hev
  have hlim : Tendsto (fun y : ℝ => (⟨1, y⟩ : ℂ) * u) (𝓝[>] 0) (𝓝 u) := by
    refine ((Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).mul continuous_const |>.tendsto' 0 _ ?_).mono_left
      nhdsWithin_le_nhds
    show (⟨1, 0⟩ : ℂ) * u = u
    rw [show (⟨1, 0⟩ : ℂ) = 1 from rfl, one_mul]
  obtain ⟨y, ⟨hyO, hy⟩, hy0⟩ :=
    ((hlim.eventually ((eventually_mem_set.2 hO).and hev)).and self_mem_nhdsWithin).exists
  exact ⟨_, hyO, hy.1 (by rw [mul_div_cancel_right₀ _ hu0]; exact hy0)⟩

end Surface

end
