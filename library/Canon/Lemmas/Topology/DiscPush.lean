import Canon.Lemmas.Topology.LogChange
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing points of the unit disc

Two explicit families of self-maps of the closed unit disc of the complex plane that fix the
unit circle pointwise and are bijections of the disc.

* The cone map `DiscPush.cone a`, for a point `a` of the open disc, maps each radius `[0, e]` of
  the disc affinely onto the segment `[a, e]`; it moves the origin to `a`.
* The polar map `DiscPush.polar κ α`, for `κ > 0`, fixes the origin, moves the circle of radius
  `r` to the circle of radius `κ r / (1 + (κ - 1) r)`, and turns it by the angle `α` if
  `r ≤ 1 / 2` and by an angle that decreases to `0` at the unit circle if `r ≥ 1 / 2`; it moves
  the point `1 / 2` to the point with modulus `κ / (κ + 1)` and argument `α`.

A cone map after a polar map moves the two points `0` and `1 / 2` to any two distinct points of
the open disc, and two points that move continuously in the open disc without meeting can be
followed in this way by a continuous family of bijections of the disc
(`DiscPush.exists_pair_push`).  The file also shows that a continuous family of bijections of a
compact Hausdorff space has a continuous family of inverses.
-/

open Metric Set

namespace DiscPush

/-! ### The cone map -/

/-- The cone map with apex `a`: `z ↦ z + (1 - |z|) a`.  It maps the radius from `0` to a point
`e` of the unit circle affinely onto the segment from `a` to `e`. -/
noncomputable def cone (a z : ℂ) : ℂ :=
  z + ((1 - ‖z‖ : ℝ) : ℂ) * a

/-- The cone map moves the origin to the apex. -/
theorem cone_zero (a : ℂ) : cone a 0 = a := by
  simp [cone]

/-- The cone map fixes the unit circle pointwise. -/
theorem cone_of_norm_eq_one (a : ℂ) {z : ℂ} (hz : ‖z‖ = 1) : cone a z = z := by
  simp [cone, hz]

/-- The cone map is jointly continuous in the apex and the point. -/
theorem continuous_cone : Continuous fun p : ℂ × ℂ => cone p.1 p.2 := by
  unfold cone
  fun_prop

/-- The cone map with apex in the closed disc maps the closed disc into itself. -/
theorem norm_cone_le {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖cone a z‖ ≤ 1 := by
  have h1 : ‖((1 - ‖z‖ : ℝ) : ℂ) * a‖ ≤ 1 - ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg a, norm_nonneg z]
  calc ‖cone a z‖ ≤ ‖z‖ + ‖((1 - ‖z‖ : ℝ) : ℂ) * a‖ := norm_add_le _ _
    _ ≤ ‖z‖ + (1 - ‖z‖) := by linarith
    _ = 1 := by ring

/-- The cone map with apex in the open disc is injective. -/
theorem cone_injective {a : ℂ} (ha : ‖a‖ < 1) : Function.Injective (cone a) := by
  intro z z' h
  have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * a := by
    unfold cone at h
    push_cast at h ⊢
    linear_combination h
  have h2 : ‖z - z'‖ ≤ ‖z - z'‖ * ‖a‖ := by
    calc ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖a‖ := by
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z - z'‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z z') (norm_nonneg a)
  have h3 : ‖z - z'‖ = 0 := by
    nlinarith [norm_nonneg (z - z'), norm_nonneg a]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- Every point of the closed disc is the image of a point of the closed disc under the cone
map. -/
theorem exists_cone_eq (a : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ cone a z = w := by
  have hc : ContinuousOn (fun r : ℝ => ‖w - ((1 - r : ℝ) : ℂ) * a‖ - r) (Icc 0 1) := by
    fun_prop
  have h0 : (0 : ℝ) ∈ Icc (‖w - ((1 - 1 : ℝ) : ℂ) * a‖ - 1) (‖w - ((1 - 0 : ℝ) : ℂ) * a‖ - 0) := by
    constructor
    · simpa using hw
    · simp
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hc h0
  have hr' : ‖w - ((1 - r : ℝ) : ℂ) * a‖ = r := by
    have : ‖w - ((1 - r : ℝ) : ℂ) * a‖ - r = 0 := hr0
    linarith
  refine ⟨w - ((1 - r : ℝ) : ℂ) * a, by rw [hr']; exact hr.2, ?_⟩
  unfold cone
  rw [hr']
  ring

/-! ### The polar map -/

/-- The profile of the polar map as a function of the radius: `1` up to the radius `1 / 2`, then
decreasing affinely to `0` at the radius `1`. -/
noncomputable def profile (r : ℝ) : ℝ :=
  min 1 (2 * (1 - r))

/-- The profile is `1` at the radius `1 / 2`. -/
theorem profile_half : profile (1 / 2) = 1 := by
  norm_num [profile]

/-- The profile vanishes at the radius `1`. -/
theorem profile_one : profile 1 = 0 := by
  norm_num [profile]

/-- The radial factor of the polar map: the circle of radius `r` is moved to the circle of
radius `factor κ r * r = κ r / (1 + (κ - 1) r)`. -/
noncomputable def factor (κ r : ℝ) : ℝ :=
  κ / (1 + (κ - 1) * r)

/-- The denominator of the radial factor is positive on the unit interval. -/
theorem denom_pos {κ r : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 < 1 + (κ - 1) * r := by
  rcases eq_or_lt_of_le h1 with rfl | h
  · linarith
  · nlinarith

/-- The radial factor is positive. -/
theorem factor_pos {κ r : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 < factor κ r :=
  div_pos hκ (denom_pos hκ h0 h1)

/-- The polar map with radial parameter `κ` and angle `α`:
`z ↦ κ / (1 + (κ - 1) |z|) * z * exp (i α profile |z|)`. -/
noncomputable def polar (κ α : ℝ) (z : ℂ) : ℂ :=
  ((factor κ ‖z‖ : ℝ) : ℂ) * z * Complex.exp (((α * profile ‖z‖ : ℝ) : ℂ) * Complex.I)

/-- The polar map fixes the origin. -/
theorem polar_zero (κ α : ℝ) : polar κ α 0 = 0 := by
  simp [polar]

/-- The polar map moves the circle of radius `r` to the circle of radius `factor κ r * r`. -/
theorem norm_polar {κ : ℝ} (hκ : 0 < κ) (α : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖polar κ α z‖ = factor κ ‖z‖ * ‖z‖ := by
  rw [polar, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos hκ (norm_nonneg z) hz).le]

/-- The polar map fixes the unit circle pointwise. -/
theorem polar_of_norm_eq_one {κ : ℝ} (hκ : 0 < κ) (α : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    polar κ α z = z := by
  have h1 : factor κ 1 = 1 := by
    unfold factor
    rw [mul_one, add_sub_cancel, div_self hκ.ne']
  simp [polar, hz, h1, profile_one]

/-- The polar map moves the point `1 / 2` to the point with modulus `κ / (κ + 1)` and argument
`α`. -/
theorem polar_half {κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    polar κ α (1 / 2) = ((κ / (κ + 1) : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  have hf : factor κ (1 / 2) = 2 * (κ / (κ + 1)) := by
    have h2 : (1 : ℝ) + (κ - 1) * (1 / 2) = (κ + 1) / 2 := by ring
    have h3 : κ + 1 ≠ 0 := by linarith
    unfold factor
    rw [h2]
    field_simp
  rw [polar, hn, hf, profile_half, mul_one]
  push_cast
  ring

/-- The polar map maps the closed disc into itself. -/
theorem norm_polar_le {κ : ℝ} (hκ : 0 < κ) (α : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖polar κ α z‖ ≤ 1 := by
  rw [norm_polar hκ α hz, factor, div_mul_eq_mul_div,
    div_le_one (denom_pos hκ (norm_nonneg z) hz)]
  nlinarith [norm_nonneg z]

/-- The polar map is injective on the closed disc. -/
theorem polar_injOn {κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    Set.InjOn (polar κ α) (closedBall (0 : ℂ) 1) := by
  intro z hz z' hz' h
  rw [mem_closedBall_zero_iff] at hz hz'
  have hn : ‖z‖ = ‖z'‖ := by
    have h1 := congrArg norm h
    rw [norm_polar hκ α hz, norm_polar hκ α hz', factor, factor, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_eq_div_iff (denom_pos hκ (norm_nonneg z) hz).ne'
        (denom_pos hκ (norm_nonneg z') hz').ne'] at h1
    have h2 : κ * (‖z‖ - ‖z'‖) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hκ.ne'
    · linarith
  unfold polar at h
  rw [hn] at h
  have hf : ((factor κ ‖z'‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (factor_pos hκ (norm_nonneg z') hz').ne'
  exact mul_left_cancel₀ hf (mul_right_cancel₀ (Complex.exp_ne_zero _) h)

/-- The polar map maps the closed disc onto itself. -/
theorem exists_polar_eq {κ : ℝ} (hκ : 0 < κ) (α : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ polar κ α z = w := by
  have hd : 0 < κ + (1 - κ) * ‖w‖ := by
    rcases eq_or_lt_of_le hw with h | h
    · rw [h]
      linarith
    · nlinarith [norm_nonneg w]
  have hr0 : 0 ≤ ‖w‖ / (κ + (1 - κ) * ‖w‖) := div_nonneg (norm_nonneg w) hd.le
  have hr1 : ‖w‖ / (κ + (1 - κ) * ‖w‖) ≤ 1 := by
    rw [div_le_one hd]
    nlinarith [norm_nonneg w]
  have hfr : factor κ (‖w‖ / (κ + (1 - κ) * ‖w‖)) = κ + (1 - κ) * ‖w‖ := by
    have hd' : κ + (1 - κ) * ‖w‖ ≠ 0 := hd.ne'
    have h2 : 1 + (κ - 1) * (‖w‖ / (κ + (1 - κ) * ‖w‖)) = κ / (κ + (1 - κ) * ‖w‖) := by
      rw [eq_div_iff hd', add_mul, mul_assoc, div_mul_cancel₀ _ hd']
      ring
    unfold factor
    rw [h2, div_div_eq_mul_div, mul_div_cancel_left₀ _ hκ.ne']
  have hnorm : ‖(((κ + (1 - κ) * ‖w‖ : ℝ) : ℂ))⁻¹ * w *
      Complex.exp (((-(α * profile (‖w‖ / (κ + (1 - κ) * ‖w‖))) : ℝ) : ℂ) * Complex.I)‖ =
      ‖w‖ / (κ + (1 - κ) * ‖w‖) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hd.le]
    ring
  refine ⟨(((κ + (1 - κ) * ‖w‖ : ℝ) : ℂ))⁻¹ * w *
      Complex.exp (((-(α * profile (‖w‖ / (κ + (1 - κ) * ‖w‖))) : ℝ) : ℂ) * Complex.I),
    by rw [hnorm]; exact hr1, ?_⟩
  have hne : ((κ + (1 - κ) * ‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  rw [polar, hnorm, hfr]
  rw [mul_assoc, mul_assoc, mul_assoc, ← Complex.exp_add, ← mul_assoc, mul_inv_cancel₀ hne,
    one_mul]
  have hz : ((-(α * profile (‖w‖ / (κ + (1 - κ) * ‖w‖))) : ℝ) : ℂ) * Complex.I +
      ((α * profile (‖w‖ / (κ + (1 - κ) * ‖w‖)) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [hz, Complex.exp_zero, mul_one]

/-- Polar maps with parameters that depend continuously on a point `x` are jointly continuous,
as long as the radial parameters are positive and the points stay in the closed disc. -/
theorem continuous_polar {A : Type*} [TopologicalSpace A] {κ α : A → ℝ} {f : A → ℂ}
    (hκ : Continuous κ) (hα : Continuous α) (hf : Continuous f) (hκ0 : ∀ x, 0 < κ x)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) : Continuous fun x => polar (κ x) (α x) (f x) := by
  unfold polar factor profile
  have hd : ∀ x, 1 + (κ x - 1) * ‖f x‖ ≠ 0 :=
    fun x => (denom_pos (hκ0 x) (norm_nonneg _) (hf1 x)).ne'
  fun_prop (disch := exact hd _)

/-! ### Inverses of a family of bijections -/

/-- A continuous family of bijections of a compact Hausdorff space, parametrised by a compact
Hausdorff space, has a continuous family of inverses. -/
theorem exists_continuous_inverse {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [TopologicalSpace X] [CompactSpace X] [T2Space X] {F : A × X → X}
    (hF : Continuous F) (hbij : ∀ a, Function.Bijective fun x => F (a, x)) :
    ∃ G : A × X → X, Continuous G ∧ (∀ a x, G (a, F (a, x)) = x) ∧
      ∀ a x, F (a, G (a, x)) = x := by
  have hΘ : Function.Bijective fun p : A × X => (p.1, F p) := by
    constructor
    · rintro ⟨a, x⟩ ⟨a', x'⟩ h
      have h1 : a = a' := congrArg Prod.fst h
      subst h1
      have h2 : F (a, x) = F (a, x') := congrArg Prod.snd h
      rw [(hbij a).1 h2]
    · rintro ⟨a, y⟩
      obtain ⟨x, hx⟩ := (hbij a).2 y
      exact ⟨(a, x), Prod.ext rfl hx⟩
  have hc : Continuous (Equiv.ofBijective _ hΘ) := continuous_fst.prodMk hF
  have key : ∀ p : A × X, ((Equiv.ofBijective _ hΘ).symm p).1 = p.1 ∧
      F ((Equiv.ofBijective _ hΘ).symm p) = p.2 := by
    intro p
    have h := (Equiv.ofBijective _ hΘ).apply_symm_apply p
    have h1 : ((Equiv.ofBijective _ hΘ) ((Equiv.ofBijective _ hΘ).symm p)).1 = p.1 :=
      congrArg Prod.fst h
    have h2 : ((Equiv.ofBijective _ hΘ) ((Equiv.ofBijective _ hΘ).symm p)).2 = p.2 :=
      congrArg Prod.snd h
    exact ⟨h1, h2⟩
  refine ⟨fun p => ((Equiv.ofBijective _ hΘ).symm p).2,
    continuous_snd.comp hc.homeoOfEquivCompactToT2.symm.continuous, fun a x => ?_, fun a x => ?_⟩
  · have h : (Equiv.ofBijective _ hΘ).symm (a, F (a, x)) = (a, x) :=
      (Equiv.ofBijective _ hΘ).symm_apply_apply (a, x)
    show ((Equiv.ofBijective _ hΘ).symm (a, F (a, x))).2 = x
    rw [h]
  · obtain ⟨h1, h2⟩ := key (a, x)
    have h3 : (a, ((Equiv.ofBijective _ hΘ).symm (a, x)).2) =
        (Equiv.ofBijective _ hΘ).symm (a, x) := Prod.ext h1.symm rfl
    show F (a, ((Equiv.ofBijective _ hΘ).symm (a, x)).2) = x
    rw [h3]
    exact h2

/-! ### Following two moving points -/

/-- Two points `x s` and `y s` that move continuously in the open unit disc without meeting are
followed by a continuous family `T s` of bijections of the closed disc that fix the unit circle:
`T s` maps `0` to `x s` and `1 / 2` to `y s`.  If both points return to their initial positions
and the logarithm of `y s - x s` does not change along the motion, so that the second point
makes no turn around the first, then the family returns to its start: `T 1 = T 0`. -/
theorem exists_pair_push {x y : unitInterval → ℂ} (hx : Continuous x) (hy : Continuous y)
    (hx1 : ∀ s, ‖x s‖ < 1) (hy1 : ∀ s, ‖y s‖ < 1) (hxy : ∀ s, x s ≠ y s) :
    ∃ T : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1, Continuous T ∧
      (∀ s, Function.Bijective fun z => T (s, z)) ∧
      (∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → T (s, z) = z) ∧
      (∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), (z : ℂ) = 0 → (T (s, z) : ℂ) = x s) ∧
      (∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1),
        (z : ℂ) = 1 / 2 → (T (s, z) : ℂ) = y s) ∧
      (x 1 = x 0 → y 1 = y 0 → Complex.logChange (fun s => y s - x s) = 0 →
        ∀ z, T (1, z) = T (0, z)) := by
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  -- the cone maps with apex `x s` and their inverses
  let C : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun a =>
    ⟨cone (x a.1) a.2, mem_closedBall_zero_iff.2 (norm_cone_le (hx1 a.1).le (hle a.2))⟩
  have hC : Continuous C :=
    (continuous_cone.comp ((hx.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hCbij : ∀ s, Function.Bijective fun z => C (s, z) := by
    intro s
    constructor
    · intro z z' hzz'
      exact Subtype.ext (cone_injective (hx1 s) (congrArg Subtype.val hzz'))
    · intro w
      obtain ⟨z, hz, hzw⟩ := exists_cone_eq (x s) (hle w)
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext hzw⟩
  obtain ⟨Cinv, hCinv, -, hCr⟩ := exists_continuous_inverse hC hCbij
  -- the position `y' s` of the second point before the cone map
  obtain ⟨y', hy'def⟩ : ∃ y' : unitInterval → ℂ, y' = fun s =>
      (Cinv (s, ⟨y s, mem_closedBall_zero_iff.2 (hy1 s).le⟩) : ℂ) := ⟨_, rfl⟩
  have hy'c : Continuous y' := by
    rw [hy'def]
    exact continuous_subtype_val.comp (hCinv.comp (continuous_id.prodMk (hy.subtype_mk _)))
  have hy'eq : ∀ s, cone (x s) (y' s) = y s := by
    intro s
    rw [hy'def]
    exact congrArg Subtype.val (hCr s ⟨y s, mem_closedBall_zero_iff.2 (hy1 s).le⟩)
  have hy'le : ∀ s, ‖y' s‖ ≤ 1 := by
    intro s
    rw [hy'def]
    exact hle _
  have hy'0 : ∀ s, y' s ≠ 0 := by
    intro s h0
    have h1 := hy'eq s
    rw [h0, cone_zero] at h1
    exact hxy s h1
  have hy'1 : ∀ s, ‖y' s‖ < 1 := by
    intro s
    refine lt_of_le_of_ne (hy'le s) fun h1 => ?_
    have h2 := hy'eq s
    rw [cone_of_norm_eq_one _ h1] at h2
    rw [h2] at h1
    exact absurd h1 (hy1 s).ne
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hy'c hy'0
  -- the parameters of the polar maps
  have hκ0 : ∀ s, 0 < ‖y' s‖ / (1 - ‖y' s‖) := fun s =>
    div_pos (norm_pos_iff.2 (hy'0 s)) (by linarith [hy'1 s])
  have hκc : Continuous fun s => ‖y' s‖ / (1 - ‖y' s‖) :=
    hy'c.norm.div (continuous_const.sub hy'c.norm) fun s => by linarith [hy'1 s]
  have hαc : Continuous fun s => (ℓ s).im := Complex.continuous_im.comp hℓ
  have hhalf : ∀ s, polar (‖y' s‖ / (1 - ‖y' s‖)) (ℓ s).im (1 / 2) = y' s := by
    intro s
    have h1 : ‖y' s‖ / (1 - ‖y' s‖) / (‖y' s‖ / (1 - ‖y' s‖) + 1) = ‖y' s‖ := by
      have h2 : 1 - ‖y' s‖ ≠ 0 := by linarith [hy'1 s]
      field_simp
      ring
    have h3 : ‖y' s‖ = Real.exp (ℓ s).re := by rw [← hexp s, Complex.norm_exp]
    rw [polar_half (hκ0 s), h1, h3, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im,
      hexp s]
  let T : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun a =>
    ⟨cone (x a.1) (polar (‖y' a.1‖ / (1 - ‖y' a.1‖)) (ℓ a.1).im a.2), mem_closedBall_zero_iff.2
      (norm_cone_le (hx1 a.1).le (norm_polar_le (hκ0 a.1) _ (hle a.2)))⟩
  have hT : Continuous T := by
    refine (continuous_cone.comp ((hx.comp continuous_fst).prodMk ?_)).subtype_mk _
    exact continuous_polar (hκc.comp continuous_fst) (hαc.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) (fun a => hκ0 a.1) fun a => hle a.2
  refine ⟨T, hT, fun s => ⟨fun z z' hzz' => ?_, fun w => ?_⟩, fun s z hz => ?_, fun s z hz => ?_,
    fun s z hz => ?_, fun hx01 hy01 hlog z => ?_⟩
  · have h1 := cone_injective (hx1 s) (congrArg Subtype.val hzz')
    exact Subtype.ext (polar_injOn (hκ0 s) _ z.2 z'.2 h1)
  · obtain ⟨v, hv, hvw⟩ := exists_cone_eq (x s) (hle w)
    obtain ⟨z, hz, hzv⟩ := exists_polar_eq (hκ0 s) (ℓ s).im hv
    refine ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext ?_⟩
    show cone (x s) (polar (‖y' s‖ / (1 - ‖y' s‖)) (ℓ s).im z) = w
    rw [hzv, hvw]
  · apply Subtype.ext
    show cone (x s) (polar (‖y' s‖ / (1 - ‖y' s‖)) (ℓ s).im z) = z
    rw [polar_of_norm_eq_one (hκ0 s) _ hz, cone_of_norm_eq_one _ hz]
  · show cone (x s) (polar (‖y' s‖ / (1 - ‖y' s‖)) (ℓ s).im z) = x s
    rw [hz, polar_zero, cone_zero]
  · show cone (x s) (polar (‖y' s‖ / (1 - ‖y' s‖)) (ℓ s).im z) = y s
    rw [hz, hhalf, hy'eq]
  · -- the family returns to its start
    have hy'01 : y' 1 = y' 0 := by
      apply cone_injective (hx1 0)
      rw [hy'eq 0, ← hx01, hy'eq 1, hy01]
    have hu : ∀ s, y s - x s = y' s * (1 - ((‖y' s‖ : ℝ) : ℂ) / y' s * x s) := by
      intro s
      rw [← hy'eq s, cone]
      have h0 := hy'0 s
      field_simp
      push_cast
      ring
    have huc : Continuous fun s => 1 - ((‖y' s‖ : ℝ) : ℂ) / y' s * x s :=
      continuous_const.sub
        (((Complex.continuous_ofReal.comp hy'c.norm).div hy'c hy'0).mul hx)
    have hunorm : ∀ s, ‖1 - ((‖y' s‖ : ℝ) : ℂ) / y' s * x s - 1‖ < ‖(1 : ℂ)‖ := by
      intro s
      rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hy'0 s)), one_mul, norm_one]
      exact hx1 s
    have hu0 : ∀ s, 1 - ((‖y' s‖ : ℝ) : ℂ) / y' s * x s ≠ 0 := by
      intro s h0
      have h1 := hunorm s
      rw [h0, zero_sub, norm_neg] at h1
      exact lt_irrefl _ h1
    have hulog : Complex.logChange (fun s => 1 - ((‖y' s‖ : ℝ) : ℂ) / y' s * x s) = 0 := by
      refine Complex.logChange_eq_zero_of_norm_sub_lt huc hunorm ?_
      rw [hy'01, hx01]
    have hℓ01 : ℓ 1 = ℓ 0 := by
      have h1 : Complex.logChange (fun s => y s - x s) =
          Complex.logChange y' + Complex.logChange
            (fun s => 1 - ((‖y' s‖ : ℝ) : ℂ) / y' s * x s) := by
        rw [funext hu]
        exact Complex.logChange_mul hy'c hy'0 huc hu0
      rw [hlog, hulog, add_zero, Complex.logChange_eq hℓ hexp] at h1
      exact (sub_eq_zero.1 h1.symm)
    apply Subtype.ext
    show cone (x 1) (polar (‖y' 1‖ / (1 - ‖y' 1‖)) (ℓ 1).im z) =
      cone (x 0) (polar (‖y' 0‖ / (1 - ‖y' 0‖)) (ℓ 0).im z)
    rw [hx01, hy'01, hℓ01]

end DiscPush
