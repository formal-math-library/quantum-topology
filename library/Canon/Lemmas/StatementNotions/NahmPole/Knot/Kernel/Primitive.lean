/-
Primitives along the normal direction of homogeneous closed pairs on the half space.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Kernel.Barrier
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives of one weighted component

For a pair `f`, `b` of complex functions on the half space, homogeneous of degree `w - 1`,
invariant along the knot, with `∂_y b = (∂₁ + i ∂₂) f` and of order `√y y^k` at the edge, the
integral of `f` from the edge for `k ≥ 0`, from infinity for `k < 0`, is homogeneous of degree
`w`, has `∂_y G = f` and `(∂₁ + i ∂₂) G = b`, and is the limit of integrals from points going there.

## Main results

* `KapustinWitten.KnotKernel.IsClosedPair.primitive_approx`: the limit, with a uniform bound.
* `KapustinWitten.KnotKernel.IsClosedPair.hasDerivAt_primitive`,
  `KapustinWitten.KnotKernel.IsClosedPair.hasDerivAt_primitive_curve`: the first derivatives.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace KapustinWitten.KnotKernel

/-- The open half space. -/
def upper : Set Coord := {z | 0 < z 3}

/-- The open half space is open. -/
theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const (continuous_apply 3)

/-- The point over the same point of the boundary at the height `t`. -/
abbrev atHeight (z : Coord) (t : ℝ) : Coord := Function.update z 3 t

/-- The square of the distance to the line over the knot. -/
abbrev radSq (z : Coord) : ℝ := z 1 ^ 2 + z 2 ^ 2

/-- One weighted component of a closed pair. -/
structure IsClosedPair (k : ℤ) (w : ℝ) (f b : Coord → ℂ) : Prop where
  /-- The first is continuously differentiable. -/
  contDiff_fst : ContDiffOn ℝ 1 f upper
  /-- So is the second. -/
  contDiff_snd : ContDiffOn ℝ 1 b upper
  /-- Both are invariant along the knot. -/
  inv : ∀ z ∈ upper, ∀ t, f (Function.update z 0 t) = f z ∧ b (Function.update z 0 t) = b z
  /-- Both are homogeneous. -/
  hom : ∀ c : ℝ, 0 < c → ∀ z ∈ upper,
    f (c • z) = c ^ (w - 1) • f z ∧ b (c • z) = c ^ (w - 1) • b z
  /-- The pair is closed. -/
  closed : ∀ z ∈ upper, fderiv ℝ b z (Pi.single 3 1) =
    fderiv ℝ f z (Pi.single 1 1) + Complex.I * fderiv ℝ f z (Pi.single 2 1)
  /-- The order at the edge. -/
  edge : ∃ δ > 0, ∃ C, ∀ z ∈ upper, radSq z = 1 → z 3 < δ →
    ‖f z‖ ≤ C * (√(z 3) * z 3 ^ k) ∧ ‖b z‖ ≤ C * (√(z 3) * z 3 ^ k)
  /-- The sign of the weight. -/
  weight : k < 0 → w < 0

/-- Where the integrals defining the primitive start. -/
def endFilter (k : ℤ) : Filter ℝ := if 0 ≤ k then 𝓝[>] 0 else atTop

/-- These limits are not trivial and concern positive numbers. -/
instance endFilter_neBot (k : ℤ) : (endFilter k).NeBot := by
  unfold endFilter; split_ifs <;> infer_instance

/-- Eventually the starting points are positive. -/
theorem endFilter_pos (k : ℤ) : ∀ᶠ a in endFilter k, 0 < a := by
  unfold endFilter
  split_ifs
  exacts [self_mem_nhdsWithin, eventually_gt_atTop 0]

/-- The primitive along the normal direction. -/
def primitive (k : ℤ) (f : Coord → ℂ) (z : Coord) : ℂ :=
  if 0 ≤ k then ∫ t in (0 : ℝ)..z 3, f (atHeight z t) else -∫ t in Ioi (z 3), f (atHeight z t)

/-- The integral from the height `a`. -/
def partialPrimitive (f : Coord → ℂ) (a : ℝ) (z : Coord) : ℂ :=
  ∫ t in a..z 3, f (atHeight z t)

/-- A function continuous on the half space is continuous on vertical lines in it. -/
theorem continuousOn_vertical {g : Coord → ℂ} (hg : ContinuousOn g upper) (z : Coord) :
    ContinuousOn (fun t => g (atHeight z t)) (Ioi 0) :=
  hg.comp ((continuous_const (y := z)).update 3 continuous_id).continuousOn fun t ht => by
    simpa [upper] using ht

/-- A function continuous on the half space and invariant along the knot is bounded above the
axis at the height one. -/
theorem exists_bound_axis {g : Coord → ℂ} (hg : ContinuousOn g upper)
    (hinv : ∀ z ∈ upper, ∀ t, g (Function.update z 0 t) = g z) :
    ∃ C, ∀ z : Coord, z 3 = 1 → radSq z ≤ 1 → ‖g z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (![0, -1, -1, 1] : Coord))
    (b := ![0, 1, 1, 1])).exists_bound_of_continuousOn
    (hg.mono fun u hu => zero_lt_one.trans_le (by simpa using hu.1 3))
  refine ⟨C, fun z h3 hr => ?_⟩
  have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := z 1) (b := 1)
    (by nlinarith [sq_nonneg (z 2)]) zero_le_one)
  have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := z 2) (b := 1)
    (by nlinarith [sq_nonneg (z 1)]) zero_le_one)
  rw [← hinv z (show 0 < z 3 by linarith) 0]
  exact hC _ ⟨fun i => by fin_cases i <;> simp [h1.1, h2.1, h3],
    fun i => by fin_cases i <;> simp [h1.2, h2.2, h3]⟩

/-- A homogeneous function is bounded by the power of the height above the axis. -/
theorem exists_bound_above {g : Coord → ℂ} {e : ℝ} (hg : ContinuousOn g upper)
    (hinv : ∀ z ∈ upper, ∀ t, g (Function.update z 0 t) = g z)
    (hhom : ∀ c : ℝ, 0 < c → ∀ z ∈ upper, g (c • z) = c ^ e • g z) :
    ∃ C ≥ 0, ∀ (z : Coord) (t : ℝ), 0 < t → radSq z ≤ t ^ 2 → ‖g (atHeight z t)‖ ≤ C * t ^ e := by
  obtain ⟨C, hC⟩ := exists_bound_axis hg hinv
  refine ⟨max C 0, le_max_right _ _, fun z t ht hr => ?_⟩
  have hv : t⁻¹ • atHeight z t ∈ upper := mul_pos (inv_pos.2 ht) (by simpa using ht)
  rw [← smul_inv_smul₀ ht.ne' (atHeight z t), hhom t ht _ hv, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), mul_comm (max C 0)]
  refine mul_le_mul_of_nonneg_left ((hC _ (by simp [ht.ne']) ?_).trans (le_max_left _ _))
    (Real.rpow_nonneg ht.le _)
  simp [radSq, atHeight, mul_pow] at hr ⊢
  rw [← mul_add, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- A homogeneous function of order `√y y^k` at the edge is so at every distance from the axis. -/
theorem exists_bound_edge {g : Coord → ℂ} {e : ℝ} {k : ℤ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ z ∈ upper, g (c • z) = c ^ e • g z)
    (hedge : ∃ δ > 0, ∃ C, ∀ z ∈ upper, radSq z = 1 → z 3 < δ → ‖g z‖ ≤ C * (√(z 3) * z 3 ^ k)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (z : Coord) (t : ℝ), 0 < radSq z → 0 < t → t < δ * √(radSq z) →
      ‖g (atHeight z t)‖ ≤
        C * √(radSq z) ^ e * (√(t / √(radSq z)) * (t / √(radSq z)) ^ k) := by
  obtain ⟨δ, hδ, C, hC⟩ := hedge
  refine ⟨δ, hδ, max C 0, le_max_right _ _, fun z t hr ht htδ => ?_⟩
  have hρ : 0 < √(radSq z) := Real.sqrt_pos.2 hr
  have hu : (√(radSq z))⁻¹ • atHeight z t ∈ upper := mul_pos (inv_pos.2 hρ) (by simpa using ht)
  have h1 : radSq ((√(radSq z))⁻¹ • atHeight z t) = 1 := by
    have e : (√(radSq z))⁻¹ ^ 2 * radSq z = 1 := by
      rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
    simp [radSq, atHeight, mul_pow] at e ⊢
    linarith
  have h3 : ((√(radSq z))⁻¹ • atHeight z t) 3 = t / √(radSq z) := by
    simp [atHeight, div_eq_inv_mul]
  rw [← smul_inv_smul₀ hρ.ne' (atHeight z t), hhom _ hρ _ hu, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _), mul_comm (max C 0), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC _ hu h1 (by rw [h3, div_lt_iff₀ hρ]; exact htδ)).trans ?_)
    (Real.rpow_nonneg hρ.le _)
  rw [h3]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_pos (Real.sqrt_pos.2 (div_pos ht hρ)) (zpow_pos (div_pos ht hρ) k)).le

/-- The derivative of the primitive along the first axis of the boundary. -/
def primitiveFst (k : ℤ) (w : ℝ) (f b : Coord → ℂ) (z : Coord) : ℂ :=
  (w * primitive k f z - z 3 * f z + Complex.I * z 2 * b z) / (z 1 + Complex.I * z 2)

/-- Rotation about the axis over the knot. -/
def rotate (z : Coord) (θ : ℝ) : Coord :=
  ![z 0, z 1 * Real.cos θ - z 2 * Real.sin θ, z 1 * Real.sin θ + z 2 * Real.cos θ, z 3]

/-- Rotations preserve the distance to the axis. -/
theorem radSq_rotate (z : Coord) (θ : ℝ) : radSq (rotate z θ) = radSq z := by
  simp [radSq, rotate]
  linear_combination (z 1 ^ 2 + z 2 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- A full turn is the identity. -/
theorem rotate_two_pi (z : Coord) : rotate z (2 * Real.pi) = z := by
  ext i; fin_cases i <;> simp [rotate]

/-- The turn by the angle zero is the identity. -/
theorem rotate_zero (z : Coord) : rotate z 0 = z := by
  ext i; fin_cases i <;> simp [rotate]

/-- The complex coordinate of the boundary does not vanish off the axis. -/
theorem zeta_ne_zero {z : Coord} (hz : z ∈ offAxis) : (z 1 : ℂ) + Complex.I * z 2 ≠ 0 := fun e => by
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp at h1 h2
  simpa [h1, h2] using hz.2

/-- For negative `k` the weight `√y y^k` decreases. -/
theorem sqrt_mul_zpow_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {k : ℤ} (hk : k < 0) :
    √t * t ^ k ≤ √s * s ^ k := by
  have e : ∀ u : ℝ, 0 < u → √u * u ^ k = u ^ (1 / 2 + (k : ℝ)) := fun u hu => by
    rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_intCast]
  rw [e t (hs.trans_le hst), e s hs]
  refine Real.rpow_le_rpow_of_nonpos hs hst ?_
  linarith [show (k : ℝ) ≤ -1 by exact_mod_cast (show k ≤ -1 by omega)]

/-- For negative `k` it is at least one below the height one. -/
theorem one_le_sqrt_mul_zpow {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {k : ℤ} (hk : k < 0) :
    1 ≤ √s * s ^ k := by
  simpa using sqrt_mul_zpow_anti hs hs1 hk

namespace IsClosedPair

variable {k : ℤ} {w : ℝ} {f b : Coord → ℂ} (h : IsClosedPair k w f b)
include h

/-- The first derivatives satisfy Euler's identity. -/
theorem euler {g : Coord → ℂ} (hg : g = f ∨ g = b) {z : Coord} (hz : z ∈ upper) :
    fderiv ℝ g z (Pi.single 0 1) = 0 ∧
      z 1 • fderiv ℝ g z (Pi.single 1 1) + z 2 • fderiv ℝ g z (Pi.single 2 1) +
        z 3 • fderiv ℝ g z (Pi.single 3 1) = (w - 1) • g z := by
  have hd : HasFDerivAt g (fderiv ℝ g z) z := by
    rcases hg with rfl | rfl
    exacts [((h.contDiff_fst.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt
        one_ne_zero).hasFDerivAt,
      ((h.contDiff_snd.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt
          one_ne_zero).hasFDerivAt]
  have h0 : fderiv ℝ g z (Pi.single 0 1) = 0 := by
    refine ((hd.comp_hasDerivAt_of_eq (z 0) (hasDerivAt_update z 0 (z 0))
      (Function.update_eq_self 0 z).symm).unique ((hasDerivAt_const (z 0)
          (g z)).congr_of_eventuallyEq ?_))
    refine Eventually.of_forall fun t => ?_
    rcases hg with rfl | rfl
    exacts [(h.inv z hz t).1, (h.inv z hz t).2]
  refine ⟨h0, ?_⟩
  have h1 : HasDerivAt (fun c : ℝ => g (c • z)) (fderiv ℝ g z z) 1 :=
    hd.comp_hasDerivAt_of_eq 1 (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const z)
        (one_smul ℝ z).symm
  have h2 : HasDerivAt (fun c : ℝ => g (c • z)) ((w - 1) • g z) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).rpow_const (p := w - 1) (Or.inl one_ne_zero)).smul_const
      (g z)).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds one_pos] with c hc
    rcases hg with rfl | rfl
    exacts [(h.hom c hc z hz).1, (h.hom c hc z hz).2]
  have hz' : z = ∑ i, z i • (Pi.single i 1 : Coord) := by ext i; simp [Finset.sum_apply,
      Pi.single_apply]
  rw [← h1.unique h2]
  conv_rhs => arg 2; rw [hz']
  simp [Fin.sum_univ_four, h0]

/-- The bound near the edge, at every distance from the axis. -/
theorem near_bound : ∃ δ > 0, ∃ C ≥ 0, ∀ (z : Coord) (t : ℝ), 0 < radSq z → 0 < t →
    t < δ * √(radSq z) → ‖f (atHeight z t)‖ + ‖b (atHeight z t)‖ ≤
      C * √(radSq z) ^ (w - 1) * (√(t / √(radSq z)) * (t / √(radSq z)) ^ k) := by
  obtain ⟨δ, hδ, C, hC⟩ := h.edge
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hf⟩ := exists_bound_edge (fun c hc z hz => (h.hom c hc z hz).1)
    ⟨δ, hδ, C, fun z hz hr hlt => (hC z hz hr hlt).1⟩
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hb⟩ := exists_bound_edge (fun c hc z hz => (h.hom c hc z hz).2)
    ⟨δ, hδ, C, fun z hz hr hlt => (hC z hz hr hlt).2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun z t hr ht hlt => ?_⟩
  rw [add_mul C₁, add_mul]
  have hs := Real.sqrt_nonneg (radSq z)
  exact add_le_add (hf z t hr ht (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hs)))
    (hb z t hr ht (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hs)))

/-- The bound far above the axis. -/
theorem far_bound : ∃ C ≥ 0, ∀ (z : Coord) (t : ℝ), 0 < t → radSq z ≤ t ^ 2 →
    ‖f (atHeight z t)‖ + ‖b (atHeight z t)‖ ≤ C * t ^ (w - 1) := by
  obtain ⟨C₁, hC₁, hf⟩ := exists_bound_above h.contDiff_fst.continuousOn
    (fun z hz t => (h.inv z hz t).1) fun c hc z hz => (h.hom c hc z hz).1
  obtain ⟨C₂, hC₂, hb⟩ := exists_bound_above h.contDiff_snd.continuousOn
    (fun z hz t => (h.inv z hz t).2) fun c hc z hz => (h.hom c hc z hz).2
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z t ht hr => by
    rw [add_mul]; exact add_le_add (hf z t ht hr) (hb z t ht hr)⟩

/-- The values on a vertical line in the half space are continuous. -/
theorem continuousOn_line (z : Coord) :
    ContinuousOn (fun t => f (atHeight z t)) (Ioi 0) ∧
      ContinuousOn (fun t => b (atHeight z t)) (Ioi 0) :=
  ⟨continuousOn_vertical h.contDiff_fst.continuousOn z,
    continuousOn_vertical h.contDiff_snd.continuousOn z⟩

/-- The values are integrable on segments in the half space. -/
theorem intervalIntegrable_line (z : Coord) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntervalIntegrable (fun t => f (atHeight z t)) volume a c :=
  ((h.continuousOn_line z).1.mono fun _ ht => (lt_min ha hc).trans_le ht.1).intervalIntegrable

/-- Near every point off the axis the primitive is the uniform limit of the integrals, and the
boundary terms tend to zero uniformly. -/
theorem primitive_approx {z : Coord} (hz : z ∈ offAxis) :
    ∃ B : ℝ → ℝ, Tendsto B (endFilter k) (𝓝 0) ∧ ∀ᶠ p in endFilter k ×ˢ 𝓝 z,
      ‖primitive k f p.2 - partialPrimitive f p.1 p.2‖ + p.1 * ‖f (atHeight p.2 p.1)‖ +
        ‖b (atHeight p.2 p.1)‖ ≤ B p.1 := by
  set ρ := √(radSq z) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hz.2
  have hN : ∀ᶠ z' in 𝓝 z, z 3 / 2 < z' 3 ∧ √(radSq z') ∈ Ioo (ρ / 2) (2 * ρ) :=
    (((continuous_apply (3 : Fin 4)).tendsto z).eventually_const_lt (half_lt_self hz.1)).and
      (((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow
          2)).sqrt).continuousAt.eventually_mem
        (Ioo_mem_nhds (half_lt_self hρ) (by linarith [hρdef])))
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨δ, hδ, C, hC0, hC⟩ := h.near_bound
    set C' := C * ((ρ / 2) ^ (w - 3 / 2 - k) + (2 * ρ) ^ (w - 3 / 2 - k))
    have hl : endFilter k = 𝓝[>] 0 := if_pos hk
    refine ⟨fun a => 3 * C' * √a, by
      rw [hl]; simpa using ((Real.continuous_sqrt.const_mul (3 * C')).tendsto 0).mono_left
          nhdsWithin_le_nhds,
          ?_⟩
    rw [hl]
    filter_upwards [((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
        (b := min (min 1 (δ * (ρ / 2))) (z 3 / 2)) (by have := hz.1; positivity)))).prod_mk hN]
      with ⟨a, z'⟩ ⟨⟨(ha : 0 < a), hlt⟩, hy, h1, h2⟩
    simp only [lt_min_iff] at hlt
    have hr : 0 < radSq z' := Real.sqrt_pos.1 ((half_pos hρ).trans h1)
    have hb : ∀ t ∈ Ioc 0 a, ‖f (atHeight z' t)‖ + ‖b (atHeight z' t)‖ ≤ C' * √t := by
      intro t ⟨ht, hta⟩
      set s := √(radSq z')
      have hs : 0 < s := Real.sqrt_pos.2 hr
      refine (hC z' t hr ht (by nlinarith)).trans ?_
      have e : s ^ (w - 1) * (√(t / s) * (t / s) ^ k) =
          s ^ (w - 3 / 2 - k) * (√t * t ^ k) := by
        rw [Real.sqrt_div' _ hs.le, div_zpow, Real.sqrt_eq_rpow s, Real.rpow_sub_intCast hs.ne',
          show w - 3 / 2 = w - 1 - 1 / 2 by ring, Real.rpow_sub hs (w - 1) (1 / 2)]
        ring
      rw [mul_assoc, e, ← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC0) ?_
        (mul_nonneg (Real.sqrt_nonneg _) (zpow_pos ht _).le) (by positivity)
      · rcases le_total 0 (w - 3 / 2 - k) with he | he
        · exact (Real.rpow_le_rpow hs.le h2.le he).trans (le_add_of_nonneg_left (by positivity))
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos hρ) h1.le he).trans
            (le_add_of_nonneg_right (by positivity))
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [zpow_natCast]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (pow_le_one₀ ht.le (hta.trans hlt.1.1.le))
    have hC' : 0 ≤ C' := by positivity
    have hint : IntervalIntegrable (fun t => f (atHeight z' t)) volume 0 a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((((h.continuousOn_line z').1.mono fun _ ht => ht.1).aestronglyMeasurable
            measurableSet_Ioc))
        (C' * √a) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
      nlinarith [hb t ht, norm_nonneg (b (atHeight z' t)), Real.sqrt_le_sqrt ht.2]
    rw [primitive, if_pos hk, partialPrimitive, ← intervalIntegral.integral_add_adjacent_intervals
      hint (h.intervalIntegrable_line z' ha (by linarith [hz.1])), add_sub_cancel_right]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f (atHeight z' t))
      (C := C' * √a) (a := 0) (b := a) fun t ht => by
        rw [uIoc_of_le ha.le] at ht
        nlinarith [hb t ht, norm_nonneg (b (atHeight z' t)), Real.sqrt_le_sqrt ht.2]
    rw [sub_zero, abs_of_pos ha] at this
    nlinarith [hb a ⟨ha, le_rfl⟩, mul_nonneg hC' (Real.sqrt_nonneg a),
      norm_nonneg (f (atHeight z' a)), norm_nonneg (b (atHeight z' a)),
      hlt.1.1]
  · obtain ⟨C, hC0, hC⟩ := h.far_bound
    have hw := h.weight hk
    have hl : endFilter k = atTop := if_neg hk.not_ge
    refine ⟨fun a => C * (-w⁻¹ + 1) * a ^ w, by
      rw [hl]; simpa using (tendsto_rpow_neg_atTop (neg_pos.2 hw)).const_mul (C * (-w⁻¹ + 1)), ?_⟩
    rw [hl]
    filter_upwards [((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2 * ρ))).prod_mk hN]
      with ⟨a, z'⟩ ⟨⟨ha1, ha⟩, hy, _, h2⟩
    have hy' : 0 < z' 3 := by linarith [hz.1]
    have hb : ∀ t, a ≤ t → ‖f (atHeight z' t)‖ + ‖b (atHeight z' t)‖ ≤ C * t ^ (w - 1) :=
      fun t ht => hC z' t (by linarith) <| by
        rw [← Real.sqrt_le_iff.trans (and_iff_right (by linarith))]
        linarith
    have hp := integrableOn_Ioi_rpow_of_lt (show w - 1 < -1 by linarith) (zero_lt_one.trans_le ha1)
    have hint : IntegrableOn (fun t => f (atHeight z' t)) (Ioi a) := by
      refine (hp.const_mul C).mono'
        (((h.continuousOn_line z').1.mono fun t (ht : a < t) =>
            (mem_Ioi.2 (by linarith))).aestronglyMeasurable
          measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : a < t) => ?_)
      linarith [hb t ht.le, norm_nonneg (b (atHeight z' t))]
    have hG : primitive k f z' - partialPrimitive f a z' = -∫ t in Ioi a, f (atHeight z' t) := by
      rw [primitive, if_neg hk.not_ge, partialPrimitive,
          ← intervalIntegral.integral_interval_add_Ioi'
        (h.intervalIntegrable_line z' hy' (by linarith)) hint, intervalIntegral.integral_symm a]
      ring
    have h3 : ‖∫ t in Ioi a, f (atHeight z' t)‖ ≤ C * (-w⁻¹) * a ^ w := by
      refine (norm_integral_le_of_norm_le (hp.const_mul C) (ae_restrict_of_forall_mem
        measurableSet_Ioi fun t (ht : a < t) =>
          (show ‖f (atHeight z' t)‖ ≤ C * t ^ (w - 1) by
            linarith [hb t ht.le, norm_nonneg (b (atHeight z' t))]))).trans_eq ?_
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith), sub_add_cancel]
      ring
    have h4 : a * (‖f (atHeight z' a)‖ + ‖b (atHeight z' a)‖) ≤ C * a ^ w := by
      refine (mul_le_mul_of_nonneg_left (hb a le_rfl) (by linarith)).trans_eq ?_
      rw [Real.rpow_sub_one (by linarith : a ≠ 0)]
      field_simp
    rw [hG, norm_neg]
    nlinarith [norm_nonneg (b (atHeight z' a))]

/-- The integrals tend to the primitive. -/
theorem tendsto_partialPrimitive {z : Coord} (hz : z ∈ offAxis) :
    Tendsto (fun a => partialPrimitive f a z) (endFilter k) (𝓝 (primitive k f z)) := by
  obtain ⟨B, hB, hle⟩ := h.primitive_approx hz
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun a =>
      norm_nonneg _)
    ?_ hB)
  filter_upwards [hle.curry, endFilter_pos k] with a ha hpos
  rw [norm_sub_rev]
  nlinarith [ha.self_of_nhds, norm_nonneg (b (atHeight z a)), norm_nonneg (f (atHeight z a))]

/-- Changing the height adds the integral between. -/
theorem primitive_atHeight {z : Coord} (hz : z ∈ offAxis) {t : ℝ} (ht : 0 < t) :
    primitive k f z = primitive k f (atHeight z t) + ∫ s in t..z 3, f (atHeight z s) := by
  have hzt : atHeight z t ∈ offAxis := ⟨by simpa using ht, by simpa using hz.2⟩
  refine tendsto_nhds_unique (h.tendsto_partialPrimitive hz) ?_
  refine ((h.tendsto_partialPrimitive hzt).add_const _).congr' ?_
  filter_upwards [endFilter_pos k] with a ha
  simpa [partialPrimitive] using intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_line z ha ht) (h.intervalIntegrable_line z ht hz.1)

/-- The derivative along the normal direction. -/
theorem hasDerivAt_primitive {z : Coord} (hz : z ∈ offAxis) :
    HasDerivAt (fun t => primitive k f (atHeight z t)) (f z) (z 3) := by
  have hy := hz.1
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable_line z hy hy)
    ((h.continuousOn_line z).1.stronglyMeasurableAtFilter isOpen_Ioi _ hy)
    ((h.continuousOn_line z).1.continuousAt (isOpen_Ioi.mem_nhds hy))
  refine ((hd.const_add (primitive k f z)).congr_deriv (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with t ht
  have := h.primitive_atHeight hz ht
  rw [intervalIntegral.integral_symm] at this
  linear_combination -this

/-- The limit at the end where the integrals start is zero. -/
theorem tendsto_primitive_atHeight {z : Coord} (hz : z ∈ offAxis) :
    Tendsto (fun a => primitive k f (atHeight z a)) (endFilter k) (𝓝 0) := by
  have := (tendsto_const_nhds (x := primitive k f z)).sub (h.tendsto_partialPrimitive hz)
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [endFilter_pos k] with a ha
  have e := h.primitive_atHeight hz ha
  simp only [partialPrimitive]
  linear_combination e

/-- Homogeneity and invariance. -/
theorem primitive_smul {z : Coord} (hz : z ∈ offAxis) :
    (∀ c : ℝ, 0 < c → primitive k f (c • z) = c ^ w • primitive k f z) ∧
      ∀ t, primitive k f (Function.update z 0 t) = primitive k f z := by
  refine ⟨fun c hc => ?_, fun t => ?_⟩
  · have hcz : c • z ∈ offAxis := ⟨mul_pos hc hz.1, by
      simpa [mul_pow, ← mul_add] using mul_pos (pow_pos hc 2) hz.2⟩
    have hT : Tendsto (fun a => c * a) (endFilter k) (endFilter k) := by
      unfold endFilter; split_ifs
      · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => mul_pos hc ha)
      · exact tendsto_id.const_mul_atTop hc
    refine tendsto_nhds_unique ((h.tendsto_partialPrimitive hcz).comp hT) ?_
    refine ((h.tendsto_partialPrimitive hz).const_smul (c ^ w)).congr' ?_
    filter_upwards [endFilter_pos k] with a ha
    have hv : ∀ s ∈ uIcc a (z 3), f (atHeight (c • z) (c * s)) = c ^ (w - 1) • f (atHeight z s) :=
      fun s hs => by
        rw [← (h.hom c hc _ (show atHeight z s ∈ upper by
          simpa [upper] using (lt_min ha hz.1).trans_le hs.1)).1]
        congr 1
        ext i; fin_cases i <;> simp [atHeight]
    simp only [Function.comp_apply, partialPrimitive, Pi.smul_apply, smul_eq_mul]
    rw [← intervalIntegral.smul_integral_comp_mul_left (fun s => f (atHeight (c • z) s)) c,
      intervalIntegral.integral_congr hv, intervalIntegral.integral_smul, smul_smul,
      mul_comm c, ← Real.rpow_add_one hc.ne', sub_add_cancel]
  · have hzt : Function.update z 0 t ∈ offAxis := by simpa [offAxis] using hz
    refine tendsto_nhds_unique (h.tendsto_partialPrimitive hzt)
      ((h.tendsto_partialPrimitive hz).congr' ?_)
    filter_upwards [endFilter_pos k] with a ha
    simp only [partialPrimitive, ne_eq, show (3 : Fin 4) ≠ 0 by decide, not_false_eq_true,
      Function.update_of_ne]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [atHeight, atHeight, Function.update_comm (by decide),
      (h.inv _ (show atHeight z s ∈ upper by
        simpa [upper] using (lt_min ha hz.1).trans_le hs.1) t).1]

/-- The integral of the derivative along the knot plane, in terms of that of the function. -/
theorem integral_fderiv {z : Coord} (hz : z ∈ offAxis) {a : ℝ} (ha : 0 < a) :
    ((z 1 : ℂ) + Complex.I * z 2) *
        (∫ t in a..z 3, fderiv ℝ f (atHeight z t) (Pi.single 1 1)) =
      w * partialPrimitive f a z + (-z 3 * f z + Complex.I * z 2 * b z) -
        (-a * f (atHeight z a) + Complex.I * z 2 * b (atHeight z a)) ∧
    ∫ t in a..z 3, fderiv ℝ f (atHeight z t) (Pi.single 2 1) =
      Complex.I * ((∫ t in a..z 3, fderiv ℝ f (atHeight z t) (Pi.single 1 1)) -
        (b z - b (atHeight z a))) := by
  have hmem : ∀ t ∈ uIcc a (z 3), atHeight z t ∈ upper := fun t ht => by
    simpa [upper] using (lt_min ha hz.1).trans_le ht.1
  have hI : ∀ (g : Coord → ℂ) (i : Fin 4), ContDiffOn ℝ 1 g upper → IntervalIntegrable
      (fun t => fderiv ℝ g (atHeight z t) (Pi.single i 1)) volume a (z 3) := fun g i hg =>
    (((continuousOn_vertical (g := fun u => fderiv ℝ g u (Pi.single i 1))
      ((hg.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl).clm_apply continuousOn_const) z)).mono
        fun t ht => (lt_min ha hz.1).trans_le ht.1).intervalIntegrable
  have hd : ∀ (g : Coord → ℂ), ContDiffOn ℝ 1 g upper → ∀ t ∈ uIcc a (z 3),
      HasDerivAt (fun s => g (atHeight z s)) (fderiv ℝ g (atHeight z t) (Pi.single 3 1)) t :=
    fun g hg t ht => ((hg.contDiffAt (isOpen_upper.mem_nhds (hmem t ht))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update z 3 t)
  have e : ∀ t ∈ uIcc a (z 3), fderiv ℝ f (atHeight z t) (Pi.single 2 1) =
      Complex.I * fderiv ℝ f (atHeight z t) (Pi.single 1 1) -
        Complex.I * fderiv ℝ b (atHeight z t) (Pi.single 3 1) := fun t ht => by
    rw [h.closed _ (hmem t ht)]
    linear_combination fderiv ℝ f (atHeight z t) (Pi.single 2 1) * Complex.I_mul_I
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt (hd b h.contDiff_snd)
    (hI b 3 h.contDiff_snd)
  rw [atHeight, Function.update_eq_self] at hb
  refine ⟨?_, ?_⟩
  · have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(t : ℂ) * f (atHeight z t) + Complex.I * z 2 * b (atHeight z t))
      (f' := fun t => ((z 1 : ℂ) + Complex.I * z 2) * fderiv ℝ f (atHeight z t) (Pi.single 1 1) -
        w * f (atHeight z t)) (a := a) (b := z 3) (fun t ht => ?_)
      (((hI f 1 h.contDiff_fst).const_mul _).sub
        ((h.intervalIntegrable_line z ha hz.1).const_mul _))
    · rw [intervalIntegral.integral_sub ((hI f 1 h.contDiff_fst).const_mul _)
        ((h.intervalIntegrable_line z ha hz.1).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at key
      simp only [atHeight, Function.update_eq_self] at key
      rw [partialPrimitive]
      linear_combination key
    · have he := (h.euler (Or.inl rfl) (hmem t ht)).2
      simp only [Complex.real_smul, atHeight, ne_eq, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 3 by decide, not_false_eq_true, Function.update_of_ne,
        Function.update_self] at he
      refine ((((hasDerivAt_id t).ofReal_comp.neg).mul (hd f h.contDiff_fst t ht)).add
        ((hd b h.contDiff_snd t ht).const_mul (Complex.I * z 2))).congr_deriv ?_
      rw [h.closed _ (hmem t ht)]
      push_cast at he ⊢
      simp only [id, Pi.neg_apply]
      linear_combination -he + (z 2 : ℂ) * fderiv ℝ f (atHeight z t)
          (Pi.single 2 1) * Complex.I_mul_I
  · rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub
      ((hI f 1 h.contDiff_fst).const_mul _) ((hI b 3 h.contDiff_snd).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hb]
    ring

/-- The derivative of the primitive along curves of constant height. -/
theorem hasDerivAt_primitive_curve {c v : ℝ → Coord} {x y : ℝ} (hx : c x ∈ offAxis)
    (hc : ∀ s, HasDerivAt c (v s) s) (hy : ∀ s, c s 3 = y) (hv : Continuous v) :
    HasDerivAt (fun s => primitive k f (c s))
      (v x 1 * primitiveFst k w f b (c x) +
        v x 2 * (Complex.I * (primitiveFst k w f b (c x) - b (c x)))) x := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have hy0 : 0 < y := hy x ▸ hx.1
  have hoff : ∀ᶠ s in 𝓝 x, c s ∈ offAxis := hcc.continuousAt.preimage_mem_nhds
      (isOpen_offAxis.mem_nhds hx)
  let F : ℝ → ℝ → ℂ := fun a s => v s 1 * (∫ t in a..c s 3, fderiv ℝ f (atHeight (c s) t)
    (Pi.single 1 1)) + v s 2 * ∫ t in a..c s 3, fderiv ℝ f (atHeight (c s) t) (Pi.single 2 1)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := endFilter k)
    (f := fun a s => partialPrimitive f a (c s)) (f' := F)
    (g' := fun s => v s 1 * primitiveFst k w f b (c s) +
      v s 2 * (Complex.I * (primitiveFst k w f b (c s) - b (c s)))) ?_ ?_
    (hoff.mono fun s hs => h.tendsto_partialPrimitive hs)
  · obtain ⟨B, hB, hle⟩ := h.primitive_approx hx
    have hM : ∀ᶠ s in 𝓝 x, c s ∈ offAxis ∧
        (|v s 1| + |v s 2|) * ((|w| + 1 + |c s 2|) / ‖(c s 1 : ℂ) + Complex.I * c s 2‖) + |v s 2| <
        (|v x 1| + |v x 2|) * ((|w| + 1 + |c x 2|) / ‖(c x 1 : ℂ) + Complex.I * c x 2‖) + |v x 2| +
            1 :=
      hoff.and (Filter.Tendsto.eventually_lt_const (lt_add_one _) (ContinuousAt.add
        (ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop)
          (norm_ne_zero_iff.2 (zeta_ne_zero hx)))) (by fun_prop)))
    set M := (|v x 1| + |v x 2|) * ((|w| + 1 + |c x 2|) / ‖(c x 1 : ℂ) + Complex.I * c x 2‖) +
      |v x 2| + 1
    rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    have hBM := (Tendsto.const_mul M hB).eventually_lt_const (show M * 0 < ε by simpa)
    filter_upwards [((endFilter_pos k).and hBM).prod_mk hM,
      (tendsto_id.prodMap (hcc.tendsto x)).eventually hle] with ⟨a, s⟩ ⟨⟨ha, haB⟩, hs, hsM⟩ hle'
    simp only [Prod.map_apply, id] at hle'
    replace ha : 0 < a := ha
    obtain ⟨e1, e2⟩ := h.integral_fderiv hs ha
    set ζ := (c s 1 : ℂ) + Complex.I * c s 2
    have hζ : ζ ≠ 0 := zeta_ne_zero hs
    set J := ∫ t in a..c s 3, fderiv ℝ f (atHeight (c s) t) (Pi.single 1 1)
    set D := (w * (primitive k f (c s) - partialPrimitive f a (c s)) +
      (-a * f (atHeight (c s) a) + Complex.I * c s 2 * b (atHeight (c s) a))) / ζ
    have e3 : primitiveFst k w f b (c s) - J = D := by
      rw [primitiveFst, sub_eq_iff_eq_add, div_eq_iff hζ, add_mul, div_mul_cancel₀ _ hζ]
      linear_combination -e1
    have hBp : 0 ≤ B a := le_trans (by positivity) hle'
    have hD : ‖D‖ ≤ (|w| + 1 + |c s 2|) / ‖ζ‖ * B a := by
      rw [norm_div, div_mul_eq_mul_div]
      gcongr
      refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
      simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs,
        abs_of_pos ha]
      have hN := norm_nonneg (primitive k f (c s) - partialPrimitive f a (c s))
      have hF : 0 ≤ a * ‖f (atHeight (c s) a)‖ := mul_nonneg ha.le (norm_nonneg _)
      have hb0 := norm_nonneg (b (atHeight (c s) a))
      nlinarith [mul_le_mul_of_nonneg_left
          (show ‖primitive k f (c s) - partialPrimitive f a (c s)‖ ≤ B a by linarith)
          (abs_nonneg w),
        mul_le_mul_of_nonneg_left (show ‖b (atHeight (c s) a)‖ ≤ B a by linarith)
          (abs_nonneg (c s 2))]
    have hbB : ‖b (atHeight (c s) a)‖ ≤ B a :=
      le_trans (le_add_of_nonneg_left (by positivity)) hle'
    rw [dist_eq_norm, show _ - F a s = v s 1 * D + v s 2 *
        (Complex.I * (D - b (atHeight (c s) a))) by
      simp only [F, e2, ← e3]; ring]
    refine lt_of_le_of_lt ?_ haB
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsM.le hBp)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs]
    nlinarith [norm_sub_le D (b (atHeight (c s) a)), abs_nonneg (v s 1), abs_nonneg (v s 2), hD,
        hbB,
      mul_le_mul_of_nonneg_left hD (abs_nonneg (v s 1)),
      mul_le_mul_of_nonneg_left (le_trans (norm_sub_le D (b (atHeight (c s) a)))
        (add_le_add hD hbB)) (abs_nonneg (v s 2))]
  · filter_upwards [(endFilter_pos k).prod_mk hoff] with ⟨a, s⟩ ⟨ha, hs⟩
    set g : Coord → Coord →L[ℝ] ℂ := fderiv ℝ f
    have hg : ContinuousOn g upper := h.contDiff_fst.continuousOn_fderiv_of_isOpen isOpen_upper
        le_rfl
    have hpt : ∀ s' : ℝ, ∀ t ∈ uIoc a y, atHeight (c s') t ∈ upper := fun s' t ht => by
      simpa [upper] using (lt_min ha hy0).trans ht.1
    have hd : ∀ s' : ℝ, ∀ t ∈ uIoc a y, HasDerivAt (fun s => f (atHeight (c s) t))
        (g (atHeight (c s') t) (Function.update (v s') 3 0)) s' := fun s' t ht => by
      refine ((h.contDiff_fst.contDiffAt (isOpen_upper.mem_nhds (hpt s' t ht))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s' (hasDerivAt_pi.2 fun i => ?_)
      rcases eq_or_ne i 3 with rfl | hi
      · simpa using hasDerivAt_const s' t
      · simpa [atHeight, hi] using hasDerivAt_pi.1 (hc s') i
    let Φ : ℝ → ℝ → ℂ := fun s' t => g (atHeight (c s') t) (Function.update (v s') 3 0)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
      (isCompact_uIcc (a := a) (b := y))).exists_bound_of_continuousOn
        (f := fun p : ℝ × ℝ => Φ p.1 p.2) (by
          refine (hg.comp (((hcc.comp continuous_fst).update 3 continuous_snd)).continuousOn
              ?_).clm_apply
            ((hv.comp continuous_fst).update 3 continuous_const).continuousOn
          rintro ⟨s', t⟩ ⟨-, ht⟩
          simpa [upper] using (lt_min ha hy0).trans_le ht.1)
    have hm : ∀ s' : ℝ, ContinuousOn (fun t => f (atHeight (c s') t)) (uIcc a y) := fun s' =>
      (h.continuousOn_line (c s')).1.mono fun t ht => (lt_min ha hy0).trans_le ht.1
    have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s' t => f (atHeight (c s') t)) (F' := Φ) (bound := fun _ => C) (a := a) (b := y)
      (μ := volume) (x₀ := s) (s := Icc (s - 1) (s + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s' => ((hm s').mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc) (hm s).intervalIntegrable
      (((continuousOn_vertical (g := fun u => g u (Function.update (v s) 3 0))
        (hg.clm_apply continuousOn_const) (c s)).mono fun t ht => (lt_min ha hy0).trans
          ht.1).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun t ht s' hs' => hC (s', t) ⟨hs', uIoc_subset_uIcc ht⟩)
      intervalIntegrable_const (Eventually.of_forall fun t ht s' _ => hd s' t ht)
    simp only [partialPrimitive, hy]
    refine this.2.congr_deriv ?_
    simp only [F, hy, ← intervalIntegral.integral_const_mul]
    have hI : ∀ i : Fin 4, IntervalIntegrable
        (fun t => g (atHeight (c s) t) (Pi.single i 1)) volume a y := fun i =>
      ((continuousOn_vertical (g := fun u => g u (Pi.single i 1)) (hg.clm_apply continuousOn_const)
        (c s)).mono fun t ht => (lt_min ha hy0).trans_le ht.1).intervalIntegrable
    rw [← intervalIntegral.integral_add ((hI 1).const_mul _) ((hI 2).const_mul _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h0 := (h.euler (Or.inl rfl) (show atHeight (c s) t ∈ upper by
      simpa [upper] using (lt_min ha hy0).trans_le ht.1)).1
    have e : Function.update (v s) 3 0 = v s 0 • Pi.single 0 1 + v s 1 • Pi.single 1 1 +
        v s 2 • (Pi.single 2 1 : Coord) := by
      ext i; fin_cases i <;> simp
    simp [Φ, e, g, h0]

/-- The derivatives along the axes of the boundary, and the Laplacian in the boundary. -/
theorem primitive_laplacian {z : Coord} (hz : z ∈ offAxis) :
    (HasDerivAt (fun t => primitive k f (Function.update z 1 t)) (primitiveFst k w f b z) (z 1) ∧
      HasDerivAt (fun t => primitive k f (Function.update z 2 t))
        (Complex.I * (primitiveFst k w f b z - b z)) (z 2)) ∧
    ∃ S₁ S₂, HasDerivAt (fun t => primitiveFst k w f b (Function.update z 1 t)) S₁ (z 1) ∧
      HasDerivAt (fun t => Complex.I * (primitiveFst k w f b (Function.update z 2 t) -
        b (Function.update z 2 t))) S₂ (z 2) ∧
      S₁ + S₂ = fderiv ℝ b z (Pi.single 1 1) - Complex.I * fderiv ℝ b z (Pi.single 2 1) := by
  have hu : z ∈ upper := hz.1
  have hl : ∀ μ : Fin 4, μ ≠ 3 → HasDerivAt (fun t => primitive k f (Function.update z μ t))
      ((Pi.single μ 1 : Coord) 1 * primitiveFst k w f b z +
        (Pi.single μ 1 : Coord) 2 * (Complex.I * (primitiveFst k w f b z - b z))) (z μ) :=
            fun μ hμ => by
    simpa using h.hasDerivAt_primitive_curve (c := fun t => Function.update z μ t)
      (v := fun _ => Pi.single μ 1) (x := z μ) (y := z 3) (by simpa using hz)
      (fun t => hasDerivAt_update z μ t) (fun t => by simp [hμ.symm]) continuous_const
  have h1 := hl 1 (by decide)
  have h2 := hl 2 (by decide)
  simp at h1 h2
  have hd : ∀ (g : Coord → ℂ), ContDiffOn ℝ 1 g upper → ∀ μ : Fin 4, HasDerivAt
      (fun t => g (Function.update z μ t)) (fderiv ℝ g z (Pi.single μ 1)) (z μ) := fun g hg μ =>
    HasFDerivAt.comp_hasDerivAt_of_eq (z μ)
      ((hg.contDiffAt (isOpen_upper.mem_nhds hu)).differentiableAt one_ne_zero).hasFDerivAt
      (hasDerivAt_update z μ (z μ)) (Function.update_eq_self μ z).symm
  have hc : ∀ μ ν : Fin 4, HasDerivAt (fun t => ((Function.update z μ t ν : ℝ) : ℂ))
      (((Pi.single μ 1 : Coord) ν : ℝ) : ℂ) (z μ) := fun μ ν =>
    (hasDerivAt_pi.1 (hasDerivAt_update z μ (z μ)) ν).ofReal_comp
  have hF : ∀ μ : Fin 4, ∀ G', HasDerivAt (fun t => primitive k f (Function.update z μ t)) G'
      (z μ) →
      HasDerivAt (fun t => primitiveFst k w f b (Function.update z μ t)) _ (z μ) := fun μ G' hG =>
    ((((hG.const_mul (w : ℂ)).sub ((hc μ 3).mul (hd f h.contDiff_fst μ))).add
      (((hc μ 2).const_mul Complex.I).mul (hd b h.contDiff_snd μ))).div
      ((hc μ 1).add ((hc μ 2).const_mul Complex.I))
      (by simpa using zeta_ne_zero hz))
  refine ⟨⟨h1, h2⟩, _, _, hF 1 _ h1, ((hF 2 _ h2).sub (hd b h.contDiff_snd 2)).const_mul Complex.I,
      ?_⟩
  have he := (h.euler (Or.inr rfl) hu).2
  simp only [Complex.real_smul] at he
  rw [h.closed z hu] at he
  simp [primitiveFst]
  field_simp [zeta_ne_zero hz]
  push_cast at he
  linear_combination ((z 1 : ℂ) + Complex.I * z 2) * (-he) +
    (-w * primitive k f z - w * z 3 * f z - w * b z * z 1 + w ^ 2 * primitive k f z + z 3 * f z +
      Complex.I * z 2 ^ 2 * fderiv ℝ b z (Pi.single 2 1) +
      z 2 * z 1 * fderiv ℝ b z (Pi.single 2 1) + b z * z 1) * Complex.I_mul_I

/-- The primitive is continuous off the axis. -/
theorem continuousOn_primitive : ContinuousOn (primitive k f) offAxis := fun z hz => by
  refine (continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_).continuousWithinAt
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨B, hB, hle⟩ := h.primitive_approx hz
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := Filter.eventually_prod_iff.1 hle
  obtain ⟨a, haε, ha, hpa⟩ :=
    ((hB.eventually_lt_const hε).and ((endFilter_pos k).and hpa)).exists
  refine ⟨{z' | pz z'}, hpz, partialPrimitive f a, ?_, fun z' hz' => hεu ?_⟩
  · set c := min a (z 3 / 2)
    have hc : 0 < c := lt_min ha (half_pos hz.1)
    have hF : Continuous fun p : Coord × ℝ => f (atHeight p.1 (max p.2 c)) :=
      h.contDiff_fst.continuousOn.comp_continuous
        (continuous_fst.update 3 (continuous_snd.max continuous_const))
        fun p => by simpa [upper] using hc.trans_le (le_max_right p.2 c)
    refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := a) (f := fun z' t => f (atHeight z' (max t c))) hF
        (continuous_apply (3 : Fin 4))).continuousAt (x := z)).congr ?_
    filter_upwards [((continuous_apply (3 : Fin 4)).tendsto z).eventually_const_lt
      (half_lt_self hz.1)] with z' hz'
    refine intervalIntegral.integral_congr fun t ht => ?_
    have : c ≤ t := le_trans (le_min (min_le_left _ _) ((min_le_right _ _).trans hz'.le)) ht.1
    simp only [max_eq_left this]
  · have := hp hpa hz'
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (f (atHeight z' a)), norm_nonneg (b (atHeight z' a))]

/-- Over the unit circle the primitive is bounded at each height. -/
theorem exists_bound_circle {t : ℝ} (ht : 0 < t) :
    ∃ C, ∀ z : Coord, radSq z = 1 → ‖primitive k f (atHeight z t)‖ ≤ C := by
  let K : Set Coord := Icc ![0, -1, -1, t] ![0, 1, 1, t] ∩ {z | radSq z = 1}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)) continuous_const)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.continuousOn_primitive.mono
    fun z hz => ⟨ht.trans_le (by simpa using hz.1.1 3), zero_lt_one.trans_eq hz.2.symm⟩)
  refine ⟨C, fun z hz => ?_⟩
  have hu : atHeight z t ∈ offAxis := ⟨by simpa using ht, by simp [atHeight, hz]⟩
  rw [← (h.primitive_smul hu).2 0]
  have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := z 1) (b := 1)
    (by nlinarith [sq_nonneg (z 2)]) zero_le_one)
  have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := z 2) (b := 1)
    (by nlinarith [sq_nonneg (z 1)]) zero_le_one)
  exact hC _ ⟨⟨fun i => by fin_cases i <;> simp [h1.1, h2.1],
    fun i => by fin_cases i <;> simp [h1.2, h2.2]⟩, by simpa [radSq, atHeight] using hz⟩

/-- Near the edge the primitive is of the order of the pair. -/
theorem primitive_edge : ∃ δ > 0, ∃ C, ∀ z ∈ upper, radSq z = 1 → z 3 < δ →
    ‖primitive k f z‖ ≤ C * (√(z 3) * z 3 ^ k) := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀⟩ := h.edge
  set δ := min δ₀ 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₀ one_pos)
  have hδ1 : δ < 1 := by have := min_le_right δ₀ 1; simp only [δ]; linarith
  have hδ0 : δ < δ₀ := by have := min_le_left δ₀ 1; simp only [δ]; linarith
  obtain ⟨C₁, hC₁⟩ := h.exists_bound_circle hδ
  refine ⟨δ, hδ, max C₀ 0 + max C₁ 0, fun z hz hr hlt => ?_⟩
  have hu : z ∈ offAxis := ⟨hz, by linarith [hr]⟩
  have hline : ∀ t, 0 < t → t ≤ δ → ‖f (atHeight z t)‖ ≤ max C₀ 0 * (√t * t ^ k) :=
      fun t ht htδ => by
    have := (hC₀ (atHeight z t) (by simpa [upper] using ht) (by simpa [radSq, atHeight] using hr)
      (by simp [atHeight]; linarith)).1
    refine this.trans ?_
    simp only [atHeight, Function.update_self]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (zpow_pos ht _).le)
  have hp : 0 ≤ √(z 3) * z 3 ^ k := mul_nonneg (Real.sqrt_nonneg _) (zpow_pos hz _).le
  rcases le_or_gt 0 k with hk | hk
  · rw [primitive, if_pos hk]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max C₀ 0 * (√(z 3) * z 3 ^ k))
      fun t ht => ?_).trans ?_
    · rw [uIoc_of_le (le_of_lt hz)] at ht
      refine (hline t ht.1 (ht.2.trans hlt.le)).trans (mul_le_mul_of_nonneg_left ?_
          (le_max_right _ _))
      exact mul_le_mul (Real.sqrt_le_sqrt ht.2) (zpow_le_zpow_left₀ hk ht.1.le ht.2)
        (zpow_pos ht.1 _).le (Real.sqrt_nonneg _)
    · have hz' : |z 3 - 0| ≤ 1 := by rw [sub_zero, abs_of_pos hz]; linarith
      nlinarith [mul_nonneg (le_max_right C₀ 0) hp, le_max_right C₁ 0]
  · rw [h.primitive_atHeight hu hδ]
    refine (norm_add_le _ _).trans ?_
    have h1 : (1 : ℝ) ≤ (√(z 3) * z 3 ^ k) :=
      (one_le_sqrt_mul_zpow hz (by linarith) hk)
    have h2 : ‖∫ s in δ..z 3, f (atHeight z s)‖ ≤ max C₀ 0 * (√(z 3) * z 3 ^ k) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := max C₀ 0 * (√(z 3) * z 3 ^ k))
        fun t ht => ?_).trans ?_
      · rw [uIoc_of_ge hlt.le] at ht
        refine (hline t (lt_trans hz ht.1) ht.2).trans (mul_le_mul_of_nonneg_left ?_
            (le_max_right _ _))
        exact sqrt_mul_zpow_anti hz ht.1.le hk
      · have hz' : |z 3 - δ| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [show (0 : ℝ) < z 3 from hz]
        nlinarith [mul_nonneg (le_max_right C₀ 0) hp]
    nlinarith [(hC₁ z hr).trans (le_max_left C₁ 0), le_max_right C₁ 0]

/-- Along a circle around the axis the primitive solves a linear equation. -/
theorem hasDerivAt_primitive_rotate {z : Coord} (hz : z ∈ offAxis) (h1 : z 3 = 1) (θ : ℝ) :
    HasDerivAt (fun θ => primitive k f (rotate z θ))
      (Complex.I * w * primitive k f (rotate z θ) - Complex.I * (f (rotate z θ) +
        (rotate z θ 1 - Complex.I * rotate z θ 2) * b (rotate z θ))) θ := by
  have hr : rotate z θ ∈ offAxis := ⟨by simpa [rotate] using hz.1, by
    have := radSq_rotate z θ; simp only [radSq] at this; linarith [hz.2]⟩
  refine (h.hasDerivAt_primitive_curve (c := rotate z)
    (v := fun θ => ![0, -rotate z θ 2, rotate z θ 1, 0]) (y := z 3) hr (fun s => ?_)
    (fun s => by simp [rotate]) (by unfold rotate; fun_prop)).congr_deriv ?_
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [rotate] using hasDerivAt_const s (z 0)
    · exact (((Real.hasDerivAt_cos s).const_mul (z 1)).sub
        ((Real.hasDerivAt_sin s).const_mul (z 2))).congr_deriv (by simp [rotate]; ring)
    · exact (((Real.hasDerivAt_sin s).const_mul (z 1)).add
        ((Real.hasDerivAt_cos s).const_mul (z 2))).congr_deriv (by simp [rotate]; ring)
    · simpa [rotate] using hasDerivAt_const s (z 3)
  · have e := div_mul_cancel₀ (w * primitive k f (rotate z θ) - rotate z θ 3 * f (rotate z θ) +
      Complex.I * rotate z θ 2 * b (rotate z θ)) (zeta_ne_zero hr)
    rw [← primitiveFst] at e
    rw [show rotate z θ 3 = 1 by simpa [rotate] using h1] at e
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    push_cast at e ⊢
    linear_combination Complex.I * e -
      (rotate z θ 2 : ℂ) * primitiveFst k w f b (rotate z θ) * Complex.I_mul_I

/-- Near the axis the primitive is bounded. -/
theorem primitive_axis (hk : 0 < k → 0 < w) (hk0 : k = 0 → |w| < 1) :
    ∃ C, ∀ z : Coord, z 3 = 1 → 0 < radSq z → radSq z < 1 → ‖primitive k f z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.far_bound
  rcases lt_or_ge k 0 with hk' | hk'
  · have hw := h.weight hk'
    refine ⟨C * (-w⁻¹), fun z h1 hr0 hr1 => ?_⟩
    rw [primitive, if_neg hk'.not_ge, norm_neg, h1]
    have hp := integrableOn_Ioi_rpow_of_lt (show w - 1 < -1 by linarith) zero_lt_one
    refine (norm_integral_le_of_norm_le (hp.const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 1 < t) => (le_add_of_nonneg_right (norm_nonneg _)).trans
        (hC z t (by linarith) (by nlinarith)))).trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      sub_add_cancel]
    ring
  obtain ⟨C₁, hC₁⟩ := h.exists_bound_circle one_pos
  have key : ∀ z : Coord, z 3 = 1 → 0 < radSq z → radSq z < 1 → ∀ g : ℝ → ℝ,
      ContinuousOn g (Icc √(radSq z) 1) →
      (∀ t ∈ Ioc √(radSq z) 1, ‖f (atHeight z t)‖ ≤ g t) →
      ‖primitive k f z‖ ≤ √(radSq z) ^ w * C₁ + ∫ t in √(radSq z)..1, g t := by
    intro z h1 hr0 hr1 g hg hle
    have hρ := Real.sqrt_pos.2 hr0
    have hρ1 : √(radSq z) ≤ 1 := Real.sqrt_le_one.2 hr1.le
    rw [h.primitive_atHeight ⟨by linarith, hr0⟩ hρ, h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ (intervalIntegral.norm_integral_le_of_norm_le hρ1
      (Eventually.of_forall hle) (hg.intervalIntegrable_of_Icc hρ1)))
    set ρ := √(radSq z)
    have hr : radSq (ρ⁻¹ • z) = 1 := by
      simp only [radSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, inv_pow]
      rw [Real.sq_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
    have e : atHeight z ρ = ρ • atHeight (ρ⁻¹ • z) 1 := by
      ext i; fin_cases i <;> simp [atHeight, hρ.ne']
    rw [e, (h.primitive_smul (z := atHeight (ρ⁻¹ • z) 1) ⟨by simp, by
      simp only [radSq] at hr; simp [atHeight] at hr ⊢; linarith⟩).1 ρ hρ, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _)]
    exact mul_le_mul_of_nonneg_left (hC₁ _ hr) (Real.rpow_nonneg hρ.le _)
  have hb : ∀ u : Coord, u 3 = 1 → radSq u ≤ 1 → ‖f u‖ + ‖b u‖ ≤ C := fun u h3 hr => by
    have := hC u 1 one_pos (by simpa using hr)
    rwa [Real.one_rpow, mul_one, atHeight, ← h3, Function.update_eq_self] at this
  rcases lt_or_ge 0 w with hw | hw
  · refine ⟨max C₁ 0 + C / w, fun z h1 hr0 hr1 => ?_⟩
    have hρ := Real.sqrt_pos.2 hr0
    refine (key z h1 hr0 hr1 (fun t => C * t ^ (w - 1)) ?_ fun t ht => ?_).trans (add_le_add ?_ ?_)
    · exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl
        (hρ.trans_le ht.1).ne')
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hC z t (hρ.trans ht.1) (by
        exact ((Real.sqrt_lt' (hρ.trans ht.1)).1 ht.1).le))
    · exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (Real.rpow_nonneg hρ.le _)).trans
        (mul_le_of_le_one_left (le_max_right _ _) (Real.rpow_le_one hρ.le
          (Real.sqrt_le_one.2 hr1.le) hw.le))
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.one_rpow, div_eq_mul_one_div C w]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hw.le) hC0
      linarith [Real.rpow_nonneg hρ.le w]
  have hk1 : k = 0 := le_antisymm (not_lt.1 fun e => absurd (hk e) hw.not_gt) hk'
  rcases hw.lt_or_eq with hw | hw
  · set q := Complex.exp (-(2 * Real.pi * Complex.I * w))
    have hq : q ≠ 1 := fun e => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
      have e' : w = -n := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        have : (w : ℂ) = -n := mul_left_cancel₀ h2 (by linear_combination -hn)
        exact_mod_cast this
      have hw1 := hk0 hk1
      rw [e', abs_neg, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, abs_lt] at hw1
      rw [show n = 0 by omega] at e'
      simp [e'] at hw
    refine ⟨2 * C * (2 * Real.pi) / ‖q - 1‖, fun z h1 hr0 hr1 => ?_⟩
    have hz : z ∈ offAxis := ⟨by linarith, hr0⟩
    rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hq))]
    let g : ℝ → ℂ := fun θ => Complex.exp (-(θ * Complex.I * w)) * primitive k f (rotate z θ)
    have hg : ∀ θ : ℝ, HasDerivAt g (Complex.exp (-(θ * Complex.I * w)) * (-Complex.I *
        (f (rotate z θ) + (rotate z θ 1 - Complex.I * rotate z θ 2) * b (rotate z θ)))) θ :=
            fun θ => by
      refine ((((((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).mul_const
          (w : ℂ)).neg).cexp).mul
        (h.hasDerivAt_primitive_rotate hz h1 θ)).congr_deriv ?_
      simp only [id, Pi.neg_apply]
      push_cast
      ring
    have hgb : ∀ θ : ℝ, ‖Complex.exp (-(θ * Complex.I * w)) * (-Complex.I * (f (rotate z θ) +
        (rotate z θ 1 - Complex.I * rotate z θ 2) * b (rotate z θ)))‖ ≤ 2 * C := fun θ => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, neg_zero, Real.exp_zero,
        one_mul]
      have hr := radSq_rotate z θ
      have hb' := hb (rotate z θ) (by simp [rotate, h1]) (hr ▸ hr1.le)
      have hn : ‖(rotate z θ 1 : ℂ) - Complex.I * rotate z θ 2‖ ≤ 1 := by
        rw [Complex.norm_def, Real.sqrt_le_one]
        simp only [radSq] at hr hr1
        simp [Complex.normSq_apply]
        nlinarith
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg (f (rotate z θ)), norm_nonneg (b (rotate z θ))]
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun θ _ => (hg θ).hasDerivWithinAt)
      (fun θ _ => hgb θ) (2 * Real.pi) (right_mem_Icc.2 Real.two_pi_pos.le)
    have e0 : g 0 = primitive k f z := by simp [g, rotate_zero]
    have e1 : g (2 * Real.pi) = q * primitive k f z := by simp [g, rotate_two_pi, q]
    rw [e0, e1, ← sub_one_mul, norm_mul, sub_zero] at this
    linarith
  · subst hw
    let p : Coord := Pi.single 3 1
    have hp : p ∈ upper := by simp [p, upper]
    have hf0 : f p = 0 := by
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
      obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.1 (h.contDiff_fst.continuousOn.continuousAt
        (isOpen_upper.mem_nhds hp)) (ε / 2) (half_pos hε)
      set s := min (min (δ / 2) (ε / (2 * (C + 1)))) 1
      have hs : 0 < s := lt_min (lt_min (half_pos hδ) (by positivity)) one_pos
      let z : Coord := ![0, s, 0, 1]
      have hz : z ∈ offAxis := ⟨by simp [z], by simp [z]; positivity⟩
      let g : ℝ → ℂ := fun θ => primitive k f (rotate z θ) + θ * (Complex.I * f p)
      have hg : ∀ θ : ℝ, HasDerivAt g (-Complex.I * (f (rotate z θ) - f p +
          (rotate z θ 1 - Complex.I * rotate z θ 2) * b (rotate z θ))) θ := fun θ =>
        ((h.hasDerivAt_primitive_rotate hz (by simp [z]) θ).add
          ((hasDerivAt_id θ).ofReal_comp.mul_const _)).congr_deriv (by push_cast; ring)
      have hgb : ∀ θ : ℝ, ‖-Complex.I * (f (rotate z θ) - f p +
          (rotate z θ 1 - Complex.I * rotate z θ 2) * b (rotate z θ))‖ ≤ ε := fun θ => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        refine (norm_add_le _ _).trans ((add_le_add (le_of_lt ?_) ?_).trans_eq (add_halves ε))
        · rw [← dist_eq_norm]
          refine hfδ (lt_of_le_of_lt ?_ (half_lt_self hδ))
          refine (dist_pi_le_iff (half_pos hδ).le).2 fun i => ?_
          have h1 : s ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          fin_cases i <;> simp [rotate, z, p, abs_of_pos hs] <;>
            nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
        · rw [norm_mul]
          have hr : radSq (rotate z θ) = s ^ 2 := by rw [radSq_rotate]; simp [z, radSq]
          have hn : ‖(rotate z θ 1 : ℂ) - Complex.I * rotate z θ 2‖ = s := by
            rw [Complex.norm_def, show Complex.normSq _ = s ^ 2 by
              rw [← hr]; simp [Complex.normSq_apply, radSq]; ring, Real.sqrt_sq hs.le]
          have hb' := hb (rotate z θ) (by simp [rotate, z])
            (hr ▸ pow_le_one₀ hs.le (min_le_right _ _))
          rw [hn]
          have h2 : s ≤ ε / (2 * (C + 1)) := (min_le_left _ _).trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at h2
          nlinarith [norm_nonneg (f (rotate z θ)), norm_nonneg (b (rotate z θ))]
      have := norm_image_sub_le_of_norm_deriv_le_segment' (fun θ _ => (hg θ).hasDerivWithinAt)
        (fun θ _ => hgb θ) (2 * Real.pi) (right_mem_Icc.2 Real.two_pi_pos.le)
      rw [show g (2 * Real.pi) - g 0 = (2 * Real.pi : ℝ) * (Complex.I * f p) by
        simp [g, rotate_zero, rotate_two_pi], norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le, sub_zero] at this
      nlinarith [Real.two_pi_pos]
    let K : Set Coord := Icc ![0, -1, -1, 1] ![0, 1, 1, 1]
    have hK : K ⊆ upper := fun u hu => zero_lt_one.trans_le (by simpa using hu.1 3)
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((h.contDiff_fst.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl).mono hK)
    refine ⟨max C₁ 0 + max L 0, fun z h1 hr0 hr1 => ?_⟩
    have hρ := Real.sqrt_pos.2 hr0
    have hρ1 : √(radSq z) ≤ 1 := Real.sqrt_le_one.2 hr1.le
    refine (key z h1 hr0 hr1 (fun t => max L 0 * √(radSq z) * t ^ (-2 : ℤ)) ?_ fun t ht => ?_).trans
      (add_le_add (by rw [Real.rpow_zero, one_mul]; exact le_max_left _ _) ?_)
    · exact continuousOn_const.mul (continuousOn_id.zpow₀ _ fun t ht => Or.inl
        (hρ.trans_le ht.1).ne')
    · have ht0 : 0 < t := hρ.trans ht.1
      let u : Coord := ![0, z 1 / t, z 2 / t, 1]
      have hu : u ∈ upper := by simp [u, upper]
      have hq : ∀ x : ℝ, |x| ≤ √(radSq z) → |x / t| ≤ √(radSq z) / t := fun x hx => by
        rw [abs_div, abs_of_pos ht0]; exact div_le_div_of_nonneg_right hx ht0.le
      have h11 := hq _ (Real.abs_le_sqrt (x := z 1) (by nlinarith [sq_nonneg (z 2)]))
      have h22 := hq _ (Real.abs_le_sqrt (x := z 2) (by nlinarith [sq_nonneg (z 1)]))
      have hle1 : √(radSq z) / t ≤ 1 := (div_le_one ht0).2 ht.1.le
      have huK : u ∈ K := ⟨fun i => by
        fin_cases i <;> simp [u] <;> linarith [abs_le.1 (h11.trans hle1),
            abs_le.1 (h22.trans hle1)],
        fun i => by
        fin_cases i <;> simp [u] <;> linarith [abs_le.1 (h11.trans hle1),
            abs_le.1 (h22.trans hle1)]⟩
      have hpK : p ∈ K := ⟨fun i => by fin_cases i <;> simp [p],
        fun i => by fin_cases i <;> simp [p]⟩
      have hl := (convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le (f := f)
        (fun v hv => (h.contDiff_fst.contDiffAt (isOpen_upper.mem_nhds (hK hv))).differentiableAt
          one_ne_zero) (fun v hv => (hL v hv).trans (le_max_left L 0)) hpK huK
      rw [hf0, sub_zero] at hl
      have hn : ‖u - p‖ ≤ √(radSq z) / t := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        fin_cases i <;> simp [u, p] <;>
          first | positivity | simpa [abs_div] using h11 | simpa [abs_div] using h22
      have e : atHeight z t = Function.update (t • u) 0 (z 0) := by
        ext i; fin_cases i <;> simp [u, atHeight, mul_div_cancel₀ _ ht0.ne']
      rw [e, (h.inv _ (show t • u ∈ upper from mul_pos ht0 hu) _).1, (h.hom t ht0 u hu).1,
          norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), zero_sub, Real.rpow_neg_one]
      refine (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hn (le_max_right _ _)))
        (inv_nonneg.2 ht0.le)).trans_eq ?_
      field_simp
    · rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num,
        fun e => hρ.not_ge (by rw [uIcc_of_le hρ1] at e; exact e.1)⟩)]
      rw [mul_assoc]
      refine mul_le_of_le_one_right (le_max_right _ _) ?_
      norm_num [zpow_neg_one]
      rw [div_neg, div_one, mul_neg, mul_sub, mul_inv_cancel₀ hρ.ne', mul_one]
      linarith

end IsClosedPair

end KapustinWitten.KnotKernel

end
