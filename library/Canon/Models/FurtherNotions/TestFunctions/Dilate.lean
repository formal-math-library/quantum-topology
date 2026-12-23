/-
Dilates of test functions on the line are smooth under distributions.
-/
import Canon.Models.FurtherNotions.TestFunctions.Complete
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dilates of test functions

A distribution can be differentiated along a curve of test functions with supports in one compact
set, if the second derivatives of the curve are bounded with all derivatives in space. Hence the
value of a distribution on the dilates of a test function is a smooth function of the dilation, as
long as the dilates keep their supports in the open subset.
-/

open TopologicalSpace Set PrefactorizationAlgebra.CompactFunctions Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.TestFunctions

/-- The remainder of first order of a function with bounded second derivative is quadratic. -/
theorem abs_remainder_le {G G' G'' : ℝ → ℝ} {s δ C : ℝ}
    (h : ∀ t ∈ Metric.closedBall s δ, HasDerivAt G (G' t) t)
    (h' : ∀ t ∈ Metric.closedBall s δ, HasDerivAt G' (G'' t) t)
    (hC : ∀ t ∈ Metric.closedBall s δ, |G'' t| ≤ C) {v : ℝ} (hv : |v| ≤ δ) :
    |G (s + v) - G s - v * G' s| ≤ C * v ^ 2 := by
  have hs : s ∈ Metric.closedBall s |v| := Metric.mem_closedBall_self (abs_nonneg v)
  have hsub : Metric.closedBall s |v| ⊆ Metric.closedBall s δ :=
    Metric.closedBall_subset_closedBall hv
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s (hsub hs))
  have h1 : ∀ t ∈ Metric.closedBall s |v|, ‖G' t - G' s‖ ≤ C * |v| := fun t ht => by
    refine ((convex_closedBall s |v|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (h' w (hsub hw)).hasDerivWithinAt) (fun w hw => hC w (hsub hw)) hs ht).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rwa [Metric.mem_closedBall, dist_eq_norm] at ht
  have h2 := (convex_closedBall s |v|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => G t - t * G' s) (f' := fun t => G' t - 1 * G' s) (C := C * |v|)
    (fun w hw => ((h w (hsub hw)).sub ((hasDerivAt_id w).mul_const (G' s))).hasDerivWithinAt)
    (fun w hw => by rw [one_mul]; exact h1 w hw) hs (y := s + v)
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs])
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self,
    ← pow_two] at h2
  refine Eq.trans_le (congrArg abs ?_) h2
  ring

variable {U W : Opens Line} {L : smooth →ₗ[ℝ] ℝ}

/-- **A distribution can be differentiated along a curve of test functions.** -/
theorem hasDerivAt_curve (hL : L ∈ distributions W) {K : Set Line} (hK : IsCompact K) (hKW : K ⊆ W)
    {c c' c'' : ℝ → smooth} {s δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ t ∈ Metric.closedBall s δ, tsupport (c t : Line → ℝ) ⊆ K)
    (hs' : tsupport (c' s : Line → ℝ) ⊆ K)
    (h : ∀ (m : ℕ) (y : Line), ∀ t ∈ Metric.closedBall s δ, HasDerivAt
      (fun t => ((slope ^ m) (c t) : Line → ℝ) y) (((slope ^ m) (c' t) : Line → ℝ) y) t)
    (h' : ∀ (m : ℕ) (y : Line), ∀ t ∈ Metric.closedBall s δ, HasDerivAt
      (fun t => ((slope ^ m) (c' t) : Line → ℝ) y) (((slope ^ m) (c'' t) : Line → ℝ) y) t)
    (hC : ∀ m : ℕ, ∃ C, ∀ t ∈ Metric.closedBall s δ, ∀ y,
      |((slope ^ m) (c'' t) : Line → ℝ) y| ≤ C) :
    HasDerivAt (fun t => L (c t)) (L (c' s)) s := by
  choose C hC using hC
  obtain ⟨A, hA⟩ := hL {b | tsupport (b : Line → ℝ) ⊆ K ∧
    ∀ m y, |((slope ^ m) b : Line → ℝ) y| ≤ C m} ⟨⟨K, hK, hKW, fun b hb => hb.1⟩,
      fun m => ⟨_, fun b hb => hb.2 m⟩⟩
  -- the remainder of first order is a small multiple of a member of this bounded set
  have key : ∀ v : ℝ, |v| ≤ δ →
      |L (c (s + v)) - L (c s) - v * L (c' s)| ≤ A * v ^ 2 := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hpos : 0 < v ^ 2 := by positivity
    set r := c (s + v) - c s - v • c' s with hr
    have hLr : L (c (s + v)) - L (c s) - v * L (c' s) = L r := by
      rw [hr, map_sub, map_sub, map_smul, smul_eq_mul]
    have hb := hA ((v ^ 2)⁻¹ • r) ⟨?_, fun m y => ?_⟩
    · rwa [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos,
        mul_comm, ← hLr] at hb
    · refine (tsupport_smul_subset_right (fun _ => (v ^ 2)⁻¹) _).trans ?_
      refine (tsupport_sub _ _).trans (union_subset ((tsupport_sub _ _).trans (union_subset ?_ ?_))
        ((tsupport_smul_subset_right (fun _ => v) _).trans hs'))
      · exact hs _ (by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
      · exact hs _ (Metric.mem_closedBall_self hδ.le)
    · rw [map_smul]
      change |(v ^ 2)⁻¹ * ((slope ^ m) r : Line → ℝ) y| ≤ _
      rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm (v ^ 2), hr, map_sub,
        map_sub, map_smul]
      exact abs_remainder_le (h m y) (h' m y) (fun t ht => hC m t ht y) hv
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.IsBigO.trans_isLittleO
    (g := fun v : ℝ => ‖v‖ ^ 2) (Asymptotics.IsBigO.of_bound A ?_)
    (Asymptotics.isLittleO_norm_pow_id one_lt_two))
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with v hv
  rw [norm_pow, norm_norm, Real.norm_eq_abs v, sq_abs]
  exact key v (by simpa using hv)

/-- The function `y ↦ f (t⁻¹ y)`. -/
def dilate (t : ℝ) : smooth →ₗ[ℝ] smooth where
  toFun f := ⟨fun y => (f : Line → ℝ) (t⁻¹ • y),
    (contDiff_coe f).comp (contDiff_id.const_smul t⁻¹)⟩
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

/-- The product with the coordinate. -/
def weight : smooth →ₗ[ℝ] smooth where
  toFun f := ⟨fun y => coordinate y * (f : Line → ℝ) y, coordinate.contDiff.mul (contDiff_coe f)⟩
  map_add' f g := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]

/-- The infinitesimal dilation `f ↦ -y f'(y)` of functions. -/
def radial : smooth →ₗ[ℝ] smooth := -weight.comp slope

theorem slope_dilate (t : ℝ) (f : smooth) : slope (dilate t f) = t⁻¹ • dilate t (slope f) := by
  ext y
  have h : HasFDerivAt (fun z => (f : Line → ℝ) (t⁻¹ • z))
      (((slope f : Line → ℝ) (t⁻¹ • y) • coordinate).comp
        (t⁻¹ • ContinuousLinearMap.id ℝ Line)) y :=
    (hasFDerivAt_slope f (t⁻¹ • y)).comp y ((hasFDerivAt_id y).const_smul t⁻¹)
  change fderiv ℝ (fun z => (f : Line → ℝ) (t⁻¹ • z)) y direction = _
  rw [h.fderiv]
  simp [coordinate, direction, dilate, mul_comm]

theorem slope_pow_dilate (t : ℝ) (f : smooth) (m : ℕ) :
    (slope ^ m) (dilate t f) = t⁻¹ ^ m • dilate t ((slope ^ m) f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, map_smul, slope_dilate,
      smul_smul, pow_succ]

theorem slope_weight (f : smooth) : slope (weight f) = weight (slope f) + f := by
  ext y
  have h : HasFDerivAt (fun z => coordinate z * (f : Line → ℝ) z)
      (coordinate y • ((slope f : Line → ℝ) y • coordinate) + (f : Line → ℝ) y • coordinate) y :=
    coordinate.hasFDerivAt.mul (hasFDerivAt_slope f y)
  change fderiv ℝ (fun z => coordinate z * (f : Line → ℝ) z) y direction = _
  rw [h.fderiv]
  simp [coordinate, direction, weight]

theorem slope_radial (f : smooth) : slope (radial f) = radial (slope f) - slope f := by
  change slope (-weight (slope f)) = -weight (slope (slope f)) - slope f
  rw [map_neg, slope_weight, neg_add, sub_eq_add_neg]

theorem slope_pow_radial (f : smooth) (m : ℕ) :
    (slope ^ m) (radial f) = radial ((slope ^ m) f) - (m : ℝ) • (slope ^ m) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, map_sub, map_smul, slope_radial,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

/-- The derivative of a dilate with a power of the dilation factor. -/
theorem hasDerivAt_dilate_apply (f : smooth) (m : ℕ) (y : Line) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => t⁻¹ ^ m * (dilate t f : Line → ℝ) y)
      (t⁻¹ ^ (m + 1) * (dilate t (radial f - (m : ℝ) • f) : Line → ℝ) y) t := by
  have h1 : HasDerivAt (fun t : ℝ => t⁻¹ • y) (-(t ^ 2)⁻¹ • y) t :=
    (hasDerivAt_inv ht).smul_const y
  have h2 : HasDerivAt (fun t => (f : Line → ℝ) (t⁻¹ • y))
      (((slope f : Line → ℝ) (t⁻¹ • y) • coordinate) (-(t ^ 2)⁻¹ • y)) t :=
    (hasFDerivAt_slope f (t⁻¹ • y)).comp_hasDerivAt t h1
  refine (((hasDerivAt_inv ht).fun_pow m).mul h2).congr_deriv ?_
  change _ = t⁻¹ ^ (m + 1) * (-(coordinate (t⁻¹ • y) * (slope f : Line → ℝ) (t⁻¹ • y)) -
    m * (f : Line → ℝ) (t⁻¹ • y))
  rw [smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← inv_pow]
  rcases m with _ | m
  · simp only [CharP.cast_eq_zero]
    ring
  · rw [Nat.add_sub_cancel]
    ring

/-- The same for each derivative in space. -/
theorem hasDerivAt_slope_pow_dilate (f : smooth) (m k : ℕ) (y : Line) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => ((slope ^ k) (t⁻¹ ^ m • dilate t f) : Line → ℝ) y)
      (((slope ^ k) (t⁻¹ ^ (m + 1) • dilate t (radial f - (m : ℝ) • f)) : Line → ℝ) y) t := by
  have e : ∀ (g : smooth) (n : ℕ) (t : ℝ), ((slope ^ k) (t⁻¹ ^ n • dilate t g) : Line → ℝ) y =
      t⁻¹ ^ (n + k) * (dilate t ((slope ^ k) g) : Line → ℝ) y := fun g n t => by
    rw [map_smul, slope_pow_dilate, smul_smul, ← pow_add]
    rfl
  have h := hasDerivAt_dilate_apply ((slope ^ k) f) (m + k) y ht
  rw [e, map_sub, map_smul, slope_pow_radial, sub_sub, ← add_smul, add_comm (k : ℝ), ← Nat.cast_add,
    add_right_comm m 1 k]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => e f m t)

theorem tsupport_radial_subset (f : smooth) :
    tsupport (radial f : Line → ℝ) ⊆ tsupport (f : Line → ℝ) := by
  refine (closure_minimal (fun y (hy : (radial f : Line → ℝ) y ≠ 0) =>
    subset_tsupport _ fun h => hy ?_) (isClosed_tsupport (slope f : Line → ℝ))).trans
      (tsupport_slope_subset f)
  change -(coordinate y * (slope f : Line → ℝ) y) = 0
  rw [h, mul_zero, neg_zero]

theorem tsupport_dilate_subset {t : ℝ} (ht : t ≠ 0) (f : smooth) :
    tsupport (dilate t f : Line → ℝ) ⊆ (t • ·) '' tsupport (f : Line → ℝ) :=
  closure_minimal (fun y hy => ⟨t⁻¹ • y, subset_tsupport _ hy, smul_inv_smul₀ ht y⟩)
    ((Homeomorph.smulOfNeZero t ht).isClosedMap _ (isClosed_tsupport _))

/-- **A distribution can be differentiated on the dilates of a test function.** -/
theorem hasDerivAt_dilate (hL : L ∈ distributions W) {f : smooth}
    (hf : HasCompactSupport (f : Line → ℝ)) {t : ℝ} (ht : 0 < t)
    (h : ∀ y ∈ tsupport (f : Line → ℝ), t • y ∈ W) (m : ℕ) :
    HasDerivAt (fun t => t⁻¹ ^ m * L (dilate t f))
      (t⁻¹ ^ (m + 1) * L (dilate t (radial f - (m : ℝ) • f))) t := by
  -- near `t` the dilates have supports in a compact set
  obtain ⟨A, B, hA, -, htA, hfB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    hf.isCompact (n := (fun p : ℝ × Line => p.1 • p.2) ⁻¹' W)
    (W.isOpen.preimage continuous_smul) (by rintro ⟨_, y⟩ ⟨rfl, hy⟩; exact h y hy)
  obtain ⟨δ, hδ, hδA⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hA.mem_nhds (htA rfl)) (Ioi_mem_nhds (half_lt_self ht)))
  have hδ0 : ∀ s ∈ Metric.closedBall t δ, t / 2 < s := fun s hs => (hδA hs).2
  have hδ1 : ∀ s ∈ Metric.closedBall t δ, s ≠ 0 := fun s hs => ((half_pos ht).trans (hδ0 s hs)).ne'
  let K : Set Line := (fun p : ℝ × Line => p.1 • p.2) ''
    (Metric.closedBall t δ ×ˢ tsupport (f : Line → ℝ))
  have hK : IsCompact K := ((isCompact_closedBall t δ).prod hf.isCompact).image continuous_smul
  have hKW : K ⊆ W := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    exact hAB ⟨(hδA hs).1, hfB hy⟩
  have hsupp : ∀ (g : smooth) (n : ℕ), tsupport (g : Line → ℝ) ⊆ tsupport (f : Line → ℝ) →
      ∀ s ∈ Metric.closedBall t δ, tsupport (s⁻¹ ^ n • dilate s g : Line → ℝ) ⊆ K :=
    fun g n hg s hs => by
      refine (tsupport_smul_subset_right (fun _ => s⁻¹ ^ n) _).trans
        ((tsupport_dilate_subset (hδ1 s hs) g).trans ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(s, y), ⟨hs, hg hy⟩, rfl⟩
  have hsub : ∀ n : ℕ, tsupport (radial f - (n : ℝ) • f : Line → ℝ) ⊆ tsupport (f : Line → ℝ) :=
    fun n => (tsupport_sub _ _).trans (union_subset (tsupport_radial_subset f)
      (tsupport_smul_subset_right (fun _ => (n : ℝ)) _))
  set f' := radial f - (m : ℝ) • f with hf'
  have hd := hasDerivAt_curve hL hK hKW (c := fun s => s⁻¹ ^ m • dilate s f)
    (c' := fun s => s⁻¹ ^ (m + 1) • dilate s f')
    (c'' := fun s => s⁻¹ ^ (m + 1 + 1) • dilate s (radial f' - ((m + 1 : ℕ) : ℝ) • f')) hδ
    (hsupp f m subset_rfl) (hsupp f' (m + 1) (hsub m) t (Metric.mem_closedBall_self hδ.le))
    (fun k y s hs => hasDerivAt_slope_pow_dilate f m k y (hδ1 s hs))
    (fun k y s hs => hasDerivAt_slope_pow_dilate f' (m + 1) k y (hδ1 s hs)) fun k => ?_
  · simpa using hd
  · set g := radial f' - ((m + 1 : ℕ) : ℝ) • f' with hg
    have hgs : tsupport (g : Line → ℝ) ⊆ tsupport (f : Line → ℝ) :=
      ((tsupport_sub _ _).trans (union_subset (tsupport_radial_subset f')
        (tsupport_smul_subset_right (fun _ => ((m + 1 : ℕ) : ℝ)) _))).trans (hsub m)
    obtain ⟨C, hC⟩ := exists_forall_abs_slope_pow_le (U := ⊤) (f := g)
      ⟨hf.isCompact.of_isClosed_subset (isClosed_tsupport _) hgs, subset_univ _⟩ k
    refine ⟨(t / 2)⁻¹ ^ (m + 1 + 1 + k) * C, fun s hs y => ?_⟩
    rw [map_smul, slope_pow_dilate, smul_smul, ← pow_add]
    change |s⁻¹ ^ (m + 1 + 1 + k) * ((slope ^ k) g : Line → ℝ) (s⁻¹ • y)| ≤ _
    have hs0 : 0 < s := (half_pos ht).trans (hδ0 s hs)
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (half_pos ht) (hδ0 s hs).le) _) (hC _) (abs_nonneg _) (by positivity)

/-- The dilations that keep a compact set inside an open subset form an open set. -/
theorem isOpen_setOf_smul_mem {K : Set Line} (hK : IsCompact K) (W : Opens Line) :
    IsOpen {t : ℝ | 0 < t ∧ ∀ y ∈ K, t • y ∈ W} := by
  refine isOpen_Ioi.inter (isOpen_iff_mem_nhds.2 fun t ht => ?_)
  obtain ⟨A, B, hA, -, htA, hKB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    hK (n := (fun p : ℝ × Line => p.1 • p.2) ⁻¹' W) (W.isOpen.preimage continuous_smul)
    (by rintro ⟨_, y⟩ ⟨rfl, hy⟩; exact ht y hy)
  exact Filter.mem_of_superset (hA.mem_nhds (htA rfl)) fun s hs y hy =>
    hAB (show (s, y) ∈ A ×ˢ B from ⟨hs, hKB hy⟩)

/-- **A distribution is smooth on the dilates of a test function.** -/
theorem contDiffOn_dilate (hL : L ∈ distributions W) {K : Set Line} (hK : IsCompact K) {f : smooth}
    (hf : tsupport (f : Line → ℝ) ⊆ K) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun t => t⁻¹ ^ m * L (dilate t f)) {t : ℝ | 0 < t ∧ ∀ y ∈ K, t • y ∈ W} := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing f m with
  | zero =>
    exact contDiffOn_zero.2 fun t ht => (hasDerivAt_dilate hL
      (hK.of_isClosed_subset (isClosed_tsupport _) hf) ht.1 (fun y hy => ht.2 y (hf hy))
        m).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd := fun t (ht : t ∈ {t : ℝ | 0 < t ∧ ∀ y ∈ K, t • y ∈ W}) =>
      hasDerivAt_dilate hL (hK.of_isClosed_subset (isClosed_tsupport _) hf) ht.1
        (fun y hy => ht.2 y (hf hy)) m
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_deriv_of_isOpen (isOpen_setOf_smul_mem hK W)]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (m := m + 1) (((tsupport_sub _ _).trans (union_subset (tsupport_radial_subset f)
      (tsupport_smul_subset_right (fun _ => (m : ℝ)) _))).trans hf)).congr
        fun t ht => (hd t ht).deriv

theorem slope_pow_weight (f : smooth) (m : ℕ) :
    (slope ^ (m + 1)) (weight f) =
      weight ((slope ^ (m + 1)) f) + ((m + 1 : ℕ) : ℝ) • (slope ^ m) f := by
  induction m with
  | zero => simp [slope_weight]
  | succ m ih =>
    have e : slope ((slope ^ m) f) = (slope ^ (m + 1)) f := by rw [pow_succ', Module.End.mul_apply]
    rw [pow_succ', Module.End.mul_apply, ih, map_add, slope_weight, map_smul, e,
      Module.End.mul_apply, Nat.cast_succ (m + 1), add_smul, one_smul, add_assoc,
      add_comm ((slope ^ (m + 1)) f)]

theorem tsupport_weight_subset (f : smooth) :
    tsupport (weight f : Line → ℝ) ⊆ tsupport (f : Line → ℝ) :=
  tsupport_mul_subset_right

/-- The product of a distribution with the coordinate is a distribution. -/
theorem comp_weight_mem_distributions (hL : L ∈ distributions U) :
    L.comp weight ∈ distributions U := fun B hB => by
  obtain ⟨⟨K, hK, hKU, hs⟩, hd⟩ := hB
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn coordinate.continuous.continuousOn
  have hw : ∀ (g : smooth) (C : ℝ), tsupport (g : Line → ℝ) ⊆ K → (∀ y, |(g : Line → ℝ) y| ≤ C) →
      ∀ y, |(weight g : Line → ℝ) y| ≤ |R| * C := fun g C hg hC y => by
    by_cases hy : y ∈ K
    · exact (abs_mul _ _).trans_le (mul_le_mul ((hR y hy).trans (le_abs_self R)) (hC y)
        (abs_nonneg _) (abs_nonneg R))
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hg (tsupport_weight_subset g h)), abs_zero]
      exact mul_nonneg (abs_nonneg R) ((abs_nonneg _).trans (hC y))
  have hsp : ∀ (m : ℕ), ∀ f ∈ B, tsupport ((slope ^ m) f : Line → ℝ) ⊆ K := fun m f hf => by
    induction m with
    | zero => exact hs f hf
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (tsupport_slope_subset _).trans ih
  have hb : IsBounded U (weight '' B) := by
    refine ⟨⟨K, hK, hKU, ?_⟩, fun m => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact (tsupport_weight_subset f).trans (hs f hf)
    · obtain ⟨C, hC⟩ := hd m
      rcases m with _ | m
      · refine ⟨|R| * C, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        exact hw f C (hs f hf) (hC f hf)
      · obtain ⟨C', hC'⟩ := hd m
        refine ⟨|R| * C + (m + 1 : ℕ) * C', ?_⟩
        rintro _ ⟨f, hf, rfl⟩ y
        rw [slope_pow_weight]
        refine (abs_add_le _ _).trans (add_le_add (hw _ C (hsp (m + 1) f hf) (hC f hf) y) ?_)
        exact (abs_mul _ _).trans_le (by
          rw [Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hC' f hf y) (Nat.cast_nonneg _))
  exact (hL _ hb).imp fun C hC f hf => hC _ ⟨f, hf, rfl⟩

/-- The infinitesimal dilation of a distribution is a distribution. -/
theorem comp_radial_mem_distributions (hL : L ∈ distributions U) :
    L.comp radial ∈ distributions U := fun B hB =>
  (comp_slope_mem_distributions (comp_weight_mem_distributions hL) B hB).imp fun C hC f hf => by
    change |L (-weight (slope f))| ≤ C
    rw [map_neg, abs_neg]
    exact hC f hf

/-- A distribution can be dilated. -/
theorem comp_dilate_mem_distributions (hL : L ∈ distributions W) {t : ℝ} (ht : t ≠ 0)
    (h : ∀ y ∈ U, t • y ∈ W) : L.comp (dilate t) ∈ distributions U := fun B hB => by
  obtain ⟨⟨K, hK, hKU, hs⟩, hd⟩ := hB
  have hb : IsBounded W (dilate t '' B) := by
    refine ⟨⟨_, hK.image (continuous_const_smul t), ?_, ?_⟩, fun m => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact h y (hKU hy)
    · rintro _ ⟨f, hf, rfl⟩
      exact (tsupport_dilate_subset ht f).trans (image_mono (hs f hf))
    · obtain ⟨C, hC⟩ := hd m
      refine ⟨|t⁻¹ ^ m| * C, ?_⟩
      rintro _ ⟨f, hf, rfl⟩ y
      rw [slope_pow_dilate]
      exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC f hf _) (abs_nonneg _))
  exact (hL _ hb).imp fun C hC f hf => hC _ ⟨f, hf, rfl⟩

end FurtherNotions.TestFunctions
