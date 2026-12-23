/-
Exponential weights on paths of pairs, and the section spaces in terms of bounded paths.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FieldPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Exponential weights

The exponent `weightExponent a b` is a smooth function of the time which is `a t` before `-1` and
`b t` after `1`.  Multiplication by its exponential moves every pointwise bound on a path of pairs
and on all its derivatives by that exponential.  So the decaying sections and the sections of the
orientations are the paths that become bounded with all derivatives after such a multiplication.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.weightExponent a b`: the exponent.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsBoundedBy.smul_time`: bounds after multiplication.
* `FarTopology.InstantonClosed.Cylinder.mem_sections_iff`: decaying sections.
* `FarTopology.InstantonClosed.Cylinder.mem_orientationSections_iff`: sections of orientations.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- The exponent that is `a t` before `-1` and `b t` after `1`. -/
def weightExponent (a b t : ℝ) : ℝ :=
  a * (t * Real.smoothTransition (-t)) + b * (t * Real.smoothTransition t)

/-- The exponent is smooth. -/
theorem contDiff_weightExponent (a b : ℝ) : ContDiff ℝ ∞ (weightExponent a b) :=
  (contDiff_const.mul (contDiff_id.mul (Real.smoothTransition.contDiff.comp contDiff_neg))).add
    (contDiff_const.mul (contDiff_id.mul Real.smoothTransition.contDiff))

/-- Exponents add with their rates. -/
theorem weightExponent_add (a b a' b' t : ℝ) :
    weightExponent (a + a') (b + b') t = weightExponent a b t + weightExponent a' b' t := by
  simp only [weightExponent]
  ring

/-- Opposite rates give the opposite exponent. -/
theorem weightExponent_neg (a b t : ℝ) : weightExponent (-a) (-b) t = -weightExponent a b t := by
  simp only [weightExponent]
  ring

/-- The exponent at negative times up to a constant. -/
theorem abs_weightExponent_sub_le_of_nonpos {a b t : ℝ} (ht : t ≤ 0) :
    |weightExponent a b t - a * t| ≤ |a| := by
  rw [weightExponent, Real.smoothTransition.zero_of_nonpos ht,
    show a * (t * Real.smoothTransition (-t)) + b * (t * 0) - a * t =
      a * (t * (Real.smoothTransition (-t) - 1)) by ring, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg a) ?_
  rcases le_or_gt t (-1) with h | h
  · simp [Real.smoothTransition.one_of_one_le (le_neg.1 h)]
  · rw [abs_le]
    constructor <;>
      nlinarith [Real.smoothTransition.nonneg (-t), Real.smoothTransition.le_one (-t)]

/-- The exponent at positive times up to a constant. -/
theorem abs_weightExponent_sub_le_of_nonneg {a b t : ℝ} (ht : 0 ≤ t) :
    |weightExponent a b t - b * t| ≤ |b| := by
  have h := abs_weightExponent_sub_le_of_nonpos (a := -b) (b := -a) (neg_nonpos.2 ht)
  rw [abs_neg] at h
  convert h using 2
  simp only [weightExponent, neg_neg]
  ring

/-- Early the exponent is linear. -/
theorem weightExponent_eventuallyEq_atBot (a b : ℝ) :
    ∀ t < -1, weightExponent a b =ᶠ[𝓝 t] fun s => a * s := fun t ht => by
  filter_upwards [Iio_mem_nhds ht] with s hs
  have hs : s < -1 := hs
  rw [weightExponent, Real.smoothTransition.zero_of_nonpos (by linarith : s ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -s)]
  ring

/-- Late the exponent is linear. -/
theorem weightExponent_eventuallyEq_atTop (a b : ℝ) :
    ∀ t, 1 < t → weightExponent a b =ᶠ[𝓝 t] fun s => b * s := fun t ht => by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs : 1 < s := hs
  rw [weightExponent, Real.smoothTransition.zero_of_nonpos (by linarith : -s ≤ 0),
    Real.smoothTransition.one_of_one_le hs.le]
  ring

/-- The rate of the exponent tends to `b`. -/
theorem tendsto_deriv_weightExponent_atTop (a b : ℝ) :
    Tendsto (deriv (weightExponent a b)) atTop (𝓝 b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  rw [(weightExponent_eventuallyEq_atTop a b t ht).deriv_eq, deriv_const_mul_field, deriv_id'',
    mul_one]

/-- The rate of the exponent tends to `a` at `-∞`. -/
theorem tendsto_deriv_weightExponent_atBot (a b : ℝ) :
    Tendsto (deriv (weightExponent a b)) atBot (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (-1)] with t ht
  rw [(weightExponent_eventuallyEq_atBot a b t ht).deriv_eq, deriv_const_mul_field, deriv_id'',
    mul_one]

/-- **All derivatives of a weight are bounded by the weight.** -/
theorem exists_abs_iteratedDeriv_exp_weightExponent_le (a b : ℝ) (i : ℕ) :
    ∃ C : ℝ, ∀ t, |iteratedDeriv i (fun s => Real.exp (weightExponent a b s)) t| ≤
      C * Real.exp (weightExponent a b t) := by
  set φ := fun s => Real.exp (weightExponent a b s) with hφdef
  have hφ : ContDiff ℝ ∞ φ := (contDiff_weightExponent a b).exp
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hφ.continuous_iteratedDeriv i (mod_cast le_top)).div hφ.continuous
      fun s => Real.exp_ne_zero _).continuousOn
  refine ⟨max |K| (max |a ^ i| |b ^ i|), fun t => ?_⟩
  have hlin : ∀ c, weightExponent a b =ᶠ[𝓝 t] (fun s => c * s) →
      |iteratedDeriv i φ t| = |c ^ i| * φ t := fun c h => by
    have h' : φ =ᶠ[𝓝 t] fun s => Real.exp (c * s) := h.mono fun s hs => congrArg Real.exp hs
    rw [h'.iteratedDeriv_eq i, iteratedDeriv_exp_const_mul, abs_mul, Real.abs_exp,
      show φ t = Real.exp (c * t) from h'.eq_of_nhds]
  rcases lt_or_ge t (-1) with ht | ht
  · rw [hlin a (weightExponent_eventuallyEq_atBot a b t ht)]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_pos _).le
  rcases lt_or_ge 1 t with ht' | ht'
  · rw [hlin b (weightExponent_eventuallyEq_atTop a b t ht')]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.exp_pos _).le
  have h := hK t ⟨ht, ht'⟩
  rw [Pi.div_apply, Real.norm_eq_abs, abs_div, Real.abs_exp, div_le_iff₀ (Real.exp_pos _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (le_max_left _ _))
    (Real.exp_pos _).le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {S : Set ℝ} {m m' : ℝ → ℝ} {u v : PairPath M}

/-- The bounds of a derivative in time. -/
theorem IsBoundedBy.timeDeriv (h : IsBoundedBy e S m u) :
    IsBoundedBy e S m (timeDeriv u) := fun j w => by
  simpa [Function.iterate_succ] using h (j + 1) w

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function of the time times a smooth path is smooth. -/
theorem isSmoothPairPath_smul (hu : IsSmoothPairPath u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothPairPath fun t => φ t • u t := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => φ p.1 :=
    hφ.contMDiff.comp contMDiff_fst
  exact ⟨h.smul hu.1, fun a => h.smul (hu.2 a)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of a product with a function of the time. -/
theorem timeDeriv_smul_time (hu : IsSmoothPairPath u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    timeDeriv (fun t => φ t • u t) =
      (fun t => deriv φ t • u t) + fun t => φ t • timeDeriv u t := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact (deriv_fun_smul (hφ.differentiable (by simp)).differentiableAt
      ((contDiff_time hu.1 x).differentiable (by simp)).differentiableAt).trans (add_comm _ _)
  · exact (deriv_fun_smul (hφ.differentiable (by simp)).differentiableAt
      ((contDiff_time (hu.2 a) x).differentiable (by simp)).differentiableAt).trans (add_comm _ _)

/-- **Bounds after multiplication by a function of the time.** -/
theorem IsBoundedBy.smul_time (h : IsBoundedBy e S m u) (hu : IsSmoothPairPath u)
    (hm : ∀ t ∈ S, 0 ≤ m t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hle : ∀ i, ∃ C : ℝ, ∀ t ∈ S, |iteratedDeriv i φ t| * m t ≤ C * m' t) :
    IsBoundedBy e S m' fun t => φ t • u t := by
  intro j
  induction j generalizing u φ with
  | zero =>
    intro w
    obtain ⟨C, hC⟩ := h 0 w
    obtain ⟨D, hD⟩ := hle 0
    refine ⟨|C| * D, fun t ht x => ?_⟩
    simp only [iteratedDeriv_zero] at hD
    have hq : ∀ q : ℝ, q ≤ C * m t → |φ t| * q ≤ |C| * D * m' t := fun q hq => calc
      |φ t| * q ≤ |φ t| * (|C| * m t) := mul_le_mul_of_nonneg_left
          (hq.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hm t ht))) (abs_nonneg _)
      _ = |C| * (|φ t| * m t) := by ring
      _ ≤ |C| * (D * m' t) := mul_le_mul_of_nonneg_left (hD t ht) (abs_nonneg C)
      _ = |C| * D * m' t := by ring
    simp only [Function.iterate_zero, id_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] at hC ⊢
    refine ⟨?_, fun a => ?_⟩
    · rw [e.iteratedDeriv_const_smul w (φ t) (contMDiff_slice hu.1 t), Pi.smul_apply, norm_smul]
      exact hq _ (hC t ht x).1
    · rw [e.iteratedDeriv_const_smul w (φ t) (contMDiff_slice (hu.2 a) t), Pi.smul_apply,
        norm_smul]
      exact hq _ ((hC t ht x).2 a)
  | succ j ih =>
    intro w
    have hu' : IsSmoothPairPath (InstantonFloer.Closed.timeDeriv u) :=
      isSmoothPairPath_iterate_timeDeriv hu 1
    have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
    have h1 := ih h hu hd fun i => by simpa [iteratedDeriv_succ'] using hle (i + 1)
    have h2 := ih h.timeDeriv hu' hφ hle
    have hs1 := isSmoothPairPath_iterate_timeDeriv (isSmoothPairPath_smul hu hd) j
    have hs2 := isSmoothPairPath_iterate_timeDeriv (isSmoothPairPath_smul hu' hφ) j
    obtain ⟨C, hC⟩ := h1 w
    obtain ⟨D, hD⟩ := h2 w
    refine ⟨C + D, fun t ht x => ?_⟩
    simp only [Function.iterate_succ_apply, timeDeriv_smul_time hu hφ,
      iterate_timeDeriv_add (isSmoothPairPath_smul hu hd) (isSmoothPairPath_smul hu' hφ),
      Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul]
    refine ⟨?_, fun a => ?_⟩
    · rw [Pi.add_def, iteratedDeriv_add e w (contMDiff_slice hs1.1 t) (contMDiff_slice hs2.1 t)]
      exact (norm_add_le _ _).trans (add_le_add (hC t ht x).1 (hD t ht x).1)
    · rw [Pi.add_def, iteratedDeriv_add e w (contMDiff_slice (hs1.2 a) t)
        (contMDiff_slice (hs2.2 a) t)]
      exact (norm_add_le _ _).trans (add_le_add ((hC t ht x).2 a) ((hD t ht x).2 a))

/-- **A weight moves the bounds by its exponential.** -/
theorem IsBoundedBy.exp_smul (h : IsBoundedBy e S m u) (hu : IsSmoothPairPath u)
    (hm : ∀ t ∈ S, 0 ≤ m t) (a b : ℝ)
    (hle : ∃ C : ℝ, ∀ t ∈ S, Real.exp (weightExponent a b t) * m t ≤ C * m' t) :
    IsBoundedBy e S m' fun t => Real.exp (weightExponent a b t) • u t := by
  refine h.smul_time hu hm (contDiff_weightExponent a b).exp fun i => ?_
  obtain ⟨C, hC⟩ := hle
  obtain ⟨K, hK⟩ := exists_abs_iteratedDeriv_exp_weightExponent_le a b i
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hK 0)) (Real.exp_pos _)
  refine ⟨K * C, fun t ht => (mul_le_mul_of_nonneg_right (hK t) (hm t ht)).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht) hK0

/-- A bounded path is bounded by `1` at all times, and conversely. -/
theorem isBddPairPath_iff : IsBddPairPath e u ↔ IsSmoothPairPath u ∧
    (∀ t x, ((u t).1 x).re = 0 ∧ ∀ a, ((u t).2 a x).re = 0) ∧
      IsBoundedBy e univ (fun _ => 1) u := by
  refine ⟨fun h => ⟨⟨h.smooth_fst, h.smooth_snd⟩, h.re_eq_zero, fun j w => ?_⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.1, fun j w => ?_⟩⟩
  · obtain ⟨C, hC⟩ := h.exists_bound j w
    exact ⟨C, fun t _ x => by simpa using hC t x⟩
  · obtain ⟨C, hC⟩ := h.2.2 j w
    exact ⟨C, fun t x => by simpa using hC t (mem_univ t) x⟩

/-- Bounds on two halves of the time. -/
theorem IsBoundedBy.union {T : Set ℝ} (hS : IsBoundedBy e S m u) (hT : IsBoundedBy e T m u)
    (hm : ∀ t ∈ S ∪ T, 0 ≤ m t) : IsBoundedBy e (S ∪ T) m u := fun j w => by
  obtain ⟨C, hC⟩ := hS j w
  obtain ⟨D, hD⟩ := hT j w
  refine ⟨max C D, fun t ht x => ?_⟩
  rcases ht with h | h
  · have hle := mul_le_mul_of_nonneg_right (le_max_left C D) (hm t (Or.inl h))
    exact ⟨(hC t h x).1.trans hle, fun a => ((hC t h x).2 a).trans hle⟩
  · have hle := mul_le_mul_of_nonneg_right (le_max_right C D) (hm t (Or.inr h))
    exact ⟨(hD t h x).1.trans hle, fun a => ((hD t h x).2 a).trans hle⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A weight is undone by the opposite one. -/
theorem exp_neg_smul_exp_smul (a b : ℝ) (u : PairPath M) (t : ℝ) :
    Real.exp (weightExponent (-a) (-b) t) • Real.exp (weightExponent a b t) • u t = u t := by
  rw [smul_smul, ← Real.exp_add, weightExponent_neg, neg_add_cancel, Real.exp_zero, one_smul]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A weight keeps the values imaginary and is invertible on them. -/
theorem re_exp_smul_eq_zero_iff (a b : ℝ) (u : PairPath M) :
    (∀ t x, ((Real.exp (weightExponent a b t) • u t).1 x).re = 0 ∧
      ∀ k, ((Real.exp (weightExponent a b t) • u t).2 k x).re = 0) ↔
    ∀ t x, ((u t).1 x).re = 0 ∧ ∀ k, ((u t).2 k x).re = 0 := by
  simp [Real.exp_ne_zero]

/-- Bounded after the weight is bounded by the inverse weight. -/
theorem isBddPairPath_exp_smul_iff (a b : ℝ) :
    IsBddPairPath e (fun t => Real.exp (weightExponent a b t) • u t) ↔ IsSmoothPairPath u ∧
      (∀ t x, ((u t).1 x).re = 0 ∧ ∀ a, ((u t).2 a x).re = 0) ∧
        IsBoundedBy e univ (fun t => Real.exp (-weightExponent a b t)) u := by
  rw [isBddPairPath_iff, re_exp_smul_eq_zero_iff]
  refine ⟨fun ⟨hs, hre, hb⟩ => ?_, fun ⟨hs, hre, hb⟩ => ⟨isSmoothPairPath_smul hs
    (contDiff_weightExponent a b).exp, hre, hb.exp_smul hs (fun t _ => (Real.exp_pos _).le) a b
      ⟨1, fun t _ => by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]⟩⟩⟩
  have h := hb.exp_smul hs (fun t _ => zero_le_one) (-a) (-b)
    (m' := fun t => Real.exp (-weightExponent a b t)) ⟨1, fun t _ => by simp [weightExponent_neg]⟩
  have h' := isSmoothPairPath_smul hs (contDiff_weightExponent (-a) (-b)).exp
  simp only [exp_neg_smul_exp_smul a b u] at h h'
  exact ⟨h', hre, h⟩

/-- **Decaying sections are the paths bounded with a weight.** -/
theorem mem_sections_iff : u ∈ sections e ↔
    ∃ δ > 0, IsBddPairPath e fun t => Real.exp (weightExponent (-δ) δ t) • u t := by
  simp only [isBddPairPath_exp_smul_iff]
  have hexp : ∀ {δ : ℝ}, 0 < δ → ∀ t, δ * |t| - δ ≤ weightExponent (-δ) δ t ∧
      weightExponent (-δ) δ t ≤ δ * |t| + δ := fun {δ} hδ t => by
    rcases le_total t 0 with ht | ht
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := δ) ht)
      rw [abs_of_nonpos ht, abs_neg, abs_of_pos hδ] at *
      constructor <;> linarith
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := δ) ht)
      rw [abs_of_nonneg ht, abs_of_pos hδ] at *
      constructor <;> linarith
  constructor
  · rintro ⟨h1, h2, hre, δ, hδ, hb⟩
    refine ⟨δ, hδ, ⟨h1, h2⟩, hre, fun j w => ?_⟩
    obtain ⟨C, hC⟩ := hb j w
    refine ⟨|C| * Real.exp δ, fun t _ x => ?_⟩
    have hle : C * Real.exp (-δ * |t|) ≤
        |C| * Real.exp δ * Real.exp (-weightExponent (-δ) δ t) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by linarith [(hexp hδ t).2]))
        (Real.exp_pos _).le (abs_nonneg C)
    exact ⟨(hC t trivial x).1.trans hle, fun a => ((hC t trivial x).2 a).trans hle⟩
  · rintro ⟨δ, hδ, ⟨h1, h2⟩, hre, hb⟩
    refine ⟨h1, h2, hre, δ, hδ, fun j w => ?_⟩
    obtain ⟨C, hC⟩ := hb j w
    refine ⟨|C| * Real.exp δ, fun t _ x => ?_⟩
    have hle : C * Real.exp (-weightExponent (-δ) δ t) ≤
        |C| * Real.exp δ * Real.exp (-δ * |t|) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by linarith [(hexp hδ t).1]))
        (Real.exp_pos _).le (abs_nonneg C)
    exact ⟨(hC t trivial x).1.trans hle, fun a => ((hC t trivial x).2 a).trans hle⟩

/-- **The sections of the orientations are bounded with a fixed weight late and with every weight
early.** -/
theorem mem_orientationSections_iff : u ∈ orientationSections e ↔
    ∃ ρ > 0, ∀ η > 0, IsBddPairPath e fun t => Real.exp (weightExponent η ρ t) • u t := by
  simp only [isBddPairPath_exp_smul_iff]
  constructor
  · rintro ⟨h1, h2, hre, ⟨ρ, hρ, hb⟩, hb'⟩
    refine ⟨ρ, hρ, fun η hη => ⟨⟨h1, h2⟩, hre, ?_⟩⟩
    rw [← Iic_union_Ici (a := (0 : ℝ))]
    refine IsBoundedBy.union (fun j w => ?_) (fun j w => ?_) fun t _ => (Real.exp_pos _).le
    · obtain ⟨C, hC⟩ := hb' η hη j w
      refine ⟨|C| * Real.exp η, fun t ht x => ?_⟩
      have hle : C * Real.exp (η * |t|) ≤
          |C| * Real.exp η * Real.exp (-weightExponent η ρ t) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := η) (b := ρ) ht)
        rw [abs_of_nonpos ht, abs_of_pos hη] at *
        linarith
      exact ⟨(hC t ht x).1.trans hle, fun a => ((hC t ht x).2 a).trans hle⟩
    · obtain ⟨C, hC⟩ := hb j w
      refine ⟨|C| * Real.exp ρ, fun t ht x => ?_⟩
      have hle : C * Real.exp (-ρ * |t|) ≤
          |C| * Real.exp ρ * Real.exp (-weightExponent η ρ t) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := η) (b := ρ) ht)
        rw [abs_of_nonneg ht, abs_of_pos hρ] at *
        linarith
      exact ⟨(hC t ht x).1.trans hle, fun a => ((hC t ht x).2 a).trans hle⟩
  · rintro ⟨ρ, hρ, h⟩
    obtain ⟨⟨h1, h2⟩, hre, hb⟩ := h 1 one_pos
    refine ⟨h1, h2, hre, ⟨ρ, hρ, fun j w => ?_⟩, fun η hη j w => ?_⟩
    · obtain ⟨C, hC⟩ := hb j w
      refine ⟨|C| * Real.exp ρ, fun t ht x => ?_⟩
      have hle : C * Real.exp (-weightExponent 1 ρ t) ≤
          |C| * Real.exp ρ * Real.exp (-ρ * |t|) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := 1) (b := ρ) ht)
        rw [abs_of_nonneg ht, abs_of_pos hρ] at *
        linarith
      exact ⟨(hC t trivial x).1.trans hle, fun a => ((hC t trivial x).2 a).trans hle⟩
    · obtain ⟨C, hC⟩ := (h η hη).2.2 j w
      refine ⟨|C| * Real.exp η, fun t ht x => ?_⟩
      have hle : C * Real.exp (-weightExponent η ρ t) ≤
          |C| * Real.exp η * Real.exp (η * |t|) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := η) (b := ρ) ht)
        rw [abs_of_nonpos ht, abs_of_pos hη] at *
        linarith
      exact ⟨(hC t trivial x).1.trans hle, fun a => ((hC t trivial x).2 a).trans hle⟩

/-- A weight with smaller rates than one that bounds keeps the path bounded. -/
theorem isBddPairPath_exp_smul_of_le {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (h : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • u t) :
    IsBddPairPath e fun t => Real.exp (weightExponent a' b' t) • u t := by
  rw [isBddPairPath_exp_smul_iff] at h ⊢
  obtain ⟨hs, hre, hbd⟩ := h
  refine ⟨hs, hre, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hbd j w
  refine ⟨|C| * Real.exp (|a' - a| + |b' - b|), fun t ht x => ?_⟩
  have hle : C * Real.exp (-weightExponent a b t) ≤
      |C| * Real.exp (|a' - a| + |b' - b|) * Real.exp (-weightExponent a' b' t) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    have hsum := weightExponent_add a b (a' - a) (b' - b) t
    simp only [add_sub_cancel] at hsum
    rcases le_total t 0 with h0 | h0
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := a' - a) (b := b' - b) h0)
      nlinarith [abs_nonneg (b' - b)]
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := a' - a) (b := b' - b) h0)
      nlinarith [abs_nonneg (a' - a)]
  exact ⟨(hC t ht x).1.trans hle, fun k => ((hC t ht x).2 k).trans hle⟩

end FarTopology.InstantonClosed.Cylinder

end
