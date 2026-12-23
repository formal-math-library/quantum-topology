import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Increasing interpolation with compact support

Finitely many points of the line are carried to finitely many points in the same order by a smooth
map with positive derivative that is the identity outside a compact interval.

## Main results

* `Canon.exists_deriv_pos_interpolation`
* `Canon.exists_deriv_pos_interpolation_above`, `Canon.exists_deriv_pos_interpolation_below`
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

namespace Canon

/-- Above a given point any two points are interchangeable by an increasing map that fixes
everything up to that point and everything far above. -/
theorem exists_deriv_pos_move_above {l y v : ℝ} (hy : l < y) (hv : l < v) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ≤ l, g t = t) ∧ g y = v ∧
      ∃ R, ∀ t, R ≤ t → g t = t := by
  set A := v - y with hA
  set r := (max (-A) 0 + (y - l)) / 4 with hr
  have hA' : max (-A) 0 < y - l := max_lt (by linarith) (by linarith)
  have hr0 : 0 < r := by positivity [le_max_right (-A) 0]
  let φ : ContDiffBump ((l + y) / 2) := ⟨r, (y - l) / 2, hr0, by linarith⟩
  let χ : ContDiffBump (y + (|A| + 2)) :=
    ⟨|A| + 1, |A| + 2, by positivity, by linarith⟩
  set h : ℝ → ℝ := fun t => A * (φ.normed volume t - χ.normed volume t) with hh
  have hhc : ContDiff ℝ ∞ h := contDiff_const.mul (φ.contDiff_normed.sub χ.contDiff_normed)
  have hint : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ p q, IntervalIntegrable f volume p q :=
    fun hf p q => hf.continuous.intervalIntegrable p q
  have hsφ : support (φ.normed volume) = Ioo l y := by
    rw [φ.support_normed_eq, Real.ball_eq_Ioo]
    exact congrArg₂ Ioo (by ring) (by ring)
  have hsχ : support (χ.normed volume) = Ioo y (y + 2 * (|A| + 2)) := by
    rw [χ.support_normed_eq, Real.ball_eq_Ioo]
    exact congrArg₂ Ioo (by ring) (by ring)
  have hpos : ∀ t, 0 < 1 + h t := fun t => by
    have hφn := φ.nonneg_normed (μ := volume) t
    have hχn := χ.nonneg_normed (μ := volume) t
    have hφl := φ.normed_le_div_measure_closedBall_rIn volume t
    have hχl := χ.normed_le_div_measure_closedBall_rIn volume t
    rw [Real.volume_real_closedBall (φ.rIn_pos.le)] at hφl
    rw [Real.volume_real_closedBall (χ.rIn_pos.le)] at hχl
    replace hφl : φ.normed volume t * (2 * r) ≤ 1 := (le_div_iff₀ (by positivity)).1 hφl
    replace hχl : χ.normed volume t * (2 * (|A| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hχl
    show 0 < 1 + A * (φ.normed volume t - χ.normed volume t)
    rcases le_total 0 A with hA0 | hA0
    · nlinarith [mul_nonneg hA0 hφn, mul_le_mul_of_nonneg_right (le_abs_self A) hχn]
    · rw [max_eq_left (by linarith)] at hr hA'
      rcases hφn.eq_or_lt with h0 | h0
      · nlinarith [mul_nonneg (neg_nonneg.2 hA0) hχn]
      · nlinarith [mul_nonneg (neg_nonneg.2 hA0) hχn,
          mul_lt_mul_of_pos_left (show -A < 2 * r by linarith) h0]
  set g : ℝ → ℝ := fun t => t + ∫ s in l..t, h s
  have hd : ∀ t, HasDerivAt g (1 + h t) t := fun t =>
    (hasDerivAt_id' t).fun_add (intervalIntegral.integral_hasDerivAt_right (hint hhc _ _)
      (hhc.continuous.stronglyMeasurableAtFilter _ _) hhc.continuous.continuousAt)
  have hderiv : deriv g = fun t => 1 + h t := funext fun t => (hd t).deriv
  have hsplit : ∀ t, ∫ s in l..t, h s =
      A * ((∫ s in l..t, φ.normed volume s) - ∫ s in l..t, χ.normed volume s) := fun t => by
    rw [← intervalIntegral.integral_sub (hint φ.contDiff_normed _ _) (hint χ.contDiff_normed _ _),
      ← intervalIntegral.integral_const_mul]
  have hone : ∀ t, y ≤ t → ∫ s in l..t, φ.normed volume s = 1 := fun t ht => by
    rw [intervalIntegral.integral_eq_integral_of_support_subset, φ.integral_normed]
    exact hsφ ▸ fun s hs => ⟨hs.1, hs.2.le.trans ht⟩
  refine ⟨g, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt,
    hderiv ▸ contDiff_const.add hhc⟩, fun t => by rw [hderiv]; exact hpos t, fun t ht => ?_, ?_,
    ⟨y + 2 * (|A| + 2), fun t ht => ?_⟩⟩
  · show t + ∫ s in l..t, h s = t
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    rw [uIcc_of_ge ht] at hs
    have h1 : φ.normed volume s = 0 := notMem_support.1 (by
      rw [hsφ]; exact fun h => h.1.not_ge hs.2)
    have h2 : χ.normed volume s = 0 := notMem_support.1 (by
      rw [hsχ]; exact fun h => h.1.not_ge (hs.2.trans hy.le))
    simp [hh, h1, h2]
  · show y + ∫ s in l..y, h s = v
    rw [hsplit, hone y le_rfl, intervalIntegral.integral_congr (f := χ.normed volume)
      (g := fun _ => (0 : ℝ)) fun s hs => notMem_support.1 (by
        rw [hsχ]; rw [uIcc_of_le hy.le] at hs; exact fun h => h.1.not_ge hs.2)]
    simp [hA]
  · show t + ∫ s in l..t, h s = t
    rw [hsplit, hone t (by linarith [abs_nonneg A]),
      intervalIntegral.integral_eq_integral_of_support_subset, χ.integral_normed]
    · simp
    exact hsχ ▸ fun s hs => ⟨hy.trans hs.1, hs.2.le.trans ht⟩

/-- Finitely many points above `l` are carried to points above `l` in the same order by a smooth
map with positive derivative that fixes everything up to `l` and everything far above. -/
theorem exists_deriv_pos_interpolation_above {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {l : ℝ}
    (hx : ∀ i ∈ s, l < x i) (hy : ∀ i ∈ s, l < y i)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i < x j → y i < y j)
    (h' : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ≤ l, f t = t) ∧
      (∃ R, ∀ t, R ≤ t → f t = t) ∧ ∀ i ∈ s, f (x i) = y i := by
  classical
  induction s using Finset.induction_on_max_value x with
  | empty =>
    exact ⟨id, contDiff_id, fun t => by simp, fun _ _ => rfl, ⟨0, fun _ _ => rfl⟩, by simp⟩
  | insert a s _ hmax ih =>
    have hs : ∀ i ∈ s, i ∈ insert a s := fun i => Finset.mem_insert_of_mem
    have ha : a ∈ insert a s := Finset.mem_insert_self a s
    obtain ⟨f, hf, hfd, hfl, ⟨R, hR⟩, hfx⟩ := ih (fun i hi => hx i (hs i hi))
      (fun i hi => hy i (hs i hi)) (fun i hi j hj => h i (hs i hi) j (hs j hj))
      fun i hi j hj => h' i (hs i hi) j (hs j hj)
    by_cases hex : ∃ j ∈ s, x j = x a
    · obtain ⟨j, hj, hja⟩ := hex
      refine ⟨f, hf, hfd, hfl, ⟨R, hR⟩, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hja, hfx j hj]
        exact h' j (hs j hj) i ha hja
      · exact hfx i hi
    push Not at hex
    have hm : StrictMono f := _root_.strictMono_of_deriv_pos hfd
    have hlt : ∀ j ∈ s, y j < min (f (x a)) (y a) := fun j hj => by
      have hx' : x j < x a := lt_of_le_of_ne (hmax j hj) (hex j hj)
      exact lt_min (hfx j hj ▸ hm hx') (h j (hs j hj) a ha hx')
    have hl₀ : l < min (f (x a)) (y a) :=
      lt_min (by simpa [hfl l le_rfl] using hm (hx a ha)) (hy a ha)
    obtain ⟨l', hl', hl'₀, hls⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds hl₀)).and
        ((s.eventually_all).2 fun j hj =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds (hlt j hj))))).exists
      (f := 𝓝[<] min (f (x a)) (y a))
    obtain ⟨hl₁, hl₂⟩ := lt_min_iff.1 (mem_Iio.1 hl')
    obtain ⟨g, hg, hgd, hgl, hga, R', hgR⟩ := exists_deriv_pos_move_above hl₁ hl₂
    refine ⟨g ∘ f, hg.comp hf, fun t => ?_, fun t ht => ?_,
      ⟨max R R', fun t ht => ?_⟩, fun i hi => ?_⟩
    · rw [deriv_comp t (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
      exact mul_pos (hgd _) (hfd _)
    · rw [comp_apply, hfl t ht, hgl t (ht.trans hl'₀)]
    · rw [comp_apply, hR t (le_of_max_le_left ht), hgR t (le_of_max_le_right ht)]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hga
      · rw [comp_apply, hfx i hi]
        exact hgl _ (hls i hi)

/-- Finitely many points of the line are carried to points in the same order by a smooth map with
positive derivative that is the identity outside a compact interval. -/
theorem exists_deriv_pos_interpolation {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i < x j → y i < y j)
    (h' : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∃ R, ∀ t, R ≤ |t| → f t = t) ∧ ∀ i ∈ s, f (x i) = y i := by
  obtain ⟨l, hl⟩ := ((s.eventually_all).2 fun i _ =>
    (eventually_lt_atBot (x i)).and (eventually_lt_atBot (y i))).exists (f := atBot)
  obtain ⟨f, hf, hfd, hfl, ⟨R, hR⟩, hfx⟩ := exists_deriv_pos_interpolation_above s x y
    (fun i hi => (hl i hi).1) (fun i hi => (hl i hi).2) h h'
  refine ⟨f, hf, hfd, ⟨max R (-l), fun t ht => ?_⟩, hfx⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 ht
  rcases le_total 0 t with h0 | h0
  · exact hR t (by rwa [abs_of_nonneg h0] at h₁)
  · exact hfl t (by rw [abs_of_nonpos h0] at h₂; linarith)

/-- Finitely many points below `l` are carried to points below `l` in the same order by a smooth
increasing bijection with positive derivative that fixes everything from `l` on. -/
theorem exists_deriv_pos_interpolation_below {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {l : ℝ}
    (hx : ∀ i ∈ s, x i < l) (hy : ∀ i ∈ s, y i < l)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i < x j → y i < y j)
    (h' : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ Surjective g ∧
      (∀ t, l ≤ t → g t = t) ∧ ∀ i ∈ s, g (x i) = y i := by
  obtain ⟨f, hf, hfd, hfl, ⟨R, hR⟩, hfx⟩ := exists_deriv_pos_interpolation_above s
    (fun i => -x i) (fun i => -y i) (l := -l) (fun i hi => neg_lt_neg (hx i hi))
    (fun i hi => neg_lt_neg (hy i hi))
    (fun i hi j hj hij => neg_lt_neg (h j hj i hi (neg_lt_neg_iff.1 hij)))
    fun i hi j hj hij => by rw [h' i hi j hj (neg_injective hij)]
  have hs : Surjective f := hf.continuous.surjective
    (tendsto_id.congr' ((eventually_ge_atTop R).mono fun t ht => (hR t ht).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-l)).mono fun t ht => (hfl t ht).symm))
  refine ⟨fun t => -f (-t), (hf.comp contDiff_neg).neg, fun t => ?_, fun u => ?_, fun t ht => ?_,
    fun i hi => ?_⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hfd _
  · obtain ⟨t, ht⟩ := hs (-u)
    exact ⟨-t, by simp [ht]⟩
  · simp [hfl (-t) (neg_le_neg ht)]
  · simp [hfx i hi]

end Canon

end
