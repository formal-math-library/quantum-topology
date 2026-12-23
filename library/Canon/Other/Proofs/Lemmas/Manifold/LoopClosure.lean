import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An immersed line with straight ends closes to an immersed loop

An injective immersion of the line into a manifold whose two ends are, in one chart, the opposite
rays `(a / u) • v` towards the centre closes up through the centre to a smoothly immersed loop
without further double points.

## Main results

* `exists_loop_of_line`: the loop.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- A parameter of the line on the unit interval, inverse to a linear one at either end. -/
private def lineParam (a b θ : ℝ) : ℝ :=
  smoothTransition (3 * θ - 1) * (a / (1 - θ)) + (1 - smoothTransition (3 * θ - 1)) * (-b / θ)

private theorem lineParam_of_le {a b θ : ℝ} (h : θ ≤ 1 / 3) : lineParam a b θ = -b / θ := by
  simp [lineParam, smoothTransition.zero_of_nonpos (show 3 * θ - 1 ≤ 0 by linarith)]

private theorem lineParam_of_ge {a b θ : ℝ} (h : 2 / 3 ≤ θ) : lineParam a b θ = a / (1 - θ) := by
  simp [lineParam, smoothTransition.one_of_one_le (show 1 ≤ 3 * θ - 1 by linarith)]

private theorem exists_hasDerivAt_lineParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {θ : ℝ}
    (h : θ ∈ Ioo (0 : ℝ) 1) : ∃ d, 0 < d ∧ HasDerivAt (lineParam a b) d θ := by
  have h1 : (1 : ℝ) - θ ≠ 0 := (sub_pos.2 h.2).ne'
  have hA : HasDerivAt (fun θ => a / (1 - θ)) (a / (1 - θ) ^ 2) θ := by
    exact ((hasDerivAt_const θ a).fun_div ((hasDerivAt_id' θ).const_sub 1) h1).congr_deriv (by simp)
  have hB : HasDerivAt (fun θ => -b / θ) (b / θ ^ 2) θ := by
    exact ((hasDerivAt_const θ (-b)).fun_div (hasDerivAt_id' θ) h.1.ne').congr_deriv (by simp)
  have hmono : Monotone fun θ : ℝ => smoothTransition (3 * θ - 1) := fun x y hxy =>
    smoothTransition.monotone (by linarith)
  set β := smoothTransition (3 * θ - 1)
  set β' := deriv (fun θ : ℝ => smoothTransition (3 * θ - 1)) θ
  have hβ : HasDerivAt (fun θ : ℝ => smoothTransition (3 * θ - 1)) β' θ :=
    (((smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).differentiable (by simp) θ).hasDerivAt
  refine ⟨β' * (a / (1 - θ)) + β * (a / (1 - θ) ^ 2) +
    (-β' * (-b / θ) + (1 - β) * (b / θ ^ 2)), ?_, (hβ.mul hA).add ((hβ.const_sub 1).mul hB)⟩
  have hp : (0 : ℝ) < 1 - θ := sub_pos.2 h.2
  have h0 : (0 : ℝ) ≤ β' := hmono.deriv_nonneg
  have hq : 0 ≤ β' * (a / (1 - θ)) + -β' * (-b / θ) := by
    rw [neg_mul, ← mul_neg, ← mul_add, neg_div, neg_neg]
    exact mul_nonneg h0 (add_pos (div_pos ha hp) (div_pos hb h.1)).le
  have hA' : 0 < a / (1 - θ) ^ 2 := by positivity
  have hB' : 0 < b / θ ^ 2 := div_pos hb (pow_pos h.1 2)
  rcases (smoothTransition.nonneg (3 * θ - 1)).eq_or_lt with e | e
  · have hβ0 : β = 0 := e.symm
    rw [hβ0] at *
    linarith
  · nlinarith [mul_pos e hA',
      mul_nonneg (sub_nonneg.2 (smoothTransition.le_one (3 * θ - 1))) hB'.le]

private theorem contDiffAt_lineParam {a b θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (lineParam a b) θ := by
  have hβ : ContDiffAt ℝ ∞ (fun θ : ℝ => smoothTransition (3 * θ - 1)) θ :=
    (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
  exact (hβ.mul (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (sub_pos.2 h.2).ne')).add
    ((contDiffAt_const.sub hβ).mul (contDiffAt_const.div contDiffAt_id h.1.ne'))

private theorem exists_lineParam_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, lineParam a b θ = u := by
  set x := min (1 / 3) (b / (|u| + 1))
  set y := min (1 / 3) (a / (|u| + 1))
  have hx : 0 < x := lt_min (by norm_num) (div_pos hb (by positivity))
  have hy : 0 < y := lt_min (by norm_num) (div_pos ha (by positivity))
  have hsub : Icc x (1 - y) ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hx.trans_le hz.1, by linarith [hz.2]⟩
  have hxy : x ≤ 1 - y := by
    linarith [min_le_left (1 / 3) (b / (|u| + 1)), min_le_left (1 / 3) (a / (|u| + 1))]
  have hl : lineParam a b x ≤ u := by
    rw [lineParam_of_le (min_le_left _ _), div_le_iff₀ hx]
    have h1 : (|u| + 1) * x ≤ b := by
      rw [← le_div_iff₀' (by positivity : (0 : ℝ) < |u| + 1)]; exact min_le_right _ _
    nlinarith [neg_abs_le u]
  have hr : u ≤ lineParam a b (1 - y) := by
    rw [lineParam_of_ge (by linarith [min_le_left (1 / 3) (a / (|u| + 1))]), sub_sub_cancel,
      le_div_iff₀ hy]
    have h1 : (|u| + 1) * y ≤ a := by
      rw [← le_div_iff₀' (by positivity : (0 : ℝ) < |u| + 1)]; exact min_le_right _ _
    nlinarith [le_abs_self u]
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc hxy
    (fun z hz => (contDiffAt_lineParam (hsub hz)).continuousAt.continuousWithinAt) ⟨hl, hr⟩
  exact ⟨θ, hsub hθ, he⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {κ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- An injective immersed line missing `P` whose ends are, in a chart centred at `P`, the rays
`(a / u) • v` and `(b / u) • v` for large positive and negative `u` closes up at `P` to an
injectively immersed loop with the velocity of `-v` there. -/
theorem exists_loop_of_line (hκ : κ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {P : M}
    (hP : P ∈ κ.source) (hP0 : κ P = 0) {L : ℝ → M} (hL : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ L)
    (hLinj : Injective L) (hLd : ∀ s, differential 𝓘(ℝ) (𝓡 n) L s 1 ≠ 0) (hLP : P ∉ range L)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) {a b U : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hU : 0 < U) (hpos : ∀ u, U ≤ u → L u = κ.symm ((a / u) • v))
    (hneg : ∀ u, u ≤ -U → L u = κ.symm ((b / u) • v)) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ ∧ Periodic γ 1 ∧ γ 0 = P ∧
      (∀ t, differential 𝓘(ℝ) (𝓡 n) γ t 1 ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ range γ = insert P (range L) ∧
      differential 𝓘(ℝ) (𝓡 n) γ 0 1 = differential (𝓡 n) (𝓡 n) κ.symm 0 (-v) := by
  classical
  set S := lineParam a b
  set γ : ℝ → M := fun t => if Int.fract t = 0 then P else L (S (Int.fract t))
  have hκP : κ.symm 0 = P := by rw [← hP0, κ.left_inv hP]
  have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ κ.target := hP0 ▸ κ.map_source hP
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (((continuous_id.neg.smul continuous_const).tendsto'
    (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n)) (by simp)).eventually
      (κ.open_target.eventually_mem h0t) : ∀ᶠ τ in 𝓝 (0 : ℝ), (-τ) • v ∈ κ.target)
  set δ := min (min r (1 / 3)) (min (a / U) (b / U))
  have hδ : 0 < δ := lt_min (lt_min hr (by norm_num)) (lt_min (div_pos ha hU) (div_pos hb hU))
  have hδ3 : δ ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hfract : ∀ {t : ℝ} {k : ℤ}, t ∈ Ico (k : ℝ) (k + 1) → Int.fract t = t - k := fun {t k} h =>
    Int.fract_eq_iff.2 ⟨sub_nonneg.2 h.1, by linarith [h.2], k, by ring⟩
  -- near an integer the loop is straight in the chart
  have hzero : ∀ (k : ℤ) (t : ℝ), |t - k| < δ →
      (-(t - k)) • v ∈ κ.target ∧ γ t = κ.symm ((-(t - k)) • v) := fun k t ht => by
    refine ⟨hrt (mem_ball_zero_iff.2 (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))), ?_⟩
    obtain ⟨hl, hu⟩ := abs_lt.1 ht
    rcases lt_trichotomy t k with h | rfl | h
    · have hf : Int.fract t = t - k + 1 := by
        rw [hfract (k := k - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩]
        push_cast; ring
      have hne : Int.fract t ≠ 0 := by rw [hf]; linarith
      have hk : 0 < (k : ℝ) - t := sub_pos.2 h
      simp only [γ, if_neg hne, S, hf]
      rw [lineParam_of_ge (by linarith), show 1 - (t - k + 1) = (k : ℝ) - t by ring, hpos]
      · congr 2
        field_simp
        ring
      · rw [le_div_iff₀ hk, ← le_div_iff₀' hU]
        linarith [((min_le_right _ _).trans (min_le_left _ _) : δ ≤ a / U)]
    · simp [γ, hκP]
    · have hf : Int.fract t = t - k := hfract ⟨h.le, by linarith⟩
      have hk : 0 < t - k := sub_pos.2 h
      simp only [γ, if_neg (hf ▸ hk.ne'), S, hf]
      rw [lineParam_of_le (by linarith), hneg]
      · congr 2
        field_simp
      · rw [div_le_iff₀ hk, neg_mul, neg_le_neg_iff, ← le_div_iff₀' hU]
        linarith [((min_le_right _ _).trans (min_le_right _ _) : δ ≤ b / U)]
  -- elsewhere it runs along the line
  have hline : ∀ (k : ℤ) (t : ℝ), t ∈ Ioo (k : ℝ) (k + 1) → γ t = L (S (t - k)) := fun k t ht => by
    have hf := hfract ⟨ht.1.le, ht.2⟩
    simp only [γ, if_neg (hf ▸ (sub_pos.2 ht.1).ne'), hf]
  have hdiff : ∀ t, ContMDiffAt 𝓘(ℝ) (𝓡 n) ∞ γ t ∧ differential 𝓘(ℝ) (𝓡 n) γ t 1 ≠ 0 ∧
      (t = 0 → differential 𝓘(ℝ) (𝓡 n) γ t 1 = differential (𝓡 n) (𝓡 n) κ.symm 0 (-v)) := by
    intro t
    by_cases hk : ∃ k : ℤ, t = k
    · obtain ⟨k, rfl⟩ := hk
      have hev : γ =ᶠ[𝓝 (k : ℝ)] κ.symm ∘ fun t => (-(t - k)) • v := by
        filter_upwards [Metric.ball_mem_nhds (k : ℝ) hδ] with t ht
        exact (hzero k t (by rwa [Metric.mem_ball, Real.dist_eq] at ht)).2
      have hl0 : (-((k : ℝ) - k)) • v = 0 := by simp
      have hat : ContMDiffAt (𝓡 n) (𝓡 n) ∞ κ.symm ((-((k : ℝ) - k)) • v) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hκ).contMDiffAt
          (κ.open_target.mem_nhds (hl0 ▸ h0t))
      have hlin : HasMFDerivAt 𝓘(ℝ) (𝓡 n) (fun t : ℝ => (-(t - k)) • v) (k : ℝ)
          (ContinuousLinearMap.toSpanSingleton ℝ (-v)) :=
        ((((hasDerivAt_id (k : ℝ)).sub_const (k : ℝ)).neg.smul_const v).congr_deriv
          (by simp)).hasFDerivAt.hasMFDerivAt
      have hd : differential 𝓘(ℝ) (𝓡 n) γ (k : ℝ) 1 =
          differential (𝓡 n) (𝓡 n) κ.symm 0 (-v) := by
        have h := (hat.mdifferentiableAt (by simp)).hasMFDerivAt.comp (k : ℝ) hlin
        unfold differential
        rw [hev.mfderiv_eq, h.mfderiv]
        change differential (𝓡 n) (𝓡 n) κ.symm ((-((k : ℝ) - k)) • v)
          (ContinuousLinearMap.toSpanSingleton ℝ (-v) (1 : ℝ)) = _
        rw [hl0, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rfl
      refine ⟨(hat.comp (k : ℝ) (((contDiff_id.sub contDiff_const).neg.smul
        contDiff_const).contMDiff.contMDiffAt)).congr_of_eventuallyEq hev, ?_, fun _ => hd⟩
      rw [hd]
      exact (map_ne_zero_iff _ (bijective_differential
        (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hκ h0t) (by simp)).1).2 (neg_ne_zero.2 hv)
    · have ht : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
        ⟨(Int.floor_le t).lt_of_ne fun e => hk ⟨_, e.symm⟩, Int.lt_floor_add_one t⟩
      have hev : γ =ᶠ[𝓝 t] L ∘ fun τ => S (τ - ⌊t⌋) :=
        eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun z hz => hline _ z hz
      have hθ : t - ⌊t⌋ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.1, by linarith [ht.2]⟩
      obtain ⟨d, hd, hS⟩ := exists_hasDerivAt_lineParam ha hb hθ
      have hSt : ContDiffAt ℝ ∞ (fun τ => S (τ - ⌊t⌋)) t :=
        (contDiffAt_lineParam hθ).comp t (f := fun τ => τ - (⌊t⌋ : ℝ))
          (contDiffAt_id.sub contDiffAt_const)
      refine ⟨(hL.contMDiffAt.comp t hSt.contMDiffAt).congr_of_eventuallyEq hev, ?_,
        fun e => absurd ⟨0, by simpa using e⟩ hk⟩
      have h := (hL.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        ((hS.comp_sub_const t (⌊t⌋ : ℝ)).hasFDerivAt.hasMFDerivAt)
      unfold differential
      rw [hev.mfderiv_eq, h.mfderiv]
      change differential 𝓘(ℝ) (𝓡 n) L (S (t - ⌊t⌋))
        (ContinuousLinearMap.toSpanSingleton ℝ d (1 : ℝ)) ≠ 0
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, ← mul_one d,
        show d * (1 : ℝ) = d • (1 : ℝ) from rfl]
      intro h0
      exact hLd _ ((smul_eq_zero.1 ((map_smul _ d (1 : ℝ)).symm.trans h0)).resolve_left hd.ne')
  have hper : Periodic γ 1 := fun t => by simp [γ]
  have hγ0 : γ 0 = P := by simp [γ]
  have hne : ∀ {t : ℝ}, Int.fract t ≠ 0 → γ t = L (S (Int.fract t)) := fun h => if_neg h
  have hmono : StrictMonoOn S (Ioo (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun z hz => (contDiffAt_lineParam hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ioo] at hz
    obtain ⟨d, hd, hS⟩ := exists_hasDerivAt_lineParam ha hb hz
    rwa [hS.deriv]
  refine ⟨γ, fun t => (hdiff t).1, hper, hγ0, fun t => (hdiff t).2.1, fun s t h => ?_,
    Subset.antisymm ?_ (insert_subset ⟨0, hγ0⟩ ?_), (hdiff 0).2.2 rfl⟩
  · have hint : ∀ {z : ℝ}, Int.fract z ≠ 0 → Int.fract z ∈ Ioo (0 : ℝ) 1 := fun h =>
      ⟨(Int.fract_nonneg _).lt_of_ne' h, Int.fract_lt_one _⟩
    have heq : Int.fract s = Int.fract t := by
      by_cases hs : Int.fract s = 0 <;> by_cases ht : Int.fract t = 0
      · rw [hs, ht]
      · exact absurd ⟨_, ((if_pos hs).symm.trans (h.trans (hne ht))).symm⟩ hLP
      · exact absurd ⟨_, (hne hs).symm.trans (h.trans (if_pos ht))⟩ hLP
      · exact hmono.injOn (hint hs) (hint ht) (hLinj ((hne hs).symm.trans (h.trans (hne ht))))
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 heq.symm
    exact ⟨z, by linarith⟩
  · rintro _ ⟨t, rfl⟩
    by_cases ht : Int.fract t = 0
    · exact Or.inl (if_pos ht)
    · exact Or.inr ⟨_, (hne ht).symm⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨θ, hθ, hθu⟩ := exists_lineParam_eq ha hb u
    exact ⟨θ, by rw [hline 0 θ (by simpa using hθ)]; simp [S, hθu]⟩

end Canon
