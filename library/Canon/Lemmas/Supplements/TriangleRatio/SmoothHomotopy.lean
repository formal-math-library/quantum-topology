/-
Smooth triangles: their decay at the vertices, and smooth homotopies in one class.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Smooth triangles

A map that is smooth on the closed disc, the points of the circle included, is in the coordinates
of the strip at such a point a smooth map of a half disc after an exponential, so it converges
there exponentially fast with all derivatives.  And two smooth triangles of one class are joined
by a path of smooth triangles: off each torus the other two are flat in charts, so homotopies are
smoothed chart by chart.

## Main results

* `Supplements.TriangleRatio.convergesExponentially_of_smooth`: the ends of a smooth triangle.
* `Supplements.TriangleRatio.exists_smooth_disc_homotopy`: smoothing a homotopy of discs.
* `Supplements.TriangleRatio.exists_smooth_triangle_homotopy`: smooth triangles of one class.
-/

open Complex Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology Real

namespace Supplements.TriangleRatio

universe u

/-- A smooth map of a compact convex set that vanishes at the origin, followed by functions with
logarithmic derivative `ℓ`: all derivatives are bounded by the function. -/
theorem exists_norm_iteratedFDerivWithin_comp_le {K : Set ℂ} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) (h0 : (0 : ℂ) ∈ K) {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) {e : ℝ × ℝ → ℂ} {ℓ : ℝ × ℝ →L[ℝ] ℂ}
    (he : ∀ q ∈ S, HasFDerivWithinAt e (e q • ℓ) S q) (hmaps : MapsTo e S K) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ℂ → F}, ContDiffOn ℝ ∞ W K →
      W 0 = 0 → ∃ C, ∀ q ∈ S, ‖iteratedFDerivWithin ℝ n (fun q => W (e q)) S q‖ ≤ C * ‖e q‖ := by
  have hKu := uniqueDiffOn_convex hconv hint
  induction n with
  | zero =>
    intro F _ _ W hW hW0
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hW.continuousOn_fderivWithin hKu (by simp))
    refine ⟨C, fun q hq => ?_⟩
    have h := hconv.norm_image_sub_le_of_norm_fderivWithin_le
      (hW.differentiableOn (by simp)) hC h0 (hmaps hq)
    simpa [hW0] using h
  | succ n ih =>
    intro F _ _ W hW hW0
    obtain ⟨C, hC⟩ := ih (W := fun z => (fderivWithin ℝ W K z).comp (z • ℓ))
      ((hW.fderivWithin hKu (by simp)).clm_comp (contDiff_id.smul contDiff_const).contDiffOn)
      (by rw [zero_smul ℂ ℓ, ContinuousLinearMap.comp_zero])
    refine ⟨C, fun q hq => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hq]
    refine le_of_eq_of_le (congrArg norm (iteratedFDerivWithin_congr (fun p hp => ?_) hq n))
      (hC q hq)
    exact (((hW.differentiableOn (by simp) _ (hmaps hp)).hasFDerivWithinAt.comp p (he p hp)
      hmaps).fderivWithin (hS p hp))

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Decay at a boundary point.**  A map that is smooth on the closed disc converges, in the
coordinates of the strip at a point of the circle, exponentially fast with all derivatives. -/
theorem convergesExponentially_comp_stripMap {U : ℂ → X}
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U (Metric.closedBall 0 1)) {r : ℂ} (hr : ‖r‖ = 1)
    {f : ℝ × ℝ → X} {c : ℂ} {ℓ : ℝ × ℝ →L[ℝ] ℂ}
    (hre : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → (c + ℓ q).re ∈ Icc (0 : ℝ) 1)
    (him : ∀ q, (c + ℓ q).im = q.2)
    (hf : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → f q = U (r * stripMap (c + ℓ q))) :
    ConvergesExponentially 𝓘(ℝ, E) f (U (r * I)) := by
  set x := U (r * I)
  set g : ℂ → ℂ := fun z => r * (-I * (z - I) / (z + I)) with hg
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + I ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith
  have hg0 : g 0 = r * I := by
    simp only [hg, zero_sub, zero_add]
    rw [mul_div_assoc, neg_div, div_self I_ne_zero, mul_neg_one, neg_neg]
  have hgmaps : ∀ z : ℂ, 0 ≤ z.im → g z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, hg]
    simp only [norm_mul, norm_div, norm_neg, norm_I, hr, one_mul]
    rw [div_le_one (norm_pos_iff.2 (hne z hz)), norm_def, norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  have hgs : ∀ z : ℂ, 0 ≤ z.im → ContDiffAt ℝ ∞ g z := fun z hz => by
    have h : ContDiffAt ℂ ∞ (fun z : ℂ => -I * (z - I) / (z + I)) z :=
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div
        (contDiffAt_id.add contDiffAt_const) (hne z hz)
    exact contDiffAt_const.mul (h.restrict_scalars ℝ)
  have hUg : ∀ z : ℂ, 0 ≤ z.im →
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => U (g z)) {z | 0 ≤ z.im} z := fun z hz =>
    (hU (g z) (hgmaps z hz)).comp z (hgs z hz).contDiffWithinAt.contMDiffWithinAt hgmaps
  -- a small half disc goes into the domain of the chart
  obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ > 0, ∀ z : ℂ, ‖z‖ ≤ ρ → 0 ≤ z.im →
      U (g z) ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    have h := (hUg 0 le_rfl).continuousWithinAt.preimage_mem_nhdsWithin
      (t := (extChartAt 𝓘(ℝ, E) x).source) (by rw [hg0]; exact extChartAt_source_mem_nhds x)
    obtain ⟨ρ, hρ, hsub⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall _).mem_iff.1 h
    exact ⟨ρ, hρ, fun z hz hz' => hsub ⟨mem_closedBall_zero_iff.2 hz, hz'⟩⟩
  set K : Set ℂ := Metric.closedBall 0 ρ ∩ {z | 0 ≤ z.im} with hKdef
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_im)
  have hKconv : Convex ℝ K := (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)
  have hKint : (interior K).Nonempty := by
    refine ⟨((ρ / 2 : ℝ) : ℂ) * I, ?_⟩
    rw [hKdef, interior_inter, interior_closedBall _ hρ.ne', interior_setOfPred_le_im]
    refine ⟨?_, by simpa using hρ⟩
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hρ
  set W : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) x (U (g z)) - extChartAt 𝓘(ℝ, E) x x with hW
  have hWs : ContDiffOn ℝ ∞ W K := by
    refine ContDiffOn.sub ?_ contDiffOn_const
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact contMDiffOn_extChartAt.comp (t := (chartAt E x).source)
      (fun z hz => (hUg z hz.2).mono fun w hw => hw.2) fun z hz => by
        rw [← extChartAt_source 𝓘(ℝ, E)]
        exact hρsub z (mem_closedBall_zero_iff.1 hz.1) hz.2
  set e : ℝ × ℝ → ℂ := fun q => cexp (π * I * (c + ℓ q)) with he
  have hes : ∀ q, HasFDerivAt e (e q • (((π : ℂ) * I) • ℓ)) q := fun q =>
    ((ℓ.hasFDerivAt.const_add c).const_mul _).cexp
  have hnorm : ∀ q, ‖e q‖ = Real.exp (-π * q.2) := fun q => by
    rw [he, norm_exp]
    congr 1
    rw [mul_assoc, re_ofReal_mul, I_mul_re, him, mul_neg, neg_mul]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ t ≥ R, Real.exp (-π * t) ≤ ρ := by
    refine ⟨-Real.log ρ / π, fun t ht => ?_⟩
    rw [← Real.le_log_iff_exp_le hρ]
    rw [ge_iff_le, div_le_iff₀ Real.pi_pos] at ht
    linarith
  have hmaps : MapsTo e (halfStrip R) K := fun q hq => by
    refine ⟨mem_closedBall_zero_iff.2 ((hnorm q).trans_le (hR _ hq.2)), ?_⟩
    show 0 ≤ (cexp (π * I * (c + ℓ q))).im
    rw [im_exp_pi_I_mul]
    have h := hre q hq.1
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le h.1) (mul_le_of_le_one_right Real.pi_pos.le h.2))
  have hfe : ∀ q ∈ halfStrip R, f q = U (g (e q)) := fun q hq => hf q hq.1
  have hWe : ∀ q ∈ halfStrip R,
      extChartAt 𝓘(ℝ, E) x (f q) - extChartAt 𝓘(ℝ, E) x x = W (e q) := fun q hq => by
    rw [hfe q hq]
  have heS : ContDiff ℝ ∞ e := (contDiff_const.mul (contDiff_const.add ℓ.contDiff)).cexp
  refine ⟨π, Real.pi_pos, R, fun q hq => ?_, ?_, fun n => ?_⟩
  · rw [hfe q hq]
    exact hρsub _ (mem_closedBall_zero_iff.1 (hmaps hq).1) (hmaps hq).2
  · refine ((hWs.comp heS.contDiffOn hmaps).add
      (contDiffOn_const (c := extChartAt 𝓘(ℝ, E) x x))).congr fun q hq => ?_
    rw [Function.comp_apply, ← hWe q hq, sub_add_cancel]
  · obtain ⟨C, hC⟩ := exists_norm_iteratedFDerivWithin_comp_le hKc hKconv hKint
      ⟨Metric.mem_closedBall_self hρ.le, le_refl (0 : ℝ)⟩
      ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Ici R))
      (fun q _ => (hes q).hasFDerivWithinAt) hmaps n hWs (by simp [hW, hg0, x])
    refine ⟨C, fun q hq => ?_⟩
    rw [iteratedFDerivWithin_congr hWe hq, ← hnorm]
    exact hC q hq

/-- The coordinates of the strip at the upper end of a turned disc. -/
theorem convergesExponentially_cornerForm {U : ℂ → X}
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U (Metric.closedBall 0 1)) {r : ℂ} (hr : ‖r‖ = 1) :
    ConvergesExponentially 𝓘(ℝ, E) (cornerForm r U) (U (r * I)) := by
  have h : ∀ q : ℝ × ℝ, 0 + equivRealProdCLM.symm q = (q.1 : ℂ) + q.2 * I := fun q => by
    rw [zero_add, equivRealProdCLM_symm_apply]
  refine convergesExponentially_comp_stripMap hU hr (c := 0)
    (ℓ := (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (fun q hq => ?_) (fun q => ?_) fun q _ => ?_
  · simpa using hq
  · simp
  · exact congrArg (fun w => U (r * stripMap w)) (h q).symm

/-- The coordinates of the strip at the lower end of a turned disc. -/
theorem convergesExponentially_cornerForm_neg {U : ℂ → X}
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U (Metric.closedBall 0 1)) {r : ℂ} (hr : ‖r‖ = 1) :
    ConvergesExponentially 𝓘(ℝ, E) (fun q => cornerForm r U (q.1, -q.2)) (U (-r * I)) := by
  refine convergesExponentially_comp_stripMap hU (by rwa [norm_neg]) (c := 1)
    (ℓ := -((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))))
    (fun q hq => ?_) (fun q => ?_) fun q hq => ?_
  · simpa [and_comm] using hq
  · simp
  · have hw : (q.1 : ℂ) + (-q.2 : ℝ) * I = equivRealProdCLM.symm (q.1, -q.2) :=
      (equivRealProdCLM_symm_apply (q.1, -q.2)).symm
    have h := StripDisc.stripMap_one_sub (exp_pi_I_mul_add_I_ne_zero
      (w := (q.1 : ℂ) + (-q.2 : ℝ) * I) (by simpa using hq.1) (by simpa using hq.2))
    rw [cornerForm, discChart, ← neg_mul_neg, ← h, hw]
    rfl

/-- **Ends of a smooth triangle.**  A Whitney triangle that is smooth on the closed disc converges
at its three vertices, in the coordinates of the strip, exponentially fast with all derivatives. -/
theorem convergesExponentially_of_smooth {Tα Tβ Tγ : Set X} {x y v : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (Metric.closedBall 0 1)) :
    ConvergesExponentially 𝓘(ℝ, E) (fun q => cornerForm 1 (diskExtension u) (q.1, -q.2)) x ∧
      ConvergesExponentially 𝓘(ℝ, E) (fun q => cornerForm (-I) (diskExtension u) (q.1, -q.2)) y ∧
      ConvergesExponentially 𝓘(ℝ, E) (cornerForm 1 (diskExtension u)) v := by
  have hx : diskExtension u (-1 * I) = x := by
    rw [neg_one_mul, StripDisc.diskExtension_apply (by simp)]
    exact hu.1 _ rfl
  have hy : diskExtension u (-(-I) * I) = y := by
    rw [neg_neg, I_mul_I, StripDisc.diskExtension_apply (by simp)]
    exact hu.2.1 _ rfl
  have hv : diskExtension u (1 * I) = v := by
    rw [one_mul, StripDisc.diskExtension_apply (by simp)]
    exact hu.2.2.1 _ rfl
  exact ⟨hx ▸ convergesExponentially_cornerForm_neg hsm norm_one,
    hy ▸ convergesExponentially_cornerForm_neg hsm (by simp),
    hv ▸ convergesExponentially_cornerForm hsm norm_one⟩

end Ends

section Disc

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type*} [TopologicalSpace X]
  [ChartedSpace V X] {ι : Type*} [Finite ι] {S : ι → Set ℂ} {T : ι → Set X}
  {u₀ u₁ : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **Smoothing a homotopy of discs.**  Two smooth maps of the disc that send closed sets into
sets with convex charts and are homotopic through such maps are so smoothly. -/
theorem exists_smooth_disc_homotopy (hS : ∀ i, IsClosed (S i))
    (hflat : ∀ x : X, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X, x ∈ χ.source ∧
      ∀ i, ∃ L : Set V, Convex ℝ L ∧ ∀ z ∈ χ.source, z ∈ T i ↔ χ z ∈ L)
    (hom : ContinuousMap.HomotopicWith u₀ u₁ fun u =>
      ∀ i, ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ∈ S i → u z ∈ T i)
    (h₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (diskExtension u₀) (Metric.closedBall 0 1))
    (h₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (diskExtension u₁) (Metric.closedBall 0 1)) :
    ∃ H : C(ℝ, C(Metric.closedBall (0 : ℂ) 1, X)), H 0 = u₀ ∧ H 1 = u₁ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, V) ∞ (fun q : ℝ × ℂ => diskExtension (H q.1) q.2)
        (Icc 0 1 ×ˢ Metric.closedBall 0 1) ∧
      ∀ τ i, ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ∈ S i → H τ z ∈ T i := by
  obtain ⟨F⟩ := hom
  set D : Set (ℝ × ℂ) := Icc 0 1 ×ˢ Metric.closedBall 0 1
  set ρ : ℝ → unitInterval := fun τ => ⟨Real.smoothTransition (3 * τ - 1),
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρ0 : ∀ τ < 1 / 3, ρ τ = 0 := fun τ hτ =>
    Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hρ1 : ∀ τ > 2 / 3, ρ τ = 1 := fun τ hτ =>
    Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  have hρc : Continuous ρ := (Real.smoothTransition.continuous.comp (by fun_prop)).subtype_mk _
  set U : ℝ → C(Metric.closedBall (0 : ℂ) 1, X) := fun τ => F.toHomotopy.curry (ρ τ)
  have hU0 : ∀ τ < 1 / 3, U τ = u₀ := fun τ h => ContinuousMap.ext fun z => by
    show F.toHomotopy (ρ τ, z) = _
    rw [hρ0 τ h]
    exact F.toHomotopy.apply_zero z
  have hU1 : ∀ τ > 2 / 3, U τ = u₁ := fun τ h => ContinuousMap.ext fun z => by
    show F.toHomotopy (ρ τ, z) = _
    rw [hρ1 τ h]
    exact F.toHomotopy.apply_one z
  have hUT : ∀ τ i, ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ∈ S i → U τ z ∈ T i :=
    fun τ => F.prop' _
  set f : ℝ × ℂ → X := fun q => diskExtension (U q.1) q.2
  have hfc : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (F.toHomotopy.continuous.comp ((hρc.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun q => q.2.2))).congr fun q => ?_
    exact (StripDisc.diskExtension_apply (u := U (q : ℝ × ℂ).1) q.2.2).symm
  set A : Set (ℝ × ℂ) := {q | q.1 ≤ 0} ∪ {q | 1 ≤ q.1}
  have hAc : IsClosed A := (isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)
  have hev : ∀ u : C(Metric.closedBall (0 : ℂ) 1, X),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (diskExtension u) (Metric.closedBall 0 1) →
      ∀ O : Set ℝ, IsOpen O → (∀ τ ∈ O, U τ = u) → ∀ q₀ : ℝ × ℂ, q₀.1 ∈ O →
      ∀ᶠ q in 𝓝[D] q₀, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, V) ∞ f D q := by
    intro u hu O hO hUu q₀ hq₀
    have hOo : IsOpen {q : ℝ × ℂ | q.1 ∈ O} := hO.preimage continuous_fst
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hq₀), self_mem_nhdsWithin]
      with q hq hqD
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (Prod.snd : ℝ × ℂ → ℂ) := contDiff_snd.contMDiff
    refine ((hu q.2 hqD.2).comp (s := D) q (hs q).contMDiffWithinAt
      fun q' hq' => hq'.2).congr_of_eventuallyEq ?_ (congrArg (diskExtension · q.2) (hUu _ hq))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hq)] with q' hq'
    exact congrArg (diskExtension · q'.2) (hUu _ hq')
  obtain ⟨G, hG, hG1⟩ := exists_smoothingHomotopy (V := V) (S := fun i => Prod.snd ⁻¹' S i) (T := T)
    (isClosed_Icc.prod Metric.isClosed_closedBall) (fun i => (hS i).preimage continuous_snd)
    hAc hflat hfc
    (fun i q hq => by
      show diskExtension (U q.1) q.2 ∈ T i
      rw [StripDisc.diskExtension_apply hq.2.2]
      exact hUT _ i _ hq.1)
    (by
      rintro q ⟨hq | hq, -⟩
      · exact hev u₀ h₀ (Iio (1 / 3)) isOpen_Iio hU0 q
          (show q.1 < 1 / 3 by linarith [show q.1 ≤ 0 from hq])
      · exact hev u₁ h₁ (Ioi (2 / 3)) isOpen_Ioi hU1 q
          (show 2 / 3 < q.1 by linarith [show 1 ≤ q.1 from hq]))
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)) subset_union_right
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGc : Continuous fun q : ℝ × Metric.closedBall (0 : ℂ) 1 =>
      G 1 (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2) :=
    hG1.continuousOn.comp_continuous (((continuous_subtype_val.comp continuous_projIcc).comp
      continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      fun q => ⟨Subtype.coe_prop _, q.2.2⟩
  refine ⟨(⟨_, hGc⟩ : C(ℝ × Metric.closedBall (0 : ℂ) 1, X)).curry, ?_, ?_, ?_, ?_⟩
  · ext z
    show G 1 (projIcc (0 : ℝ) 1 zero_le_one 0, z) = _
    rw [projIcc_of_le_left _ le_rfl]
    refine (hG.fixed 1 hone ⟨Or.inl (le_refl (0 : ℝ)), ⟨le_rfl, zero_le_one⟩, z.2⟩).trans ?_
    show diskExtension (U 0) z = _
    rw [hU0 0 (by norm_num), StripDisc.diskExtension_apply z.2]
  · ext z
    show G 1 (projIcc (0 : ℝ) 1 zero_le_one 1, z) = _
    rw [projIcc_of_right_le _ le_rfl]
    refine (hG.fixed 1 hone ⟨Or.inr (le_refl (1 : ℝ)), hone, z.2⟩).trans ?_
    show diskExtension (U 1) z = _
    rw [hU1 1 (by norm_num), StripDisc.diskExtension_apply z.2]
  · refine hG1.congr fun q hq => ?_
    rw [StripDisc.diskExtension_apply hq.2]
    show G 1 (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2) = _
    rw [projIcc_of_mem _ hq.1]
  · exact fun τ i z hz => hG.mapsTo 1 hone i ⟨hz, Subtype.coe_prop _, z.2⟩

end Disc

section Triangle

variable {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}

/-- The torus of a family of a multi-diagram is closed. -/
theorem isClosed_torus_curve (i : Fin N) : IsClosed (torus (range ∘ D.curve i)) := by
  rw [show torus (range ∘ D.curve i) = range fun σ : Fin D.d → Circle =>
      SymmetricProductSpace.mk fun k => D.curve i k (σ k) from
    Subset.antisymm (fun z hz => exists_param_of_mem_torus hz)
      (range_subset_iff.2 fun σ => ⟨_, fun k => ⟨σ k, rfl⟩, rfl⟩)]
  exact (isClosedEmbedding_torusParam (D.isCurveFamily_curve i)).isClosed_range

/-- Off the torus of a third family there are charts in which those of all three are flat. -/
theorem exists_flatChart_of_notMem (hij : i ≠ j) {z : SymmetricProductSpace D.Surface D.d}
    (hz : z ∉ torus (range ∘ D.curve l)) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞ (SymmetricProductSpace D.Surface D.d),
      z ∈ χ.source ∧ IsFlatIn (torus (range ∘ D.curve i)) χ ∧
        IsFlatIn (torus (range ∘ D.curve j)) χ ∧ IsFlatIn (torus (range ∘ D.curve l)) χ := by
  have hs : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve i k (Circle.exp θ) :=
    fun i k => (D.curve_isSmoothEmbedding i k).contMDiff.comp contMDiff_circleExp
  obtain ⟨χ, hχ, hzχ, hi, hj, -⟩ := hasFlatCharts_tori (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) (hs i) (hs j) z
  have ho := (isClosed_torus_curve D l).isOpen_compl
  have hsub : (χ.restr (torus (range ∘ D.curve l))ᶜ).source ⊆ χ.source := inter_subset_left
  have hflat : ∀ {T}, IsFlatIn T χ → IsFlatIn T (χ.restr (torus (range ∘ D.curve l))ᶜ) := by
    rintro T (h | ⟨L, hL⟩)
    · exact Or.inl (h.mono_right hsub)
    · exact Or.inr ⟨L, fun w hw => hL w (hsub hw)⟩
  refine ⟨_, restr_mem_maximalAtlas _ hχ ho, ?_, hflat hi, hflat hj, Or.inl ?_⟩
  · rw [χ.restr_source' _ ho]
    exact ⟨hzχ, hz⟩
  · rw [χ.restr_source' _ ho]
    exact disjoint_right.2 fun w hw => hw.2

/-- **Homotopies of smooth triangles.**  Two smooth Whitney triangles of one class are joined by a
path of smooth Whitney triangles. -/
theorem exists_smooth_triangle_homotopy (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {u₀ u₁ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u₀)
    (hu₁ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u₁)
    (hψ : (Quot.mk _ ⟨u₀, hu₀⟩ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v) = Quot.mk _ ⟨u₁, hu₁⟩)
    (h₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u₀) (Metric.closedBall 0 1))
    (h₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u₁) (Metric.closedBall 0 1)) :
    ∃ H : ℝ → C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      ContinuousOn H (Icc 0 1) ∧ H 0 = u₀ ∧ H 1 = u₁ ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v (H τ) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (H τ))
          (Metric.closedBall 0 1) := by
  set Tα := torus (range ∘ D.curve i)
  set Tβ := torus (range ∘ D.curve j)
  set Tγ := torus (range ∘ D.curve l)
  have key : ∀ a b : {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
      IsWhitneyTriangle Tα Tβ Tγ x y v w}, Relation.EqvGen (fun a b =>
        ContinuousMap.HomotopicWith a.1 b.1 (IsWhitneyTriangle Tα Tβ Tγ x y v)) a b →
      ContinuousMap.HomotopicWith a.1 b.1 (IsWhitneyTriangle Tα Tβ Tγ x y v) := by
    intro a b h
    induction h with
    | rel _ _ h => exact h
    | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hom := key _ _ (Quot.eq.1 hψ)
  set S : Fin 6 → Set ℂ := ![{-I}, {-1}, {I}, {z | ‖z‖ = 1 ∧ 0 ≤ z.re},
    {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0}, {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im}] with hS
  set T : Fin 6 → Set (SymmetricProductSpace D.Surface D.d) := ![{x}, {y}, {v}, Tα, Tβ, Tγ] with hT
  have hiff : ∀ u, IsWhitneyTriangle Tα Tβ Tγ x y v u ↔
      ∀ i, ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ∈ S i → u z ∈ T i := fun u => by
    simp [Fin.forall_fin_succ, hS, hT, IsWhitneyTriangle]
  have hSc : ∀ i, IsClosed (S i) := by
    have hn : IsClosed {z : ℂ | ‖z‖ = 1} := isClosed_eq continuous_norm continuous_const
    have hre := isClosed_le continuous_re (continuous_const (y := (0 : ℝ)))
    simp only [Fin.forall_fin_succ, hS]
    exact ⟨isClosed_singleton, isClosed_singleton, isClosed_singleton,
      hn.inter (isClosed_le continuous_const continuous_re),
      hn.inter (hre.inter (isClosed_le continuous_im continuous_const)),
      hn.inter (hre.inter (isClosed_le continuous_const continuous_im)), fun i => i.elim0⟩
  have hflat : ∀ z : SymmetricProductSpace D.Surface D.d,
      ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞ (SymmetricProductSpace D.Surface D.d),
        z ∈ χ.source ∧ ∀ i, ∃ L : Set (Fin D.d → ℂ), Convex ℝ L ∧
          ∀ w ∈ χ.source, w ∈ T i ↔ χ w ∈ L := fun z => by
    obtain ⟨χ, hχ, hz, hα, hβ, hγ⟩ : ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞
        (SymmetricProductSpace D.Surface D.d),
        z ∈ χ.source ∧ IsFlatIn Tα χ ∧ IsFlatIn Tβ χ ∧ IsFlatIn Tγ χ := by
      by_cases h : z ∈ Tγ
      · by_cases h' : z ∈ Tα
        · have h'' : z ∉ Tβ := fun h'' => by
            have := D.torus_inter_inter_eq_empty hij hjl hil
            exact (this ▸ ⟨⟨h', h''⟩, h⟩ : z ∈ (∅ : Set _))
          obtain ⟨χ, hχ, hz, h1, h2, h3⟩ := exists_flatChart_of_notMem D hil h''
          exact ⟨χ, hχ, hz, h1, h3, h2⟩
        · obtain ⟨χ, hχ, hz, h1, h2, h3⟩ := exists_flatChart_of_notMem D hjl h'
          exact ⟨χ, hχ, hz, h3, h1, h2⟩
      · exact exists_flatChart_of_notMem D hij h
    have hpoint : ∀ p, ∃ L : Set (Fin D.d → ℂ), Convex ℝ L ∧
        ∀ w ∈ χ.source, w ∈ ({p} : Set _) ↔ χ w ∈ L := fun p =>
      ⟨χ '' ({p} ∩ χ.source), ((subsingleton_singleton.anti inter_subset_left).image _).convex,
        fun w hw => ⟨fun h => ⟨w, ⟨h, hw⟩, rfl⟩, fun ⟨w', hw', he⟩ =>
          χ.injOn hw'.2 hw he ▸ hw'.1⟩⟩
    have hconv : ∀ {T'}, IsFlatIn T' χ → ∃ L : Set (Fin D.d → ℂ), Convex ℝ L ∧
        ∀ w ∈ χ.source, w ∈ T' ↔ χ w ∈ L := by
      rintro T' (h | ⟨L, hL⟩)
      · exact ⟨∅, convex_empty, fun w hw => iff_of_false (disjoint_right.1 h hw) id⟩
      · exact ⟨L, L.convex, hL⟩
    refine ⟨χ, hχ, hz, ?_⟩
    simp only [Fin.forall_fin_succ, hT]
    exact ⟨hpoint x, hpoint y, hpoint v, hconv hα, hconv hβ, hconv hγ, fun i => i.elim0⟩
  obtain ⟨H, hH0, hH1, hHs, hHT⟩ := exists_smooth_disc_homotopy hSc hflat
    (by simpa only [funext fun u => propext (hiff u)] using hom) h₀ h₁
  refine ⟨H, H.continuous.continuousOn, hH0, hH1, fun τ hτ => ⟨(hiff _).2 (hHT τ), ?_⟩⟩
  exact hHs.comp (contMDiffOn_const.prodMk_space contMDiffOn_id) fun z hz => ⟨hτ, hz⟩

end Triangle

end Supplements.TriangleRatio
