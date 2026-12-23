/-
The perturbations of a stretched manifold and the positive chamber.
-/
import Canon.Lemmas.SeibergWitten.Chambers.PairingCriterion
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndProfile
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.Volume
import Canon.Lemmas.SeibergWitten.Generic.Perturbations
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.Reduction.Main

/-!
# The perturbation `⋆θ` on a stretched manifold

Let `η` be a closed two-form which on the collar is `⋆θ`, for a co-closed one-form `θ` of the
cross section: the components `θ` may turn along the torus, as the frame does.  For a profile `ρ`
the stretched perturbation is `⋆θ` on the stretched collar and `η` elsewhere.  It is closed, and
its pairings with maps to the circle have a combination which grows at least linearly in the length
of the neck when that of their angular forms pairs with `θ` by at least a positive constant.  So
long necks take it off the wall for every field without zeros, and for first Betti number one into
the positive chamber of a class on which the combination is positive.

## Main definitions and results

* `SeibergWitten.Cylinder.stretchedForm`: the perturbation.
* `SeibergWitten.Cylinder.IsCollar.stretchedForm_apply_stretchFrame`: its components.
* `SeibergWitten.Cylinder.IsCollar.eventually_stretchedForm_mem_restrictedPerturbations`: off
  the wall.
* `SeibergWitten.Cylinder.IsCollar.eventually_stretchedForm_mem_positiveChamber`: the chamber.
* `SeibergWitten.Cylinder.tendsto_integral_cappedProfile_sub_one`: the capped profiles give long
  necks.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeibergWitten.Cylinder

/-- The integrals of the capped profiles grow without bound. -/
theorem tendsto_integral_cappedProfile_sub_one :
    Tendsto (fun n => ∫ t in (-(1 / 2) : ℝ)..(1 / 2), (cappedProfile n t - 1)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_log_atTop.comp
    (tendsto_id.atTop_mul_const (show (0 : ℝ) < 1 / 4 by norm_num))))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with n hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h14 : 1 / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
  have h0 : (0 : ℝ) < 1 / n := by positivity
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => cappedProfile n t - 1) volume a b := fun a b =>
    ((contDiff_cappedProfile n).continuous.sub continuous_const).intervalIntegrable a b
  have heq : ∫ t in (1 / n)..(1 / 4), (cappedProfile n t - 1) = Real.log (n * (1 / 4)) := by
    rw [intervalIntegral.integral_congr (g := fun t => 1 / t) fun t ht => ?_,
      integral_one_div_of_pos h0 (by norm_num)]
    · congr 1
      field_simp
    · rw [uIcc_of_le h14] at ht
      have ht0 : 0 < t := h0.trans_le ht.1
      rw [cappedProfile_eq hn0 (by rw [abs_of_pos ht0]; exact ht.1),
        endProfile_of_le_quarter (by rw [abs_of_pos ht0]; exact ht.2), abs_of_pos ht0,
        add_sub_cancel_right]
  show Real.log (id n * (1 / 4)) ≤ _
  rw [id, ← heq]
  exact intervalIntegral.integral_mono_interval (by linarith) h14 (by norm_num)
    (ae_of_all _ fun t => sub_nonneg.2 (one_le_cappedProfile n t)) (hi _ _)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- The form `⋆θ` of the stretched collar of profile `ρ`, spread into the closed form `η`. -/
def stretchedForm (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (U : Set M)
    (τ : M → ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (θ : M → Fin 3 → ℝ)
    (ρ : ℝ → ℝ) : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  η + frameTwoForm he fun x i => U.indicator (fun y => θ y i * (ρ (τ y) - 1)) x

/-- The components in the old frame. -/
theorem stretchedForm_apply (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (θ : M → Fin 3 → ℝ) (ρ : ℝ → ℝ) (x : M) (i : Fin 3) :
    stretchedForm he U τ η θ ρ x ![e (i + 1) x, e (i + 2) x] =
      η x ![e (i + 1) x, e (i + 2) x] + U.indicator (fun y => θ y i * (ρ (τ y) - 1)) x := by
  rw [stretchedForm]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, frameTwoForm_apply_succ]

/-- A profile less one vanishes outside the neck. -/
theorem IsNeckProfile.sub_one_eq_zero {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {t : ℝ}
    (ht : t ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : ρ t - 1 = 0 := by
  rw [hρ.eq_one t ?_, sub_self]
  by_contra h
  exact ht (abs_le.1 (not_le.1 h).le)

namespace IsCollar

variable (hU : IsCollar he u U τ) {θ : M → Fin 3 → ℝ} {ρ : ℝ → ℝ}
include hU

/-- The stretched frame has the orientation of the frame. -/
theorem orientation_stretchFrame (hρ : IsNeckProfile ρ) (x : M) :
    (((hU.isLocalFrameOn_stretchFrame hρ).toBasisAt (mem_univ x)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      ((he.toBasisAt (mem_univ x)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
  symm
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have h2 : (⇑(((hU.isLocalFrameOn_stretchFrame hρ).toBasisAt (mem_univ x)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) ∘ ⇑(finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) =
      fun i => stretchFactor U τ ρ i x • (he.toBasisAt (mem_univ x)) i := by
    funext i
    simp [IsLocalFrameOn.toBasisAt_coe, stretchFrame]
  rw [h2, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one, Fin.prod_univ_three]
  have hs : 0 < neckScale U τ ρ x := by linarith [one_le_neckScale (U := U) (τ := τ) hρ x]
  simp [stretchFactor, inv_pos.2 hs]

/-- **The components in the stretched frame** are those of `η` when `η` is `⋆θ` on the collar,
for `θ` without component along the neck. -/
theorem stretchedForm_apply_stretchFrame (hρ : IsNeckProfile ρ)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hθ : ∀ x ∈ U, θ x 2 = 0)
    (hη : ∀ x ∈ U, ∀ i, η x ![e (i + 1) x, e (i + 2) x] = θ x i) (x : M) (i : Fin 3) :
    stretchedForm he U τ η θ ρ x
        ![stretchFrame U τ ρ e (i + 1) x, stretchFrame U τ ρ e (i + 2) x] =
      η x ![e (i + 1) x, e (i + 2) x] := by
  have hfac : stretchedForm he U τ η θ ρ x
        ![stretchFrame U τ ρ e (i + 1) x, stretchFrame U τ ρ e (i + 2) x] =
      stretchFactor U τ ρ (i + 1) x * stretchFactor U τ ρ (i + 2) x *
        stretchedForm he U τ η θ ρ x ![e (i + 1) x, e (i + 2) x] := by
    have := ContinuousMultilinearMap.map_smul_univ
      (stretchedForm he U τ η θ ρ x).toContinuousMultilinearMap
      ![stretchFactor U τ ρ (i + 1) x, stretchFactor U τ ρ (i + 2) x]
      ![e (i + 1) x, e (i + 2) x]
    rw [show (fun j => ![stretchFactor U τ ρ (i + 1) x, stretchFactor U τ ρ (i + 2) x] j •
        ![e (i + 1) x, e (i + 2) x] j) =
        ![stretchFrame U τ ρ e (i + 1) x, stretchFrame U τ ρ e (i + 2) x] from
      funext fun j => by fin_cases j <;> rfl] at this
    simpa [Fin.prod_univ_two, mul_assoc] using this
  rw [hfac, stretchedForm_apply]
  by_cases hx : x ∈ U
  · have hne : ρ (τ x) ≠ 0 := by linarith [hρ.one_le (τ x)]
    have h2 := hθ x hx
    rw [indicator_of_mem hx, hη x hx i]
    fin_cases i
    all_goals simp [stretchFactor, neckScale_of_mem hx, h2]
    all_goals field_simp
    all_goals ring
  · simp [indicator_of_notMem hx,
      (hU.eventually_stretchFactor_eq_one hx hρ (i + 1)).self_of_nhds,
      (hU.eventually_stretchFactor_eq_one hx hρ (i + 2)).self_of_nhds]

/-- **The spread one-form is co-closed**: `θ` is, and it has no component along the neck. -/
theorem indicator_mul_mem_coclosedForms (hθs : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => θ x i) U)
    (hθ : ∀ x ∈ U, θ x 2 = 0)
    (hθdiv : ∀ x ∈ U, ∑ i, (frameDeriv e i (fun y => θ y i) x +
      frameDivergence he i x * θ x i) = 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → g t = 0) :
    (fun x i => U.indicator (fun y => θ y i * g (τ y)) x) ∈ coclosedForms he := by
  have hz : ∀ x ∉ U, ∀ i, (fun y => U.indicator (fun y => θ y i * g (τ y)) y) =ᶠ[𝓝 x] fun _ => 0 :=
    fun x hx i => by
      filter_upwards [hU.eventually_indicator_eq_zero hg0 hx] with y hy
      by_cases h : y ∈ U
      · rw [indicator_of_mem h] at hy
        rw [indicator_of_mem h, hy, mul_zero]
      · exact indicator_of_notMem h _
  have heq : ∀ x ∈ U, ∀ i,
      (fun y => U.indicator (fun y => θ y i * g (τ y)) y) =ᶠ[𝓝 x] fun y => θ y i * g (τ y) :=
    fun x hx i => by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
  refine ⟨contMDiff_pi_space.2 fun i x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ U
    · exact (((hθs i).contMDiffAt (hU.isOpen.mem_nhds hx)).mul ((hg.contMDiff (τ x)).comp x
        (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)))).congr_of_eventuallyEq (heq x hx i)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hz x hx i)
  by_cases hx : x ∈ U
  · have hθd : ∀ i, MDifferentiableAt I 𝓘(ℝ) (fun y => θ y i) x := fun i =>
      ((hθs i).contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt I 𝓘(ℝ) (fun y => g (τ y)) x :=
      (((hg.contMDiff (τ x)).comp x
        (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)))).mdifferentiableAt (by simp)
    have hgi : ∀ i, frameDeriv e i (fun y => g (τ y)) x =
        (Pi.single 2 1 : Fin 3 → ℝ) i * deriv g (τ x) := fun i => by
      have h := hU.frameDeriv_indicator (hg.differentiable (by simp)) hg0 i x
      rw [indicator_of_mem hx] at h
      rw [← h]
      have hev : (fun y => g (τ y)) =ᶠ[𝓝 x] U.indicator fun y => g (τ y) := by
        filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        exact (indicator_of_mem hy (fun y => g (τ y))).symm
      unfold frameDeriv
      rw [hev.mfderiv_eq]
      rfl
    have hd : ∀ i, frameDeriv e i (fun y => U.indicator (fun y => θ y i * g (τ y)) y) x =
        frameDeriv e i (fun y => θ y i * g (τ y)) x := fun i => by
      unfold frameDeriv
      rw [(heq x hx i).mfderiv_eq]
      rfl
    simp only [hd, frameDeriv_fun_mul e _ (hθd _) hgd, hgi, indicator_of_mem hx]
    have h0 := hθdiv x hx
    simp only [Fin.sum_univ_three, Pi.single_apply] at h0 ⊢
    simp [hθ x hx]
    linear_combination g (τ x) * h0 - g (τ x) * frameDivergence he 2 x * hθ x hx
  · refine Finset.sum_eq_zero fun i _ => ?_
    beta_reduce
    rw [indicator_of_notMem hx, mul_zero, add_zero, frameDeriv, (hz x hx i).mfderiv_eq,
      mfderiv_const]
    rfl

variable [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The stretched perturbation is closed. -/
theorem stretchedForm_mem_closedTwoForms {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k)
    (hθs : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => θ x i) U) (hθ : ∀ x ∈ U, θ x 2 = 0)
    (hθdiv : ∀ x ∈ U, ∑ i, (frameDeriv e i (fun y => θ y i) x +
      frameDivergence he i x * θ x i) = 0) (hρ : IsNeckProfile ρ) :
    stretchedForm he U τ η θ ρ ∈ closedTwoForms he k := by
  simpa [stretchedForm] using smul_add_smul_mem_closedTwoForms 1 1 hη
    (SeibergWitten.frameTwoForm_mem_closedTwoForms (hU.indicator_mul_mem_coclosedForms hθs hθ
      hθdiv (hρ.contDiff.sub contDiff_const) fun _ ht => hρ.sub_one_eq_zero ht) k)

variable {α : Type*} {l : Filter α} {ρ : α → ℝ → ℝ} (hρ : ∀ n, IsNeckProfile (ρ n))
  (hlong : Tendsto (fun n => ∫ t in (-(1 / 2) : ℝ)..(1 / 2), (ρ n t - 1)) l atTop)
  (hne : (U ∩ τ ⁻¹' Ioo (-(1 / 2)) (1 / 2)).Nonempty)
  (o : Manifold.Orientation I M)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  {κ : Type*} [Fintype κ] (c : κ → ℝ) {F : κ → M → ℂ} (hF : ∀ j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (F j))
  (hθs : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => θ x i) U) (hθ : ∀ x ∈ U, θ x 2 = 0)
  (hθdiv : ∀ x ∈ U, ∑ i, (frameDeriv e i (fun y => θ y i) x +
    frameDivergence he i x * θ x i) = 0)
  {w : ℝ} (hw : 0 < w)
  (hFθ : ∀ x ∈ U, w ≤ ∑ j, c j * ∑ i, angularForm I (F j) x (fun _ => e i x) * θ x i)
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : ∀ k, η ∈ closedTwoForms he k)
include hρ hlong hne ho hF hθs hθ hθdiv hw hFθ hη

/-- **The pairings with the maps grow**: for long necks their combination exceeds any bound. -/
theorem eventually_lt_integral_stretchedForm (B C : ℝ) :
    ∀ᶠ n in l, ∀ (k : ℕ) (ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      ζ ∈ closedTwoForms he k →
      -C ≤ ∑ j, c j * Manifold.integral I o
        (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j)) ζ) →
      stretchedForm he U τ η θ (ρ n) + ζ ∈ closedTwoForms he k ∧
        B < ∑ j, c j * Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm I (F j)) (stretchedForm he U τ η θ (ρ n) + ζ)) := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨A, -, hA⟩ := hU.exists_integral_indicator
  have hb0 : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → neckBump t = 0 := fun t ht => by
    refine neckBump.zero_of_le_dist ?_
    simp only [neckBump, Real.dist_eq, sub_zero]
    by_contra h
    exact ht (abs_le.1 (not_le.1 h).le)
  have hA0 : 0 < A := by
    obtain ⟨x, hxU, hx⟩ := hne
    have hb := hU.contMDiff_indicator neckBump.contDiff hb0
    have hpos : 0 < ∫ y, U.indicator (fun y => neckBump (τ y)) y ∂frameVolume e := by
      refine hb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _)
        (fun y => indicator_nonneg (fun z _ => neckBump.nonneg) y) (x := x) ?_
      rw [indicator_of_mem hxU]
      refine (neckBump.pos_of_mem_ball ?_).ne'
      simp only [Metric.mem_ball, neckBump, Real.dist_eq, sub_zero]
      exact abs_lt.2 hx
    rw [hA _ neckBump.contDiff hb0] at hpos
    exact pos_of_mul_pos_left hpos
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ => neckBump.nonneg)
  set P : κ → ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ := fun j ξ =>
    Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j)) ξ)
  filter_upwards [(Filter.Tendsto.const_mul_atTop (mul_pos hw hA0) hlong).eventually_gt_atTop
    (B + C - ∑ j, c j * P j η)] with n hn k ζ hζ hC
  have hS := hU.stretchedForm_mem_closedTwoForms (hη k) hθs hθ hθdiv (hρ n)
  have hSζ : stretchedForm he U τ η θ (ρ n) + ζ ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 1 1 hS hζ
  refine ⟨hSζ, ?_⟩
  have hsub : ∀ t, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → ρ n t - 1 = 0 := fun _ ht =>
    (hρ n).sub_one_eq_zero ht
  have hg : ContDiff ℝ ∞ fun t => ρ n t - 1 := (hρ n).contDiff.sub contDiff_const
  have hκ := hU.indicator_mul_mem_coclosedForms hθs hθ hθdiv hg hsub
  have i3 := fun j => integrable_sum_angularForm_mul he (hF j)
    (hκ.1.continuous.memLp_of_hasCompactSupport (μ := frameVolume e) (p := 2)
      (HasCompactSupport.of_compactSpace _))
  have hsplit : ∀ j, P j (stretchedForm he U τ η θ (ρ n) + ζ) = P j η + P j ζ +
      ∫ x, ∑ i, angularForm I (F j) x (fun _ => e i x) *
        U.indicator (fun y => θ y i * (ρ n (τ y) - 1)) x ∂frameVolume e := fun j => by
    have i1 := integrable_sum_angularForm_mul he (hF j) (memLp_pi_iff.2 fun i =>
      ((hη k).1 (i + 1) (i + 2)).memLp)
    have i2 := integrable_sum_angularForm_mul he (hF j) (memLp_pi_iff.2 fun i =>
      (hζ.1 (i + 1) (i + 2)).memLp)
    have i12 : Integrable (fun x => (∑ i, angularForm I (F j) x (fun _ => e i x) *
        η x ![e (i + 1) x, e (i + 2) x]) + ∑ i, angularForm I (F j) x (fun _ => e i x) *
        ζ x ![e (i + 1) x, e (i + 2) x]) (frameVolume e) := i1.add i2
    simp only [P, integral_wedgeOne_angularForm_eq o he ho (hF j) hSζ,
      integral_wedgeOne_angularForm_eq o he ho (hF j) (hη k),
      integral_wedgeOne_angularForm_eq o he ho (hF j) hζ]
    rw [← integral_add i1 i2, ← integral_add i12 (i3 j)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, stretchedForm_apply,
      Fin.sum_univ_three]
    ring
  have hle : w * (A * ∫ t in (-(1 / 2) : ℝ)..(1 / 2), (ρ n t - 1)) ≤
      ∑ j, c j * ∫ x, ∑ i, angularForm I (F j) x (fun _ => e i x) *
        U.indicator (fun y => θ y i * (ρ n (τ y) - 1)) x ∂frameVolume e := by
    simp only [← integral_const_mul (μ := frameVolume e) (c _)]
    rw [← integral_finsetSum _ fun j _ => (i3 j).const_mul (c j), ← hA _ hg hsub,
      ← integral_const_mul]
    refine integral_mono (((hU.contMDiff_indicator hg hsub).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul w)
      (integrable_finsetSum _ fun j _ => (i3 j).const_mul (c j)) fun x => ?_
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx, ← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hFθ x hx) (sub_nonneg.2 ((hρ n).one_le _))
    · simp [indicator_of_notMem hx]
  show B < ∑ j, c j * P j (stretchedForm he U τ η θ (ρ n) + ζ)
  change -C ≤ ∑ j, c j * P j ζ at hC
  simp only [hsplit, mul_add, Finset.sum_add_distrib]
  rw [mul_assoc] at hn
  linarith

/-- **Long necks take the perturbation off the wall**, for every first Betti number and every
field without zeros. -/
theorem eventually_stretchedForm_mem_restrictedPerturbations {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (h1 : ∀ j x, ‖F j x‖ = 1) (C : ℝ) :
    ∀ᶠ n in l, ∀ (k : ℕ) (ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      ζ ∈ closedTwoForms he k →
      -C ≤ ∑ j, c j * Manifold.integral I o
        (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j)) ζ) →
      stretchedForm he U τ η θ (ρ n) + ζ ∈
        restrictedPerturbations (hU.isLocalFrameOn_stretchFrame (hρ n)) v k := by
  filter_upwards [hU.eventually_lt_integral_stretchedForm hρ hlong hne o ho c hF hθs hθ hθdiv hw
    hFθ hη (∑ j, c j * (4 * Real.pi * Manifold.integral I o
      (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j))
        (IsHalfChernClass.halfChernForm he v)))) C] with n hn k ζ hζ hC
  obtain ⟨hcl, hlt⟩ := hn k ζ hζ hC
  obtain ⟨j, hj⟩ : ∃ j, c j * (4 * Real.pi * Manifold.integral I o
      (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j))
        (IsHalfChernClass.halfChernForm he v))) ≠ c j * Manifold.integral I o
      (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j))
        (stretchedForm he U τ η θ (ρ n) + ζ)) := by
    by_contra! h
    exact hlt.ne (Finset.sum_congr rfl fun j _ => h j)
  have ho' := fun x => (hU.orientation_stretchFrame (hρ n) x).trans (ho x)
  refine Chambers.mem_restrictedPerturbations_of_integral_ne o ho' hv hv0 (hF j) (h1 j)
    ((closedTwoForms_eq_of_frames he (hU.isLocalFrameOn_stretchFrame (hρ n)) k).subset hcl) ?_
  rw [← integral_wedgeOne_halfChernForm_eq_of_frames o he ho (hU.isLocalFrameOn_stretchFrame (hρ n))
    ho' (hF j) (h1 j) hv hv0]
  exact fun h => hj (by rw [← h])

/-- **Long necks bring the perturbation to the positive chamber.**  For first Betti number one,
for maps to the circle, every bound `C` and every field without zeros, every long enough neck
brings the stretched form plus a closed form of pairing at least `-C` to the positive chamber of
each class on which the combination of the maps is positive. -/
theorem eventually_stretchedForm_mem_positiveChamber [ConnectedSpace M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (hb : bettiNumber 1 M = 1)
    {β : κ → (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hβ : ∀ j, IsWindingHom (F j) (β j)) (C : ℝ) :
    ∀ᶠ n in l, ∀ (k : ℕ) (ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      ζ ∈ closedTwoForms he k →
      -C ≤ ∑ j, c j * Manifold.integral I o
        (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j)) ζ) →
      ∀ t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M),
      ¬ IsOfFinAddOrder t → 0 < ∑ j, c j * β j t →
      stretchedForm he U τ η θ (ρ n) + ζ ∈
        IsChamberInvariant.positiveChamber o (hU.isLocalFrameOn_stretchFrame (hρ n)) v k t := by
  filter_upwards [hU.eventually_lt_integral_stretchedForm hρ hlong hne o ho c hF hθs hθ hθdiv hw
    hFθ hη (∑ j, c j * (4 * Real.pi * Manifold.integral I o
      (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j))
        (IsHalfChernClass.halfChernForm he v)))) C] with n hn k ζ hζ hC t ht hβt
  obtain ⟨hcl, hlt⟩ := hn k ζ hζ hC
  have he' := hU.isLocalFrameOn_stretchFrame (hρ n)
  have ho' := fun x => (hU.orientation_stretchFrame (hρ n) x).trans (ho x)
  obtain ⟨L⟩ := nonempty_chamberLine he' hb ht
  have hcl' := (closedTwoForms_eq_of_frames he he' k).subset hcl
  refine (Chambers.mem_positiveChamber_iff hv hv0 L o ho').2 ⟨hcl', ?_⟩
  have key : ∀ j, 4 * Real.pi * Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm I (F j)) (IsHalfChernClass.halfChernForm he v)) -
      Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I (F j))
        (stretchedForm he U τ η θ (ρ n) + ζ)) =
      (β j t : ℝ) / L.cls t * wallCoord he' v (stretchedForm he U τ η θ (ρ n) + ζ) L.form :=
    fun j => by
      obtain ⟨g, hg, hge⟩ := L.angular (F j) (β j) (hF j) (hβ j)
      rw [integral_wedgeOne_halfChernForm_eq_of_frames o he ho he' ho' (hF j) (hβ j).2.1 hv hv0]
      exact Chambers.integral_wedgeOne_sub_eq_wallCoord o ho' hv hv0 (hF j) L.harmonic hg hge hcl'
  have hsum : (∑ j, c j * β j t) / L.cls t *
      wallCoord he' v (stretchedForm he U τ η θ (ρ n) + ζ) L.form < 0 := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ => ?_)
      ((Finset.sum_sub_distrib ..).trans_lt (sub_neg.2 hlt))
    rw [← mul_sub, key j]
    ring
  exact neg_of_mul_neg_right hsum
    (div_pos hβt (by exact_mod_cast L.cls_pos)).le

end IsCollar

end SeibergWitten.Cylinder
