import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A tube along an arc between two points of a line

An arc that leaves the line at height one of a plane upwards and returns to it downwards has a
tube whose rungs are horizontal in the plane near both ends, in opposite senses. In an oriented
surface the two senses agree along the arc, which is what makes the tube an embedding.

## Main results

* `Canon.exists_arcTube`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon

/-- An open set holding a real segment holds a rectangle round it. -/
theorem exists_reProdIm_subset {W : Set ℂ} (hW : IsOpen W) {a b : ℝ}
    (h : ∀ t ∈ Icc a b, (t : ℂ) ∈ W) :
    ∃ r > 0, Ioo (a - r) (b + r) ×ℂ Ioo (-r) r ⊆ W := by
  rcases lt_or_ge b a with hab | hab
  · refine ⟨(a - b) / 2, by linarith, fun z hz => ?_⟩
    have h1 : a - (a - b) / 2 < z.re := hz.1.1
    have h2 : z.re < b + (a - b) / 2 := hz.1.2
    linarith
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open hW
    (image_subset_iff.2 h)
  refine ⟨δ / 2, by positivity, fun z ⟨hre, him⟩ => hsub (mem_thickening_iff.2
    ⟨_, ⟨max a (min z.re b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, rfl⟩, ?_⟩)⟩
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  have h1 : |z.re - max a (min z.re b)| ≤ δ / 2 := by
    rw [abs_le]
    constructor <;> rcases max_cases a (min z.re b) with h | h <;>
      rcases min_cases z.re b with h' | h' <;> linarith [hre.1, hre.2]
  have h2 : |z.im| < δ / 2 := abs_lt.2 ⟨him.1, him.2⟩
  linarith

/-- The determinant times the imaginary part of a vector sent to `-1`. -/
theorem det_mul_im_of_apply {L : ℂ →L[ℝ] ℂ} {v : ℂ} {s : ℝ} (hv : L v = (s : ℂ)) :
    L.det * v.im = -s * (L 1).im := by
  have hdet : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have he : v.re • L 1 + v.im • L I = (s : ℂ) := by
    rw [← hv, ← map_smul, ← map_smul, ← map_add]
    simp [real_smul, re_add_im]
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp at h1 h2
  rw [hdet]
  linear_combination (L 1).re * h2 - (L 1).im * h1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A tube along the arc `c` from the line at height one of the plane `D` back to it, whose rungs
are horizontal near both ends and that meets the half plane below nowhere else. -/
theorem exists_arcTube {D c : ℂ → X} (hD : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D)
    (hDi : Injective D) (hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ c) (hci : Injective c)
    {ε : ℝ} (hε : ∀ z, c z ∈ range D → 0 < ε * (fderiv ℝ (invFun D ∘ c) z).det)
    {F V : Set X} (hF : IsClosed F) (hDF : D '' {z | z.im ≤ 1} ⊆ F) (hV : IsOpen V)
    {t₀ t₁ a₀ a₁ : ℝ} (ht : t₀ < t₁) (h0 : D ⟨a₀, 1⟩ = c t₀) (h1 : D ⟨a₁, 1⟩ = c t₁)
    (d0 : 0 < deriv (fun t : ℝ => (invFun D (c t)).im) t₀)
    (d1 : deriv (fun t : ℝ => (invFun D (c t)).im) t₁ < 0)
    (hout : ∀ t ∈ Ioo t₀ t₁, c (t : ℝ) ∉ F) (hcV : ∀ t ∈ Icc t₀ t₁, c (t : ℝ) ∈ V) :
    ∃ ρ > 0, 2 * ρ < t₁ - t₀ ∧ ∃ B : ℂ → X,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ B (Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ) ∧
      InjOn B (Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ) ∧
      (∀ z ∈ Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ,
        Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B z)) ∧
      MapsTo B (Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ) V ∧
      (∀ t ∈ Icc t₀ t₁, B (t : ℝ) = c (t : ℝ)) ∧
      (∀ z ∈ Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ, |z.re - t₀| < ρ →
        B z = D (invFun D (c (z.re : ℝ)) - (z.im : ℂ))) ∧
      (∀ z ∈ Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ, |z.re - t₁| < ρ →
        B z = D (invFun D (c (z.re : ℝ)) + (z.im : ℂ))) ∧
      ∀ z ∈ Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ, z.re ∈ Ioo t₀ t₁ →
        B z ∉ D '' {w | w.im ≤ 1} := by
  classical
  -- the arc in the plane, and the plane in the chart of the arc
  set O : Set ℝ := {t | c (t : ℝ) ∈ range D}
  set O' : Set ℂ := D ⁻¹' range c
  set γ : ℝ → ℂ := fun t => invFun D (c (t : ℝ))
  set R : ℂ → ℂ := invFun c ∘ D
  set T : ℂ → ℂ := invFun D ∘ c
  set y : ℝ → ℝ := fun t => (γ t).im
  have hO : IsOpen O :=
    hD.isOpen_range.preimage (hc.contMDiff.continuous.comp continuous_ofReal)
  have hO' : IsOpen O' := hc.isOpen_range.preimage hD.contMDiff.continuous
  have hTs : ContDiffOn ℝ ∞ T (c ⁻¹' range D) :=
    ((contMDiffOn_invFun_of_isLocalDiffeomorph hD hDi).comp hc.contMDiff.contMDiffOn
      subset_rfl).contDiffOn
  have hRs : ContDiffOn ℝ ∞ R O' :=
    ((contMDiffOn_invFun_of_isLocalDiffeomorph hc hci).comp hD.contMDiff.contMDiffOn
      subset_rfl).contDiffOn
  have hγs : ContDiffOn ℝ ∞ γ O := hTs.comp ofRealCLM.contDiff.contDiffOn fun t ht' => ht'
  have hys : ContDiffOn ℝ ∞ y O := imCLM.contDiff.comp_contDiffOn hγs
  have hRγ : ∀ t ∈ O, γ t ∈ O' ∧ R (γ t) = (t : ℂ) := fun t htO => by
    have e : D (γ t) = c (t : ℝ) := invFun_eq htO
    exact ⟨⟨_, e.symm⟩, by simp only [R, comp_apply, e, leftInverse_invFun hci _]⟩
  have hTR : ∀ q ∈ O', R q ∈ c ⁻¹' range D ∧ T (R q) = q := fun q hq => by
    have e : c (R q) = D q := invFun_eq hq
    exact ⟨⟨_, e.symm⟩, by simp only [T, comp_apply, e, leftInverse_invFun hDi _]⟩
  have ht₀O : t₀ ∈ O := ⟨_, h0⟩
  have ht₁O : t₁ ∈ O := ⟨_, h1⟩
  have hy : ∀ {t a}, D ⟨a, 1⟩ = c (t : ℝ) → y t = 1 := fun {t a} h => by
    simp only [y, γ, ← h, leftInverse_invFun hDi _]
  have hy₀ : y t₀ = 1 := hy h0
  have hy₁ : y t₁ = 1 := hy h1
  -- margins at the ends
  have hdy : ContinuousOn (deriv y) O := hys.continuousOn_deriv_of_isOpen hO (by simp)
  set P₀ : Set ℝ := O ∩ deriv y ⁻¹' Ioi 0
  set P₁ : Set ℝ := O ∩ deriv y ⁻¹' Iio 0
  obtain ⟨δ₀, hδ₀, hP₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hdy.isOpen_inter_preimage hO isOpen_Ioi).mem_nhds (show t₀ ∈ P₀ from ⟨ht₀O, d0⟩))
  obtain ⟨δ₁, hδ₁, hP₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hdy.isOpen_inter_preimage hO isOpen_Iio).mem_nhds (show t₁ ∈ P₁ from ⟨ht₁O, d1⟩))
  set δ : ℝ := min (min δ₀ δ₁) (t₁ - t₀) / 5
  have hδ : 0 < δ := div_pos (lt_min (lt_min hδ₀ hδ₁) (sub_pos.2 ht)) (by norm_num)
  have hδ5 : 5 * δ ≤ δ₀ ∧ 5 * δ ≤ δ₁ ∧ 5 * δ ≤ t₁ - t₀ := by
    have := min_le_left (min δ₀ δ₁) (t₁ - t₀)
    have := min_le_right (min δ₀ δ₁) (t₁ - t₀)
    have := min_le_left δ₀ δ₁
    have := min_le_right δ₀ δ₁
    refine ⟨?_, ?_, ?_⟩ <;> simp only [δ] <;> linarith
  have hb₀ : closedBall t₀ (2 * δ) ⊆ P₀ :=
    (closedBall_subset_closedBall (by linarith [hδ5.1])).trans hP₀
  have hb₁ : closedBall t₁ (2 * δ) ⊆ P₁ :=
    (closedBall_subset_closedBall (by linarith [hδ5.2.1])).trans hP₁
  let χ₀ : ContDiffBump t₀ := ⟨δ, 2 * δ, hδ, by linarith⟩
  let χ₁ : ContDiffBump t₁ := ⟨δ, 2 * δ, hδ, by linarith⟩
  have hsep : ∀ t, t ∈ closedBall t₀ (2 * δ) → t ∈ closedBall t₁ (2 * δ) → False :=
    fun t ha hb => lt_asymm (show 0 < deriv y t from (hb₀ ha).2) (hb₁ hb).2
  have hpair : ∀ t, χ₀ t + χ₁ t ≤ 1 := fun t => by
    by_cases ha : t ∈ closedBall t₀ (2 * δ)
    · rw [χ₁.zero_of_le_dist (x := t) (le_of_lt (not_le.1 fun h => hsep t ha h)), add_zero]
      exact χ₀.le_one
    · rw [χ₀.zero_of_le_dist (x := t) (le_of_lt (not_le.1 ha)), zero_add]
      exact χ₁.le_one
  -- the tube in the chart of the arc
  set flat : ℂ → ℂ := fun z => equivRealProdCLM.symm (z.re, ε * z.im)
  set Bh : ℂ → ℂ := fun z => flat z + χ₀ z.re • (R (γ z.re - (z.im : ℂ)) - flat z) +
    χ₁ z.re • (R (γ z.re + (z.im : ℂ)) - flat z)
  set Ω₀ : Set ℂ := re ⁻¹' (closedBall t₀ (2 * δ))ᶜ ∪
    (re ⁻¹' O ∩ (fun z => γ z.re - (z.im : ℂ)) ⁻¹' O')
  set Ω₁ : Set ℂ := re ⁻¹' (closedBall t₁ (2 * δ))ᶜ ∪
    (re ⁻¹' O ∩ (fun z => γ z.re + (z.im : ℂ)) ⁻¹' O')
  have hγre : ContinuousOn (fun z : ℂ => γ z.re) (re ⁻¹' O) :=
    hγs.continuousOn.comp continuous_re.continuousOn fun z hz => hz
  have him : Continuous fun z : ℂ => (z.im : ℂ) := continuous_ofReal.comp continuous_im
  have hΩ : IsOpen (Ω₀ ∩ Ω₁) :=
    ((isClosed_closedBall.isOpen_compl.preimage continuous_re).union
      ((hγre.sub him.continuousOn).isOpen_inter_preimage (hO.preimage continuous_re) hO')).inter
    ((isClosed_closedBall.isOpen_compl.preimage continuous_re).union
      ((hγre.add him.continuousOn).isOpen_inter_preimage (hO.preimage continuous_re) hO'))
  have hflat : ContDiff ℝ ∞ flat :=
    equivRealProdCLM.symm.contDiff.comp (reCLM.contDiff.prodMk (contDiff_const.mul imCLM.contDiff))
  have himS : ContDiff ℝ ∞ fun z : ℂ => (z.im : ℂ) := ofRealCLM.contDiff.comp imCLM.contDiff
  have hγS : ∀ {z : ℂ}, z.re ∈ O → ContDiffAt ℝ ∞ (fun w : ℂ => γ w.re) z := fun {z} hz =>
    (hγs.contDiffAt (hO.mem_nhds hz)).comp z reCLM.contDiff.contDiffAt
  have hside : ∀ {t : ℝ} (χ : ContDiffBump t) (σ : ℂ → ℂ), χ.rOut = 2 * δ →
      ∀ z, (z.re ∉ closedBall t (2 * δ) ∨ (z.re ∈ O ∧ σ z ∈ O' ∧ ContDiffAt ℝ ∞ σ z)) →
      ContDiffAt ℝ ∞ (fun w => χ w.re • (R (σ w) - flat w)) z := by
    intro t χ σ hr z hz
    rcases hz with hz | ⟨-, hz', hσ⟩
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closedBall.isOpen_compl.preimage continuous_re).mem_nhds hz]
        with w hw
      rw [χ.zero_of_le_dist (x := w.re) (hr ▸ le_of_lt (not_le.1 hw)), zero_smul]
    · exact (χ.contDiff.contDiffAt.comp z reCLM.contDiff.contDiffAt).smul
        (((hRs.contDiffAt (hO'.mem_nhds hz')).comp z hσ).sub hflat.contDiffAt)
  have hBh : ∀ z ∈ Ω₀ ∩ Ω₁, ContDiffAt ℝ ∞ Bh z := fun z hz =>
    (hflat.contDiffAt.add (hside χ₀ _ rfl z (hz.1.imp_right fun h =>
      ⟨h.1, h.2, (hγS h.1).sub himS.contDiffAt⟩))).add
      (hside χ₁ _ rfl z (hz.2.imp_right fun h => ⟨h.1, h.2, (hγS h.1).add himS.contDiffAt⟩))
  -- on the axis the tube is the arc
  have hax : ∀ t : ℝ, (t : ℂ) ∈ Ω₀ ∩ Ω₁ ∧ Bh t = t := fun t => by
    have hfl : flat t = t := by simp [flat, Complex.ext_iff]
    have key : ∀ {u : ℝ} (χ : ContDiffBump u), χ.rOut = 2 * δ → closedBall u (2 * δ) ⊆ O →
        (t ∉ closedBall u (2 * δ) ∨ (t ∈ O ∧ γ t ∈ O')) ∧ χ t • (R (γ t) - (t : ℂ)) = 0 :=
      fun {u} χ hr hu => by
        by_cases ht' : t ∈ closedBall u (2 * δ)
        · exact ⟨.inr ⟨hu ht', (hRγ t (hu ht')).1⟩, by rw [(hRγ t (hu ht')).2, sub_self, smul_zero]⟩
        · exact ⟨.inl ht', by
            rw [χ.zero_of_le_dist (x := t) (hr ▸ le_of_lt (not_le.1 ht')), zero_smul]⟩
    obtain ⟨k₀, e₀⟩ := key χ₀ rfl (hb₀.trans inter_subset_left)
    obtain ⟨k₁, e₁⟩ := key χ₁ rfl (hb₁.trans inter_subset_left)
    refine ⟨⟨k₀.imp (fun h => by simpa using h) fun h => by simpa using h,
      k₁.imp (fun h => by simpa using h) fun h => by simpa using h⟩, ?_⟩
    simp only [Bh, ofReal_re, ofReal_im, ofReal_zero, sub_zero, add_zero, hfl, e₀, e₁]
  have hbij : ∀ t : ℝ, Injective (fderiv ℝ Bh t) := fun t => by
    set L := fderiv ℝ Bh (t : ℂ)
    have hd : HasFDerivAt Bh L (t : ℂ) :=
      ((hBh _ (hax t).1).differentiableAt (by simp)).hasFDerivAt
    have hL1 : L 1 = 1 := by
      have h₁ : HasDerivAt (fun s : ℝ => Bh (s : ℂ)) (L 1) t :=
        hd.comp_hasDerivAt t ofRealCLM.hasDerivAt
      rw [show (fun s : ℝ => Bh (s : ℂ)) = fun s : ℝ => (s : ℂ) from
        funext fun s => (hax s).2] at h₁
      exact h₁.unique ofRealCLM.hasDerivAt
    have hline : HasDerivAt (fun u : ℝ => (t : ℂ) + (u : ℂ) * I) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
    have hrung : HasDerivAt (fun v : ℝ => flat ((t : ℂ) + (v : ℂ) * I)) ((ε : ℂ) * I) 0 := by
      have : (fun v : ℝ => flat ((t : ℂ) + (v : ℂ) * I)) =
          fun v : ℝ => (t : ℂ) + (v : ℂ) * ((ε : ℂ) * I) := by
        funext v
        simp [flat, Complex.ext_iff, mul_comm]
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((ε : ℂ) * I)).const_add (t : ℂ)
    -- each summand moves off the axis to the same side
    have hside' : ∀ {u : ℝ} (χ : ContDiffBump u) (σ : ℝ), χ.rOut = 2 * δ →
        (∀ s ∈ closedBall u (2 * δ), s ∈ O ∧ 0 < -σ * deriv y s) →
        ∃ d : ℂ, HasDerivAt (fun v : ℝ => χ t •
          (R (γ t + (σ * v : ℝ)) - flat ((t : ℂ) + (v : ℂ) * I))) d 0 ∧
          -ε ^ 2 * χ t ≤ ε * d.im ∧ (χ t ≠ 0 → -ε ^ 2 * χ t < ε * d.im) := by
      intro u χ σ hr hu
      by_cases ht' : t ∈ closedBall u (2 * δ)
      swap
      · rw [χ.zero_of_le_dist (x := t) (hr ▸ le_of_lt (not_le.1 ht'))]
        exact ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ), by simp, by simp⟩
      obtain ⟨htO, hy'⟩ := hu t ht'
      obtain ⟨hγO', hRt⟩ := hRγ t htO
      have hR : HasFDerivAt R (fderiv ℝ R (γ t)) (γ t) :=
        ((hRs.contDiffAt (hO'.mem_nhds hγO')).differentiableAt (by simp)).hasFDerivAt
      have hT : HasFDerivAt T (fderiv ℝ T t) (t : ℂ) :=
        ((hTs.contDiffAt ((hD.isOpen_range.preimage hc.contMDiff.continuous).mem_nhds
          htO)).differentiableAt (by simp)).hasFDerivAt
      set v := fderiv ℝ R (γ t) (σ : ℝ)
      have hTv : fderiv ℝ T t v = ((σ : ℝ) : ℂ) := by
        have hid : HasFDerivAt (T ∘ R) (ContinuousLinearMap.id ℝ ℂ) (γ t) :=
          (hasFDerivAt_id (γ t)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hO'.mem_nhds hγO') fun q hq => (hTR q hq).2)
        have hcomp := (hRt ▸ hT : HasFDerivAt T (fderiv ℝ T t) (R (γ t))).comp (γ t) hR
        exact congrArg (fun A : ℂ →L[ℝ] ℂ => A ((σ : ℝ) : ℂ)) (hcomp.unique hid)
      have hy1 : deriv y t = (fderiv ℝ T t 1).im :=
        (imCLM.hasFDerivAt.comp_hasDerivAt t (hT.comp_hasDerivAt t ofRealCLM.hasDerivAt)).deriv
      have hdet := hε t htO
      have hv : 0 < ε * v.im := by
        have h := det_mul_im_of_apply hTv
        rw [← hy1] at h
        by_contra hn
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hdet.le (not_lt.1 hn),
          mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul hdet.ne')) hy']
      refine ⟨χ t • (v - (ε : ℂ) * I), ?_, ?_, fun hne => ?_⟩
      · have h₁ : HasDerivAt (fun v' : ℝ => γ t + ((σ * v' : ℝ) : ℂ)) ((σ : ℝ) : ℂ) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_mul σ).ofReal_comp).const_add (γ t)
        have h₂ := (show HasFDerivAt R (fderiv ℝ R (γ t)) (γ t + ((σ * (0 : ℝ) : ℝ) : ℂ)) by
          simpa using hR).comp_hasDerivAt 0 h₁
        exact (h₂.sub hrung).const_smul (χ t)
      · simp only [smul_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, smul_eq_mul,
          mul_one, mul_zero, add_zero]
        nlinarith [mul_nonneg (χ.nonneg (x := t)) hv.le]
      · simp only [smul_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, smul_eq_mul,
          mul_one, mul_zero, add_zero]
        nlinarith [mul_pos (lt_of_le_of_ne (χ.nonneg (x := t)) (Ne.symm hne)) hv]
    obtain ⟨e₀, he₀, hl₀, hs₀⟩ := hside' χ₀ (-1) rfl fun s hs =>
      ⟨(hb₀ hs).1, by simpa using (hb₀ hs).2⟩
    obtain ⟨e₁, he₁, hl₁, hs₁⟩ := hside' χ₁ 1 rfl fun s hs =>
      ⟨(hb₁ hs).1, by simpa using (hb₁ hs).2⟩
    have hI : HasDerivAt (fun v : ℝ => Bh ((t : ℂ) + (v : ℂ) * I)) (L I) 0 :=
      (show HasFDerivAt Bh L ((t : ℂ) + ((0 : ℝ) : ℂ) * I) by simpa using hd).comp_hasDerivAt 0
        hline
    have hI' : HasDerivAt (fun v : ℝ => Bh ((t : ℂ) + (v : ℂ) * I)) ((ε : ℂ) * I + e₀ + e₁) 0 := by
      refine ((hrung.add he₀).add he₁).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      simp [Bh, sub_eq_add_neg]
    have him' : 0 < ε * (L I).im := by
      rw [hI.unique hI']
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      have hε0 : ε ≠ 0 := left_ne_zero_of_mul (hε _ ht₀O).ne'
      have := hpair t
      rcases (χ₀.nonneg (x := t)).eq_or_lt with h | h
      · rcases (χ₁.nonneg (x := t)).eq_or_lt with h' | h'
        · nlinarith [mul_self_pos.2 hε0]
        · nlinarith [hs₁ h'.ne', mul_self_pos.2 hε0]
      · nlinarith [hs₀ h.ne', mul_self_pos.2 hε0]
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have e : v = v.re • (1 : ℂ) + v.im • I := by simp [real_smul, re_add_im]
    rw [e, map_add, map_smul, map_smul, hL1] at hv
    have h2 := congrArg Complex.im hv
    simp at h2
    rcases h2 with h2 | h2
    · have h3 := congrArg Complex.re hv
      simp [h2] at h3
      exact Complex.ext h3 h2
    · rw [h2, mul_zero] at him'
      exact absurd him' (lt_irrefl _)
  -- an open neighbourhood of the axis with all properties
  set Ω' : Set ℂ := {z | z ∈ Ω₀ ∩ Ω₁ ∧ (fderiv ℝ Bh z).det ≠ 0}
  have hΩ' : IsOpen Ω' :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((show ContDiffOn ℝ ∞ Bh (Ω₀ ∩ Ω₁) from fun z hz => (hBh z hz).contDiffWithinAt
        ).continuousOn_fderiv_of_isOpen hΩ (by simp))).isOpen_inter_preimage hΩ
          isOpen_compl_singleton
  have hinj' : ∀ z ∈ Ω', Injective (fderiv ℝ Bh z) := fun z hz => LinearMap.ker_eq_bot.1
    ((LinearMap.isUnit_iff_ker_eq_bot _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hz.2)))
  have hmem : ∀ t : ℝ, (t : ℂ) ∈ Ω' := fun t => ⟨(hax t).1, ((LinearMap.isUnit_iff_isUnit_det _).1
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 (hbij t)))).ne_zero⟩
  set A : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc t₀ t₁
  have hinjA : InjOn Bh A := by
    rintro _ ⟨s, -, rfl⟩ _ ⟨s', -, rfl⟩ h
    rwa [(hax s).2, (hax s').2] at h
  obtain ⟨U, hU, hAU, hUi⟩ := hinjA.exists_isOpen_superset
    (isCompact_Icc.image continuous_ofReal)
    (by rintro _ ⟨s, -, rfl⟩; exact (hBh _ (hax s).1).continuousAt) (by
      rintro _ ⟨s, -, rfl⟩
      have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Bh (s : ℂ) :=
        isLocalDiffeomorphAt_of_bijective_mfderiv hΩ
          (show ContDiffOn ℝ ∞ Bh (Ω₀ ∩ Ω₁) from fun z hz =>
            (hBh z hz).contDiffWithinAt).contMDiffOn (hax s).1 (by
              rw [mfderiv_eq_fderiv]
              exact ⟨hbij s, (LinearMap.injective_iff_surjective
                (f := (fderiv ℝ Bh (s : ℂ)).toLinearMap)).1 (hbij s)⟩)
      obtain ⟨Φ, hs, he⟩ := hl
      exact ⟨Φ.source, Φ.open_source.mem_nhds hs, Φ.toPartialEquiv.injOn.congr he.symm⟩)
  have hcBh : ContinuousOn (c ∘ Bh) (Ω₀ ∩ Ω₁) := hc.contMDiff.continuous.comp_continuousOn
    fun z hz => (hBh z hz).continuousAt.continuousWithinAt
  set W : Set ℂ := (Ω₀ ∩ Ω₁) ∩ c ∘ Bh ⁻¹' V ∩ Ω' ∩ U
  have hW : IsOpen W := ((hcBh.isOpen_inter_preimage hΩ hV).inter hΩ').inter hU
  obtain ⟨r, hr, hrW⟩ := exists_reProdIm_subset hW (a := t₀) (b := t₁) fun t ht' =>
    ⟨⟨⟨(hax t).1, show c (Bh t) ∈ V by rw [(hax t).2]; exact hcV t ht'⟩, hmem t⟩,
      hAU ⟨t, ht', rfl⟩⟩
  obtain ⟨r', hr', hr'W⟩ := exists_reProdIm_subset (hcBh.isOpen_inter_preimage hΩ hF.isOpen_compl)
    (a := t₀ + δ) (b := t₁ - δ) fun t ht' => ⟨(hax t).1, show c (Bh t) ∈ Fᶜ by
      rw [(hax t).2]
      exact hout t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
  refine ⟨min (min r r') δ, lt_min (lt_min hr hr') hδ, by
    linarith [hδ5.2.2, min_le_right (min r r') δ], c ∘ Bh, ?_⟩
  set ρ := min (min r r') δ with hρdef
  have hρr : ρ ≤ r ∧ ρ ≤ r' ∧ ρ ≤ δ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hbox : Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ ⊆ W := fun z hz => hrW
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hnear : ∀ z : ℂ, z ∈ W → |z.re - t₀| ≤ δ →
      c (Bh z) = D (γ z.re - (z.im : ℂ)) := fun z hz hzt => by
    have hcl : z.re ∈ closedBall t₀ (2 * δ) := by
      rw [mem_closedBall, Real.dist_eq]; linarith
    have hq := (hz.1.1.1.1.resolve_left fun h => h hcl).2
    have e₀ : χ₀ z.re = 1 := χ₀.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
    have e₁ : χ₁ z.re = 0 :=
      χ₁.zero_of_le_dist (x := z.re) (le_of_lt (not_le.1 fun h => hsep _ hcl h))
    simp only [Bh, e₀, e₁, one_smul, zero_smul, add_zero, add_sub_cancel]
    exact invFun_eq hq
  have hnear' : ∀ z : ℂ, z ∈ W → |z.re - t₁| ≤ δ →
      c (Bh z) = D (γ z.re + (z.im : ℂ)) := fun z hz hzt => by
    have hcl : z.re ∈ closedBall t₁ (2 * δ) := by
      rw [mem_closedBall, Real.dist_eq]; linarith
    have hq := (hz.1.1.1.2.resolve_left fun h => h hcl).2
    have e₁ : χ₁ z.re = 1 := χ₁.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
    have e₀ : χ₀ z.re = 0 :=
      χ₀.zero_of_le_dist (x := z.re) (le_of_lt (not_le.1 fun h => hsep _ h hcl))
    simp only [Bh, e₀, e₁, one_smul, zero_smul, add_zero, add_sub_cancel]
    exact invFun_eq hq
  refine ⟨fun z hz => (hc.contMDiff.contMDiffAt.comp z
      (hBh z (hbox hz).1.1.1).contMDiffAt).contMDiffWithinAt,
    fun z hz z' hz' h => hUi (hbox hz).2 (hbox hz').2 (hci h), fun z hz => ?_,
    fun z hz => (hbox hz).1.1.2, fun t _ => congrArg c (hax t).2,
    fun z hz h => hnear z (hbox hz) (h.le.trans hρr.2.2),
    fun z hz h => hnear' z (hbox hz) (h.le.trans hρr.2.2), fun z hz hzt => ?_⟩
  · rw [mfderiv_comp z (hc.mdifferentiable (by simp) _)
      ((hBh z (hbox hz).1.1.1).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hc.mfderivToContinuousLinearEquiv (by simp) (Bh z)).injective.comp
      (hinj' z (hbox hz).1.2)
  -- beside the ends the rungs lie above the line, and in the middle off the closed set
  have hup : ∀ q : ℂ, 1 < q.im → D q ∉ D '' {w | w.im ≤ 1} := fun q hq ⟨w, hw, he⟩ =>
    absurd (hDi he ▸ hw : q.im ≤ 1) (not_le.2 hq)
  by_cases hm₀ : z.re ≤ t₀ + δ
  · rw [comp_apply, hnear z (hbox hz) (by rw [abs_le]; constructor <;> linarith [hzt.1])]
    refine hup _ ?_
    simp only [sub_im, ofReal_im, sub_zero]
    show 1 < y z.re
    rw [← hy₀]
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ (t₀ + δ))
      (hys.continuousOn.mono fun s hs => ?_) (fun s hs => ?_)
      ⟨le_rfl, by linarith⟩ ⟨hzt.1.le, hm₀⟩ hzt.1
    · exact (hb₀ (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;>
        linarith [hs.1, hs.2])).1
    · rw [interior_Icc] at hs
      exact (hb₀ (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;>
        linarith [hs.1, hs.2])).2
  by_cases hm₁ : t₁ - δ ≤ z.re
  · rw [comp_apply, hnear' z (hbox hz) (by rw [abs_le]; constructor <;> linarith [hzt.2])]
    refine hup _ ?_
    simp only [add_im, ofReal_im, add_zero]
    show 1 < y z.re
    rw [← hy₁]
    refine strictAntiOn_of_deriv_neg (convex_Icc (t₁ - δ) t₁)
      (hys.continuousOn.mono fun s hs => ?_) (fun s hs => ?_)
      ⟨hm₁, hzt.2.le⟩ ⟨by linarith, le_rfl⟩ hzt.2
    · exact (hb₁ (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;>
        linarith [hs.1, hs.2])).1
    · rw [interior_Icc] at hs
      exact (hb₁ (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;>
        linarith [hs.1, hs.2])).2
  intro hmem'
  exact (hr'W ⟨⟨by linarith [hρr.2.1], by linarith [hρr.2.1]⟩,
    ⟨by linarith [hz.2.1, hρr.2.1], by linarith [hz.2.2, hρr.2.1]⟩⟩).2 (hDF hmem')

end Canon
