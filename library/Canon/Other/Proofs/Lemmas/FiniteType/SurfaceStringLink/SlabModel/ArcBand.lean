import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.ArcTube
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# A band along an arc with straight feet

A tube along an arc, run through with a parameter that is affine in the height near the ends and
shifted sideways there, is a band that starts and ends straight at the two ends of the arc, as
thin and with feet as short as wanted.

## Main results

* `Canon.exists_arcBand`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon

/-- Where its derivative does not vanish a smooth function of one variable has a smooth inverse. -/
private theorem exists_inverse_of_deriv_ne_zero {y : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hy : ContDiffOn ℝ ∞ y O) {t₀ : ℝ} (ht : t₀ ∈ O) (hd : ∀ t ∈ O, deriv y t ≠ 0) :
    ∃ δ > 0, ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (ball (y t₀) δ) ∧ θ (y t₀) = t₀ ∧
      ∀ s ∈ ball (y t₀) δ, θ s ∈ O ∧ y (θ s) = s ∧ HasDerivAt θ (deriv y (θ s))⁻¹ s := by
  have hcd : ContDiffAt ℝ ∞ y t₀ := hy.contDiffAt (hO.mem_nhds ht)
  have hf' := (hcd.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (hd t₀ ht)
  set e := hcd.toOpenPartialHomeomorph y hf' (by simp)
  have he : (e : ℝ → ℝ) = y := hcd.toOpenPartialHomeomorph_coe hf' (by simp)
  have hsrc : t₀ ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hmap : e.symm (y t₀) = t₀ := by rw [← he]; exact e.left_inv hsrc
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target hO) (y t₀)
      ⟨he ▸ e.map_source hsrc, show e.symm (y t₀) ∈ O by rw [hmap]; exact ht⟩
  have key : ∀ s ∈ ball (y t₀) δ, s ∈ e.target ∧ e.symm s ∈ O ∧ y (e.symm s) = s := fun s hs =>
    ⟨(hsub hs).1, (hsub hs).2, by rw [← he]; exact e.right_inv (hsub hs).1⟩
  refine ⟨δ, hδ, e.symm, fun s hs => ?_, hmap, fun s hs =>
    ⟨(key s hs).2.1, (key s hs).2.2, ?_⟩⟩
  all_goals
    obtain ⟨hst, hsO, -⟩ := key s hs
    have hs' : HasDerivAt e (deriv y (e.symm s)) (e.symm s) := by
      rw [he]
      exact ((hy.contDiffAt (hO.mem_nhds hsO)).differentiableAt (by simp)).hasDerivAt
  · exact (e.contDiffAt_symm_deriv (hd _ hsO) hst hs'
      (by rw [he]; exact hy.contDiffAt (hO.mem_nhds hsO))).contDiffWithinAt
  · exact e.hasDerivAt_symm hst (hd _ hsO) hs'

/-- The parameters of a band: along the arc increasing from `s₀` at the start to `s₁` at the end,
sideways `w` times the second coordinate with shifts less than half of that near both ends. -/
private theorem exists_bandParameter {s₀ s₁ k₀ k₁ : ℝ → ℝ} {t₀ t₁ ρ w : ℝ} (hw : 0 < w)
    (hwρ : 2 * w ≤ ρ) (hρt : 2 * ρ < t₁ - t₀)
    (hs : ∀ r ∈ Ioo (-(1 / 4) : ℝ) (5 / 4), ContDiffAt ℝ ∞ s₀ r ∧ ContDiffAt ℝ ∞ s₁ r ∧
      ContDiffAt ℝ ∞ k₀ r ∧ ContDiffAt ℝ ∞ k₁ r)
    (hb : ∀ r ∈ Ioo (-(1 / 4) : ℝ) (5 / 4),
      |s₀ r - t₀| < ρ ∧ |s₁ r - t₁| < ρ ∧ |k₀ r| < w / 2 ∧ |k₁ r| < w / 2)
    (hd : ∀ r ∈ Ioo (-(1 / 4) : ℝ) (5 / 4), 0 < deriv s₀ r ∧ 0 < deriv s₁ r)
    (h0 : s₀ 0 = t₀) (h1 : s₁ 1 = t₁) :
    ∃ G : ℂ → ℂ, (∀ z ∈ bandStrip, ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
        G z ∈ Ioo (t₀ - ρ) (t₁ + ρ) ×ℂ Ioo (-ρ) ρ) ∧
      InjOn G bandStrip ∧
      (∀ z : ℂ, z.re ≤ 3 / 8 → G z = ⟨s₀ z.re, w * z.im + k₀ z.re⟩) ∧
      (∀ z : ℂ, 5 / 8 ≤ z.re → G z = ⟨s₁ z.re, w * z.im + k₁ z.re⟩) ∧
      (∀ z ∈ bandStrip, z.re ∈ Ioo (0 : ℝ) 1 → (G z).re ∈ Ioo t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁, ∃ z ∈ bandStrip, |z.im| < 1 / 2 ∧ G z = t := by
  set χ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 3 / 2)
  set θ : ℝ → ℝ := fun r => (1 - χ r) * s₀ r + χ r * s₁ r with hθ
  set k : ℝ → ℝ := fun r => (1 - χ r) * k₀ r + χ r * k₁ r with hk
  set J : Set ℝ := Ioo (-(1 / 4) : ℝ) (5 / 4)
  have hχ01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hθs : ∀ r ∈ J, ContDiffAt ℝ ∞ θ r ∧ ContDiffAt ℝ ∞ k r := fun r hr => by
    obtain ⟨e₀, e₁, f₀, f₁⟩ := hs r hr
    exact ⟨((contDiffAt_const.sub hχs.contDiffAt).mul e₀).add (hχs.contDiffAt.mul e₁),
      ((contDiffAt_const.sub hχs.contDiffAt).mul f₀).add (hχs.contDiffAt.mul f₁)⟩
  have hθd : ∀ r ∈ J, 0 < deriv θ r := fun r hr => by
    obtain ⟨hr₀, hr₁, -⟩ := hb r hr
    obtain ⟨p₀, p₁⟩ := hd r hr
    have hχd := (hχs.differentiable (by simp) r).hasDerivAt
    have hdθ := ((hχd.const_sub 1).mul ((hs r hr).1.differentiableAt (by simp)).hasDerivAt).add
      (hχd.mul ((hs r hr).2.1.differentiableAt (by simp)).hasDerivAt)
    rw [show deriv θ r = _ from hdθ.deriv]
    have hχ' : 0 ≤ deriv χ r := Monotone.deriv_nonneg
      (fun a b hab => Real.smoothTransition.monotone (by linarith))
    have hgap : 0 < s₁ r - s₀ r := by
      linarith [(abs_lt.1 hr₀).2, (abs_lt.1 hr₁).1]
    rcases (hχ01 r).2.eq_or_lt with h | h
    · rw [h]; nlinarith [mul_nonneg hχ' hgap.le]
    · nlinarith [mul_nonneg hχ' hgap.le, mul_nonneg (hχ01 r).1 p₁.le,
        mul_pos (sub_pos.2 h) p₀]
  have hθmono : StrictMonoOn θ J := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun r hr => (hθs r hr).1.continuousAt.continuousWithinAt) fun r hr =>
      hθd r (interior_subset hr)
  have hθlo : ∀ r ≤ 3 / 8, θ r = s₀ r ∧ k r = k₀ r := fun r hr => by
    have : χ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [hθ, hk, this]
  have hθhi : ∀ r, 5 / 8 ≤ r → θ r = s₁ r ∧ k r = k₁ r := fun r hr => by
    have : χ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [hθ, hk, this]
  have hθ0 : θ 0 = t₀ := (hθlo 0 (by norm_num)).1.trans h0
  have hθ1 : θ 1 = t₁ := (hθhi 1 (by norm_num)).1.trans h1
  have hbd : ∀ r ∈ J, |k r| < w / 2 ∧ t₀ - ρ < θ r ∧ θ r < t₁ + ρ := fun r hr => by
    obtain ⟨hr₀, hr₁, hc₀, hc₁⟩ := hb r hr
    obtain ⟨a, a'⟩ := abs_lt.1 hr₀
    obtain ⟨b, b'⟩ := abs_lt.1 hr₁
    obtain ⟨p, p'⟩ := abs_lt.1 hc₀
    obtain ⟨q, q'⟩ := abs_lt.1 hc₁
    have hχ := hχ01 r
    simp only [hk, hθ, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      rcases hχ.1.eq_or_lt with h | h <;>
      first | (rw [← h]; linarith) | nlinarith
  set G : ℂ → ℂ := fun z => equivRealProdCLM.symm (θ z.re, w * z.im + k z.re) with hG
  have hGre : ∀ z, (G z).re = θ z.re := fun z => by simp [hG]
  have hGim : ∀ z, (G z).im = w * z.im + k z.re := fun z => by simp [hG]
  refine ⟨G, fun z hz => ⟨?_, ?_, ?_⟩, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_,
    fun t htI => ?_⟩
  · exact equivRealProdCLM.symm.contDiff.contDiffAt.comp z
      (((hθs z.re hz.1).1.comp z reCLM.contDiff.contDiffAt).prodMk
        ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).add
          ((hθs z.re hz.1).2.comp z reCLM.contDiff.contDiffAt)))
  · have eθ := ((hθs z.re hz.1).1.differentiableAt (by simp)).hasDerivAt
    have ek := ((hθs z.re hz.1).2.differentiableAt (by simp)).hasDerivAt
    have h : HasFDerivAt G ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((deriv θ z.re • reCLM).prod (w • imCLM + deriv k z.re • reCLM))) z :=
      equivRealProdCLM.symm.hasFDerivAt.comp z ((eθ.comp_hasFDerivAt z reCLM.hasFDerivAt).prodMk
        ((imCLM.hasFDerivAt.const_mul w).add (ek.comp_hasFDerivAt z reCLM.hasFDerivAt)))
    rw [h.fderiv, injective_iff_map_eq_zero]
    intro v hv
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.map_eq_zero_iff] at hv
    simp [Prod.ext_iff, (hθd z.re hz.1).ne'] at hv
    obtain ⟨hvr, hvi⟩ := hv
    refine Complex.ext hvr ?_
    simpa [hvr, hw.ne'] using hvi
  · obtain ⟨hk', h₁, h₂⟩ := hbd z.re hz.1
    obtain ⟨p, p'⟩ := abs_lt.1 hk'
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hGre]
      exact ⟨h₁, h₂⟩
    · rw [mem_preimage, hGim]
      constructor <;> nlinarith [hz.2.1, hz.2.2]
  · intro z hz z' hz' h
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    rw [hGre, hGre] at e1
    have hre := hθmono.injOn hz.1 hz'.1 e1
    rw [hGim, hGim, hre] at e2
    exact Complex.ext hre (mul_left_cancel₀ hw.ne' (by linarith))
  · exact Complex.ext (by rw [hGre, (hθlo _ hz).1]) (by rw [hGim, (hθlo _ hz).2])
  · exact Complex.ext (by rw [hGre, (hθhi _ hz).1]) (by rw [hGim, (hθhi _ hz).2])
  · rw [hGre, ← hθ0, ← hθ1]
    exact ⟨hθmono ⟨by norm_num, by norm_num⟩ hz.1 hr.1,
      hθmono hz.1 ⟨by norm_num, by norm_num⟩ hr.2⟩
  · obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc zero_le_one
      (fun r hr => (hθs r ⟨by linarith [hr.1], by linarith [hr.2]⟩).1.continuousAt
        |>.continuousWithinAt) (show t ∈ Icc (θ 0) (θ 1) by rwa [hθ0, hθ1])
    have hrJ : r ∈ J := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hu : |-k r / w| < 1 / 2 := by
      rw [abs_div, abs_neg, abs_of_pos hw, div_lt_iff₀ hw]
      linarith [(hbd r hrJ).1]
    refine ⟨⟨r, -k r / w⟩, ⟨hrJ, ⟨by linarith [(abs_lt.1 hu).1],
      by linarith [(abs_lt.1 hu).2]⟩⟩, hu, ?_⟩
    exact Complex.ext (by rw [hGre]; simpa using hrt) (by rw [hGim, ofReal_im]; field_simp; ring)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- An arc from the line at height one of the plane `D` back to it carries bands that start and
end straight on it, with any small width and any small length of the feet, avoid the half plane
below in between and hold the arc in their middle half. -/
theorem exists_arcBand {D c : ℂ → X} (hD : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D)
    (hDi : Injective D) (hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ c) (hci : Injective c)
    [IsManifold (𝓡 2) ∞ X] [T2Space X]
    {ε : ℝ} (hε : ∀ z, c z ∈ range D → 0 < ε * (fderiv ℝ (invFun D ∘ c) z).det)
    {F V : Set X} (hF : IsClosed F) (hDF : D '' {z | z.im ≤ 1} ⊆ F) (hV : IsOpen V)
    {t₀ t₁ a₀ a₁ : ℝ} (ht : t₀ < t₁) (h0 : D ⟨a₀, 1⟩ = c t₀) (h1 : D ⟨a₁, 1⟩ = c t₁)
    (d0 : 0 < deriv (fun t : ℝ => (invFun D (c t)).im) t₀)
    (d1 : deriv (fun t : ℝ => (invFun D (c t)).im) t₁ < 0)
    (hout : ∀ t ∈ Ioo t₀ t₁, c (t : ℝ) ∉ F) (hcV : ∀ t ∈ Icc t₀ t₁, c (t : ℝ) ∈ V) :
    ∃ w₀ > 0, ∀ w ∈ Ioc 0 w₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ band : ℂ → X,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ band bandStrip ∧ InjOn band bandStrip ∧
      (∀ z ∈ bandStrip, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) band z)) ∧
      (∀ z ∈ bandStrip, z.re < 1 / 4 → band z = D ⟨a₀ - w * z.im, 1 + η * z.re⟩) ∧
      (∀ z ∈ bandStrip, 3 / 4 < z.re → band z = D ⟨a₁ + w * z.im, 1 + η * (1 - z.re)⟩) ∧
      (∀ z ∈ bandStrip, z.re ∈ Ioo (0 : ℝ) 1 → band z ∉ D '' {q | q.im ≤ 1}) ∧
      MapsTo band bandStrip V ∧
      (fun t : ℝ => c t) '' Icc t₀ t₁ ⊆ band '' (bandStrip ∩ {z | |z.im| < 1 / 2}) := by
  obtain ⟨ρ, hρ, hρt, B, hBs, hBi, hBd, hBV, hBax, hB₀, hB₁, hBout⟩ :=
    exists_arcTube hD hDi hc hci hε hF hDF hV ht h0 h1 d0 d1 hout hcV
  -- the arc in the plane
  set O : Set ℝ := {t | c (t : ℝ) ∈ range D}
  set γ : ℝ → ℂ := fun t => invFun D (c (t : ℝ)) with hγ
  set y : ℝ → ℝ := fun t => (γ t).im with hy
  have hO : IsOpen O :=
    hD.isOpen_range.preimage (hc.contMDiff.continuous.comp continuous_ofReal)
  have hγs : ContDiffOn ℝ ∞ γ O := (((contMDiffOn_invFun_of_isLocalDiffeomorph hD hDi).comp
    hc.contMDiff.contMDiffOn subset_rfl).contDiffOn.comp ofRealCLM.contDiff.contDiffOn
      fun t ht' => ht')
  have hys : ContDiffOn ℝ ∞ y O := imCLM.contDiff.comp_contDiffOn hγs
  have hdy : ContinuousOn (deriv y) O := hys.continuousOn_deriv_of_isOpen hO (by simp)
  have hγ₀ : γ t₀ = ⟨a₀, 1⟩ := by simp only [hγ, ← h0, leftInverse_invFun hDi _]
  have hγ₁ : γ t₁ = ⟨a₁, 1⟩ := by simp only [hγ, ← h1, leftInverse_invFun hDi _]
  obtain ⟨δ₀, hδ₀, θ₀, hθ₀s, hθ₀1, hθ₀⟩ := exists_inverse_of_deriv_ne_zero
    (hdy.isOpen_inter_preimage hO isOpen_Ioi) (hys.mono inter_subset_left)
    (show t₀ ∈ O ∩ deriv y ⁻¹' Ioi 0 from ⟨⟨_, h0⟩, d0⟩) fun t ht' => ne_of_gt ht'.2
  obtain ⟨δ₁, hδ₁, θ₁, hθ₁s, hθ₁1, hθ₁⟩ := exists_inverse_of_deriv_ne_zero
    (hdy.isOpen_inter_preimage hO isOpen_Iio) (hys.mono inter_subset_left)
    (show t₁ ∈ O ∩ deriv y ⁻¹' Iio 0 from ⟨⟨_, h1⟩, d1⟩) fun t ht' => ne_of_lt ht'.2
  rw [show y t₀ = 1 by simp [hy, hγ₀]] at hθ₀ hθ₀s hθ₀1
  rw [show y t₁ = 1 by simp [hy, hγ₁]] at hθ₁ hθ₁s hθ₁1
  refine ⟨ρ / 2, by linarith, fun w hw => ?_⟩
  -- heights so near to one that the feet are short
  have hev : ∀ (θ : ℝ → ℝ) (δ t a : ℝ), 0 < δ → ContDiffOn ℝ ∞ θ (ball 1 δ) → θ 1 = t →
      t ∈ O → γ t = ⟨a, 1⟩ →
      ∀ᶠ s in 𝓝 (1 : ℝ), s ∈ ball 1 δ ∧ |θ s - t| < ρ ∧ |(γ (θ s)).re - a| < w / 2 := by
    intro θ δ t a hδ hθ he htO hγt
    have hb : ball (1 : ℝ) δ ∈ 𝓝 1 := ball_mem_nhds 1 hδ
    have hcθ : ContinuousAt θ 1 := hθ.continuousOn.continuousAt hb
    have hcγ : ContinuousAt (fun s => (γ (θ s)).re) 1 := (continuous_re.continuousAt).comp
      ((he.symm ▸ hγs.continuousOn.continuousAt (hO.mem_nhds htO) :
        ContinuousAt γ (θ 1)).comp hcθ)
    filter_upwards [hb, hcθ.preimage_mem_nhds (he.symm ▸ ball_mem_nhds t hρ),
      hcγ.preimage_mem_nhds (show ball a (w / 2) ∈ 𝓝 ((γ (θ 1)).re) by
        rw [he, hγt]; exact ball_mem_nhds a (by linarith [hw.1]))] with s hs h₁ h₂
    exact ⟨hs, by simpa [Real.dist_eq, he] using h₁, h₂⟩
  obtain ⟨σ, hσ, hev'⟩ := Metric.eventually_nhds_iff.1
    ((hev θ₀ δ₀ t₀ a₀ hδ₀ hθ₀s hθ₀1 ⟨_, h0⟩ hγ₀).and (hev θ₁ δ₁ t₁ a₁ hδ₁ hθ₁s hθ₁1 ⟨_, h1⟩ hγ₁))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < σ / 2 by linarith)] with η hη
  have hnear : ∀ r ∈ Icc (-1 : ℝ) 2, dist (1 + η * r) 1 < σ := fun r hr => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hη.1]
    have : |r| ≤ 2 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
    nlinarith [hη.1, hη.2, abs_nonneg r]
  -- the parameter along the arc and the sideways shift
  set s₀ : ℝ → ℝ := fun r => θ₀ (1 + η * r)
  set s₁ : ℝ → ℝ := fun r => θ₁ (1 + η * (1 - r))
  have hJ : ∀ r ∈ Ioo (-(1 / 4) : ℝ) (5 / 4),
      (1 + η * r ∈ ball 1 δ₀ ∧ |s₀ r - t₀| < ρ ∧ |(γ (s₀ r)).re - a₀| < w / 2) ∧
      (1 + η * (1 - r) ∈ ball 1 δ₁ ∧ |s₁ r - t₁| < ρ ∧ |(γ (s₁ r)).re - a₁| < w / 2) :=
    fun r hr => ⟨(hev' (hnear r ⟨by linarith [hr.1], by linarith [hr.2]⟩)).1,
      (hev' (hnear (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)).2⟩
  have hd : ∀ r ∈ Ioo (-(1 / 4) : ℝ) (5 / 4),
      HasDerivAt s₀ (η * (deriv y (s₀ r))⁻¹) r ∧
      HasDerivAt s₁ (η * -(deriv y (s₁ r))⁻¹) r := fun r hr => by
    obtain ⟨⟨hb₀, -⟩, hb₁, -⟩ := hJ r hr
    constructor
    · refine ((hθ₀ _ hb₀).2.2.comp r
        (((hasDerivAt_id' r).const_mul η).const_add (1 : ℝ))).congr_deriv ?_
      simp only [s₀]; ring
    · refine ((hθ₁ _ hb₁).2.2.comp r
        ((((hasDerivAt_id' r).const_sub (1 : ℝ)).const_mul η).const_add (1 : ℝ))).congr_deriv ?_
      simp only [s₁]; ring
  obtain ⟨G, hG, hGi, hlo, hhi, hmid, hcov⟩ := exists_bandParameter (s₀ := s₀) (s₁ := s₁)
    (k₀ := fun r => (γ (s₀ r)).re - a₀) (k₁ := fun r => a₁ - (γ (s₁ r)).re) hw.1
    (by linarith [hw.2]) hρt (fun r hr => by
      obtain ⟨⟨hb₀, -, -⟩, hb₁, -, -⟩ := hJ r hr
      have e₀ : ContDiffAt ℝ ∞ s₀ r := (hθ₀s.contDiffAt (isOpen_ball.mem_nhds hb₀)).comp r
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
      have e₁ : ContDiffAt ℝ ∞ s₁ r := (hθ₁s.contDiffAt (isOpen_ball.mem_nhds hb₁)).comp r
        (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)))
      exact ⟨e₀, e₁, (reCLM.contDiff.contDiffAt.comp r ((show ContDiffAt ℝ ∞ γ (s₀ r) from
        hγs.contDiffAt (hO.mem_nhds (hθ₀ _ hb₀).1.1)).comp r e₀)).sub contDiffAt_const,
        contDiffAt_const.sub (reCLM.contDiff.contDiffAt.comp r ((show ContDiffAt ℝ ∞ γ (s₁ r) from
          hγs.contDiffAt (hO.mem_nhds (hθ₁ _ hb₁).1.1)).comp r e₁))⟩)
    (fun r hr => ⟨(hJ r hr).1.2.1, (hJ r hr).2.2.1, (hJ r hr).1.2.2, by
      simpa only [abs_sub_comm a₁] using (hJ r hr).2.2.2⟩)
    (fun r hr => by
      obtain ⟨⟨hb₀, -, -⟩, hb₁, -, -⟩ := hJ r hr
      rw [(hd r hr).1.deriv, (hd r hr).2.deriv]
      exact ⟨mul_pos hη.1 (inv_pos.2 (hθ₀ _ hb₀).1.2),
        mul_pos hη.1 (neg_pos.2 (inv_lt_zero.2 (hθ₁ _ hb₁).1.2))⟩)
    (by simp [s₀, hθ₀1]) (by simp [s₁, hθ₁1])
  have hBat : ∀ z ∈ bandStrip, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ B (G z) := fun z hz =>
    hBs.contMDiffAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hG z hz).2.2)
  refine ⟨B ∘ G, fun z hz =>
      ((hBat z hz).comp z (hG z hz).1.contMDiffAt).contMDiffWithinAt,
    hBi.comp hGi fun z hz => (hG z hz).2.2, fun z hz => ?_, fun z hz hr => ?_,
    fun z hz hr => ?_, fun z hz hr => hBout _ (hG z hz).2.2 (hmid z hz hr),
    fun z hz => hBV (hG z hz).2.2, ?_⟩
  · rw [mfderiv_comp z ((hBat z hz).mdifferentiableAt (by simp))
      ((hG z hz).1.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hBd _ (hG z hz).2.2).comp (hG z hz).2.1
  · obtain ⟨⟨hb, hρ₀, -⟩, -⟩ := hJ z.re hz.1
    have e := hlo z (by linarith)
    rw [comp_apply, hB₀ _ (hG z hz).2.2 (by rw [e]; exact hρ₀), e]
    refine congrArg D (Complex.ext ?_ ?_)
    · simp only [sub_re, ofReal_re]
      show (γ (s₀ z.re)).re - _ = _
      ring
    · simp only [sub_im, ofReal_im, sub_zero]
      exact (hθ₀ _ hb).2.1
  · obtain ⟨-, hb, hρ₁, -⟩ := hJ z.re hz.1
    have e := hhi z (by linarith)
    rw [comp_apply, hB₁ _ (hG z hz).2.2 (by rw [e]; exact hρ₁), e]
    refine congrArg D (Complex.ext ?_ ?_)
    · simp only [add_re, ofReal_re]
      show (γ (s₁ z.re)).re + _ = _
      ring
    · simp only [add_im, ofReal_im, add_zero]
      exact (hθ₁ _ hb).2.1
  · rintro _ ⟨t, htI, rfl⟩
    obtain ⟨z, hz, hzim, hGz⟩ := hcov t htI
    exact ⟨z, ⟨hz, hzim⟩, by rw [comp_apply, hGz]; exact hBax t htI⟩

end Canon
