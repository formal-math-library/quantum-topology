/-
The multiplicities of a functional at a crossing of two curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Hat
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Multiple

/-!
# The multiplicities at a crossing

* `SeibergWitten.HeegaardPlug.exists_quadrants`: the multiplicities in the four quarters.
-/

open Filter Set Topology FloerAnalysis.CPT Complex
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivative of a product of a function of the real and one of the imaginary part. -/
theorem fderiv_re_mul_im {u v : ℝ → ℝ} {u' v' : ℝ} {z : ℂ} (hu : HasDerivAt u u' z.re)
    (hv : HasDerivAt v v' z.im) (a : ℂ) :
    fderiv ℝ (fun w : ℂ => u w.re * v w.im) z a = u' * v z.im * a.re + u z.re * v' * a.im := by
  have h1 : HasFDerivAt (fun w : ℂ => u w.re) (u' • reCLM) z :=
    hu.comp_hasFDerivAt z reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => v w.im) (v' • imCLM) z :=
    hv.comp_hasFDerivAt z imCLM.hasFDerivAt
  rw [show (fun w : ℂ => u w.re * v w.im) = (fun w : ℂ => u w.re) * fun w : ℂ => v w.im from rfl,
    (h1.mul h2).fderiv]
  simp
  ring

/-- The one-form `u(x) v(y) dy`. -/
def imForm (u v : ℝ → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ := (u w.re * v w.im) • imCLM

/-- The one-form `-u(x) v(y) dx`. -/
def reForm (u v : ℝ → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ := -(u w.re * v w.im) • reCLM

/-- A product of smooth functions of the two parts is smooth. -/
theorem contDiff_re_mul_im {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun w : ℂ => u w.re * v w.im :=
  (hu.comp reCLM.contDiff).mul (hv.comp imCLM.contDiff)

/-- The exterior derivative of `u(x) v(y) dy`. -/
theorem planarCurl_imForm {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {u' : ℝ → ℝ}
    (h : ∀ t, HasDerivAt u (u' t) t) : planarCurl (imForm u v) = fun z => u' z.re * v z.im := by
  funext z
  have h1 := planarCurl_reIm (A := fun _ => 0) (z := z) (differentiableAt_const (0 : ℝ))
    ((contDiff_re_mul_im hu hv).differentiable (by simp) z)
  simp only [zero_smul, zero_add] at h1
  refine h1.trans ?_
  rw [fderiv_re_mul_im (h _) ((hv.differentiable (by simp) _).hasDerivAt)]
  simp

/-- The exterior derivative of `-u(x) v(y) dx`. -/
theorem planarCurl_reForm {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {v' : ℝ → ℝ}
    (h : ∀ t, HasDerivAt v (v' t) t) : planarCurl (reForm u v) = fun z => u z.re * v' z.im := by
  funext z
  have h1 := planarCurl_reIm (B := fun _ => 0) (z := z)
    ((contDiff_re_mul_im hu hv).neg.differentiable (by simp) z) (differentiableAt_const (0 : ℝ))
  simp only [zero_smul, add_zero] at h1
  refine h1.trans ?_
  rw [fderiv_fun_neg, neg_apply,
    fderiv_re_mul_im ((hu.differentiable (by simp) _).hasDerivAt) (h _)]
  simp

/-- The halves of the interval on which the sides of the hat live. -/
def side (i : Bool) : Set ℝ := if i then Icc (1 / 8) (3 / 8) else Icc (-3 / 8) (-1 / 8)

/-- The sides lie in the interval. -/
theorem side_subset (i : Bool) : side i ⊆ Icc (-3 / 8) (3 / 8) := by
  cases i
  · exact Icc_subset_Icc (by norm_num) (by norm_num)
  · exact Icc_subset_Icc (by norm_num) (by norm_num)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The two-form `u(x) v(y) dx dy` in a chart. -/
def boxDensity (φ : OpenPartialHomeomorph S ℂ) (u v : ℝ → ℝ) : S → ℝ :=
  localDensity φ fun z => u z.re * v z.im

/-- These two-forms are additive in the first function. -/
theorem boxDensity_sub_left (φ : OpenPartialHomeomorph S ℂ) (u₁ u₂ v : ℝ → ℝ) :
    boxDensity φ (fun t => u₁ t - u₂ t) v = boxDensity φ u₁ v - boxDensity φ u₂ v := by
  funext p
  by_cases hp : p ∈ φ.source
  · simp [boxDensity, localDensity, indicator_of_mem hp, sub_mul]
  · simp [boxDensity, localDensity, indicator_of_notMem hp]

/-- These two-forms are additive in the second function. -/
theorem boxDensity_sub_right (φ : OpenPartialHomeomorph S ℂ) (u v₁ v₂ : ℝ → ℝ) :
    boxDensity φ u (fun t => v₁ t - v₂ t) = boxDensity φ u v₁ - boxDensity φ u v₂ := by
  funext p
  by_cases hp : p ∈ φ.source
  · simp [boxDensity, localDensity, indicator_of_mem hp, sub_mul, mul_sub]
  · simp [boxDensity, localDensity, indicator_of_notMem hp]

variable [RiemannSurface S] {φ : OpenPartialHomeomorph S ℂ} {L J : (S → ℝ) →ₗ[ℝ] ℝ}

/-- **The four multiplicities at a crossing.** A functional that vanishes on the differentials of
the one-forms without periods along the two axes of a chart has a multiplicity in every quarter. The
sums over opposite quarters agree, and if all four vanish, the functional vanishes on a two-form
that is positive at the crossing. -/
theorem exists_quadrants [CompactSpace S]
    (hJ0 : ∀ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam → J (curl lam) = 0)
    (hJ : ∀ c, IsSmoothDensity c → (∀ p, 0 ≤ c p) → (∃ p, c p ≠ 0) → 0 < J c)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    {Q : Set ℂ} (hQ : Icc (-3 / 8) (3 / 8) ×ℂ Icc (-3 / 8) (3 / 8) = Q) (hR : Q ⊆ φ.target)
    (hdet : ∀ p ∈ φ.source, 0 < planeDet (funJac φ p))
    (hL : ∀ (M : ℂ → ℂ →L[ℝ] ℝ) (P : ℂ → ℝ), ContDiff ℝ ∞ M → ContDiff ℝ ∞ P → (∀ w ∉ Q, M w = 0) →
      (∀ w ∉ Q, P w = 0) → (∀ w, w.im = 0 → M w 1 = 0) →
        (∀ w, w.re = 0 → M w I = fderiv ℝ P w I) → L (curl (localForm φ M)) = 0) :
    ∃ r : Bool → Bool → ℝ,
      (∀ i j, IsMultiple L J (φ.source ∩ φ ⁻¹' (side i ×ℂ side j)) (r i j)) ∧
      r true true + r false false = r true false + r false true ∧
      ((∀ i j, r i j = 0) → ∃ c, IsSmoothDensity c ∧ (∀ p, 0 ≤ c p) ∧ 0 < c (φ.symm 0) ∧
        L c = 0) := by
  obtain ⟨f, h, hf, hh, hd, hf0, hf1, hf2, hh0, hh1, hh2, hh3⟩ := exists_hat
  have hQc : IsCompact Q := hQ ▸ isCompact_Icc.reProdIm isCompact_Icc
  have hside : ∀ i, ∃ a b, a < b ∧ side i = Icc a b ∧ (0 : ℝ) ∉ Icc a b := by
    rintro (_ | _)
    · exact ⟨_, _, by norm_num, rfl, fun h => by norm_num at h⟩
    · exact ⟨_, _, by norm_num, rfl, fun h => by norm_num at h⟩
  have hsub : ∀ i j, side i ×ℂ side j ⊆ Q := fun i j w hw =>
    hQ ▸ ⟨side_subset i hw.1, side_subset j hw.2⟩
  have hh4 : ∀ i, ∀ t ∉ side i, h i t = 0 := by
    rintro (_ | _) t ht
    · exact hh2 t ht
    · exact hh3 t ht
  have hr : ∀ i j, ∃ r, IsMultiple L J (φ.source ∩ φ ⁻¹' (side i ×ℂ side j)) r := by
    intro i j
    have hsub' := hsub i j
    obtain ⟨a, b, hab, h1, h0⟩ := hside i
    obtain ⟨a', b', hab', h1', h0'⟩ := hside j
    rw [h1, h1'] at hsub' ⊢
    refine exists_isMultiple hJ0 hJ hφ hab hab' (hsub'.trans hR) fun M hM hM0 =>
      hL M 0 hM contDiff_const (fun w hw => hM0 w fun h => hw (hsub' h)) (fun _ _ => rfl)
        (fun w hw => ?_) fun w hw => ?_
    · rw [hM0 w fun h => h0' (hw ▸ h.2)]
      rfl
    · rw [hM0 w fun h => h0 (hw ▸ h.1)]
      simp
  choose r hr using hr
  have hzero : ∀ {u v : ℝ → ℝ}, (∀ t ∉ Icc (-3 / 8) (3 / 8), u t = 0) →
      (∀ t ∉ Icc (-3 / 8) (3 / 8), v t = 0) → ∀ w ∉ Q, u w.re * v w.im = 0 := by
    intro u v hu hv w hw
    rw [← hQ, mem_reProdIm, not_and_or] at hw
    rcases hw with hw | hw
    · rw [hu _ hw, zero_mul]
    · rw [hv _ hw, mul_zero]
  have him : ∀ {u v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ContDiff ℝ ∞ (imForm u v) :=
    fun hu hv => (contDiff_re_mul_im hu hv).smul contDiff_const
  have hre : ∀ {u v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ContDiff ℝ ∞ (reForm u v) :=
    fun hu hv => (contDiff_re_mul_im hu hv).neg.smul contDiff_const
  have him0 : ∀ {u v : ℝ → ℝ}, (∀ t ∉ Icc (-3 / 8) (3 / 8), u t = 0) →
      (∀ t ∉ Icc (-3 / 8) (3 / 8), v t = 0) → ∀ w ∉ Q, imForm u v w = 0 := fun hu hv w hw => by
    rw [imForm, hzero hu hv w hw, zero_smul]
  have hre0 : ∀ {u v : ℝ → ℝ}, (∀ t ∉ Icc (-3 / 8) (3 / 8), u t = 0) →
      (∀ t ∉ Icc (-3 / 8) (3 / 8), v t = 0) → ∀ w ∉ Q, reForm u v w = 0 := fun hu hv w hw => by
    rw [reForm, hzero hu hv w hw, neg_zero, zero_smul]
  have hIm : ∀ {u u' v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → (∀ t, HasDerivAt u (u' t) t) →
      (∀ t ∉ Icc (-3 / 8) (3 / 8), u t = 0) → (∀ t ∉ Icc (-3 / 8) (3 / 8), v t = 0) →
      boxDensity φ u' v = curl (localForm φ (imForm u v)) := fun hu hv hd hu0 hv0 => by
    rw [curl_localForm hφ hQc hR (him hu hv) (him0 hu0 hv0), planarCurl_imForm hu hv hd]
    rfl
  have hRe : ∀ {u v v' : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → (∀ t, HasDerivAt v (v' t) t) →
      (∀ t ∉ Icc (-3 / 8) (3 / 8), u t = 0) → (∀ t ∉ Icc (-3 / 8) (3 / 8), v t = 0) →
      boxDensity φ u v' = curl (localForm φ (reForm u v)) := fun hu hv hd hu0 hv0 => by
    rw [curl_localForm hφ hQc hR (hre hu hv) (hre0 hu0 hv0), planarCurl_reForm hu hv hd]
    rfl
  set k : ℝ → ℝ := fun t => h false t - h true t with hk
  have hks : ContDiff ℝ ∞ k := (hh _).sub (hh _)
  have hh5 : ∀ i, ∀ t ∉ Icc (-3 / 8) (3 / 8), h i t = 0 := fun i t ht =>
    hh4 i t fun h' => ht (side_subset i h')
  have hk0 : ∀ t ∉ Icc (-3 / 8) (3 / 8), k t = 0 := fun t ht => by simp [hk, hh5 _ t ht]
  -- the integrals over the quadrants agree
  have jA : ∀ j, J (boxDensity φ (h true) (h j)) = J (boxDensity φ (h false) (h j)) := fun j => by
    have h1 := hJ0 _ (isSmoothForm_localForm hφ hQc hR (him hf (hh j)) (him0 hf0 (hh5 j)))
    rw [← hIm hf (hh j) hd hf0 (hh5 j), boxDensity_sub_left, map_sub] at h1
    linarith
  have jB : ∀ i, J (boxDensity φ (h i) (h true)) = J (boxDensity φ (h i) (h false)) := fun i => by
    have h1 := hJ0 _ (isSmoothForm_localForm hφ hQc hR (hre (hh i) hf) (hre0 (hh5 i) hf0))
    rw [← hRe (hh i) hf hd (hh5 i) hf0, boxDensity_sub_right, map_sub] at h1
    linarith
  have hbox : ∀ {u v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (∀ t ∉ Icc (-3 / 8) (3 / 8), u t = 0) → (∀ t ∉ Icc (-3 / 8) (3 / 8), v t = 0) →
        IsSmoothDensity (boxDensity φ u v) := fun hu hv hu0 hv0 =>
    isSmoothDensity_localDensity hφ hQc hR (contDiff_re_mul_im hu hv) (hzero hu0 hv0)
  have hpos : ∀ {u v : ℝ → ℝ}, (∀ t, 0 ≤ u t) → (∀ t, 0 ≤ v t) → ∀ p, 0 ≤ boxDensity φ u v p :=
    fun hu hv p => by
      by_cases hp : p ∈ φ.source
      · rw [boxDensity, localDensity, indicator_of_mem hp]
        exact mul_nonneg (mul_nonneg (hu _) (hv _)) (hdet p hp).le
      · rw [boxDensity, localDensity, indicator_of_notMem hp]
  have hval : ∀ {u v : ℝ → ℝ} {w : ℂ}, w ∈ Q → 0 < u w.re → 0 < v w.im →
      0 < boxDensity φ u v (φ.symm w) := fun {u v w} hw hu hv => by
    have hp := φ.map_target (hR hw)
    rw [boxDensity, localDensity, indicator_of_mem hp, φ.right_inv (hR hw)]
    exact mul_pos (mul_pos hu hv) (hdet _ hp)
  have hj : 0 < J (boxDensity φ (h true) (h true)) := by
    obtain ⟨t, ht⟩ := hh1 true
    have ht' : t ∈ Icc (-3 / 8) (3 / 8) := by_contra fun h' => ht (hh5 true t h')
    have ht0 : 0 < h true t := (hh0 true t).lt_of_ne' ht
    exact hJ _ (hbox (hh _) (hh _) (hh5 _) (hh5 _)) (hpos (hh0 _) (hh0 _))
      ⟨_, (hval (w := ⟨t, t⟩) (hQ ▸ ⟨ht', ht'⟩) ht0 ht0).ne'⟩
  have hrL : ∀ {i j} {u v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → (∀ t ∉ side i, u t = 0) →
      (∀ t ∉ side j, v t = 0) → L (boxDensity φ u v) = r i j * J (boxDensity φ u v) := by
    intro i j u v hu hv hu0 hv0
    refine hr i j _ (hbox hu hv (fun t ht => hu0 t fun h' => ht (side_subset i h'))
      fun t ht => hv0 t fun h' => ht (side_subset j h')) (φ.symm '' (side i ×ℂ side j)) ?_ ?_ ?_
    · refine IsCompact.image_of_continuousOn ?_ (φ.continuousOn_symm.mono ((hsub i j).trans hR))
      obtain ⟨a, b, -, h1, -⟩ := hside i
      obtain ⟨a', b', -, h1', -⟩ := hside j
      exact h1 ▸ h1' ▸ isCompact_Icc.reProdIm isCompact_Icc
    · rintro _ ⟨w, hw, rfl⟩
      have hwt := hR (hsub i j hw)
      exact ⟨φ.map_target hwt, by rwa [mem_preimage, φ.right_inv hwt]⟩
    · refine fun p hp => localDensity_eq_zero (fun w hw => ?_) hp
      rcases not_and_or.1 (mt mem_reProdIm.2 hw) with h' | h'
      · rw [hu0 _ h', zero_mul]
      · rw [hv0 _ h', mul_zero]
  refine ⟨r, hr, ?_, fun h0 => ⟨boxDensity φ f f, hbox hf hf hf0 hf0, hpos hf1 hf1, ?_, ?_⟩⟩
  · have h1 := hL (imForm f k) (fun w => f w.re * f w.im) (him hf hks) (contDiff_re_mul_im hf hf)
      (him0 hf0 hk0) (hzero hf0 hf0) (fun w _ => by simp [imForm]) fun w _ => by
        rw [fderiv_re_mul_im (hd _) (hd _)]
        simp [imForm, hk]
    rw [← hIm hf hks hd hf0 hk0, boxDensity_sub_left, boxDensity_sub_right, boxDensity_sub_right,
      map_sub, map_sub, map_sub, hrL (hh _) (hh _) (hh4 false) (hh4 false),
      hrL (hh _) (hh _) (hh4 false) (hh4 true), hrL (hh _) (hh _) (hh4 true) (hh4 false),
      hrL (hh _) (hh _) (hh4 true) (hh4 true), ← jB true, ← jA false, ← jB true, ← jA true] at h1
    refine mul_right_cancel₀ hj.ne' ?_
    linarith
  · exact hval (hQ ▸ by constructor <;> norm_num) hf2 hf2
  · set m : ℝ → ℝ := fun t => t * h true t - t * h false t with hm
    have hn : ∀ i, ContDiff ℝ ∞ fun t => t * h i t := fun i => contDiff_id.mul (hh i)
    have hn0 : ∀ i, ∀ t ∉ side i, t * h i t = 0 := fun i t ht => by rw [hh4 i t ht, mul_zero]
    have hms : ContDiff ℝ ∞ m := (hn _).sub (hn _)
    have hm0 : ∀ t ∉ Icc (-3 / 8) (3 / 8), m t = 0 := fun t ht => by simp [hm, hh5 _ t ht]
    have hE : ContDiff ℝ ∞ fun t => t * f t := contDiff_id.mul hf
    have hE0 : ∀ t ∉ Icc (-3 / 8) (3 / 8), t * f t = 0 := fun t ht => by rw [hf0 t ht, mul_zero]
    have hEd : ∀ t, HasDerivAt (fun t => t * f t) (f t - m t) t := fun t =>
      ((hasDerivAt_id t).mul (hd t)).congr_deriv (by simp [hm]; ring)
    have e1 : L (boxDensity φ f f) = L (boxDensity φ f m) := by
      have h1 := hL (reForm f fun t => t * f t) 0 (hre hf hE) contDiff_const (hre0 hf0 hE0)
        (fun _ _ => rfl) (fun w hw => by simp [reForm, hw]) fun w _ => by simp [reForm]
      rw [← hRe hf hE hEd hf0 hE0, boxDensity_sub_right, map_sub] at h1
      linarith
    have e2 : L (boxDensity φ f m) = L (boxDensity φ m m) := by
      have h1 := hL (imForm (fun t => t * f t) m) 0 (him hE hms) contDiff_const (him0 hE0 hm0)
        (fun _ _ => rfl) (fun w hw => by simp [imForm]) fun w hw => by simp [imForm, hw]
      rw [← hIm hE hms hEd hE0 hm0, boxDensity_sub_left, map_sub] at h1
      linarith
    rw [e1, e2, boxDensity_sub_left, boxDensity_sub_right, boxDensity_sub_right,
      map_sub, map_sub, map_sub, hrL (hn _) (hn _) (hn0 true) (hn0 true),
      hrL (hn _) (hn _) (hn0 true) (hn0 false), hrL (hn _) (hn _) (hn0 false) (hn0 true),
      hrL (hn _) (hn _) (hn0 false) (hn0 false)]
    simp [h0]

end SeibergWitten.HeegaardPlug
