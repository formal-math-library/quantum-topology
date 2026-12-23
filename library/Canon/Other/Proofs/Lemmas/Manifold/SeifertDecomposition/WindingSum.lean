import Canon.Other.Proofs.Lemmas.Analysis.PlaneWedge
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The windings at the zeros of a function on a closed surface add up to zero

If a smooth complex function on a closed oriented surface is, near each of its zeros and in a
positive disc about it, a power of the coordinate or of its conjugate, then the winding numbers of
these powers have sum zero: the pullback of the two-form `d(h(|z|²) dθ)` is exact and is
concentrated near the zeros.

## Main results

* `Canon.sum_winding_eq_zero`
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : ClosedOrientedManifold 2}

namespace IsPositiveDiscChart

variable {c d : ℂ → S.carrier}

/-- The change from one positive disc to another. -/
private theorem exists_change (hc : IsPositiveDiscChart S c) (hd : IsPositiveDiscChart S d) :
    ∃ g : ℂ → ℂ, (∀ z ∈ c ⁻¹' range d, d (g z) = c z ∧ c =ᶠ[𝓝 z] d ∘ g ∧
      DifferentiableAt ℝ g z) ∧ InjOn g (c ⁻¹' range d) ∧
        g '' (c ⁻¹' range d) = d ⁻¹' range c := by
  have hcd : ∀ z ∈ c ⁻¹' range d, d (Function.invFun d (c z)) = c z := fun z hz =>
    Function.invFun_eq hz
  refine ⟨Function.invFun d ∘ c, fun z hz => ⟨hcd z hz, ?_, ?_⟩, fun z hz w hw e => ?_, ?_⟩
  · exact eventually_of_mem ((hd.isOpen_range.preimage hc.contMDiff.continuous).mem_nhds hz)
      fun w hw => (hcd w hw).symm
  · have h : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.invFun d) (c z) :=
      (hd.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hd.injective).contMDiffOn_invFun
        |>.contMDiffAt (hd.isOpen_range.mem_nhds hz)
    exact (h.comp z (hc.contMDiff z)).contDiffAt.differentiableAt (by simp)
  · exact hc.injective ((hcd z hz).symm.trans ((congrArg d e).trans (hcd w hw)))
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, (hcd z hz).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, ⟨w, hz.symm⟩, by
        simpa [hz] using Function.leftInverse_invFun hd.injective w⟩

end IsPositiveDiscChart

/-- A density: a coefficient in every positive disc, continuous and changing by the Jacobian. -/
private structure IsDensity (S : ClosedOrientedManifold 2) (D : (ℂ → S.carrier) → ℂ → ℝ) :
    Prop where
  continuous : ∀ c, IsPositiveDiscChart S c → Continuous (D c)
  change : ∀ c d, IsPositiveDiscChart S c → IsPositiveDiscChart S d → ∀ (g : ℂ → ℂ) (z : ℂ),
    c =ᶠ[𝓝 z] d ∘ g → DifferentiableAt ℝ g z → D c z = (fderiv ℝ g z).det * D d (g z)

namespace IsDensity

variable {D : (ℂ → S.carrier) → ℂ → ℝ}

private theorem integral_change (hD : IsDensity S D) {c d : ℂ → S.carrier}
    (hc : IsPositiveDiscChart S c) (hd : IsPositiveDiscChart S d) {v : S.carrier → ℝ}
    (hv : ∀ x, v x ≠ 0 → x ∈ range c ∧ x ∈ range d) :
    ∫ z, v (c z) * D c z = ∫ z, v (d z) * D d z := by
  obtain ⟨g, hg, hinj, himg⟩ := hc.exists_change hd
  have hU : MeasurableSet (c ⁻¹' range d) :=
    (hd.isOpen_range.preimage hc.contMDiff.continuous).measurableSet
  have e₁ : ∫ z, v (c z) * D c z = ∫ z in c ⁻¹' range d, v (c z) * D c z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      mul_eq_zero_of_left (by_contra fun h => hz (hv (c z) h).2) _).symm
  have e₂ : ∫ z, v (d z) * D d z = ∫ z in d ⁻¹' range c, v (d z) * D d z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      mul_eq_zero_of_left (by_contra fun h => hz (hv (d z) h).1) _).symm
  rw [e₁, e₂, ← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU (f' := fderiv ℝ g)
      (fun z hz => (hg z hz).2.2.hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hU fun z hz => ?_
  obtain ⟨he, heq, hdiff⟩ := hg z hz
  simp only [smul_eq_mul, abs_of_pos (hc.det_fderiv_pos hd heq hdiff), he,
    hD.change c d hc hd g z heq hdiff]
  ring

private theorem integrable (hD : IsDensity S D) {c : ℂ → S.carrier} (hc : IsPositiveDiscChart S c)
    {v : S.carrier → ℝ} (hv : Continuous v) (hs : tsupport v ⊆ range c) :
    Integrable fun z => v (c z) * D c z :=
  ((hv.comp hc.contMDiff.continuous).mul (hD.continuous c hc)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (hc.isOpenEmbedding.isInducing.isCompact_preimage'
      (isClosed_tsupport v).isCompact hs) fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport (show c z ∉ tsupport v from hz)])

end IsDensity

variable {κ : Type} [Fintype κ] {c : κ → ℂ → S.carrier}

private theorem isDensity_wedgeCoefficient {g u : S.carrier → ℝ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g)
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) :
    IsDensity S fun c => wedgeCoefficient (g ∘ c) (u ∘ c) where
  continuous c hc := by
    have h : ∀ (a : S.carrier → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a → ∀ v : ℂ,
        Continuous fun z => fderiv ℝ (a ∘ c) z v := fun a ha v =>
      ((ha.comp hc.contMDiff).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((h g hg 1).mul (h u hu _)).sub ((h g hg _).mul (h u hu 1))
  change c d _ hd g' z he hg' := by
    rw [wedgeCoefficient_congr (he.fun_comp g) (he.fun_comp u)]
    exact wedgeCoefficient_comp (a := g ∘ d) (b := u ∘ d)
      ((hg.comp hd.contMDiff).contDiff.differentiable (by simp) _)
      ((hu.comp hd.contMDiff).contDiff.differentiable (by simp) _) hg'

/-- The wedge of two differentials has integral zero over a closed surface. -/
private theorem sum_integral_wedgeCoefficient_eq_zero (hc : ∀ k, IsPositiveDiscChart S (c k))
    (ρ : κ → S.carrier → ℝ) (hρ : ∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ k))
    (hρs : ∀ k, tsupport (ρ k) ⊆ range (c k)) (hρ1 : ∀ x, ∑ k, ρ k x = 1)
    {g u : S.carrier → ℝ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g)
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) :
    ∑ k, ∫ z, ρ k (c k z) * wedgeCoefficient (g ∘ c k) (u ∘ c k) z = 0 := by
  classical
  let gl : κ → S.carrier → ℝ := fun l x => ρ l x * g x
  have hgl : ∀ l, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (gl l) := fun l => (hρ l).mul hg
  have hD : ∀ l, IsDensity S fun c => wedgeCoefficient (gl l ∘ c) (u ∘ c) := fun l =>
    isDensity_wedgeCoefficient (hgl l) hu
  have hgls : ∀ l, tsupport (gl l) ⊆ range (c l) := fun l =>
    tsupport_mul_subset_left.trans (hρs l)
  -- a wedge vanishes off the support of its first function
  have hzero : ∀ l k z, wedgeCoefficient (gl l ∘ c k) (u ∘ c k) z ≠ 0 → c k z ∈ range (c l) :=
    fun l k z hne => by
      by_contra hz
      refine hne ?_
      have : gl l ∘ c k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [((isClosed_tsupport (gl l)).isOpen_compl.preimage
          (hc k).contMDiff.continuous).mem_nhds fun hm => hz (hgls l hm)] with y hy
        exact image_eq_zero_of_notMem_tsupport (f := gl l) hy
      simp [wedgeCoefficient, this.fderiv_eq]
  have hsum : ∀ k z, wedgeCoefficient (g ∘ c k) (u ∘ c k) z =
      ∑ l, wedgeCoefficient (gl l ∘ c k) (u ∘ c k) z := fun k z => by
    have hd : ∀ l ∈ Finset.univ, DifferentiableAt ℝ (gl l ∘ c k) z := fun l _ =>
      ((hgl l).comp (hc k).contMDiff).contDiff.differentiable (by simp) z
    have he : fderiv ℝ (g ∘ c k) z = ∑ l, fderiv ℝ (gl l ∘ c k) z := by
      rw [← fderiv_sum hd]
      congr 1
      funext y
      simp [gl, ← Finset.sum_mul, hρ1]
    simp [wedgeCoefficient, he, Finset.sum_mul, Finset.sum_sub_distrib]
  calc ∑ k, ∫ z, ρ k (c k z) * wedgeCoefficient (g ∘ c k) (u ∘ c k) z
      = ∑ k, ∑ l, ∫ z, ρ k (c k z) * wedgeCoefficient (gl l ∘ c k) (u ∘ c k) z :=
        Finset.sum_congr rfl fun k _ => by
          simp only [hsum, Finset.mul_sum]
          exact integral_finsetSum _ fun l _ => (hD l).integrable (hc k) (hρ k).continuous (hρs k)
    _ = ∑ k, ∑ l, ∫ z, ρ k (c l z) * wedgeCoefficient (gl l ∘ c l) (u ∘ c l) z := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hv : ∀ x, (range (c l)).indicator (ρ k) x ≠ 0 → x ∈ range (c k) ∧ x ∈ range (c l) :=
          fun x hx => ⟨hρs k (subset_tsupport _ fun h => hx (by simp [indicator_apply, h])),
            mem_of_indicator_ne_zero hx⟩
        calc ∫ z, ρ k (c k z) * wedgeCoefficient (gl l ∘ c k) (u ∘ c k) z
            = ∫ z, (range (c l)).indicator (ρ k) (c k z) *
                wedgeCoefficient (gl l ∘ c k) (u ∘ c k) z :=
              integral_congr_ae (Eventually.of_forall fun z => by
                by_cases h : c k z ∈ range (c l)
                · simp [indicator_of_mem h]
                · simp [by_contra fun hne => h (hzero l k z hne)])
          _ = ∫ z, (range (c l)).indicator (ρ k) (c l z) *
                wedgeCoefficient (gl l ∘ c l) (u ∘ c l) z := (hD l).integral_change (hc k) (hc l) hv
          _ = _ := by simp
    _ = ∑ l, ∫ z, wedgeCoefficient (gl l ∘ c l) (u ∘ c l) z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← integral_finsetSum]
        · simp [← Finset.sum_mul, hρ1]
        · intro k _
          refine (((hρ k).continuous.comp (hc l).contMDiff.continuous).mul
            ((hD l).continuous _ (hc l))).integrable_of_hasCompactSupport (HasCompactSupport.intro
              ((hc l).isOpenEmbedding.isInducing.isCompact_preimage'
                (isClosed_tsupport (gl l)).isCompact (hgls l)) fun z hz => ?_)
          have : gl l ∘ c l =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [((isClosed_tsupport (gl l)).isOpen_compl.preimage
              (hc l).contMDiff.continuous).mem_nhds hz] with y hy
            exact image_eq_zero_of_notMem_tsupport (f := gl l) hy
          simp [wedgeCoefficient, this.fderiv_eq]
    _ = 0 := Finset.sum_eq_zero fun l _ => integral_wedgeCoefficient_eq_zero
        (((hgl l).comp (hc l).contMDiff).contDiff.of_le (WithTop.coe_le_coe.2 le_top))
        ((hu.comp (hc l).contMDiff).contDiff.of_le (WithTop.coe_le_coe.2 le_top))
        (HasCompactSupport.intro ((hc l).isOpenEmbedding.isInducing.isCompact_preimage'
          (isClosed_tsupport (gl l)).isCompact (hgls l)) fun z hz =>
            image_eq_zero_of_notMem_tsupport (f := gl l) hz)

omit [Fintype κ] in
/-- The pullback of the profile's two-form along a function on the surface is the sum of two
wedges. -/
private theorem pullback_eq_wedgeCoefficient {h : ℝ → ℝ} (hh : IsProfile h) {G : ℂ → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℝ G z) :
    wedgeCoefficient (profileFormRe h ∘ G) (Complex.reCLM ∘ G) z +
        wedgeCoefficient (profileFormIm h ∘ G) (Complex.imCLM ∘ G) z =
      (fderiv ℝ G z).det * profileDensity h (G z) := by
  rw [wedgeCoefficient_comp (hh.contDiff_profileFormRe.differentiable (by simp) _)
      Complex.reCLM.differentiableAt hG,
    wedgeCoefficient_comp (hh.contDiff_profileFormIm.differentiable (by simp) _)
      Complex.imCLM.differentiableAt hG, ← hh.curl_profileForm]
  simp only [wedgeCoefficient, ContinuousLinearMap.fderiv]
  simp
  ring

/-- If a smooth function on a closed surface is a power with winding number `w i` of the
coordinate in disjoint positive discs about its zeros, the winding numbers have sum zero. -/
theorem sum_winding_eq_zero {ι : Type*} [Fintype ι] {F : S.carrier → ℂ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F) {φ : ι → ℂ → S.carrier}
    (hφ : ∀ i, IsPositiveDiscChart S (φ i))
    (hdisj : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) {w : ι → ℤ}
    (hzero : ∀ x, F x = 0 → ∃ i, φ i 0 = x)
    (hmodel : ∀ i, ∀ᶠ z in 𝓝 0, F (φ i z) = windingPower (w i) z) : ∑ i, w i = 0 := by
  classical
  -- small discs about the zeros, and a profile that is `1` outside them
  have hr : ∀ i, ∃ r > 0, r ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) r, F (φ i z) = windingPower (w i) z :=
    fun i => by
      obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.1 (hmodel i)
      exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
        fun z hz => hs z (ball_subset_ball (min_le_left _ _) hz)⟩
  choose r hr hr1 hm using hr
  let B : ι → Set S.carrier := fun i => φ i '' ball 0 (r i)
  have hBo : ∀ i, IsOpen (B i) := fun i => (hφ i).isOpenEmbedding.isOpenMap _ isOpen_ball
  have hK : IsCompact (⋃ i, B i)ᶜ := (isOpen_iUnion hBo).isClosed_compl.isCompact
  obtain ⟨m, hm0, hmF⟩ := hK.exists_forall_le' (f := fun x => Complex.normSq (F x)) (a := 0)
    (Complex.continuous_normSq.comp hF.continuous).continuousOn fun x hx =>
      Complex.normSq_pos.2 fun h0 => hx <| by
        obtain ⟨i, rfl⟩ := hzero x h0
        exact mem_iUnion.2 ⟨i, 0, mem_ball_self (hr i), rfl⟩
  obtain ⟨a, ha0, ha1, ham, har⟩ : ∃ a > 0, a ≤ 1 ∧ a < m ∧
      ∀ i, a < (r i ^ 2) ^ (w i).natAbs := by
    have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ a < m ∧ ∀ i, a < (r i ^ 2) ^ (w i).natAbs :=
      eventually_mem_nhdsWithin.and <| eventually_nhdsWithin_of_eventually_nhds <|
        (eventually_le_nhds one_pos).and <| (eventually_lt_nhds hm0).and <|
          eventually_all.2 fun i => eventually_lt_nhds (pow_pos (pow_pos (hr i) 2) _)
    obtain ⟨a, ha⟩ := h.exists
    exact ⟨a, ha⟩
  obtain ⟨h, hh, hone, hpos⟩ := exists_integral_profileDensity_pos ha0 ha1
  have hvan : ∀ y, a < Complex.normSq y → profileDensity h y = 0 := fun y hy => by
    have he : h =ᶠ[𝓝 (Complex.normSq y)] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds hy).mono fun s hs => hone s hs.le
    simp [profileDensity, he.deriv_eq]
  -- a finite cover by discs with a partition of unity
  choose ch hch hch0 _ using fun x => exists_isPositiveDiscChart S x (univ_mem (f := 𝓝 x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => range (ch x))
    (fun x => (hch x).isOpen_range) fun x _ => mem_iUnion.2 ⟨x, 0, hch0 x⟩
  obtain ⟨ρ, hρs⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (fun x : t => range (ch x)) (fun x => (hch x).isOpen_range) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  let c : t → ℂ → S.carrier := fun k => ch k
  have hc : ∀ k, IsPositiveDiscChart S (c k) := fun k => hch k
  let D : (ℂ → S.carrier) → ℂ → ℝ := fun c z =>
    (fderiv ℝ (F ∘ c) z).det * profileDensity h (F (c z))
  have hre := isDensity_wedgeCoefficient (hh.contDiff_profileFormRe.contMDiff.comp hF)
    (Complex.reCLM.contDiff.contMDiff.comp hF)
  have him := isDensity_wedgeCoefficient (hh.contDiff_profileFormIm.contMDiff.comp hF)
    (Complex.imCLM.contDiff.contMDiff.comp hF)
  have hDeq : ∀ c, IsPositiveDiscChart S c → ∀ z, D c z =
      wedgeCoefficient ((profileFormRe h ∘ F) ∘ c) ((Complex.reCLM ∘ F) ∘ c) z +
        wedgeCoefficient ((profileFormIm h ∘ F) ∘ c) ((Complex.imCLM ∘ F) ∘ c) z := fun c hc z =>
    (pullback_eq_wedgeCoefficient hh ((hF.comp hc.contMDiff).contDiff.differentiable (by simp) z)).symm
  have hD : IsDensity S D := by
    refine ⟨fun c hc => ?_, fun c d hc hd g z he hg => ?_⟩
    · exact ((hre.continuous c hc).add (him.continuous c hc)).congr fun z => (hDeq c hc z).symm
    · rw [hDeq c hc, hDeq d hd, mul_add]
      exact congrArg₂ (· + ·) (hre.change c d hc hd g z he hg) (him.change c d hc hd g z he hg)
  have hρ1 : ∀ x, ∑ k, ρ k x = 1 := fun x =>
    (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ x))
  have hint : ∀ {g u : S.carrier → ℝ}, IsDensity S (fun c => wedgeCoefficient (g ∘ c) (u ∘ c)) → ∀ k,
      Integrable fun z => ρ k (c k z) * wedgeCoefficient (g ∘ c k) (u ∘ c k) z := fun hd k =>
    hd.integrable (hc k) (ρ k).contMDiff.continuous (hρs k)
  have htotal : ∑ k, ∫ z, ρ k (c k z) * D (c k) z = 0 := by
    have e : ∀ k, ∫ z, ρ k (c k z) * D (c k) z =
        (∫ z, ρ k (c k z) * wedgeCoefficient ((profileFormRe h ∘ F) ∘ c k) ((Complex.reCLM ∘ F) ∘ c k) z) +
          ∫ z, ρ k (c k z) *
            wedgeCoefficient ((profileFormIm h ∘ F) ∘ c k) ((Complex.imCLM ∘ F) ∘ c k) z := fun k => by
      rw [← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hDeq _ (hc k), mul_add]
      exacts [hint hre k, hint him k]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib,
      sum_integral_wedgeCoefficient_eq_zero hc (fun k => ρ k)
        (fun k => (ρ k).contMDiff) hρs hρ1 (hh.contDiff_profileFormRe.contMDiff.comp hF)
        (Complex.reCLM.contDiff.contMDiff.comp hF),
      sum_integral_wedgeCoefficient_eq_zero hc (fun k => ρ k)
        (fun k => (ρ k).contMDiff) hρs hρ1 (hh.contDiff_profileFormIm.contMDiff.comp hF)
        (Complex.imCLM.contDiff.contMDiff.comp hF), add_zero]
  -- the density is concentrated in the small discs
  have hBdisj : ∀ i j x, x ∈ B i → x ∈ B j → i = j := fun i j x hi hj =>
    by_contra fun hne => disjoint_left.1 (hdisj hne) (image_subset_range _ _ hi)
      (image_subset_range _ _ hj)
  have hsplit : ∀ k z, ρ k (c k z) * D (c k) z =
      ∑ i, (B i).indicator (ρ k) (c k z) * D (c k) z := fun k z => by
    by_cases hz : ∃ i, c k z ∈ B i
    · obtain ⟨i, hi⟩ := hz
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [indicator_of_notMem fun h => hj (hBdisj j i _ h hi), zero_mul]) (by simp),
        indicator_of_mem hi]
    · have h0 : D (c k) z = 0 := mul_eq_zero_of_right _ <| hvan _ <|
        ham.trans_le (hmF _ fun hx => hz (mem_iUnion.1 hx))
      simp [h0]
  have hi1 : ∀ i k, Integrable fun z => (B i).indicator (ρ k) (c k z) * D (c k) z := fun i k => by
    refine ((hD.integrable (hc k) (ρ k).contMDiff.continuous (hρs k)).indicator
      ((hBo i).preimage (hc k).contMDiff.continuous).measurableSet).congr
        (Eventually.of_forall fun z => ?_)
    by_cases hz : c k z ∈ B i <;> simp [c, hz]
  have hmem : ∀ i z, φ i z ∈ B i ↔ z ∈ ball (0 : ℂ) (r i) := fun i z =>
    (hφ i).injective.mem_set_image
  have hi2 : ∀ i, ∀ k : t, Integrable fun z => (B i).indicator (ρ k) (φ i z) * D (φ i) z :=
    fun i k => by
    refine (((hD.continuous _ (hφ i)).mul ((ρ k).contMDiff.continuous.comp
      (hφ i).contMDiff.continuous)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) (r i)) |>.mono_set ball_subset_closedBall
        |>.integrable_indicator measurableSet_ball).congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball (0 : ℂ) (r i)
    · simp [hz, (hmem i z).2 hz, mul_comm]
    · simp [hz, mt (hmem i z).1 hz]
  have hdisc : ∀ i, ∫ z, (B i).indicator (fun _ => (1 : ℝ)) (φ i z) * D (φ i) z =
      w i * ∫ z, profileDensity h z := fun i => by
    rw [← integral_profileDensity_windingPower hh]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball (0 : ℂ) (r i)
    · have he : F ∘ φ i =ᶠ[𝓝 z] windingPower (w i) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz) (hm i)
      simp only [B, indicator_of_mem (mem_image_of_mem _ hz), one_mul, D, he.fderiv_eq,
        hm i z hz]
    · simp only
      rw [indicator_of_notMem (mt (hmem i z).1 hz), zero_mul, hvan _ ?_, mul_zero]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
      rw [Complex.normSq_eq_norm_sq, norm_windingPower, ← pow_mul, mul_comm, pow_mul]
      exact (har i).trans_le (pow_le_pow_left₀ (sq_nonneg _)
        (pow_le_pow_left₀ (hr i).le hz 2) _)
  have key : (∑ i, (w i : ℝ)) * ∫ z, profileDensity h z = 0 := by
    rw [Finset.sum_mul, ← htotal, Finset.sum_congr rfl fun k _ => (integral_congr_ae
      (Eventually.of_forall (hsplit k))).trans (integral_finsetSum _ fun i _ => hi1 i k),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (w i : ℝ) * ∫ z, profileDensity h z
        = ∑ k, ∫ z, (B i).indicator (ρ k) (φ i z) * D (φ i) z := by
          rw [← hdisc, ← integral_finsetSum _ fun k _ => hi2 i k]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only
          rw [← Finset.sum_mul]
          by_cases hz : φ i z ∈ B i
          · simp only [indicator_of_mem hz, hρ1]
          · simp [hz]
      _ = ∑ k, ∫ z, (B i).indicator (ρ k) (c k z) * D (c k) z :=
          Finset.sum_congr rfl fun k _ => hD.integral_change (hφ i) (hc k) fun x hx =>
            ⟨image_subset_range _ _ (mem_of_indicator_ne_zero hx),
              hρs k (subset_tsupport _ fun h0 => hx (by simp [indicator_apply, h0]))⟩
  exact_mod_cast (mul_eq_zero.1 key).resolve_right hpos.ne'

end Canon

end
