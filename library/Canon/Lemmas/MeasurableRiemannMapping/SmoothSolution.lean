/-
The Beltrami equation with a smooth coefficient on the whole plane.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Degree
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Smooth solutions of the Beltrami equation on the plane

Let `μ` be smooth with `‖μ‖ < 1` and let `u` be locally an `L¹` limit of smooth `u n` with
`∂̄(u n) - μ (1 + ∂(u n)) → 0`, continuous outside a disc and tending to zero at infinity.  In
isothermal coordinates of `μ` the function `z + u` is holomorphic almost everywhere, so it has a
smooth representative `F`.  As `F` is open and stays at bounded distance from the identity, its
rescalings are nearly the identity, hence injective, and it is a diffeomorphism of the plane.

## Main statements

* `MeasurableRiemannMapping.exists_coordinate`: isothermal coordinates on the plane.
* `MeasurableRiemannMapping.injective_of_norm_sub_le`: injectivity from bounded distance.
* `MeasurableRiemannMapping.exists_smooth_solution`: the solution.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace MeasurableRiemannMapping

/-- A smooth coefficient of length less than one has smooth isothermal coordinates near each
point of the plane. -/
theorem exists_coordinate {μ : ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) (hb : ∀ z, ‖μ z‖ < 1) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ z₀ ∈ V ∧ Bornology.IsBounded V ∧
      ContDiffOn ℝ ∞ g V ∧ InjOn g V ∧
      (∀ z ∈ V, normSq (wirtingerBar g z) < normSq (wirtinger g z)) ∧
      ∀ z ∈ V, wirtingerBar g z = μ z * wirtinger g z := by
  obtain ⟨e, he₀, -, hes, -, heq⟩ := FloerAnalysis.Beltrami.exists_isothermal
    (μ := fun p : ℝ × ℂ => μ p.2) isOpen_univ (hμ.comp contDiff_snd).contDiffOn
    (mem_univ ((0 : ℝ), z₀)) (hb z₀)
  set ι : ℂ → ℝ × ℂ := fun z => (0, z)
  have hιd : ∀ z, HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ ℂ) z := fun z =>
    (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
  have hιc : ContDiff ℝ ∞ ι := (ContinuousLinearMap.inr ℝ ℝ ℂ).contDiff
  set g : ℂ → ℂ := fun z => (e (ι z)).2
  set V := ι ⁻¹' e.source ∩ ball z₀ 1
  have hV : IsOpen V := (e.open_source.preimage hιc.continuous).inter isOpen_ball
  have hd : ∀ z ∈ V, wirtinger g z = FloerAnalysis.Beltrami.dzAt (fun q => (e q).2) (ι z) ∧
      wirtingerBar g z = FloerAnalysis.Beltrami.dbarAt (fun q => (e q).2) (ι z) := by
    intro z hz
    have h1 : DifferentiableAt ℝ (fun q => (e q).2) (ι z) :=
      ((hes.differentiableOn (by simp)).differentiableAt
        (e.open_source.mem_nhds hz.1)).snd
    have h2 : HasFDerivAt g _ z := h1.hasFDerivAt.comp z (hιd z)
    simp [wirtinger, wirtingerBar, h2.fderiv, FloerAnalysis.Beltrami.dzAt,
      FloerAnalysis.Beltrami.dbarAt]
  refine ⟨g, V, hV, ⟨he₀, mem_ball_self one_pos⟩, isBounded_ball.subset inter_subset_right,
    (contDiff_snd.comp_contDiffOn hes).comp hιc.contDiffOn fun z hz => hz.1, ?_, ?_, ?_⟩
  · intro a ha b hb' hab
    have h1 : (e (ι a)).1 = (e (ι b)).1 := by rw [(heq _ ha.1).1, (heq _ hb'.1).1]
    have := e.injOn ha.1 hb'.1 (Prod.ext h1 hab)
    exact congrArg Prod.snd this
  · intro z hz
    obtain ⟨-, hlt, hne, hbel⟩ := heq _ hz.1
    rw [(hd z hz).1, (hd z hz).2, hbel, normSq_mul]
    have h1 : normSq (μ z) < 1 := by
      rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (μ z), hb z]
    exact mul_lt_of_lt_one_left (normSq_pos.2 hne) h1
  · intro z hz
    rw [(hd z hz).1, (hd z hz).2]
    exact (heq _ hz.1).2.2.2

/-- A function holomorphic in coordinates is still one after a rescaling of the plane. -/
theorem isHolomorphicInCoordinates_rescale {F : ℂ → ℂ}
    (hF : IsHolomorphicInCoordinates F univ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsHolomorphicInCoordinates (fun z => (ρ : ℂ)⁻¹ * F (ρ * z)) univ := by
  intro p _
  obtain ⟨g, V, k, hV, hpV, -, hg, hpos, hk, he⟩ := hF (ρ * p) trivial
  set m : ℂ → ℂ := fun z => (ρ : ℂ) * z
  have hm : ContDiff ℝ 1 m := contDiff_const.mul contDiff_id
  have himg : (g ∘ m) '' (m ⁻¹' V) ⊆ g '' V := by
    rw [image_comp]
    exact image_mono (image_preimage_subset m V)
  refine ⟨g ∘ m, m ⁻¹' V, fun w => (ρ : ℂ)⁻¹ * k w, hV.preimage hm.continuous, hpV,
    subset_univ _, hg.comp hm.contDiffOn (mapsTo_preimage m V), fun z hz => ?_,
    (hk.mono himg).const_mul _, fun z hz => congrArg ((ρ : ℂ)⁻¹ * ·) (he hz)⟩
  obtain ⟨c1, c2⟩ := wirtinger_comp_holomorphic (u := g) (w := m)
    ((hg.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hz))
    (differentiableAt_id.const_mul _)
  have hd : deriv m z = ρ := by simp [m]
  rw [c1, c2, hd, conj_ofReal, normSq_mul, normSq_mul]
  exact mul_lt_mul_of_pos_right (hpos (m z) hz) (normSq_pos.2 (by exact_mod_cast hρ.ne'))

/-- A function holomorphic in coordinates on the plane at bounded distance from the identity is
injective: its rescalings are close to the identity. -/
theorem injective_of_norm_sub_le {F : ℂ → ℂ} (hF : IsHolomorphicInCoordinates F univ) {M : ℝ}
    (hM : ∀ z, ‖F z - z‖ ≤ M) : Injective F := by
  intro p q hpq
  set ρ : ℝ := max (max (200 * M) (4 * ‖p‖)) (max (4 * ‖q‖) 1)
  have hρM : 200 * M ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρp : 4 * ‖p‖ ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρq : 4 * ‖q‖ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hnorm : ‖(ρ : ℂ)⁻¹‖ = ρ⁻¹ := by simp [abs_of_pos hρ]
  have hinj := (isHolomorphicInCoordinates_rescale hF hρ).injOn_ball isOpen_univ
    isPreconnected_univ (δ := 1 / 200) le_rfl (subset_univ _) fun z _ => by
      have h : (ρ : ℂ)⁻¹ * F (ρ * z) - z = (ρ : ℂ)⁻¹ * (F (ρ * z) - ρ * z) := by
        field_simp
      rw [h, norm_mul, hnorm]
      calc ρ⁻¹ * ‖F (ρ * z) - ρ * z‖ ≤ ρ⁻¹ * (ρ / 200) :=
            mul_le_mul_of_nonneg_left ((hM _).trans (by linarith)) (by positivity)
        _ = 1 / 200 := by field_simp
  have hmem : ∀ w : ℂ, 4 * ‖w‖ ≤ ρ → (ρ : ℂ)⁻¹ * w ∈ ball (0 : ℂ) (1 / 2) := fun w hw => by
    rw [mem_ball_zero_iff, norm_mul, hnorm, inv_mul_lt_iff₀ hρ]
    linarith [norm_nonneg w]
  have := hinj (hmem p hρp) (hmem q hρq) (by simp [mul_inv_cancel_left₀ hρ', hpq])
  simpa [hρ'] using this

/-- A function holomorphic in coordinates on the plane at bounded distance from the identity is
onto. -/
theorem surjective_of_norm_sub_le {F : ℂ → ℂ} (hF : IsHolomorphicInCoordinates F univ) {M : ℝ}
    (hM : ∀ z, ‖F z - z‖ ≤ M) : Surjective F := by
  intro w
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hne : ∃ x ∈ (univ : Set ℂ), ∃ y ∈ (univ : Set ℂ), F x ≠ F y := by
    refine ⟨0, trivial, (2 * M + 1 : ℝ), trivial, fun h => ?_⟩
    have h2 := hM ((2 * M + 1 : ℝ) : ℂ)
    rw [← h] at h2
    have h3 := norm_le_norm_add_norm_sub' ((2 * M + 1 : ℝ) : ℂ) (F 0)
    rw [norm_sub_rev, norm_real, Real.norm_of_nonneg (by linarith)] at h3
    have h4 := hM 0
    rw [sub_zero] at h4
    linarith
  have hw : w ∈ ball (0 : ℂ) (2 * M + ‖w‖ + 1 - M) :=
    mem_ball_zero_iff.2 (by linarith [norm_nonneg w])
  obtain ⟨z, -, hz⟩ := hF.ball_subset_image isOpen_univ isPreconnected_univ hne hM0
    (by linarith [norm_nonneg w]) (subset_univ _) (fun z _ => hM z) hw
  exact ⟨z, hz⟩

/-- **The smooth solution.** -/
theorem exists_smooth_solution {μ : ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) (hb : ∀ z, ‖μ z‖ < 1)
    {u : ℂ → ℂ} {un : ℕ → ℂ → ℂ} (hu : LocallyIntegrable u) (hun : ∀ n, ContDiff ℝ 1 (un n))
    (hlim : ∀ r, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r, ‖un n z - u z‖) atTop (𝓝 0))
    (hdef : ∀ r, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r,
      ‖wirtingerBar (un n) z - μ z * (1 + wirtinger (un n) z)‖) atTop (𝓝 0))
    {R : ℝ} (hfar : ContinuousOn u {z | R < ‖z‖}) (hzero : Tendsto u (cocompact ℂ) (𝓝 0)) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ Bijective F ∧
      (∀ z, wirtingerBar F z = μ z * wirtinger F z ∧
        normSq (wirtingerBar F z) < normSq (wirtinger F z)) ∧
      (fun z => F z - z) =ᵐ[volume] u ∧ Tendsto (fun z => F z - z) (cocompact ℂ) (𝓝 0) := by
  classical
  choose g V hV hzV hVb hg hgi hpos hbel using exists_coordinate hμ hb
  set F₀ : ℂ → ℂ := fun z => z + u z
  set Fn : ℕ → ℂ → ℂ := fun n z => z + un n z
  have hW : ∀ c, ∃ r, V c ⊆ closedBall 0 r := fun c => (hVb c).subset_closedBall 0
  have hμc : Continuous μ := hμ.continuous
  have hFn : ∀ n, ContDiff ℝ 1 (Fn n) := fun n => contDiff_id.add (hun n)
  have hwc : ∀ n, Continuous (wirtinger (Fn n)) ∧ Continuous (wirtingerBar (Fn n)) := fun n => by
    simpa [continuousOn_univ] using continuousOn_wirtinger isOpen_univ (hFn n).contDiffOn
  have hdefect : ∀ n z, wirtingerBar (Fn n) z - μ z * wirtinger (Fn n) z =
      wirtingerBar (un n) z - μ z * (1 + wirtinger (un n) z) := fun n z => by
    obtain ⟨h1, h2⟩ := wirtinger_add (f := fun w : ℂ => w) (z := z) differentiableAt_id
      ((hun n).differentiable one_ne_zero z)
    obtain ⟨i1, i2⟩ := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z)
      differentiableAt_id
    simp only [Fn, h1, h2, i1, i2, deriv_id'']
    ring
  have hF₀ : ∀ r, IntegrableOn F₀ (closedBall 0 r) := fun r =>
    (continuous_id.locallyIntegrable.add hu).integrableOn_isCompact (isCompact_closedBall _ _)
  have hlocal : ∀ c, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (g c '' V c) ∧
      F₀ =ᵐ[volume.restrict (V c)] k ∘ g c := by
    intro c
    obtain ⟨r, hr⟩ := hW c
    have hint : ∀ {f : ℂ → ℂ}, Continuous f → IntegrableOn f (V c) := fun hf =>
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set hr
    refine exists_differentiableOn_comp_ae_eq (Fn := Fn) (hV c) ((hg c).of_le (by simp)) (hgi c)
      (hpos c) (hbel c) ((hF₀ r).mono_set hr) hFn (fun n => hint (hFn n).continuous)
      (fun n => hint ((hwc n).2.sub (hμc.mul (hwc n).1))) ?_ ?_
    · refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_) (hlim r)
      refine le_of_eq_of_le ?_ (setIntegral_mono_set ?_ ?_ (Eventually.of_forall hr))
      · exact integral_congr_ae (Eventually.of_forall fun z => by simp [Fn, F₀])
      · exact ((((hun n).continuous.locallyIntegrable).sub hu).integrableOn_isCompact
          (isCompact_closedBall _ _)).norm
      · exact Eventually.of_forall fun z => norm_nonneg _
    · refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_) (hdef r)
      simp only [← hdefect]
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun z => norm_nonneg _)
        (Eventually.of_forall hr)
      exact (((hwc n).2.sub (hμc.mul (hwc n).1)).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))
  choose k hk hae using hlocal
  have hkc : ∀ c, ContDiffOn ℝ ∞ (k c ∘ g c) (V c) := fun c => by
    have hW := IsHolomorphicInCoordinates.isOpen_image_of_normSq_lt (hV c)
      ((hg c).of_le (by simp)) (hpos c)
    exact (((hk c).contDiffOn hW).restrict_scalars ℝ).comp (hg c) (mapsTo_image _ _)
  have hagree : ∀ a b, EqOn (k a ∘ g a) (k b ∘ g b) (V a ∩ V b) := fun a b => by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ((hV a).inter (hV b))
      ((hkc a).continuousOn.mono inter_subset_left) ((hkc b).continuousOn.mono inter_subset_right)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae a)
      (s := V a ∩ V b), ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae b)
      (s := V a ∩ V b)] with z h1 h2
    exact h1.symm.trans h2
  set F : ℂ → ℂ := fun z => k z (g z z)
  have hFk : ∀ c, EqOn F (k c ∘ g c) (V c) := fun c z hz => hagree z c ⟨hzV z, hz⟩
  have hsmooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun z =>
    ((hkc z).contDiffAt ((hV z).mem_nhds (hzV z))).congr_of_eventuallyEq
      ((hFk z).eventuallyEq_of_mem ((hV z).mem_nhds (hzV z)))
  have hholo : IsHolomorphicInCoordinates F univ := fun c _ =>
    ⟨g c, V c, k c, hV c, hzV c, subset_univ _, (hg c).of_le (by simp), hpos c, hk c, hFk c⟩
  have hFu : F =ᵐ[volume] F₀ := by
    obtain ⟨S, hS, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
    have hall : ∀ᵐ z, ∀ c ∈ S, z ∈ V c → F₀ z = F z :=
      (ae_ball_iff hS).2 fun c _ => by
        filter_upwards [(ae_restrict_iff' (hV c).measurableSet).1 (hae c)] with z hz hzc
        exact (hz hzc).trans (hFk c hzc).symm
    filter_upwards [hall] with z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1
      (hcov.symm.subset (mem_iUnion.2 ⟨z, hzV z⟩) : z ∈ ⋃ c ∈ S, V c)
    exact (hz c hc hzc).symm
  have hfar' : EqOn F F₀ {z | R < ‖z‖} :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hFu)
      (isOpen_lt continuous_const continuous_norm) hsmooth.continuous.continuousOn
      (continuousOn_id.add hfar)
  have hout : ∀ᶠ z in cocompact ℂ, R < ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R
  have htend : Tendsto (fun z => F z - z) (cocompact ℂ) (𝓝 0) := by
    refine hzero.congr' (hout.mono fun z hz => ?_)
    simp [hfar' hz, F₀]
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖F z - z‖ ≤ M := by
    obtain ⟨C, hC, hCs⟩ := mem_cocompact.1 ((htend.norm).eventually
      (Iio_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)))
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn
      (hsmooth.continuous.sub continuous_id).continuousOn
    exact ⟨max M 1, fun z => (em (z ∈ C)).elim (fun h => (hM z h).trans (le_max_left _ _))
      fun h => (le_of_lt (hCs h : ‖F z - z‖ < 1)).trans (le_max_right _ _)⟩
  have hinj := injective_of_norm_sub_le hholo hM
  refine ⟨F, hsmooth, ⟨hinj, surjective_of_norm_sub_le hholo hM⟩, fun z => ?_, ?_, htend⟩
  · have hWo := IsHolomorphicInCoordinates.isOpen_image_of_normSq_lt (hV z)
      ((hg z).of_le (by simp)) (hpos z)
    have hkinj : InjOn (k z) (g z '' V z) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩ hab
      exact congrArg (g z) (hinj ((hFk z ha).trans (hab.trans (hFk z hb').symm)))
    have hd := (hk z).differentiableAt (hWo.mem_nhds (mem_image_of_mem _ (hzV z)))
    have hne := deriv_ne_zero_of_injOn hWo (hk z) hkinj (mem_image_of_mem _ (hzV z))
    obtain ⟨e1, e2⟩ := wirtinger_congr ((hFk z).eventuallyEq_of_mem ((hV z).mem_nhds (hzV z)))
    obtain ⟨c1, c2⟩ := wirtinger_comp (hd.restrictScalars ℝ)
      (((hg z).differentiableOn (by simp)).differentiableAt ((hV z).mem_nhds (hzV z)))
    obtain ⟨k1, k2⟩ := wirtinger_of_differentiableAt hd
    rw [e1, e2, c1, c2, k1, k2, zero_mul, zero_mul, add_zero, add_zero, normSq_mul, normSq_mul]
    refine ⟨by rw [hbel z z (hzV z)]; ring, ?_⟩
    exact mul_lt_mul_of_pos_left (hpos z z (hzV z)) (normSq_pos.2 hne)
  · filter_upwards [hFu] with z hz
    simp [hz, F₀]

end MeasurableRiemannMapping
