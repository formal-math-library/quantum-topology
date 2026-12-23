/-
Readings of forms on pairs at the absolute heights.
-/
import Canon.Lemmas.Manifold.Propagator.ModelSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpAbsolute
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashedKernel

/-!
# Readings at the absolute heights

A smooth form on pairs and two heights, taken at the absolute heights, is read near a pair with
a point on the seam by charts of the seam at the feet, a chart at a point off the seam and the
heights as a smooth form of these and of their absolute values, so as a form of sharp orders
below one half, with the differential at the absolute heights.  The same holds of a smooth form
on pairs.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isHalfReading_of_absolute`: the reading by a
  parametrisation.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isHalfReading_absolutePullback_both`,
  `isHalfReading_absolutePullback_fst`, `isHalfReading_absolutePullback_snd`.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isHalfReading_both_of_isSmoothFormOn`,
  `isHalfReading_fst_of_isSmoothFormOn`, `isHalfReading_snd_of_isSmoothFormOn`.
-/

open Set Filter Function Manifold Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- A smooth change of a height into a short interval which keeps small heights. -/
theorem exists_heightCut {η : ℝ} (hη : 0 < η) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ a, |β a| < η) ∧ ∀ a, |a| < η / 4 → β a = a := by
  let f : ContDiffBump (0 : ℝ) := ⟨η / 4, η / 2, by linarith, by linarith⟩
  refine ⟨fun a => a * f a, contDiff_id.mul f.contDiff, fun a => ?_, fun a ha => ?_⟩
  · dsimp only
    by_cases ha : η / 2 ≤ |a|
    · rw [f.zero_of_le_dist (by simpa [Real.dist_eq] using ha), mul_zero, abs_zero]
      exact hη
    · rw [abs_mul, abs_of_nonneg (f.nonneg (x := a))]
      refine (mul_le_of_le_one_right (abs_nonneg a) f.le_one).trans_lt ?_
      linarith [not_le.1 ha]
  · simp only [f.one_of_mem_closedBall
      (show a ∈ Metric.closedBall (0 : ℝ) f.rIn by simpa [Real.dist_eq] using ha.le), mul_one]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {Y : Type*} {foot : N → Y} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
  {R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ}
  {R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {x₀ : N} {h : ι → N → ℝ}

omit [IsManifold I ∞ N] in
/-- Zero forms have a reading. -/
theorem isHalfReading_of_eventually_eq_zero (hh : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i))
    (h0 : ∀ i, h i x₀ = 0) (hR : ∀ᶠ y in 𝓝 x₀, R y = 0 ∧ R' y = 0) :
    IsHalfReading I foot R R' x₀ h := by
  have he : ∀ᶠ y in 𝓝 x₀, (R y = 0 ∧ R' y = 0) ∧ ∀ i, |h i y| < 1 :=
    hR.and (eventually_all.2 fun i => (hh i).continuous.abs.continuousAt.eventually_lt
      continuousAt_const (by simp [h0 i]))
  obtain ⟨Ω, hΩ, hΩo, hx⟩ := eventually_nhds_iff.1 he
  have hz : ∀ (q : ℕ), (signFamily
      (0 : EuclideanSpace ℝ (Fin 0) × ((ι → ℝ) × (ι → ℝ)) →
        (EuclideanSpace ℝ (Fin 0) × ((ι → ℝ) × (ι → ℝ))) [⋀^Fin q]→L[ℝ] ℝ)) = 0 := fun q =>
    funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl
  have hsharp : ∀ q : ℕ, IsSharp (finBasis ℝ (EuclideanSpace ℝ (Fin 0))) univ (0 : ℝ)
      (0 : EuclideanSpace ℝ (Fin 0) × (ι → ℝ) →
        (EuclideanSpace ℝ (Fin 0) × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ) := fun q =>
    hz q ▸ isSharp_signFamily isOpen_univ contDiffOn_const
  refine ⟨0, fun _ => 0, Ω, univ, 1, 0, 0, 0, ⟨hΩo, hx, one_pos, fun y hy i => (hΩ y hy).2 i⟩,
    ⟨contMDiffOn_const, mapsTo_univ _ _, fun _ _ _ _ _ => rfl⟩,
    ⟨by norm_num, hsharp p, hsharp (p + 1)⟩, ⟨contDiffOn_const, fun z _ => ?_⟩,
    fun y hy => ?_, fun y hy => ?_⟩
  · exact (congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)
      (congrFun (fderiv_const 0) z)).trans (map_zero _)
  · rw [(hΩ y hy).1.1]
    exact (congrFun (Manifold.pullback_zero _) y).symm
  · rw [(hΩ y hy).1.2]
    exact (congrFun (Manifold.pullback_zero _) y).symm

variable {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type*}
  [TopologicalSpace HZ] {J : ModelWithCorners ℝ EZ HZ} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace HZ Z] [IsManifold J ∞ Z] {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [FiniteDimensional ℝ X₀] {Ω₀ : Set Z} {K : (z : Z) → TangentSpace J z [⋀^Fin p]→L[ℝ] ℝ}
  {K' : (z : Z) → TangentSpace J z [⋀^Fin (p + 1)]→L[ℝ] ℝ}

omit [IsManifold I ∞ N] in
/-- **The reading by a parametrisation.** -/
theorem isHalfReading_of_absolute (hΩ₀ : IsOpen Ω₀) (hK : Manifold.IsSmoothFormOn J Ω₀ K)
    (hd : ∀ z ∈ Ω₀, Manifold.extDeriv J K z = K' z)
    {O : Set (X₀ × ((ι → ℝ) × (ι → ℝ)))} {Ψ : X₀ × ((ι → ℝ) × (ι → ℝ)) → Z} (hO : IsOpen O)
    (hΨ : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, X₀ × ((ι → ℝ) × (ι → ℝ))) J ∞ Ψ z) (hΨO : MapsTo Ψ O Ω₀)
    (hh : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i)) (h0 : ∀ i, h i x₀ = 0)
    {φ : N → X₀} {Ω : Set N} (hΩ : IsOpen Ω) (hx : x₀ ∈ Ω) (hx₀ : (φ x₀, 0) ∈ O)
    (hφ : ContMDiffOn I 𝓘(ℝ, X₀) ∞ φ Ω)
    (hfoot : ∀ y ∈ Ω, ∀ y' ∈ Ω, foot y = foot y' → φ y = φ y')
    (hread : ∀ y ∈ Ω, R y = Manifold.pullback I J (fun z => Ψ (φ z,
      ((fun i => h i z), fun i => (SignType.sign (h i y) : ℝ) * h i z))) K y)
    (hread' : ∀ y ∈ Ω, R' y = Manifold.pullback I J (fun z => Ψ (φ z,
      ((fun i => h i z), fun i => (SignType.sign (h i y) : ℝ) * h i z))) K' y) :
    IsHalfReading I foot R R' x₀ h := by
  classical
  obtain ⟨u, v, hu, hux, hv, hv0, huv⟩ := mem_nhds_prod_iff'.1 (hO.mem_nhds hx₀)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 hv0
  obtain ⟨β, hβ, hβη, hβid⟩ := exists_heightCut hη
  set e : X₀ ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ X₀)) := toEuclidean
  set X := EuclideanSpace ℝ (Fin (finrank ℝ X₀))
  set κ : X × ((ι → ℝ) × (ι → ℝ)) → X₀ × ((ι → ℝ) × (ι → ℝ)) :=
    fun z => (e.symm z.1, ((fun i => β (z.2.1 i)), fun i => β (z.2.2 i))) with hκ
  have hκs : ContDiff ℝ ∞ κ :=
    (e.symm.contDiff.comp contDiff_fst).prodMk
      ((contDiff_pi.2 fun i => hβ.comp ((contDiff_apply ℝ ℝ i).comp
        (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_pi.2 fun i => hβ.comp ((contDiff_apply ℝ ℝ i).comp
          (contDiff_snd.comp contDiff_snd))))
  set U : Set X := e.symm ⁻¹' u
  have hU : IsOpen U := hu.preimage e.symm.continuous
  have hW : IsOpen (U ×ˢ (univ : Set ((ι → ℝ) × (ι → ℝ)))) := hU.prod isOpen_univ
  have hκO : MapsTo κ (U ×ˢ univ) O := fun z hz => huv ⟨hz.1, hball (by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hη, pi_norm_lt_iff hη]
    exact ⟨fun i => hβη _, fun i => hβη _⟩)⟩
  have hΦ : ∀ z ∈ U ×ˢ (univ : Set ((ι → ℝ) × (ι → ℝ))),
      ContMDiffAt 𝓘(ℝ, X × ((ι → ℝ) × (ι → ℝ))) J ∞ (Ψ ∘ κ) z := fun z hz =>
    (hΨ _ (hκO hz)).comp z hκs.contMDiff.contMDiffAt
  have hΦO : MapsTo (Ψ ∘ κ) (U ×ˢ univ) Ω₀ := hΨO.comp hκO
  set A : X × ((ι → ℝ) × (ι → ℝ)) → (X × ((ι → ℝ) × (ι → ℝ))) [⋀^Fin p]→L[ℝ] ℝ :=
    fun z => Manifold.pullback 𝓘(ℝ, X × ((ι → ℝ) × (ι → ℝ))) J (Ψ ∘ κ) K z with hA
  set A' : X × ((ι → ℝ) × (ι → ℝ)) → (X × ((ι → ℝ) × (ι → ℝ))) [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
    fun z => Manifold.pullback 𝓘(ℝ, X × ((ι → ℝ) × (ι → ℝ))) J (Ψ ∘ κ) K' z with hA'
  have hAs : ContDiffOn ℝ ∞ A (U ×ˢ univ) :=
    contDiffOn_of_isSmoothFormOn (hK.pullback hW hΦ hΦO)
  have hA's : ContDiffOn ℝ ∞ A' (U ×ˢ univ) :=
    contDiffOn_of_isSmoothFormOn
      (((hK.extDeriv hΩ₀).congr hΩ₀ fun z hz => (hd z hz).symm).pullback hW hΦ hΦO)
  have hAd : ∀ z ∈ U ×ˢ (univ : Set ((ι → ℝ) × (ι → ℝ))), extDeriv A z = A' z := fun z hz =>
    (congrFun (Manifold.extDeriv_self A) z).symm.trans
      ((hK.extDeriv_pullback hW hΦ hΦO hz).trans
        (Manifold.BoundaryKernel.pullback_congr_apply (hd _ (hΦO hz))))
  set Ω' := Ω ∩ φ ⁻¹' u ∩ ⋂ i, {y | |h i y| < η / 4}
  have hΩ' : IsOpen Ω' := (hφ.continuousOn.isOpen_inter_preimage hΩ hu).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt (hh i).continuous.abs continuous_const)
  have hsub : ∀ y ∈ Ω', y ∈ Ω := fun y hy => hy.1.1
  -- the pull-backs by the coordinates
  have hpull : ∀ {q : ℕ} (L : (z : Z) → TangentSpace J z [⋀^Fin q]→L[ℝ] ℝ), ∀ y ∈ Ω',
      Manifold.pullback I 𝓘(ℝ, X × (ι → ℝ)) (fun z => (e (φ z), fun i => h i z))
          (signFamily fun z =>
            Manifold.pullback 𝓘(ℝ, X × ((ι → ℝ) × (ι → ℝ))) J (Ψ ∘ κ) L z) y =
        Manifold.pullback I J (fun z => Ψ (φ z,
          ((fun i => h i z), fun i => (SignType.sign (h i y) : ℝ) * h i z))) L y := by
    intro q L y hy
    set Λ := (signLift fun i => (SignType.sign (h i y) : ℝ) :
      X × (ι → ℝ) →L[ℝ] X × ((ι → ℝ) × (ι → ℝ))) with hΛ
    set ψ : N → X × (ι → ℝ) := fun z => (e (φ z), fun i => h i z)
    have hψ : MDifferentiableAt I 𝓘(ℝ, X × (ι → ℝ)) ψ y :=
      ((e.contDiff.contMDiff.contMDiffAt.comp y
        (hφ.contMDiffAt (hΩ.mem_nhds (hsub y hy)))).prodMk_space
          (contMDiffAt_pi_space.2 fun i => hh i y)).mdifferentiableAt (by simp)
    have hΛψ : Λ (ψ y) ∈ U ×ˢ (univ : Set ((ι → ℝ) × (ι → ℝ))) :=
      ⟨show e.symm (e (φ y)) ∈ u by rw [e.symm_apply_apply]; exact hy.1.2, mem_univ _⟩
    refine (Manifold.BoundaryKernel.pullback_congr_apply
      (α' := Manifold.pullback 𝓘(ℝ, X × (ι → ℝ)) 𝓘(ℝ, X × ((ι → ℝ) × (ι → ℝ))) Λ
        (Manifold.pullback 𝓘(ℝ, X × ((ι → ℝ) × (ι → ℝ))) J (Ψ ∘ κ) L))
      (ContinuousAlternatingMap.ext fun w => ?_)).trans ?_
    · rw [Manifold.pullback_apply, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [Manifold.pullback_pullback_at Λ.differentiableAt.mdifferentiableAt hψ,
      Manifold.pullback_pullback_at (h := Ψ ∘ κ) (g := fun z => Λ (ψ z))
        ((hΦ _ hΛψ).mdifferentiableAt (by simp))
        (Λ.differentiableAt.mdifferentiableAt.comp y hψ)]
    refine Manifold.pullback_eq_of_eventuallyEq L ?_
    filter_upwards [hΩ'.mem_nhds hy] with z hz
    have hz' : ∀ i, |h i z| < η / 4 := fun i => mem_iInter.1 hz.2 i
    have hz'' : ∀ i, |(SignType.sign (h i y) : ℝ) * h i z| < η / 4 := fun i => by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans_lt (hz' i)
      rcases SignType.trichotomy (SignType.sign (h i y)) with e | e | e <;> simp [e]
    simp only [ψ, hΛ, hκ, signLift_apply, comp_apply, e.symm_apply_apply, hβid _ (hz' _),
      hβid _ (hz'' _)]
  refine ⟨finrank ℝ X₀, fun z => e (φ z), Ω', U, η / 4, 0, signFamily A, signFamily A',
    ⟨hΩ', ⟨⟨hx, hux⟩, mem_iInter.2 fun i => by simp [h0 i, hη]⟩, by linarith,
      fun y hy i => mem_iInter.1 hy.2 i⟩,
    ⟨e.contDiff.contMDiff.comp_contMDiffOn (hφ.mono hsub),
      fun y hy => show e.symm (e (φ y)) ∈ u by rw [e.symm_apply_apply]; exact hy.1.2,
      fun y hy y' hy' he => congrArg e (hfoot y (hsub y hy) y' (hsub y' hy') he)⟩,
    ⟨by norm_num, isSharp_signFamily hU hAs, isSharp_signFamily hU hA's⟩,
    ⟨fun z hz => ?_, fun z hz => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · exact (contDiffAt_signFamily hU hAs hz.1
      fun i => (hz.2 i (mem_univ _)).1).1.contDiffWithinAt
  · rw [(contDiffAt_signFamily hU hAs hz.1 fun i => (hz.2 i (mem_univ _)).1).2]
    simp only [signFamily, linearPullback, hAd (signLift _ z) ⟨hz.1, mem_univ _⟩]
  · exact (hread y (hsub y hy)).trans (hpull K y hy).symm
  · exact (hread' y (hsub y hy)).trans (hpull K' y hy).symm

end General

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- A form at the absolute heights is at each point a pull-back by the heights with their signs
there. -/
theorem absolutePullback_eq_signedPullback (ht : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t)
    (H : (z : (M × M) × (ℝ × ℝ)) → TangentSpace (ModelWithCorners.prod (ModelWithCorners.prod
        (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ) (x : M × M)
    (σ : ℝ × ℝ) (h₁ : σ.1 = SignType.sign (t x.1)) (h₂ : σ.2 = SignType.sign (t x.2)) :
    absolutePullback t H x =
      Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
          (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) (fun z : M × M =>
          (z, (σ.1 * t z.1, σ.2 * t z.2))) H x := by
  have hm : ∀ (c : ℝ) (z : M), HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ) (fun w => c * t w) z
      (((c • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ).comp
        (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t z : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)) := fun c z => by
    have h1 := ((c • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasMFDerivAt (x := t z)).comp z
      ((ht z).mdifferentiableAt (by simp)).hasMFDerivAt
    exact h1
  have hd : HasMFDerivAt (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
      (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) (fun z : M × M =>
      (z, (σ.1 * t z.1, σ.2 * t z.2))) x
      ((ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))).prod
        (((((σ.1 • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ).comp
          (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t x.1 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (k + 1)))
              (EuclideanSpace ℝ (Fin (k + 1))))).prod
          ((((σ.2 • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ).comp
          (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t x.2 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1)))
              (EuclideanSpace ℝ (Fin (k + 1))))))) := by
    have h₁ := (hm σ.1 x.1).comp x (hasMFDerivAt_fst (I' := 𝓡∂ (k + 1)) x)
    have h₂ := (hm σ.2 x.2).comp x (hasMFDerivAt_snd (I := 𝓡∂ (k + 1)) x)
    exact (hasMFDerivAt_id x).prodMk ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, hd.mfderiv]
  unfold absolutePullback absoluteHeight
  rw [show σ.1 * t x.1 = |t x.1| by rw [h₁, sign_mul_self],
    show σ.2 * t x.2 = |t x.2| by rw [h₂, sign_mul_self]]
  simp only [h₁, h₂]
  refine congrArg _ (funext fun i => ?_)
  rfl

/-- A height keeps its sign near a point where it is not zero. -/
theorem eventually_sign_eq {f : M → ℝ} {x : M} (hf : ContinuousAt f x) (hx : f x ≠ 0) :
    ∀ᶠ z in 𝓝 x, SignType.sign (f z) = SignType.sign (f x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (hf.eventually_lt continuousAt_const h).mono fun z hz => by
      simp [sign_neg hz, sign_neg h]
  · exact (continuousAt_const.eventually_lt hf h).mono fun z hz => by
      simp [sign_pos hz, sign_pos h]

section Swap

variable {Y Y' : Type*} {foot : M × M → Y} {foot' : M × M → Y'} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {h : ι → M × M → ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ} {x₀ : M × M}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- A reading of a pair gives one of the pair in the other order. -/
theorem IsHalfReading.swap (hR : IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
    foot R R' x₀ h)
    (hh : ∀ i, ContMDiff (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ) ∞ (h i))
    (hfoot : ∀ y y' : M × M, foot' y = foot' y' → foot y.swap = foot y'.swap) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) foot'
        (Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
        (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.swap R)
      (Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
          (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.swap R') x₀.swap fun i y => h i y.swap := by
  obtain ⟨m, φ, Ω, U, δ, δ', F, F', ⟨hΩ, hx, hδ, hsmall⟩, ⟨hφ, hmap, hf⟩, hsharp, hoff, hread,
    hread'⟩ := hR
  have hs : ContMDiff (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
      (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) ∞ (Prod.swap : M × M → M × M) := contMDiff_snd.prodMk contMDiff_fst
  refine ⟨m, fun y => φ y.swap, Prod.swap ⁻¹' Ω, U, δ, δ', F, F',
    ⟨hΩ.preimage continuous_swap, by simpa using hx, hδ, fun y hy => hsmall _ hy⟩,
    ⟨hφ.comp hs.contMDiffOn subset_rfl, fun y hy => hmap hy,
      fun y hy y' hy' he => hf _ hy _ hy' (hfoot y y' he)⟩,
    hsharp, hoff, fun y hy => ?_, fun y hy => ?_⟩
  all_goals
    refine Eq.trans (Manifold.BoundaryKernel.pullback_congr_apply
      (f := Prod.swap) (x := y) (by first | exact hread _ hy | exact hread' _ hy)) ?_
    exact Manifold.pullback_pullback_at (h := fun y => (φ y, fun i => h i y))
      (((hφ.contMDiffAt (hΩ.mem_nhds hy)).prodMk_space
        (contMDiffAt_pi_space.2 fun i => hh i _)).mdifferentiableAt (by simp))
      ((hs y).mdifferentiableAt (by simp)) _

end Swap

variable {Ω₀ : Set ((M × M) × (ℝ × ℝ))}
  {H : (z : (M × M) × (ℝ × ℝ)) →
    TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ}
  {G : (z : (M × M) × (ℝ × ℝ)) →
    TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {O : Set (M × M)}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  (hC : IsSeamCollar (k := k) seam V B p t δ)

include hC in
omit [IsManifold (𝓡 k) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- The height vanishes on the seam and the feet of its points are themselves. -/
theorem IsSeamCollar.retraction_height_seam (s : S) : p (seam s) = s ∧ t (seam s) = 0 := by
  have h := hC.param_mem (s, 0) ⟨mem_univ _, by simp [hC.pos]⟩
  rw [hC.param_zero] at h
  exact h.2

include hC in
omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- The inverse of the collar in a chart of the seam. -/
theorem IsSeamCollar.seamChart_inverse (s : S) :
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞
        (fun z : EuclideanSpace ℝ (Fin k) × ℝ => B ((extChartAt (𝓡 k) s).symm z.1, z.2))
        ((extChartAt (𝓡 k) s).target ×ˢ Ioo (-δ) δ) ∧
      IsOpen (V ∩ p ⁻¹' (extChartAt (𝓡 k) s).source) ∧
      seam s ∈ V ∩ p ⁻¹' (extChartAt (𝓡 k) s).source ∧
      ContMDiffOn (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (fun x => extChartAt (𝓡 k) s (p x))
        (V ∩ p ⁻¹' (extChartAt (𝓡 k) s).source) ∧
      ∀ x ∈ V ∩ p ⁻¹' (extChartAt (𝓡 k) s).source,
        B ((extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s (p x)), t x) = x := by
  refine ⟨?_, ?_, ⟨hC.range_subset (mem_range_self s), ?_⟩, ?_, fun x hx => ?_⟩
  · exact hC.contMDiffOn_param.comp
      (((contMDiffOn_extChartAt_symm s).comp contMDiffOn_fst fun z hz => hz.1).prodMk
        contMDiffOn_snd) fun z hz => ⟨mem_univ _, hz.2⟩
  · exact hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen
      (isOpen_extChartAt_source s)
  · rw [mem_preimage, (hC.retraction_height_seam s).1]
    exact mem_extChartAt_source s
  · exact ((contMDiffOn_extChartAt (n := ∞)).comp
      (hC.contMDiffOn_retraction.mono inter_subset_left) fun x hx => by
        simpa [extChartAt_source] using hx.2)
  · rw [(extChartAt (𝓡 k) s).left_inv hx.2, (hC.param_inverse x hx.1).2]

include hC in
/-- **A form on pairs and two heights at the absolute heights is read by both feet and
heights.** -/
theorem IsSeamCollar.isHalfReading_absolutePullback_both (hΩ₀ : IsOpen Ω₀)
    (hH : Manifold.IsSmoothFormOn (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
        (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) Ω₀ H) (hd : ∀ z ∈ Ω₀, Manifold.extDeriv (ModelWithCorners.prod
        (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) H z = G z)
    (s s' : S) (hmem : ((seam s, seam s'), ((0 : ℝ), (0 : ℝ))) ∈ Ω₀) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map p p)
        (absolutePullback t H) (absolutePullback t G)
      (seam s, seam s') (![fun x => t x.1, fun x => t x.2] : Fin 2 → M × M → ℝ) := by
  set E₀ := EuclideanSpace ℝ (Fin k)
  set c := extChartAt (𝓡 k) s
  set c' := extChartAt (𝓡 k) s'
  obtain ⟨hg, hD, hsD, hc, hinv⟩ := hC.seamChart_inverse s
  obtain ⟨hg', hD', hsD', hc', hinv'⟩ := hC.seamChart_inverse s'
  set Ψ : (E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (M × M) × (ℝ × ℝ) := fun z =>
    ((B (c.symm z.1.1, z.2.1 0), B (c'.symm z.1.2, z.2.1 1)), (z.2.2 0, z.2.2 1))
  set D : Set ((E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :=
    {z | ((z.1.1, z.2.1 0) : E₀ × ℝ) ∈ c.target ×ˢ Ioo (-δ) δ} ∩
      {z | ((z.1.2, z.2.1 1) : E₀ × ℝ) ∈ c'.target ×ˢ Ioo (-δ) δ}
  have hDo : IsOpen D :=
    (((isOpen_extChartAt_target s).prod isOpen_Ioo).preimage (by fun_prop)).inter
      (((isOpen_extChartAt_target s').prod isOpen_Ioo).preimage (by fun_prop))
  have hΨ : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, (E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) ∞ Ψ z :=
      by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, (E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (𝓡∂ (k + 1)) ∞ (fun z => B (c.symm z.1.1, z.2.1 0)) z :=
      (hg.contMDiffAt (((isOpen_extChartAt_target s).prod isOpen_Ioo).mem_nhds hz.1)).comp z
        (f := fun z : (E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) => (z.1.1, z.2.1 0))
        ((contDiffAt_fst.fst.contMDiffAt).prodMk
          (((contDiffAt_apply ℝ ℝ (0 : Fin 2) _).comp z contDiffAt_snd.fst).contMDiffAt))
    have h2 : ContMDiffAt 𝓘(ℝ, (E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (𝓡∂ (k + 1)) ∞ (fun z => B (c'.symm z.1.2, z.2.1 1)) z :=
      (hg'.contMDiffAt (((isOpen_extChartAt_target s').prod isOpen_Ioo).mem_nhds hz.2)).comp z
        (f := fun z : (E₀ × E₀) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) => (z.1.2, z.2.1 1))
        ((contDiffAt_fst.snd.contMDiffAt).prodMk
          (((contDiffAt_apply ℝ ℝ (1 : Fin 2) _).comp z contDiffAt_snd.fst).contMDiffAt))
    exact (h1.prodMk h2).prodMk
      (((contDiffAt_apply ℝ ℝ (0 : Fin 2) _).comp z contDiffAt_snd.snd).prodMk
        ((contDiffAt_apply ℝ ℝ (1 : Fin 2) _).comp z contDiffAt_snd.snd)).contMDiffAt
  set Ω := (V ∩ p ⁻¹' c.source) ×ˢ (V ∩ p ⁻¹' c'.source)
  set φ : M × M → E₀ × E₀ := fun x => (c (p x.1), c' (p x.2))
  have hx₀ : (φ (seam s, seam s'), (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ))) ∈ D ∩ Ψ ⁻¹' Ω₀ := by
    simp only [φ, (hC.retraction_height_seam s).1, (hC.retraction_height_seam s').1]
    refine ⟨⟨⟨mem_extChartAt_target s, by simp [hC.pos]⟩,
      ⟨mem_extChartAt_target s', by simp [hC.pos]⟩⟩, ?_⟩
    simpa [Ψ, c, c', hC.param_zero] using hmem
  refine isHalfReading_of_absolute hΩ₀ hH hd
    (ContinuousOn.isOpen_inter_preimage (fun z hz => (hΨ z hz).continuousAt.continuousWithinAt)
      hDo hΩ₀)
    (fun z hz => hΨ z hz.1) (fun z hz => hz.2) (Fin.forall_fin_two.2
      ⟨hC.contMDiff_height.comp contMDiff_fst, hC.contMDiff_height.comp contMDiff_snd⟩)
    (Fin.forall_fin_two.2 ⟨(hC.retraction_height_seam s).2, (hC.retraction_height_seam s').2⟩)
    (hD.prod hD') ⟨hsD, hsD'⟩ hx₀
    ((hc.comp contMDiffOn_fst fun x hx => hx.1).prodMk_space
      (hc'.comp contMDiffOn_snd fun x hx => hx.2))
    (fun x _ y _ he => Prod.ext (congrArg c (congrArg Prod.fst he))
      (congrArg c' (congrArg Prod.snd he))) (fun x hx => ?_) fun x hx => ?_
  all_goals
    rw [absolutePullback_eq_signedPullback hC.contMDiff_height _ x
      (SignType.sign (t x.1), SignType.sign (t x.2)) rfl rfl]
    refine Manifold.pullback_eq_of_eventuallyEq _ ?_
    filter_upwards [(hD.prod hD').mem_nhds hx] with z hz
    simp only [Ψ, φ, c, c', Matrix.cons_val_zero, Matrix.cons_val_one, hinv _ hz.1, hinv' _ hz.2]

include hC in
/-- One height: the form is read by a foot and a chart at the other point. -/
theorem IsSeamCollar.isHalfReading_of_oneHeight {Ω₁ : Set ((M × M) × ℝ)} (hΩ₁ : IsOpen Ω₁)
    {K : (z : (M × M) × ℝ) → TangentSpace ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod
        𝓘(ℝ)) z [⋀^Fin q]→L[ℝ] ℝ}
    {K' : (z : (M × M) × ℝ) → TangentSpace ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod
        𝓘(ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hK : Manifold.IsSmoothFormOn ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ)) Ω₁
        K)
    (hd : ∀ z ∈ Ω₁, Manifold.extDeriv ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        K z = K' z) (s : S) {y : M}
    (hy : (𝓡∂ (k + 1)).IsInteriorPoint y) (hmem : ((seam s, y), (0 : ℝ)) ∈ Ω₁)
    (hR : ∀ᶠ x in 𝓝 (seam s, y),
      R x = Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
          ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
          (fun z => (z, (SignType.sign (t x.1) : ℝ) * t z.1)) K x ∧
        R' x = Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
            ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
          (fun z => (z, (SignType.sign (t x.1) : ℝ) * t z.1)) K' x) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map p id) R R' (seam s, y)
        fun (_ : Unit) x => t x.1 := by
  set E₀ := EuclideanSpace ℝ (Fin k)
  set E₁ := EuclideanSpace ℝ (Fin (k + 1))
  set c := extChartAt (𝓡 k) s
  set χ := extChartAt (𝓡∂ (k + 1)) y
  obtain ⟨hg, hD, hsD, hc, hinv⟩ := hC.seamChart_inverse s
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hR
  set Ψ : (E₀ × E₁) × ((Unit → ℝ) × (Unit → ℝ)) → (M × M) × ℝ := fun z =>
    ((B (c.symm z.1.1, z.2.1 ()), χ.symm z.1.2), z.2.2 ())
  set D : Set ((E₀ × E₁) × ((Unit → ℝ) × (Unit → ℝ))) :=
    {z | ((z.1.1, z.2.1 ()) : E₀ × ℝ) ∈ c.target ×ˢ Ioo (-δ) δ} ∩
      {z | z.1.2 ∈ interior χ.target}
  have hDo : IsOpen D :=
    (((isOpen_extChartAt_target s).prod isOpen_Ioo).preimage (by fun_prop)).inter
      (isOpen_interior.preimage (by fun_prop))
  have hΨ : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, (E₀ × E₁) × ((Unit → ℝ) × (Unit → ℝ)))
      ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ)) ∞ Ψ z := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, (E₀ × E₁) × ((Unit → ℝ) × (Unit → ℝ)))
        (𝓡∂ (k + 1)) ∞ (fun z => B (c.symm z.1.1, z.2.1 ())) z :=
      (hg.contMDiffAt (((isOpen_extChartAt_target s).prod isOpen_Ioo).mem_nhds hz.1)).comp z
        (f := fun z : (E₀ × E₁) × ((Unit → ℝ) × (Unit → ℝ)) => (z.1.1, z.2.1 ()))
        ((contDiffAt_fst.fst.contMDiffAt).prodMk
          (((contDiffAt_apply ℝ ℝ () _).comp z contDiffAt_snd.fst).contMDiffAt))
    exact (h1.prodMk (((contMDiffOn_extChartAt_symm y).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hz.2)).comp z (contDiffAt_fst.snd.contMDiffAt))).prodMk
        ((contDiffAt_apply ℝ ℝ () _).comp z contDiffAt_snd.snd).contMDiffAt
  set Ω := ((V ∩ p ⁻¹' c.source) ×ˢ χ.source) ∩ W
  have hΩ : IsOpen Ω := (hD.prod (isOpen_extChartAt_source y)).inter hWo
  set φ : M × M → E₀ × E₁ := fun x => (c (p x.1), χ x.2)
  have hint : χ y ∈ interior χ.target :=
    (ModelWithCorners.isInteriorPoint_iff (I := 𝓡∂ (k + 1))).1 hy
  have hx₀ : (φ (seam s, y), (0 : (Unit → ℝ) × (Unit → ℝ))) ∈ D ∩ Ψ ⁻¹' Ω₁ := by
    simp only [φ, (hC.retraction_height_seam s).1]
    refine ⟨⟨⟨mem_extChartAt_target s, by simp [hC.pos]⟩, hint⟩, ?_⟩
    show ((B (c.symm (c s), 0), χ.symm (χ y)), (0 : ℝ)) ∈ Ω₁
    rwa [c.left_inv (mem_extChartAt_source s), χ.left_inv (mem_extChartAt_source y),
      hC.param_zero]
  refine isHalfReading_of_absolute hΩ₁ hK hd
    (ContinuousOn.isOpen_inter_preimage (fun z hz => (hΨ z hz).continuousAt.continuousWithinAt)
      hDo hΩ₁)
    (fun z hz => hΨ z hz.1) (fun z hz => hz.2)
    (fun _ => hC.contMDiff_height.comp contMDiff_fst)
    (fun _ => (hC.retraction_height_seam s).2) hΩ
    ⟨⟨hsD, mem_extChartAt_source y⟩, hxW⟩ hx₀
    ((hc.comp contMDiffOn_fst fun x hx => hx.1.1).prodMk_space
      ((contMDiffOn_extChartAt (n := ∞)).comp contMDiffOn_snd fun x hx => by
        simpa [χ, extChartAt_source] using hx.1.2))
    (fun x _ z _ he => Prod.ext (congrArg (fun w : S × M => c w.1) he)
      (congrArg (fun w : S × M => χ w.2) he)) (fun x hx => ?_) fun x hx => ?_
  all_goals
    first | rw [(hW x hx.2).1] | rw [(hW x hx.2).2]
    refine Manifold.pullback_eq_of_eventuallyEq _ ?_
    filter_upwards [hΩ.mem_nhds hx] with z hz
    simp only [Ψ, φ, c, hinv _ hz.1.1, χ.left_inv hz.1.2]

include hC in
/-- **A form at the absolute heights is read by a foot and the other point.** -/
theorem IsSeamCollar.isHalfReading_absolutePullback_fst (hΩ₀ : IsOpen Ω₀)
    (hH : Manifold.IsSmoothFormOn (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
        (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) Ω₀ H) (hd : ∀ z ∈ Ω₀, Manifold.extDeriv (ModelWithCorners.prod
        (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) H z = G z)
    (s : S) (y : M)
    (hcases : ((𝓡∂ (k + 1)).IsInteriorPoint y ∧ t y ≠ 0 ∧
        ((seam s, y), ((0 : ℝ), |t y|)) ∈ Ω₀) ∨
      ∀ᶠ z in 𝓝 (seam s, y), ∀ a, H (z, a) = 0 ∧ G (z, a) = 0) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map p id)
        (absolutePullback t H) (absolutePullback t G) (seam s, y)
      fun (_ : Unit) x => t x.1 := by
  have ht := hC.contMDiff_height
  rcases hcases with ⟨hy, hty, hmem⟩ | hzero
  · set f : (M × M) × ℝ → (M × M) × (ℝ × ℝ) :=
      fun z => (z.1, (z.2, (SignType.sign (t y) : ℝ) * t z.1.2))
    have hf : ContMDiff ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) ∞ f :=
      contMDiff_fst.prodMk (contMDiff_snd.prodMk_space
        (contMDiff_const.mul (ht.comp (contMDiff_snd.comp contMDiff_fst))))
    have hΩ₁ : IsOpen (f ⁻¹' Ω₀) := hΩ₀.preimage hf.continuous
    refine hC.isHalfReading_of_oneHeight hΩ₁
      (hH.pullback hΩ₁ (fun z _ => hf z) (mapsTo_preimage f Ω₀))
      (K' := Manifold.pullback ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
          (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) f G)
      (fun z hz => (hH.extDeriv_pullback hΩ₁ (fun z _ => hf z) (mapsTo_preimage f Ω₀) hz).trans
        (Manifold.BoundaryKernel.pullback_congr_apply (hd _ hz))) s hy
      (show ((seam s, y), ((0 : ℝ), (SignType.sign (t y) : ℝ) * t y)) ∈ Ω₀ by
        rwa [sign_mul_self]) ?_
    filter_upwards [(continuous_snd.tendsto (seam s, y)).eventually
      (eventually_sign_eq (ht.continuous.continuousAt) hty)] with x hx
    have hl : MDifferentiableAt (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
        ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (fun z : M × M => (z, (SignType.sign (t x.1) : ℝ) * t z.1)) x :=
      ((contMDiff_id.prodMk (contMDiff_const.mul (ht.comp contMDiff_fst))) x).mdifferentiableAt
        (by simp)
    constructor
    all_goals
      rw [absolutePullback_eq_signedPullback ht _ x
        (SignType.sign (t x.1), SignType.sign (t y)) rfl (by rw [hx])]
      exact (Manifold.pullback_pullback_at ((hf _).mdifferentiableAt (by simp)) hl _).symm
  · refine isHalfReading_of_eventually_eq_zero (fun _ => ht.comp contMDiff_fst)
      (fun _ => (hC.retraction_height_seam s).2) (hzero.mono fun x hx => ?_)
    simp only [absolutePullback, (hx _).1, (hx _).2]
    exact ⟨ContinuousAlternatingMap.ext fun _ => rfl, ContinuousAlternatingMap.ext fun _ => rfl⟩

include hC in
/-- **A form at the absolute heights is read by the other point and a foot.** -/
theorem IsSeamCollar.isHalfReading_absolutePullback_snd (hΩ₀ : IsOpen Ω₀)
    (hH : Manifold.IsSmoothFormOn (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
        (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) Ω₀ H) (hd : ∀ z ∈ Ω₀, Manifold.extDeriv (ModelWithCorners.prod
        (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) H z = G z)
    (x : M) (s : S)
    (hcases : ((𝓡∂ (k + 1)).IsInteriorPoint x ∧ t x ≠ 0 ∧
        ((x, seam s), (|t x|, (0 : ℝ))) ∈ Ω₀) ∨
      ∀ᶠ z in 𝓝 (x, seam s), ∀ a, H (z, a) = 0 ∧ G (z, a) = 0) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map id p)
        (absolutePullback t H) (absolutePullback t G) (x, seam s)
      fun (_ : Unit) x => t x.2 := by
  have ht := hC.contMDiff_height
  rcases hcases with ⟨hy, hty, hmem⟩ | hzero
  · set f : (M × M) × (ℝ × ℝ) → (M × M) × (ℝ × ℝ) := Prod.map Prod.swap Prod.swap
    have hs : ContMDiff (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
        (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) ∞ (Prod.swap : M × M → M × M) :=
      contMDiff_snd.prodMk contMDiff_fst
    have hf : ContMDiff (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
        𝓘(ℝ, ℝ × ℝ)) (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
        𝓘(ℝ, ℝ × ℝ)) ∞ f := (hs.comp contMDiff_fst).prodMk
      ((contDiff_snd.prodMk contDiff_fst).contMDiff.comp contMDiff_snd)
    have hΩ₁ : IsOpen (f ⁻¹' Ω₀) := hΩ₀.preimage hf.continuous
    have key := hC.isHalfReading_absolutePullback_fst hΩ₁
      (hH.pullback hΩ₁ (fun z _ => hf z) (mapsTo_preimage f Ω₀))
      (G := Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
          (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
          (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) f G)
      (fun z hz => (hH.extDeriv_pullback hΩ₁ (fun z _ => hf z) (mapsTo_preimage f Ω₀) hz).trans
        (Manifold.BoundaryKernel.pullback_congr_apply (hd _ hz))) s x (Or.inl ⟨hy, hty, hmem⟩)
    have hswap : ∀ {j : ℕ} (L : (z : (M × M) × (ℝ × ℝ)) → TangentSpace (ModelWithCorners.prod
        (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin j]→L[ℝ] ℝ),
        Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
            (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.swap (absolutePullback t
            (Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
            (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
            (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) f L)) =
          absolutePullback t L := fun L => funext fun z => by
      have hlift : ∀ a b : ℝ, ContMDiff (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
          (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) ∞
          fun w : M × M => (w, (a * t w.1, b * t w.2)) := fun a b =>
        contMDiff_id.prodMk ((contMDiff_const.mul (ht.comp contMDiff_fst)).prodMk_space
          (contMDiff_const.mul (ht.comp contMDiff_snd)))
      rw [absolutePullback_eq_signedPullback ht L z (SignType.sign (t z.1), SignType.sign (t z.2))
        rfl rfl, Manifold.BoundaryKernel.pullback_congr_apply
          (absolutePullback_eq_signedPullback ht _ (Prod.swap z)
            (SignType.sign (t z.2), SignType.sign (t z.1)) rfl rfl),
        Manifold.pullback_pullback_at ((hlift _ _ _).mdifferentiableAt (by simp))
          ((hs z).mdifferentiableAt (by simp))]
      exact Manifold.pullback_pullback_at (h := f) ((hf _).mdifferentiableAt (by simp))
        (((hlift _ _).comp hs z).mdifferentiableAt (by simp)) _
    have h2 := key.swap (foot' := Prod.map id p) (fun _ => ht.comp contMDiff_fst)
      fun y y' he => congrArg Prod.swap he
    rwa [hswap, hswap] at h2
  · refine isHalfReading_of_eventually_eq_zero (fun _ => ht.comp contMDiff_snd)
      (fun _ => (hC.retraction_height_seam s).2) (hzero.mono fun z hz => ?_)
    simp only [absolutePullback, (hz _).1, (hz _).2]
    exact ⟨ContinuousAlternatingMap.ext fun _ => rfl, ContinuousAlternatingMap.ext fun _ => rfl⟩

include hC in
/-- **A smooth form on pairs is read by both feet and heights.** -/
theorem IsSeamCollar.isHalfReading_both_of_isSmoothFormOn (hO : IsOpen O)
    (hR : Manifold.IsSmoothFormOn (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) O R)
        (hdR : ∀ z ∈ O, Manifold.extDeriv (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) R z = R'
        z)
    (s s' : S) (hmem : (seam s, seam s') ∈ O) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map p p) R R'
        (seam s, seam s')
      (![fun x => t x.1, fun x => t x.2] : Fin 2 → M × M → ℝ) := by
  have ht := hC.contMDiff_height
  have hΩ : IsOpen (Prod.fst ⁻¹' O : Set ((M × M) × (ℝ × ℝ))) := hO.preimage continuous_fst
  have hf : ContMDiff (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
      𝓘(ℝ, ℝ × ℝ)) (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) ∞ (Prod.fst : (M × M) × (ℝ × ℝ)
      → M × M) := contMDiff_fst
  have key := hC.isHalfReading_absolutePullback_both hΩ
    (hR.pullback hΩ (fun z _ => hf z) (mapsTo_preimage _ O))
    (G := Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
        𝓘(ℝ, ℝ × ℝ)) (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.fst R')
    (fun z hz => (hR.extDeriv_pullback hΩ (fun z _ => hf z) (mapsTo_preimage _ O) hz).trans
      (Manifold.BoundaryKernel.pullback_congr_apply (hdR _ hz))) s s' hmem
  have hfst : ∀ {j : ℕ} (L : (x : M × M) → TangentSpace (ModelWithCorners.prod (𝓡∂ (k + 1))
      (𝓡∂ (k + 1))) x [⋀^Fin j]→L[ℝ] ℝ),
      absolutePullback t
          (Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (k + 1))
          (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ)) (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.fst L) =
          L := fun L => funext fun x => by
    rw [absolutePullback_eq_signedPullback ht _ x (SignType.sign (t x.1), SignType.sign (t x.2)) rfl
        rfl]
    refine (Manifold.pullback_pullback_at (h := Prod.fst) ((hf _).mdifferentiableAt (by simp))
      (((contMDiff_id.prodMk ((contMDiff_const.mul (ht.comp contMDiff_fst)).prodMk_space
        (contMDiff_const.mul (ht.comp contMDiff_snd)))) x).mdifferentiableAt (by simp)) L).trans ?_
    exact Manifold.pullback_id_at L x
  rwa [hfst, hfst] at key

include hC in
/-- **A smooth form on pairs is read by a foot and the other point.** -/
theorem IsSeamCollar.isHalfReading_fst_of_isSmoothFormOn (hO : IsOpen O)
    (hR : Manifold.IsSmoothFormOn (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) O R)
        (hdR : ∀ z ∈ O, Manifold.extDeriv (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) R z = R'
        z)
    (s : S) (y : M)
    (hcases : ((𝓡∂ (k + 1)).IsInteriorPoint y ∧ (seam s, y) ∈ O) ∨
      ∀ᶠ z in 𝓝 (seam s, y), R z = 0 ∧ R' z = 0) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map p id) R R' (seam s, y)
        fun (_ : Unit) x => t x.1 := by
  have ht := hC.contMDiff_height
  rcases hcases with ⟨hy, hmem⟩ | hzero
  · have hΩ : IsOpen (Prod.fst ⁻¹' O : Set ((M × M) × ℝ)) := hO.preimage continuous_fst
    have hf : ContMDiff ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) ∞ (Prod.fst : (M × M) × ℝ → M × M) :=
        contMDiff_fst
    refine hC.isHalfReading_of_oneHeight hΩ
      (hR.pullback hΩ (fun z _ => hf z) (mapsTo_preimage _ O))
      (K' := Manifold.pullback ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
          (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.fst R')
      (fun z hz => (hR.extDeriv_pullback hΩ (fun z _ => hf z) (mapsTo_preimage _ O) hz).trans
        (Manifold.BoundaryKernel.pullback_congr_apply (hdR _ hz))) s hy hmem
      (Eventually.of_forall fun x => ?_)
    have hl : MDifferentiableAt (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
        ((ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (fun z : M × M => (z, (SignType.sign (t x.1) : ℝ) * t z.1)) x :=
      ((contMDiff_id.prodMk (contMDiff_const.mul (ht.comp contMDiff_fst))) x).mdifferentiableAt
        (by simp)
    constructor
    all_goals
      rw [Manifold.pullback_pullback_at ((hf _).mdifferentiableAt (by simp)) hl]
      exact (Manifold.pullback_id_at _ x).symm
  · exact isHalfReading_of_eventually_eq_zero (fun _ => ht.comp contMDiff_fst)
      (fun _ => (hC.retraction_height_seam s).2) hzero

include hC in
/-- **A smooth form on pairs is read by the other point and a foot.** -/
theorem IsSeamCollar.isHalfReading_snd_of_isSmoothFormOn (hO : IsOpen O)
    (hR : Manifold.IsSmoothFormOn (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) O R)
        (hdR : ∀ z ∈ O, Manifold.extDeriv (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) R z = R'
        z)
    (x : M) (s : S)
    (hcases : ((𝓡∂ (k + 1)).IsInteriorPoint x ∧ (x, seam s) ∈ O) ∨
      ∀ᶠ z in 𝓝 (x, seam s), R z = 0 ∧ R' z = 0) :
    IsHalfReading (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (Prod.map id p) R R' (x, seam s)
        fun (_ : Unit) x => t x.2 := by
  have ht := hC.contMDiff_height
  rcases hcases with ⟨hy, hmem⟩ | hzero
  · have hs : ContMDiff (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
      (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) ∞ (Prod.swap : M × M → M × M) :=
      contMDiff_snd.prodMk contMDiff_fst
    have hΩ : IsOpen (Prod.swap ⁻¹' O : Set (M × M)) := hO.preimage continuous_swap
    have key := hC.isHalfReading_fst_of_isSmoothFormOn hΩ
      (hR.pullback hΩ (fun z _ => hs z) (mapsTo_preimage _ O))
      (R' := Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1)))
          (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.swap R')
      (fun z hz => (hR.extDeriv_pullback hΩ (fun z _ => hs z) (mapsTo_preimage _ O) hz).trans
        (Manifold.BoundaryKernel.pullback_congr_apply (hdR _ hz))) s x (Or.inl ⟨hy, hmem⟩)
    have hswap : ∀ {j : ℕ} (L : (z : M × M) → TangentSpace (ModelWithCorners.prod (𝓡∂ (k + 1))
        (𝓡∂ (k + 1))) z [⋀^Fin j]→L[ℝ] ℝ),
        Manifold.pullback (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod
            (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.swap (Manifold.pullback (ModelWithCorners.prod
            (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) (ModelWithCorners.prod (𝓡∂ (k + 1)) (𝓡∂ (k + 1))) Prod.swap
            L) = L :=
      fun L => funext fun z => by
        rw [Manifold.pullback_pullback_at ((hs _).mdifferentiableAt (by simp))
          ((hs z).mdifferentiableAt (by simp))]
        simpa using Manifold.pullback_id_at L z
    have h2 := key.swap (foot' := Prod.map id p) (fun _ => ht.comp contMDiff_fst)
      fun y y' he => congrArg Prod.swap he
    rwa [hswap, hswap] at h2
  · exact isHalfReading_of_eventually_eq_zero (fun _ => ht.comp contMDiff_snd)
      (fun _ => (hC.retraction_height_seam s).2) hzero

end QuantisationTheory.BVBFV.SeamRegularisation

end
