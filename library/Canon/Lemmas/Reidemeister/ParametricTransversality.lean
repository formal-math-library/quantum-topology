/-
Parametric transversality in the zero-dimensional case, from Sard's lemma in equal dimension and
the implicit function theorem.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Canon.Lemmas.Reidemeister.ParametricTransversality.Basic

/-!
# Parametric transversality, zero-dimensional case

Let `g : P × X → Y` be a `C¹` map on an open set `Ω` of a product of finite-dimensional real
normed spaces, thought of as a family `g (p, ·)` of maps depending on a parameter `p : P`.  Assume
that at every zero of `g` in `Ω` the partial derivative in the parameter direction is onto.

* `ParamTransversality.ae_injective_fderiv_inr`: if `X` and `Y` have the same dimension, then for
  almost every parameter `p`, at every zero `x` of `g (p, ·)` the partial derivative in the
  direction of `X` is injective (hence invertible): the zeros are nondegenerate.
* `ParamTransversality.ae_ne_zero`: if the dimension of `X` is smaller than that of `Y`, then for
  almost every parameter `p` the map `g (p, ·)` has no zero.

The proof parametrises the zero set of `g` near each of its points by a `C¹` map defined on a
space of the dimension of `P` (implicit function theorem), observes that a degenerate zero is a
critical point of the parametrisation followed by the projection to `P`, and applies Sard's lemma
in equal dimension.
-/

open MeasureTheory Set Filter Topology Module

namespace ParamTransversality

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Local form of parametric transversality: near a zero `z₀` of `g` at which the partial
derivative in the parameter direction is onto, the parameters of the degenerate zeros form a null
set. -/
theorem exists_mem_nhds_measure_fst_image_eq_zero [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : P × X → Y} {Ω : Set (P × X)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXY : finrank ℝ X = finrank ℝ Y) {z₀ : P × X} (hz₀ : z₀ ∈ Ω)
    (h0 : g z₀ = 0)
    (hsurj : Function.Surjective (fderiv ℝ g z₀ ∘L ContinuousLinearMap.inl ℝ P X)) :
    ∃ U ∈ 𝓝 z₀, μ (Prod.fst '' (U ∩ degenerateZeros g Ω)) = 0 := by
  classical
  set Dp : P →L[ℝ] Y := fderiv ℝ g z₀ ∘L ContinuousLinearMap.inl ℝ P X with hDp
  obtain ⟨A, hA⟩ := Dp.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hA' : ∀ y, Dp (A y) = y := fun y => by
    have := congrArg (fun T : Y →L[ℝ] Y => T y) hA
    simpa using this
  let K : Submodule ℝ P := LinearMap.ker (Dp : P →ₗ[ℝ] Y)
  -- the linear part of the reparametrisation `((k, x), y) ↦ (k + A y, x)`
  let L : (K × X) × Y →L[ℝ] P × X :=
    ((K.subtypeL.comp (ContinuousLinearMap.fst ℝ K X)).comp (ContinuousLinearMap.fst ℝ (K × X) Y)
        + A.comp (ContinuousLinearMap.snd ℝ (K × X) Y)).prod
      ((ContinuousLinearMap.snd ℝ K X).comp (ContinuousLinearMap.fst ℝ (K × X) Y))
  have hL : ∀ v : (K × X) × Y, L v = ((v.1.1 : P) + A v.2, v.1.2) := fun v => rfl
  let G : (K × X) × Y → Y := fun v => g ((z₀.1, 0) + L v)
  let u : (K × X) × Y := ((0, z₀.2), 0)
  have hu : (z₀.1, (0 : X)) + L u = z₀ := by
    simp [hL, u]
  have hgz₀ : ContDiffAt ℝ 1 g z₀ := hg.contDiffAt (hΩ.mem_nhds hz₀)
  have cdG : ContDiffAt ℝ 1 G u := by
    have h1 : ContDiffAt ℝ 1 (fun v : (K × X) × Y => (z₀.1, (0 : X)) + L v) u :=
      (contDiff_const.add L.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ 1 g ((z₀.1, (0 : X)) + L u) := by rw [hu]; exact hgz₀
    exact h2.comp u h1
  have hGu : G u = 0 := by
    change g ((z₀.1, 0) + L u) = 0
    rw [hu, h0]
  have hfG : fderiv ℝ G u = (fderiv ℝ g z₀).comp L := by
    have h1 : HasFDerivAt (fun v : (K × X) × Y => (z₀.1, (0 : X)) + L v) L u :=
      (L.hasFDerivAt).const_add _
    have h2 : HasFDerivAt g (fderiv ℝ g z₀) ((z₀.1, (0 : X)) + L u) := by
      rw [hu]
      exact (hgz₀.differentiableAt (by norm_num)).hasFDerivAt
    exact (h2.comp u h1).fderiv
  have hinv : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ (K × X) Y).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ Y, ?_⟩
    ext y
    rw [hfG]
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have : L ((0 : K × X), y) = ContinuousLinearMap.inl ℝ P X (A y) := by
      simp [hL]
    rw [this]
    exact (hA' y).symm
  set η : K × X → Y := cdG.implicitFunction (by norm_num) hinv with hη
  have hη0 : η (0, z₀.2) = 0 := cdG.implicitFunction_apply_self (by norm_num) hinv
  have hηG : ∀ᶠ w in 𝓝 ((0 : K), z₀.2), G (w, η w) = 0 := by
    have := cdG.eventually_apply_implicitFunction (by norm_num) hinv
    simpa [hGu, u] using this
  have hηiff : ∀ᶠ v in 𝓝 u, G v = 0 ↔ η v.1 = v.2 := by
    have := cdG.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
    simpa [hGu] using this
  have hηC : ContDiffAt ℝ 1 η ((0 : K), z₀.2) :=
    cdG.contDiffAt_implicitFunction (by norm_num) hinv
  -- the parametrisation of the zero set and its first component
  let Θ : K × X → P × X := fun w => (z₀.1, 0) + L (w, η w)
  let f : K × X → P := fun w => (Θ w).1
  have hΘ0 : Θ (0, z₀.2) = z₀ := by
    change (z₀.1, (0 : X)) + L ((0, z₀.2), η (0, z₀.2)) = z₀
    rw [hη0]
    exact hu
  have hΘc : ContinuousAt Θ ((0 : K), z₀.2) := by
    have h1 : ContinuousAt (fun w : K × X => (w, η w)) ((0 : K), z₀.2) :=
      continuousAt_id.prodMk hηC.continuousAt
    exact (continuous_const.add L.continuous).continuousAt.comp h1
  -- the open set where the parameter derivative composed with `A` stays injective
  let T : P × X → (Y →L[ℝ] Y) := fun z => (fderiv ℝ g z ∘L ContinuousLinearMap.inl ℝ P X) ∘L A
  have hTc : ContinuousAt T z₀ := by
    have h1 : ContinuousAt (fderiv ℝ g) z₀ := hgz₀.continuousAt_fderiv (by norm_num)
    exact (h1.clm_comp continuousAt_const).clm_comp continuousAt_const
  have hT0 : T z₀ = ContinuousLinearMap.id ℝ Y := hA
  have hTinj : ∀ᶠ z in 𝓝 z₀, Function.Injective (T z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, dist (T z) (T z₀) < 1 :=
      hTc.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h1] with z hz
    rw [hT0, dist_eq_norm] at hz
    refine (injective_iff_map_eq_zero (T z)).2 fun y hy => ?_
    have h2 : (T z - ContinuousLinearMap.id ℝ Y) y = -y := by
      simp [hy]
    have h3 : ‖y‖ ≤ ‖T z - ContinuousLinearMap.id ℝ Y‖ * ‖y‖ := by
      calc ‖y‖ = ‖(T z - ContinuousLinearMap.id ℝ Y) y‖ := by rw [h2, norm_neg]
        _ ≤ ‖T z - ContinuousLinearMap.id ℝ Y‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    by_contra hy0
    have h4 : 0 < ‖y‖ := norm_pos_iff.2 hy0
    nlinarith
  have hΩ' : ∀ᶠ z in 𝓝 z₀, z ∈ Ω ∧ Function.Injective (T z) :=
    (hΩ.eventually_mem hz₀).and hTinj
  -- the good neighbourhood `W` of the base point in the parameter space of the zero set
  let W : Set (K × X) := {w | ContDiffAt ℝ 1 η w ∧ (∀ᶠ w' in 𝓝 w, G (w', η w') = 0) ∧
    (Θ w ∈ Ω ∧ Function.Injective (T (Θ w)))}
  have hW : W ∈ 𝓝 ((0 : K), z₀.2) := by
    have h1 : ∀ᶠ w in 𝓝 ((0 : K), z₀.2), ContDiffAt ℝ 1 η w := hηC.eventually (by simp)
    have h2 : ∀ᶠ w in 𝓝 ((0 : K), z₀.2), ∀ᶠ w' in 𝓝 w, G (w', η w') = 0 :=
      hηG.eventually_nhds
    have h3 : ∀ᶠ w in 𝓝 ((0 : K), z₀.2), Θ w ∈ Ω ∧ Function.Injective (T (Θ w)) := by
      have : Tendsto Θ (𝓝 ((0 : K), z₀.2)) (𝓝 z₀) := by
        have := hΘc.tendsto
        rwa [hΘ0] at this
      exact this.eventually hΩ'
    exact h1.and (h2.and h3)
  -- every point of `W` is a zero, and the derivative of the parametrisation
  have hfd : ∀ w ∈ W, HasFDerivAt f ((ContinuousLinearMap.fst ℝ P X).comp
      (L.comp ((ContinuousLinearMap.id ℝ (K × X)).prod (fderiv ℝ η w)))) w := by
    intro w hw
    have hηd : HasFDerivAt η (fderiv ℝ η w) w := (hw.1.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun w : K × X => (w, η w))
        ((ContinuousLinearMap.id ℝ (K × X)).prod (fderiv ℝ η w)) w :=
      (hasFDerivAt_id w).prodMk hηd
    have h2 : HasFDerivAt Θ (L.comp ((ContinuousLinearMap.id ℝ (K × X)).prod (fderiv ℝ η w))) w :=
      ((L.hasFDerivAt).comp w h1).const_add _
    exact (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.comp w h2
  have hcrit : ∀ w ∈ W, ¬ Function.Injective
      (fderiv ℝ g (Θ w) ∘L ContinuousLinearMap.inr ℝ P X) →
      ¬ Function.Injective (fderiv ℝ f w) := by
    intro w hw hninj
    have hηd : HasFDerivAt η (fderiv ℝ η w) w := (hw.1.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun w : K × X => (w, η w))
        ((ContinuousLinearMap.id ℝ (K × X)).prod (fderiv ℝ η w)) w :=
      (hasFDerivAt_id w).prodMk hηd
    have h2 : HasFDerivAt Θ (L.comp ((ContinuousLinearMap.id ℝ (K × X)).prod (fderiv ℝ η w))) w :=
      ((L.hasFDerivAt).comp w h1).const_add _
    have hgd : HasFDerivAt g (fderiv ℝ g (Θ w)) (Θ w) :=
      ((hg.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hw.2.2.1)).hasFDerivAt
    have hcomp := hgd.comp w h2
    have hzero : HasFDerivAt (g ∘ Θ) (0 : K × X →L[ℝ] Y) w := by
      refine (hasFDerivAt_const (0 : Y) w).congr_of_eventuallyEq ?_
      filter_upwards [hw.2.1] with w' hw'
      exact hw'
    have hD := hcomp.unique hzero
    -- a nonzero vector in the kernel of the partial derivative in the direction of `X`
    obtain ⟨δx, hδx, hδx0⟩ : ∃ δx : X, fderiv ℝ g (Θ w) (0, δx) = 0 ∧ δx ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hninj
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      exact hcon x (by simpa using hx)
    set y' : Y := fderiv ℝ η w (0, δx) with hy'
    have h3 : fderiv ℝ g (Θ w) (L (((0 : K), δx), y')) = 0 := by
      have := congrArg (fun S : K × X →L[ℝ] Y => S ((0 : K), δx)) hD
      simpa using this
    have h4 : L (((0 : K), δx), y') = (A y', 0) + (0, δx) := by
      simp [hL]
    have h5 : T (Θ w) y' = 0 := by
      rw [h4, map_add, hδx, add_zero] at h3
      exact h3
    have h6 : y' = 0 := (injective_iff_map_eq_zero (T (Θ w))).1 hw.2.2.2 y' h5
    have h7 : fderiv ℝ f w ((0 : K), δx) = 0 := by
      rw [(hfd w hw).fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply]
      rw [← hy', h6, hL]
      simp
    intro hinj
    have : ((0 : K), δx) = 0 := hinj (by rw [h7, map_zero])
    exact hδx0 (by simpa using congrArg Prod.snd this)
  -- Sard's lemma for the parametrisation
  have hfin : finrank ℝ P = finrank ℝ (K × X) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Dp : P →ₗ[ℝ] Y)
    have h2 : LinearMap.range (Dp : P →ₗ[ℝ] Y) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [h2, finrank_top] at h1
    rw [Module.finrank_prod, hXY]
    have : finrank ℝ K = finrank ℝ (LinearMap.ker (Dp : P →ₗ[ℝ] Y)) := rfl
    omega
  let e : P ≃L[ℝ] K × X := ContinuousLinearEquiv.ofFinrankEq hfin
  let crit : Set (K × X) := {w | w ∈ W ∧ ¬ Function.Injective (fderiv ℝ f w)}
  have hsard : μ (f '' crit) = 0 := by
    have h1 : μ ((f ∘ e) '' (e ⁻¹' crit)) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
        (f' := fun q => (fderiv ℝ f (e q)).comp (e : P →L[ℝ] K × X)) (fun q hq => ?_)
        (fun q hq => ?_)
      · have h2 : HasFDerivAt f (fderiv ℝ f (e q)) (e q) :=
          (hfd (e q) hq.1).differentiableAt.hasFDerivAt
        exact (h2.comp q e.hasFDerivAt).hasFDerivWithinAt
      · refine det_eq_zero_of_not_injective _ fun hinj => hq.2 ?_
        intro a b hab
        obtain ⟨a', rfl⟩ := e.surjective a
        obtain ⟨b', rfl⟩ := e.surjective b
        exact congrArg e (hinj hab)
    have h2 : (f ∘ e) '' (e ⁻¹' crit) = f '' crit := by
      rw [image_comp, image_preimage_eq _ e.surjective]
    rwa [h2] at h1
  -- the neighbourhood `U` of `z₀` and the inclusion of the bad parameters in the critical values
  let πK : P →L[ℝ] K :=
    (ContinuousLinearMap.id ℝ P - A.comp Dp).codRestrict K (fun x => by
      change Dp ((ContinuousLinearMap.id ℝ P - A.comp Dp) x) = 0
      simp [hA'])
  have hπK : ∀ x : P, ((πK x : K) : P) = x - A (Dp x) := fun x => rfl
  let v : P × X → (K × X) × Y := fun z => ((πK (z.1 - z₀.1), z.2), Dp (z.1 - z₀.1))
  have hv0 : v z₀ = u := by
    simp [v, u]
  have hvc : Continuous v := by
    fun_prop
  have hLv : ∀ z : P × X, (z₀.1, (0 : X)) + L (v z) = z := by
    intro z
    rw [hL]
    ext
    · have h1 : ((πK (z.1 - z₀.1) : K) : P) = (z.1 - z₀.1) - A (Dp (z.1 - z₀.1)) := hπK _
      change z₀.1 + (((πK (z.1 - z₀.1) : K) : P) + A (Dp (z.1 - z₀.1))) = z.1
      rw [h1]
      abel
    · simp [v]
  let U : Set (P × X) := {z | (G (v z) = 0 ↔ η (v z).1 = (v z).2) ∧ (v z).1 ∈ W}
  have hU : U ∈ 𝓝 z₀ := by
    have hvt : Tendsto v (𝓝 z₀) (𝓝 u) := by
      have := hvc.continuousAt (x := z₀)
      rwa [ContinuousAt, hv0] at this
    have h1 : ∀ᶠ z in 𝓝 z₀, (G (v z) = 0 ↔ η (v z).1 = (v z).2) := hvt.eventually hηiff
    have h2 : ∀ᶠ z in 𝓝 z₀, (v z).1 ∈ W := by
      have : Tendsto (fun z => (v z).1) (𝓝 z₀) (𝓝 ((0 : K), z₀.2)) :=
        (continuous_fst.tendsto u).comp hvt
      exact this.eventually hW
    exact h1.and h2
  refine ⟨U, hU, measure_mono_null ?_ hsard⟩
  rintro _ ⟨z, ⟨hzU, hzΩ, hz0, hzninj⟩, rfl⟩
  have hGv : G (v z) = 0 := by
    change g ((z₀.1, 0) + L (v z)) = 0
    rw [hLv, hz0]
  have hηv : η (v z).1 = (v z).2 := hzU.1.1 hGv
  have hΘv : Θ (v z).1 = z := by
    change (z₀.1, (0 : X)) + L ((v z).1, η (v z).1) = z
    rw [hηv]
    exact hLv z
  refine ⟨(v z).1, ⟨hzU.2, hcrit _ hzU.2 ?_⟩, ?_⟩
  · rw [hΘv]
    exact hzninj
  · change (Θ (v z).1).1 = z.1
    rw [hΘv]

/-- The parameters of the degenerate zeros of a family form a null set, if the partial derivative
in the parameter direction is onto at every zero and the spaces `X` and `Y` have the same
dimension. -/
theorem measure_fst_image_degenerateZeros [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : P × X → Y} {Ω : Set (P × X)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXY : finrank ℝ X = finrank ℝ Y)
    (hsurj : ∀ z ∈ Ω, g z = 0 →
      Function.Surjective (fderiv ℝ g z ∘L ContinuousLinearMap.inl ℝ P X)) :
    μ (Prod.fst '' degenerateZeros g Ω) = 0 := by
  have hloc : ∀ z ∈ degenerateZeros g Ω, ∃ U ∈ 𝓝 z,
      μ (Prod.fst '' (U ∩ degenerateZeros g Ω)) = 0 := fun z hz =>
    exists_mem_nhds_measure_fst_image_eq_zero μ hΩ hg hXY hz.1 hz.2.1 (hsurj z hz.1 hz.2.1)
  choose! U hU hUμ using hloc
  obtain ⟨t, hts, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U)
    (s := degenerateZeros g Ω) (fun z hz => mem_nhdsWithin_of_mem_nhds (hU z hz))
  have hsub : Prod.fst '' degenerateZeros g Ω ⊆
      ⋃ z ∈ t, Prod.fst '' (U z ∩ degenerateZeros g Ω) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', hz't, hzU⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨z', hz't, z, ⟨hzU, hz⟩, rfl⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff htc).2 fun z hz => hUμ z (hts hz))

/-- **Parametric transversality, equal dimensions.**  Let `g : P × X → Y` be `C¹` on the open set
`Ω`, with `X` and `Y` of the same finite dimension, and suppose that at every zero of `g` in `Ω`
the partial derivative in the direction of the parameter space `P` is onto.  Then for almost every
parameter `p`, every zero `x` of `g (p, ·)` is nondegenerate: the partial derivative in the
direction of `X` is injective there. -/
theorem ae_injective_fderiv_inr [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : P × X → Y} {Ω : Set (P × X)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXY : finrank ℝ X = finrank ℝ Y)
    (hsurj : ∀ z ∈ Ω, g z = 0 →
      Function.Surjective (fderiv ℝ g z ∘L ContinuousLinearMap.inl ℝ P X)) :
    ∀ᵐ p ∂μ, ∀ x, (p, x) ∈ Ω → g (p, x) = 0 →
      Function.Injective (fderiv ℝ g (p, x) ∘L ContinuousLinearMap.inr ℝ P X) := by
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_fst_image_degenerateZeros μ hΩ hg hXY hsurj)
  intro p hp
  simp only [Set.mem_ofPred_eq, not_forall] at hp
  obtain ⟨x, hxΩ, hx0, hx⟩ := hp
  exact ⟨(p, x), ⟨hxΩ, hx0, hx⟩, rfl⟩

/-- **Parametric transversality, excess of equations.**  Let `g : P × X → Y` be `C¹` on the open
set `Ω`, with the dimension of `X` smaller than that of `Y`, and suppose that at every zero of `g`
in `Ω` the partial derivative in the direction of the parameter space `P` is onto.  Then for almost
every parameter `p` the map `g (p, ·)` has no zero in `Ω`. -/
theorem ae_ne_zero [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : P × X → Y} {Ω : Set (P × X)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXY : finrank ℝ X < finrank ℝ Y)
    (hsurj : ∀ z ∈ Ω, g z = 0 →
      Function.Surjective (fderiv ℝ g z ∘L ContinuousLinearMap.inl ℝ P X)) :
    ∀ᵐ p ∂μ, ∀ x, (p, x) ∈ Ω → g (p, x) ≠ 0 := by
  -- pad `X` by a space `E` of the missing dimension
  set k : ℕ := finrank ℝ Y - finrank ℝ X with hk
  have hkpos : 0 < k := Nat.sub_pos_of_lt hXY
  let E := Fin k → ℝ
  let φ : P × (X × E) →L[ℝ] P × X :=
    (ContinuousLinearMap.fst ℝ P (X × E)).prod
      ((ContinuousLinearMap.fst ℝ X E).comp (ContinuousLinearMap.snd ℝ P (X × E)))
  have hφ : ∀ z : P × (X × E), φ z = (z.1, z.2.1) := fun z => rfl
  let g' : P × (X × E) → Y := fun z => g (φ z)
  let Ω' : Set (P × (X × E)) := φ ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage φ.continuous
  have hg' : ContDiffOn ℝ 1 g' Ω' := hg.comp φ.contDiff.contDiffOn (fun z hz => hz)
  have hXY' : finrank ℝ (X × E) = finrank ℝ Y := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    exact Nat.add_sub_of_le hXY.le
  have hfd : ∀ z ∈ Ω', fderiv ℝ g' z = (fderiv ℝ g (φ z)).comp φ := by
    intro z hz
    have h1 : HasFDerivAt g (fderiv ℝ g (φ z)) (φ z) :=
      ((hg.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt
    exact (h1.comp z φ.hasFDerivAt).fderiv
  have hsurj' : ∀ z ∈ Ω', g' z = 0 →
      Function.Surjective (fderiv ℝ g' z ∘L ContinuousLinearMap.inl ℝ P (X × E)) := by
    intro z hz hz0
    have h1 := hsurj (φ z) hz hz0
    intro y
    obtain ⟨q, hq⟩ := h1 y
    refine ⟨q, ?_⟩
    rw [hfd z hz]
    simpa [hφ] using hq
  filter_upwards [ae_injective_fderiv_inr μ hΩ' hg' hXY' hsurj'] with p hp x hxΩ hx0
  have hz : (p, (x, (0 : E))) ∈ Ω' := by
    change φ (p, (x, (0 : E))) ∈ Ω
    rwa [hφ]
  have hinj := hp (x, 0) hz (by change g (φ (p, (x, (0 : E)))) = 0; rwa [hφ])
  rw [hfd _ hz] at hinj
  have h1 : ((fderiv ℝ g (φ (p, (x, (0 : E))))).comp φ ∘L ContinuousLinearMap.inr ℝ P (X × E))
      ((0 : X), (fun _ => (1 : ℝ) : E)) = 0 := by
    have h0 : φ (ContinuousLinearMap.inr ℝ P (X × E) ((0 : X), (fun _ => (1 : ℝ) : E))) = 0 := by
      rw [hφ]
      simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h0, map_zero]
  have h2 := hinj (h1.trans (map_zero _).symm)
  have h3 : (fun _ => (1 : ℝ) : E) = 0 := congrArg Prod.snd h2
  have h4 := congrFun h3 ⟨0, hkpos⟩
  simp at h4

end ParamTransversality
