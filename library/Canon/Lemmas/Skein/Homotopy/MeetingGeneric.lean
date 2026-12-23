/-
Generic sweeps of an arc meet a curve transversally.
-/
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Generic sweeps meet a curve transversally

Two statements of general position.

* `ParamTransversality.ae_injective_fderiv_inr_of_surjective`: parametric transversality in the
  zero-dimensional case, under the hypothesis that the *full* derivative of the family
  `g : P × X → Y` is onto at every zero (in `ParamTransversality.ae_injective_fderiv_inr` the
  partial derivative in the parameter direction is asked to be onto).  If `X` and `Y` have the
  same dimension then for almost every parameter `p` the zeros of `g (p, ·)` are nondegenerate.

* `Skein.Homotopy.ae_linearIndependent_meeting`: the sweep
  `(s, τ) ↦ α s + τ • (D s + lam s • w)` of an arc `α` which is monotone for a linear functional
  `ℓ`, in a direction `D + lam • w` killed by `ℓ`, meets a given curve `Y` transversally for
  almost every `w = p.1 • e₁ + p.2 • e₂` in the kernel of `ℓ`: at every meeting point the two
  partial derivatives of the sweep and the velocity of the curve are linearly independent.

The first is proved as in `Canon.Lemmas.Reidemeister.ParametricTransversality`: near a zero the
zero set is parametrised by a `C¹` map defined on the kernel of the derivative (implicit function
theorem), a degenerate zero is a critical point of the parametrisation followed by the projection
to `P`, and Sard's lemma in equal dimension applies.
-/

open MeasureTheory Set Filter Topology Module
open scoped ContDiff

namespace ParamTransversality

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Local form of parametric transversality with the full derivative onto: near a zero `z₀` of
`g` at which the derivative of `g` is onto, the parameters of the degenerate zeros form a null
set. -/
theorem exists_mem_nhds_measure_fst_image_eq_zero_of_surjective [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : P × X → Y} {Ω : Set (P × X)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXY : finrank ℝ X = finrank ℝ Y) {z₀ : P × X} (hz₀ : z₀ ∈ Ω)
    (h0 : g z₀ = 0) (hsurj : Function.Surjective (fderiv ℝ g z₀)) :
    ∃ U ∈ 𝓝 z₀, μ (Prod.fst '' (U ∩ degenerateZeros g Ω)) = 0 := by
  classical
  set Dg : P × X →L[ℝ] Y := fderiv ℝ g z₀ with hDg
  obtain ⟨A, hA⟩ := Dg.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hA' : ∀ y, Dg (A y) = y := fun y => by
    have := congrArg (fun T : Y →L[ℝ] Y => T y) hA
    simpa using this
  let K : Submodule ℝ (P × X) := LinearMap.ker (Dg : P × X →ₗ[ℝ] Y)
  -- the linear part of the reparametrisation `(k, y) ↦ k + A y`
  let L : K × Y →L[ℝ] P × X :=
    K.subtypeL.comp (ContinuousLinearMap.fst ℝ K Y) + A.comp (ContinuousLinearMap.snd ℝ K Y)
  have hL : ∀ v : K × Y, L v = (v.1 : P × X) + A v.2 := fun v => rfl
  let G : K × Y → Y := fun v => g (z₀ + L v)
  let u : K × Y := (0, 0)
  have hu : z₀ + L u = z₀ := by
    simp [hL, u]
  have hgz₀ : ContDiffAt ℝ 1 g z₀ := hg.contDiffAt (hΩ.mem_nhds hz₀)
  have cdG : ContDiffAt ℝ 1 G u := by
    have h1 : ContDiffAt ℝ 1 (fun v : K × Y => z₀ + L v) u :=
      (contDiff_const.add L.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ 1 g (z₀ + L u) := by rw [hu]; exact hgz₀
    exact h2.comp u h1
  have hGu : G u = 0 := by
    change g (z₀ + L u) = 0
    rw [hu, h0]
  have hfG : fderiv ℝ G u = Dg.comp L := by
    have h1 : HasFDerivAt (fun v : K × Y => z₀ + L v) L u := (L.hasFDerivAt).const_add _
    have h2 : HasFDerivAt g Dg (z₀ + L u) := by
      rw [hu]
      exact (hgz₀.differentiableAt (by norm_num)).hasFDerivAt
    exact (h2.comp u h1).fderiv
  have hinv : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ K Y).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ Y, ?_⟩
    ext y
    rw [hfG]
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have : L ((0 : K), y) = A y := by
      simp [hL]
    rw [this]
    exact (hA' y).symm
  set η : K → Y := cdG.implicitFunction (by norm_num) hinv with hη
  have hη0 : η 0 = 0 := cdG.implicitFunction_apply_self (by norm_num) hinv
  have hηG : ∀ᶠ w in 𝓝 (0 : K), G (w, η w) = 0 := by
    have := cdG.eventually_apply_implicitFunction (by norm_num) hinv
    simpa [hGu, u] using this
  have hηiff : ∀ᶠ v in 𝓝 u, G v = 0 ↔ η v.1 = v.2 := by
    have := cdG.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
    simpa [hGu] using this
  have hηC : ContDiffAt ℝ 1 η (0 : K) := cdG.contDiffAt_implicitFunction (by norm_num) hinv
  -- the parametrisation of the zero set and its first component
  let Θ : K → P × X := fun w => z₀ + L (w, η w)
  let f : K → P := fun w => (Θ w).1
  have hΘ0 : Θ 0 = z₀ := by
    change z₀ + L ((0 : K), η 0) = z₀
    rw [hη0]
    exact hu
  have hΘc : ContinuousAt Θ (0 : K) := by
    have h1 : ContinuousAt (fun w : K => (w, η w)) (0 : K) :=
      continuousAt_id.prodMk hηC.continuousAt
    exact (continuous_const.add L.continuous).continuousAt.comp h1
  -- the open set where the derivative composed with `A` stays injective
  let T : P × X → (Y →L[ℝ] Y) := fun z => fderiv ℝ g z ∘L A
  have hTc : ContinuousAt T z₀ := by
    have h1 : ContinuousAt (fderiv ℝ g) z₀ := hgz₀.continuousAt_fderiv (by norm_num)
    exact h1.clm_comp continuousAt_const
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
  let W : Set K := {w | ContDiffAt ℝ 1 η w ∧ (∀ᶠ w' in 𝓝 w, G (w', η w') = 0) ∧
    (Θ w ∈ Ω ∧ Function.Injective (T (Θ w)))}
  have hW : W ∈ 𝓝 (0 : K) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : K), ContDiffAt ℝ 1 η w := hηC.eventually (by simp)
    have h2 : ∀ᶠ w in 𝓝 (0 : K), ∀ᶠ w' in 𝓝 w, G (w', η w') = 0 := hηG.eventually_nhds
    have h3 : ∀ᶠ w in 𝓝 (0 : K), Θ w ∈ Ω ∧ Function.Injective (T (Θ w)) := by
      have : Tendsto Θ (𝓝 (0 : K)) (𝓝 z₀) := by
        have := hΘc.tendsto
        rwa [hΘ0] at this
      exact this.eventually hΩ'
    exact h1.and (h2.and h3)
  -- the derivative of the parametrisation
  have hΘd : ∀ w ∈ W, HasFDerivAt Θ
      (L.comp ((ContinuousLinearMap.id ℝ K).prod (fderiv ℝ η w))) w := by
    intro w hw
    have hηd : HasFDerivAt η (fderiv ℝ η w) w := (hw.1.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun w : K => (w, η w))
        ((ContinuousLinearMap.id ℝ K).prod (fderiv ℝ η w)) w := (hasFDerivAt_id w).prodMk hηd
    exact ((L.hasFDerivAt).comp w h1).const_add _
  have hfd : ∀ w ∈ W, HasFDerivAt f ((ContinuousLinearMap.fst ℝ P X).comp
      (L.comp ((ContinuousLinearMap.id ℝ K).prod (fderiv ℝ η w)))) w := fun w hw =>
    (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.comp w (hΘd w hw)
  -- the projection onto the kernel along the range of `A`
  let πK : P × X →L[ℝ] K :=
    (ContinuousLinearMap.id ℝ (P × X) - A.comp Dg).codRestrict K (fun x => by
      change Dg ((ContinuousLinearMap.id ℝ (P × X) - A.comp Dg) x) = 0
      simp [hA'])
  have hπK : ∀ x : P × X, ((πK x : K) : P × X) = x - A (Dg x) := fun x => rfl
  have hcrit : ∀ w ∈ W, ¬ Function.Injective
      (fderiv ℝ g (Θ w) ∘L ContinuousLinearMap.inr ℝ P X) →
      ¬ Function.Injective (fderiv ℝ f w) := by
    intro w hw hninj
    have hgd : HasFDerivAt g (fderiv ℝ g (Θ w)) (Θ w) :=
      ((hg.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hw.2.2.1)).hasFDerivAt
    have hcomp := hgd.comp w (hΘd w hw)
    have hzero : HasFDerivAt (g ∘ Θ) (0 : K →L[ℝ] Y) w := by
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
    -- its components in the kernel and along the range of `A`
    set k₀ : K := πK (0, δx) with hk₀
    set y₀ : Y := Dg (0, δx) with hy₀
    have hsplit : ((0 : P), δx) = (k₀ : P × X) + A y₀ := by
      rw [hπK]
      abel
    set y' : Y := fderiv ℝ η w k₀ with hy'
    have h3 : fderiv ℝ g (Θ w) ((k₀ : P × X) + A y') = 0 := by
      have := congrArg (fun S : K →L[ℝ] Y => S k₀) hD
      simpa [hL] using this
    have h4 : fderiv ℝ g (Θ w) ((k₀ : P × X) + A y₀) = 0 := by
      rw [← hsplit]
      exact hδx
    have h5 : T (Θ w) (y' - y₀) = 0 := by
      change fderiv ℝ g (Θ w) (A (y' - y₀)) = 0
      have h6 : A (y' - y₀) = ((k₀ : P × X) + A y') - ((k₀ : P × X) + A y₀) := by
        rw [map_sub]
        abel
      rw [h6, map_sub, h3, h4, sub_zero]
    have h6 : y' = y₀ := sub_eq_zero.1 ((injective_iff_map_eq_zero (T (Θ w))).1 hw.2.2.2 _ h5)
    have h7 : fderiv ℝ f w k₀ = 0 := by
      rw [(hfd w hw).fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply]
      rw [← hy', h6, hL]
      change ((k₀ : P × X) + A y₀).1 = 0
      rw [← hsplit]
    intro hinj
    have hk0 : k₀ = 0 := hinj (by rw [h7, map_zero])
    have hy0 : y₀ = 0 := by
      rw [← h6, hy', hk0, map_zero]
    have : ((0 : P), δx) = 0 := by
      rw [hsplit, hk0, hy0]
      simp
    exact hδx0 (by simpa using congrArg Prod.snd this)
  -- Sard's lemma for the parametrisation
  have hfin : finrank ℝ P = finrank ℝ K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Dg : P × X →ₗ[ℝ] Y)
    have h2 : LinearMap.range (Dg : P × X →ₗ[ℝ] Y) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [h2, finrank_top, Module.finrank_prod] at h1
    have : finrank ℝ K = finrank ℝ (LinearMap.ker (Dg : P × X →ₗ[ℝ] Y)) := rfl
    omega
  let e : P ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq hfin
  let crit : Set K := {w | w ∈ W ∧ ¬ Function.Injective (fderiv ℝ f w)}
  have hsard : μ (f '' crit) = 0 := by
    have h1 : μ ((f ∘ e) '' (e ⁻¹' crit)) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
        (f' := fun q => (fderiv ℝ f (e q)).comp (e : P →L[ℝ] K)) (fun q hq => ?_)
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
  let v : P × X → K × Y := fun z => (πK (z - z₀), Dg (z - z₀))
  have hv0 : v z₀ = u := by
    simp [v, u]
  have hvc : Continuous v := by
    fun_prop
  have hLv : ∀ z : P × X, z₀ + L (v z) = z := by
    intro z
    rw [hL]
    change z₀ + (((πK (z - z₀) : K) : P × X) + A (Dg (z - z₀))) = z
    rw [hπK]
    abel
  let U : Set (P × X) := {z | (G (v z) = 0 ↔ η (v z).1 = (v z).2) ∧ (v z).1 ∈ W}
  have hU : U ∈ 𝓝 z₀ := by
    have hvt : Tendsto v (𝓝 z₀) (𝓝 u) := by
      have := hvc.continuousAt (x := z₀)
      rwa [ContinuousAt, hv0] at this
    have h1 : ∀ᶠ z in 𝓝 z₀, (G (v z) = 0 ↔ η (v z).1 = (v z).2) := hvt.eventually hηiff
    have h2 : ∀ᶠ z in 𝓝 z₀, (v z).1 ∈ W := by
      have : Tendsto (fun z => (v z).1) (𝓝 z₀) (𝓝 (0 : K)) :=
        (continuous_fst.tendsto u).comp hvt
      exact this.eventually hW
    exact h1.and h2
  refine ⟨U, hU, measure_mono_null ?_ hsard⟩
  rintro _ ⟨z, ⟨hzU, hzΩ, hz0, hzninj⟩, rfl⟩
  have hGv : G (v z) = 0 := by
    change g (z₀ + L (v z)) = 0
    rw [hLv, hz0]
  have hηv : η (v z).1 = (v z).2 := hzU.1.1 hGv
  have hΘv : Θ (v z).1 = z := by
    change z₀ + L ((v z).1, η (v z).1) = z
    rw [hηv]
    exact hLv z
  refine ⟨(v z).1, ⟨hzU.2, hcrit _ hzU.2 ?_⟩, ?_⟩
  · rw [hΘv]
    exact hzninj
  · change (Θ (v z).1).1 = z.1
    rw [hΘv]

/-- **Parametric transversality, zero-dimensional case, with the full derivative onto.**  Let
`g : P × X → Y` be `C¹` on the open set `Ω`, with `X` and `Y` of the same dimension, and suppose
that the derivative of `g` is onto at every zero of `g` in `Ω`.  Then for almost every parameter
`p`, every zero `x` of `g (p, ·)` is nondegenerate: the partial derivative in the direction of
`X` is injective there. -/
theorem ae_injective_fderiv_inr_of_surjective [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : P × X → Y} {Ω : Set (P × X)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hXY : Module.finrank ℝ X = Module.finrank ℝ Y)
    (hsurj : ∀ z ∈ Ω, g z = 0 → Function.Surjective (fderiv ℝ g z)) :
    ∀ᵐ p ∂μ, ∀ x, (p, x) ∈ Ω → g (p, x) = 0 →
      Function.Injective (fderiv ℝ g (p, x) ∘L ContinuousLinearMap.inr ℝ P X) := by
  have hloc : ∀ z ∈ degenerateZeros g Ω, ∃ U ∈ 𝓝 z,
      μ (Prod.fst '' (U ∩ degenerateZeros g Ω)) = 0 := fun z hz =>
    exists_mem_nhds_measure_fst_image_eq_zero_of_surjective μ hΩ hg hXY hz.1 hz.2.1
      (hsurj z hz.1 hz.2.1)
  choose! U hU hUμ using hloc
  obtain ⟨t, hts, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U)
    (s := degenerateZeros g Ω) (fun z hz => mem_nhdsWithin_of_mem_nhds (hU z hz))
  have hsub : Prod.fst '' degenerateZeros g Ω ⊆
      ⋃ z ∈ t, Prod.fst '' (U z ∩ degenerateZeros g Ω) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', hz't, hzU⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨z', hz't, ⟨z, ⟨hzU, hz⟩, rfl⟩⟩
  have hnull : μ (Prod.fst '' degenerateZeros g Ω) = 0 :=
    measure_mono_null hsub ((measure_biUnion_null_iff htc).2 fun z hz => hUμ z (hts hz))
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro p hp
  simp only [Set.mem_ofPred_eq, not_forall] at hp
  obtain ⟨x, hxΩ, hx0, hx⟩ := hp
  exact ⟨(p, x), ⟨hxΩ, hx0, hx⟩, rfl⟩

end ParamTransversality

noncomputable section

namespace Skein.Homotopy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a differentiable map in a direction `v` is the derivative of the map along
the line through the point in that direction. -/
theorem fderiv_apply_eq_of_hasDerivAt_line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : G → F} {z v : G} {c : F} (hg : DifferentiableAt ℝ g z)
    (h : HasDerivAt (fun ε : ℝ => g (z + ε • v)) c 0) : fderiv ℝ g z v = c := by
  have h1 : HasDerivAt (fun ε : ℝ => z + ε • v) v 0 := by
    have h2 : HasDerivAt (fun ε : ℝ => ε • v) ((1 : ℝ) • v) 0 := (hasDerivAt_id 0).smul_const v
    rw [one_smul] at h2
    exact h2.const_add z
  have h3 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hg.hasFDerivAt
  exact (h3.comp_hasDerivAt 0 h1).unique h

/-- A function which is affine along a line has the slope as derivative. -/
theorem hasDerivAt_add_smul (C c : F) : HasDerivAt (fun ε : ℝ => C + ε • c) c 0 := by
  have h2 : HasDerivAt (fun ε : ℝ => ε • c) ((1 : ℝ) • c) 0 := (hasDerivAt_id 0).smul_const c
  rw [one_smul] at h2
  exact h2.const_add C

/-- The difference between the sweep `(s, τ) ↦ α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂))`
of an arc and a curve `Y`, as a function of the parameter `p = z.1` and of the unknowns
`(s, τ, t) = z.2`: its zeros are the meetings of the sweep with the curve. -/
def sweepMeet (α D : ℝ → F) (lam : ℝ → ℝ) (e₁ e₂ : F) (Y : ℝ → F)
    (z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : F :=
  α z.2.1 + z.2.2.1 • (D z.2.1 + lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) - Y z.2.2.2

variable {α D : ℝ → F} {lam : ℝ → ℝ} {e₁ e₂ : F} {Y : ℝ → F}

/-- The derivative of the family in the direction of the first parameter. -/
theorem fderiv_sweepMeet_param_one {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (sweepMeet α D lam e₁ e₂ Y) z) :
    fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((1, 0), (0, 0, 0)) = (z.2.2.1 * lam z.2.1) • e₁ := by
  refine fderiv_apply_eq_of_hasDerivAt_line hg ?_
  have h : (fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y
      (z + ε • (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ))))) =
      fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y z + ε • ((z.2.2.1 * lam z.2.1) • e₁) := by
    funext ε
    simp only [sweepMeet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, mul_one]
    module
  rw [h]
  exact hasDerivAt_add_smul _ _

/-- The derivative of the family in the direction of the second parameter. -/
theorem fderiv_sweepMeet_param_two {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (sweepMeet α D lam e₁ e₂ Y) z) :
    fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((0, 1), (0, 0, 0)) = (z.2.2.1 * lam z.2.1) • e₂ := by
  refine fderiv_apply_eq_of_hasDerivAt_line hg ?_
  have h : (fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y
      (z + ε • (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ))))) =
      fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y z + ε • ((z.2.2.1 * lam z.2.1) • e₂) := by
    funext ε
    simp only [sweepMeet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, mul_one]
    module
  rw [h]
  exact hasDerivAt_add_smul _ _

/-- The derivative of the family in the direction of the parameter `s` of the arc. -/
theorem fderiv_sweepMeet_arc {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (sweepMeet α D lam e₁ e₂ Y) z)
    (hα : DifferentiableAt ℝ α z.2.1) (hD : DifferentiableAt ℝ D z.2.1)
    (hlam : DifferentiableAt ℝ lam z.2.1) :
    fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((0, 0), (1, 0, 0)) =
      deriv α z.2.1 + z.2.2.1 • (deriv D z.2.1 + deriv lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) := by
  refine fderiv_apply_eq_of_hasDerivAt_line hg ?_
  have h : (fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y
      (z + ε • (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ), (0 : ℝ))))) =
      fun ε : ℝ => α (z.2.1 + ε) + z.2.2.1 • (D (z.2.1 + ε) + lam (z.2.1 + ε) •
        (z.1.1 • e₁ + z.1.2 • e₂)) - Y z.2.2.2 := by
    funext ε
    simp only [sweepMeet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, mul_one]
  rw [h]
  have hα' : HasDerivAt (fun ε : ℝ => α (z.2.1 + ε)) (deriv α z.2.1) 0 := by
    refine HasDerivAt.comp_const_add z.2.1 0 ?_
    rw [add_zero]
    exact hα.hasDerivAt
  have hD' : HasDerivAt (fun ε : ℝ => D (z.2.1 + ε)) (deriv D z.2.1) 0 := by
    refine HasDerivAt.comp_const_add z.2.1 0 ?_
    rw [add_zero]
    exact hD.hasDerivAt
  have hlam' : HasDerivAt (fun ε : ℝ => lam (z.2.1 + ε)) (deriv lam z.2.1) 0 := by
    refine HasDerivAt.comp_const_add z.2.1 0 ?_
    rw [add_zero]
    exact hlam.hasDerivAt
  have h1 : HasDerivAt (fun ε : ℝ => lam (z.2.1 + ε) • (z.1.1 • e₁ + z.1.2 • e₂))
      (deriv lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) 0 := hlam'.smul_const _
  have h2 : HasDerivAt (fun ε : ℝ => D (z.2.1 + ε) + lam (z.2.1 + ε) • (z.1.1 • e₁ + z.1.2 • e₂))
      (deriv D z.2.1 + deriv lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) 0 := hD'.add h1
  have h3 : HasDerivAt (fun ε : ℝ => z.2.2.1 • (D (z.2.1 + ε) + lam (z.2.1 + ε) •
      (z.1.1 • e₁ + z.1.2 • e₂)))
      (z.2.2.1 • (deriv D z.2.1 + deriv lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂))) 0 :=
    h2.const_smul _
  exact (hα'.add h3).sub_const _

/-- The derivative of the family in the direction of the sweeping parameter `τ`. -/
theorem fderiv_sweepMeet_sweep {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (sweepMeet α D lam e₁ e₂ Y) z) :
    fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((0, 0), (0, 1, 0)) =
      D z.2.1 + lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂) := by
  refine fderiv_apply_eq_of_hasDerivAt_line hg ?_
  have h : (fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y
      (z + ε • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ), (0 : ℝ))))) =
      fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y z +
        ε • (D z.2.1 + lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) := by
    funext ε
    simp only [sweepMeet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, mul_one]
    module
  rw [h]
  exact hasDerivAt_add_smul _ _

/-- The derivative of the family in the direction of the parameter `t` of the curve. -/
theorem fderiv_sweepMeet_curve {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (sweepMeet α D lam e₁ e₂ Y) z)
    (hY : DifferentiableAt ℝ Y z.2.2.2) :
    fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((0, 0), (0, 0, 1)) = -deriv Y z.2.2.2 := by
  refine fderiv_apply_eq_of_hasDerivAt_line hg ?_
  have h : (fun ε : ℝ => sweepMeet α D lam e₁ e₂ Y
      (z + ε • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))))) =
      fun ε : ℝ => α z.2.1 + z.2.2.1 • (D z.2.1 + lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) -
        Y (z.2.2.2 + ε) := by
    funext ε
    simp only [sweepMeet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, mul_one]
  rw [h]
  have hY' : HasDerivAt (fun ε : ℝ => Y (z.2.2.2 + ε)) (deriv Y z.2.2.2) 0 := by
    refine HasDerivAt.comp_const_add z.2.2.2 0 ?_
    rw [add_zero]
    exact hY.hasDerivAt
  exact hY'.const_sub _

/-- The family `sweepMeet` is `C¹` on the set where the parameter of the curve lies in a set on
which the curve is smooth. -/
theorem contDiffOn_sweepMeet (hα : ContDiff ℝ ∞ α) (hD : ContDiff ℝ ∞ D) (hlam : ContDiff ℝ ∞ lam)
    {V : Set ℝ} (hY : ContDiffOn ℝ ∞ Y V) :
    ContDiffOn ℝ 1 (sweepMeet α D lam e₁ e₂ Y) {z | z.2.2.2 ∈ V} := by
  have h1 : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      α z.2.1 + z.2.2.1 • (D z.2.1 + lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂))) := by
    fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => Y z.2.2.2) {z | z.2.2.2 ∈ V} :=
    hY.comp (contDiff_snd.snd.snd).contDiffOn (fun z hz => hz)
  exact (h1.contDiffOn.sub h2).of_le (by exact_mod_cast le_top)

/-- **Generic sweeps meet a curve transversally**, in a three-dimensional normed space.  See
`Skein.Homotopy.ae_linearIndependent_meeting`. -/
theorem ae_linearIndependent_meeting_of_finrank [FiniteDimensional ℝ F] (hF : finrank ℝ F = 3)
    (hα : ContDiff ℝ ∞ α) (hD : ContDiff ℝ ∞ D) (hlam : ContDiff ℝ ∞ lam)
    (ℓ : F →L[ℝ] ℝ) (hℓD : ∀ s, ℓ (D s) = 0) (he₁ : ℓ e₁ = 0) (he₂ : ℓ e₂ = 0)
    (he : LinearIndependent ℝ ![e₁, e₂])
    {U : Set ℝ} (hU : IsOpen U) (hmono : ∀ s ∈ U, ℓ (deriv α s) ≠ 0)
    (hlamU : ∀ s ∈ U, lam s ≠ 0) {V : Set ℝ} (hV : IsOpen V) (hY : ContDiffOn ℝ ∞ Y V) :
    ∀ᵐ p : ℝ × ℝ, ∀ s ∈ U, ∀ τ : ℝ, τ ≠ 0 → ∀ t ∈ V,
      α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂)) = Y t →
      LinearIndependent ℝ ![deriv α s + τ • (deriv D s + deriv lam s • (p.1 • e₁ + p.2 • e₂)),
        D s + lam s • (p.1 • e₁ + p.2 • e₂), deriv Y t] := by
  classical
  set Ω : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) := {z | z.2.1 ∈ U ∧ z.2.2.1 ≠ 0 ∧ z.2.2.2 ∈ V} with hΩdef
  have hΩ : IsOpen Ω := by
    have h1 : IsOpen {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | z.2.1 ∈ U} := hU.preimage (by fun_prop)
    have h2 : IsOpen {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | z.2.2.1 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have h3 : IsOpen {z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | z.2.2.2 ∈ V} := hV.preimage (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hg : ContDiffOn ℝ 1 (sweepMeet α D lam e₁ e₂ Y) Ω :=
    (contDiffOn_sweepMeet hα hD hlam hY).mono fun z hz => hz.2.2
  have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ (sweepMeet α D lam e₁ e₂ Y) z := fun z hz =>
    (hg.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
  have hαd : Differentiable ℝ α := hα.differentiable (by simp)
  have hDd : Differentiable ℝ D := hD.differentiable (by simp)
  have hlamd : Differentiable ℝ lam := hlam.differentiable (by simp)
  have hℓD' : ∀ s, ℓ (deriv D s) = 0 := by
    intro s
    have h1 : HasDerivAt (fun s => ℓ (D s)) (ℓ (deriv D s)) s :=
      ℓ.hasFDerivAt.comp_hasDerivAt s (hDd s).hasDerivAt
    have h2 : (fun s => ℓ (D s)) = fun _ => (0 : ℝ) := funext hℓD
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const s 0)
  have hsurj : ∀ z ∈ Ω, sweepMeet α D lam e₁ e₂ Y z = 0 →
      Function.Surjective (fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z) := by
    intro z hz _
    have hdz := hdiff z hz
    set a : F := deriv α z.2.1 +
      z.2.2.1 • (deriv D z.2.1 + deriv lam z.2.1 • (z.1.1 • e₁ + z.1.2 • e₂)) with ha
    have hℓa : ℓ a ≠ 0 := by
      have h1 : ℓ a = ℓ (deriv α z.2.1) := by
        simp [ha, hℓD', he₁, he₂]
      rw [h1]
      exact hmono _ hz.1
    have hli : LinearIndependent ℝ ![e₁, e₂, a] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
      have h2 : c 2 = 0 := by
        have h3 := congrArg ℓ hc
        simp only [map_add, map_smul, he₁, he₂, smul_eq_mul, mul_zero, zero_add, map_zero] at h3
        exact (mul_eq_zero.1 h3).resolve_right hℓa
      rw [h2, zero_smul, add_zero] at hc
      have h4 := Fintype.linearIndependent_iff.1 he ![c 0, c 1] (by
        simpa [Fin.sum_univ_two] using hc)
      intro i
      fin_cases i
      · simpa using h4 0
      · simpa using h4 1
      · exact h2
    have hspan : Submodule.span ℝ (Set.range ![e₁, e₂, a]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank' (by simp [hF])
    have hc : z.2.2.1 * lam z.2.1 ≠ 0 := mul_ne_zero hz.2.1 (hlamU _ hz.1)
    have hrange : LinearMap.range (fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z :
        (ℝ × ℝ) × (ℝ × ℝ × ℝ) →ₗ[ℝ] F) = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨(z.2.2.1 * lam z.2.1)⁻¹ • (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ))), ?_⟩
        change fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((z.2.2.1 * lam z.2.1)⁻¹ •
          (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ)))) = e₁
        rw [map_smul, fderiv_sweepMeet_param_one hdz, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · refine ⟨(z.2.2.1 * lam z.2.1)⁻¹ • (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ))), ?_⟩
        change fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) z ((z.2.2.1 * lam z.2.1)⁻¹ •
          (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ)))) = e₂
        rw [map_smul, fderiv_sweepMeet_param_two hdz, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · exact ⟨(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ), (0 : ℝ))),
          fderiv_sweepMeet_arc hdz (hαd _) (hDd _) (hlamd _)⟩
    exact LinearMap.range_eq_top.1 hrange
  have hXY : finrank ℝ (ℝ × ℝ × ℝ) = finrank ℝ F := by
    simp [hF]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have key := ParamTransversality.ae_injective_fderiv_inr_of_surjective
    (volume : Measure (ℝ × ℝ)) hΩ hg hXY hsurj
  filter_upwards [key] with p hp s hs τ hτ t ht hmeet
  have hzΩ : (p, (s, τ, t)) ∈ Ω := ⟨hs, hτ, ht⟩
  have h0 : sweepMeet α D lam e₁ e₂ Y (p, (s, τ, t)) = 0 := by
    change α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂)) - Y t = 0
    rw [hmeet, sub_self]
  have hinj := hp (s, τ, t) hzΩ h0
  have hdz := hdiff _ hzΩ
  have hYd : DifferentiableAt ℝ Y t :=
    ((hY.differentiableOn (by simp)).differentiableAt (hV.mem_nhds ht))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  have hdec : (((0 : ℝ), (0 : ℝ)), (c 0, c 1, -c 2)) =
      c 0 • (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ), (0 : ℝ))) +
      c 1 • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ), (0 : ℝ))) +
      (-c 2) • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
    simp
  have hv : fderiv ℝ (sweepMeet α D lam e₁ e₂ Y) (p, (s, τ, t))
      (((0 : ℝ), (0 : ℝ)), (c 0, c 1, -c 2)) = 0 := by
    rw [hdec, map_add, map_add, map_smul, map_smul, map_smul,
      fderiv_sweepMeet_arc hdz (hαd _) (hDd _) (hlamd _), fderiv_sweepMeet_sweep hdz,
      fderiv_sweepMeet_curve hdz hYd, smul_neg, neg_smul, neg_neg]
    exact hc
  have hzero : ((c 0, c 1, -c 2) : ℝ × ℝ × ℝ) = 0 := hinj (by
    rw [map_zero]
    exact hv)
  have h1 : c 0 = 0 := congrArg Prod.fst hzero
  have h2 : c 1 = 0 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hzero
  have h3 : c 2 = 0 := neg_eq_zero.1 (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hzero)
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- **Generic sweeps meet a curve transversally.**  Let `α` be a smooth arc in Euclidean
three-space which is monotone on `U` for a linear functional `ℓ`, let `D` be a smooth field of
directions killed by `ℓ`, let `e₁, e₂` be independent vectors killed by `ℓ`, and let `lam` be a
smooth function without zeros on `U`.  Then for almost every `p`, the sweep
`(s, τ) ↦ α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂))` of the arc meets a given curve `Y`,
smooth on the open set `V`, transversally away from `τ = 0`: at every meeting point the two
partial derivatives of the sweep and the velocity of the curve are linearly independent. -/
theorem ae_linearIndependent_meeting
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hD : ContDiff ℝ ∞ D) (hlam : ContDiff ℝ ∞ lam)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓD : ∀ s, ℓ (D s) = 0)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ℓ e₁ = 0) (he₂ : ℓ e₂ = 0)
    (he : LinearIndependent ℝ ![e₁, e₂])
    {U : Set ℝ} (hU : IsOpen U) (hmono : ∀ s ∈ U, ℓ (deriv α s) ≠ 0)
    (hlamU : ∀ s ∈ U, lam s ≠ 0)
    {Y : ℝ → EuclideanSpace ℝ (Fin 3)} {V : Set ℝ} (hV : IsOpen V) (hY : ContDiffOn ℝ ∞ Y V) :
    ∀ᵐ p : ℝ × ℝ, ∀ s ∈ U, ∀ τ : ℝ, τ ≠ 0 → ∀ t ∈ V,
      α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂)) = Y t →
      LinearIndependent ℝ ![deriv α s + τ • (deriv D s + deriv lam s • (p.1 • e₁ + p.2 • e₂)),
        D s + lam s • (p.1 • e₁ + p.2 • e₂), deriv Y t] :=
  ae_linearIndependent_meeting_of_finrank (by simp) hα hD hlam ℓ hℓD he₁ he₂ he hU hmono hlamU hV hY

end Skein.Homotopy
