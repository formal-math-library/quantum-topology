import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Regular parameters of a family of square systems of equations

If a family of as many equations as variables is submersive at each solution, then for almost every
parameter the system is regular at each of its solutions: the solutions form a manifold of the
dimension of the parameters, and the other parameters are critical values of its projection.

## Main results

* `Canon.isOpen_setOf_surjective`
* `Canon.measure_setOf_singular_solution_eq_zero`
-/

noncomputable section

open Set Module Filter Topology MeasureTheory

namespace Canon

variable {X P V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
/-- Surjective linear maps between finite-dimensional spaces form an open set. -/
theorem isOpen_setOf_surjective : IsOpen {L : X →L[ℝ] V | Function.Surjective L} := by
  have e : {L : X →L[ℝ] V | Function.Surjective L} =
      ⋃ S : V →L[ℝ] X, (fun L : X →L[ℝ] V => L.comp S) ⁻¹' {T | Function.Injective T} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun hL => ?_, fun ⟨S, hS⟩ => ?_⟩
    · obtain ⟨S, hS⟩ := L.toLinearMap.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 hL)
      refine ⟨LinearMap.toContinuousLinearMap S, ?_⟩
      have h : ∀ v, L (S v) = v := fun v => LinearMap.congr_fun hS v
      exact Function.LeftInverse.injective (g := id) h
    · exact Function.Surjective.of_comp (g := S)
        ((LinearMap.injective_iff_surjective (f := (L.comp S).toLinearMap)).1 hS)
  rw [e]
  exact isOpen_iUnion fun S => ContinuousLinearMap.isOpen_injective.preimage (by fun_prop)

/-- The parameters at which a square system, submersive at its solutions in the family, has a
singular solution form a null set. -/
theorem measure_setOf_singular_solution_eq_zero (hdim : finrank ℝ X = finrank ℝ V)
    {O : Set (X × P)} (hO : IsOpen O) {Φ : X × P → V} (hΦ : ContDiffOn ℝ 1 Φ O)
    (hsurj : ∀ z ∈ O, Φ z = 0 → Function.Surjective (fderiv ℝ Φ z)) :
    μ {p | ∃ x, (x, p) ∈ O ∧ Φ (x, p) = 0 ∧ ∃ w ≠ 0, fderiv ℝ Φ (x, p) (w, 0) = 0} = 0 := by
  let Z : Set (X × P) := {z | z ∈ O ∧ Φ z = 0 ∧ ∃ w ≠ 0, fderiv ℝ Φ z (w, 0) = 0}
  suffices key : ∀ z₀ ∈ Z, ∃ W ∈ 𝓝 z₀, μ (Prod.snd '' (W ∩ Z)) = 0 by
    choose! W hW hWd using key
    obtain ⟨t, ht, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (fun z (hz : z ∈ Z) => mem_nhdsWithin_of_mem_nhds (hW z hz))
    refine measure_mono_null (fun p ⟨x, hx⟩ => ?_)
      ((measure_biUnion_null_iff htc).2 fun y hy => hWd y (ht hy))
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover (show (x, p) ∈ Z from hx))
    exact mem_iUnion₂.2 ⟨y, hy, (x, p), ⟨hxy, hx⟩, rfl⟩
  intro z₀ hz₀
  have hat : ContDiffAt ℝ 1 Φ z₀ := hΦ.contDiffAt (hO.mem_nhds hz₀.1)
  set L : X × P →L[ℝ] V := fderiv ℝ Φ z₀ with hL
  obtain ⟨π₀, hπ₀⟩ := L.ker.subtype.exists_leftInverse_of_injective L.ker.ker_subtype
  let π : X × P →L[ℝ] L.ker := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ w : L.ker, π w = w := fun w => LinearMap.congr_fun hπ₀ w
  let A : X × P →L[ℝ] V × L.ker := L.prod π
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun z hz => ?_
    simp only [A, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hz
    exact (congrArg Subtype.val ((hπ ⟨z, hz.1⟩).symm.trans hz.2) :)
  have hrank : finrank ℝ P = finrank ℝ L.ker := by
    have hr := (L : X × P →ₗ[ℝ] V).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj z₀ hz₀.1 hz₀.2.1), finrank_top, Module.finrank_prod] at hr
    omega
  let e : (X × P) ≃L[ℝ] V × L.ker := (LinearMap.linearEquivOfInjective (A : X × P →ₗ[ℝ] V × L.ker)
    hA (by rw [Module.finrank_prod, Module.finrank_prod]; omega)).toContinuousLinearEquiv
  let c : P ≃L[ℝ] L.ker := ContinuousLinearEquiv.ofFinrankEq hrank
  let Θ : X × P → V × L.ker := fun z => (Φ z, π z)
  have hΘ : ContDiffAt ℝ 1 Θ z₀ := hat.prodMk π.contDiff.contDiffAt
  have hd : HasFDerivAt Θ (e : X × P →L[ℝ] V × L.ker) z₀ :=
    (hat.differentiableAt one_ne_zero).hasFDerivAt.prodMk π.hasFDerivAt
  set g := hΘ.localInverse hd one_ne_zero
  have hg : ContDiffAt ℝ 1 g (Θ z₀) := hΘ.to_localInverse hd one_ne_zero
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hleft : ∀ᶠ z in 𝓝 z₀, g (Θ z) = z :=
    (hΘ.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse
  have hcont : ∀ᶠ z in 𝓝 z₀, Θ z ∈ Metric.ball (Θ z₀) ε :=
    hΘ.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  let f : P → P := fun q => (g (0, c q)).2
  let s : Set P := {q | ((0 : V), c q) ∈ Metric.ball (Θ z₀) ε}
  have hs : IsOpen s := Metric.isOpen_ball.preimage (continuous_const.prodMk c.continuous)
  have hf : ContDiffOn ℝ 1 f s := contDiff_snd.comp_contDiffOn
    (hgu.comp (contDiff_const.prodMk c.contDiff).contDiffOn fun q hq => hball hq)
  have hcrit : μ (f '' {q ∈ s | (fderiv ℝ f q).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fun q => fderiv ℝ f q)
      (fun q hq => ((hf.differentiableOn one_ne_zero q hq.1).differentiableAt
        (hs.mem_nhds hq.1)).hasFDerivAt.hasFDerivWithinAt) fun q hq => hq.2
  obtain ⟨W, hWsub, hWo, hzW⟩ := mem_nhds_iff.1
    ((hleft.and hcont).and (hO.mem_nhds hz₀.1))
  refine ⟨W, hWo.mem_nhds hzW, measure_mono_null ?_ hcrit⟩
  rintro _ ⟨z, ⟨hzW, hzO, hz0, w, hw, hwz⟩, rfl⟩
  obtain ⟨⟨hzg, hzb⟩, -⟩ := hWsub hzW
  have hzΘ : ((0 : V), c (c.symm (π z))) = Θ z := by simp [Θ, hz0]
  have hsz : c.symm (π z) ∈ s := by
    show ((0 : V), c (c.symm (π z))) ∈ Metric.ball (Θ z₀) ε
    rwa [hzΘ]
  refine ⟨c.symm (π z), ⟨hsz, ?_⟩, ?_⟩
  · have hdg : HasFDerivAt g (fderiv ℝ g (Θ z)) (Θ z) :=
      ((hgu.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hzb)).differentiableAt
        one_ne_zero |>.hasFDerivAt
    have hdΘ : HasFDerivAt Θ ((fderiv ℝ Φ z).prod π) z :=
      ((hΦ.contDiffAt (hO.mem_nhds hzO)).differentiableAt one_ne_zero).hasFDerivAt.prodMk
        π.hasFDerivAt
    have hcomp : (fderiv ℝ g (Θ z)).comp ((fderiv ℝ Φ z).prod π) = ContinuousLinearMap.id ℝ _ :=
      (hdg.comp z hdΘ).unique ((hasFDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWo.mem_nhds hzW) fun y hy => (hWsub hy).1.1))
    have hgw : fderiv ℝ g (Θ z) ((0 : V), π (w, 0)) = (w, 0) := by
      have := DFunLike.congr_fun hcomp (w, (0 : P))
      simpa [hwz] using this
    have hπw : π (w, 0) ≠ 0 := fun h0 => hw (by
      rw [h0, show ((0 : V), (0 : L.ker)) = 0 from rfl, map_zero] at hgw
      exact (congrArg Prod.fst hgw).symm)
    have hdq : HasFDerivAt (fun q : P => g (0, c q))
        ((fderiv ℝ g (Θ z)).comp ((0 : P →L[ℝ] V).prod (c : P →L[ℝ] L.ker))) (c.symm (π z)) :=
      HasFDerivAt.comp (c.symm (π z)) (f := fun q : P => ((0 : V), c q)) (by rwa [hzΘ])
        ((hasFDerivAt_const (0 : V) _).prodMk c.hasFDerivAt)
    have hfq : fderiv ℝ f (c.symm (π z)) (c.symm (π (w, 0))) = 0 := by
      rw [show f = (fun q : P => (g (0, c q)).2) from rfl, (hdq.snd).fderiv]
      simp [hgw]
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hker => hπw ?_
    have : c.symm (π (w, 0)) ∈ (fderiv ℝ f (c.symm (π z))).toLinearMap.ker := hfq
    rw [hker, Submodule.mem_bot] at this
    simpa using congrArg c this
  · show (g (0, c (c.symm (π z)))).2 = z.2
    rw [hzΘ, hzg]

end Canon

end
