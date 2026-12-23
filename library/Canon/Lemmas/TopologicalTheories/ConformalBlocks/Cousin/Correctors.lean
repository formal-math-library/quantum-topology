/-
Solving `∂̄u = σ` up to fixed forms, with bounded coefficients.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module

/-!
# Correctors for the equation `∂̄u = σ`

When finitely many forms of type `(0, 1)` separate the holomorphic forms, every form of type
`(0, 1)` becomes `∂̄` of a function after a combination of them is subtracted, with coefficients
bounded by the pairings of the form with finitely many holomorphic forms.  Cut-off polar parts at
points which meet every component separate the holomorphic forms as soon as their orders are
large enough.

## Main results

* `FarTopology.ConformalBlocks.exists_dbar_eq_sub_sum`: the equation up to the correctors.
* `FarTopology.ConformalBlocks.exists_separating_circleIntegrals`: finitely many Cauchy integrals
  at points of every component separate the holomorphic forms.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff Manifold NNReal

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **The equation `∂̄u = σ` up to correctors.**  If the forms `τ i` separate the holomorphic
forms, there are finitely many holomorphic forms `θ l` and a number `C` such that every `σ` is,
up to a combination of the `τ i` with coefficients at most `C` times the pairings of `σ` with
the `θ l`, `∂̄` of a smooth function. -/
theorem exists_dbar_eq_sub_sum {ι : Type*} [Fintype ι] {τ : ι → atlas ℂ X → ℂ → ℂ}
    (hτ : ∀ i, τ i ∈ zeroOneForms X)
    (hsep : ∀ θ ∈ holomorphicOneForms X, (∀ i, formPairing (τ i) θ = 0) → θ = 0) :
    ∃ (d : ℕ) (θ : Fin d → atlas ℂ X → ℂ → ℂ), (∀ l, θ l ∈ holomorphicOneForms X) ∧
      ∃ C, 0 ≤ C ∧ ∀ σ ∈ zeroOneForms X, ∃ (a : ι → ℂ) (u : X → ℂ), IsSmoothFunction u ∧
        dbar u = σ - ∑ i, a i • τ i ∧ ∀ i, ‖a i‖ ≤ C * ∑ l, ‖formPairing σ (θ l)‖ := by
  classical
  let V := holomorphicOneForms X
  have : Module.Finite ℂ V := finite_holomorphicOneForms
  have hlin : ∀ σ ∈ zeroOneForms X, ∃ f : Module.Dual ℂ V,
      ∀ θ : V, f θ = formPairing σ θ.1 := by
    intro σ hσ
    refine ⟨{ toFun := fun θ => formPairing σ θ.1, map_add' := ?_, map_smul' := ?_ },
      fun θ => rfl⟩
    · intro θ θ'
      simp only [formPairing, Submodule.coe_add, Pi.add_apply, mul_add]
      exact integralForm_add (isDensity_zeroOne_mul hσ θ.2) (isDensity_zeroOne_mul hσ θ'.2)
    · intro c θ
      simp only [formPairing, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integralForm_smul]
      congr 1
      funext e z
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  choose f hf using hlin
  set M : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ V :=
    Fintype.linearCombination ℂ fun i => f (τ i) (hτ i) with hM
  have hMs : Function.Surjective M := by
    rw [← LinearMap.range_eq_top, hM, Fintype.range_linearCombination]
    refine Submodule.span_eq_top_of_ne_zero fun θ hθ => ?_
    by_contra hcon
    push Not at hcon
    refine hθ (Subtype.ext (hsep θ.1 θ.2 fun i => ?_))
    rw [← hf _ (hτ i) θ]
    exact hcon _ ⟨i, rfl⟩
  obtain ⟨R, hR⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hMs)
  let B := Module.finBasis ℂ V
  refine ⟨Module.finrank ℂ V, fun l => (B l).1, fun l => (B l).2,
    ∑ l, ∑ i, ‖R (B.coord l) i‖, Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ =>
      norm_nonneg _, fun σ hσ => ?_⟩
  set F := f σ hσ
  set a := R F with ha
  have hMa : M a = F := LinearMap.congr_fun hR F
  have hterm : ∀ i, a i • τ i ∈ zeroOneForms X := fun i => Submodule.smul_mem _ _ (hτ i)
  obtain ⟨u, hu, hdu⟩ := (exists_dbar_eq_iff
    (sub_mem hσ (sum_mem (t := Finset.univ) fun i _ => hterm i))).2 fun θ hθ => by
      have hF := LinearMap.congr_fun hMa ⟨θ, hθ⟩
      simp only [hM, F, Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, hf] at hF
      have hsum : formPairing (∑ i, a i • τ i) θ = formPairing σ θ := by
        rw [← hF]
        simp only [formPairing, Finset.sum_apply, Finset.sum_mul]
        rw [integralForm_sum _ fun i _ => isDensity_zeroOne_mul (hterm i) hθ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integralForm_smul]
        congr 1
        funext e z
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hadd : formPairing (σ - ∑ i, a i • τ i) θ + formPairing (∑ i, a i • τ i) θ =
          formPairing σ θ := by
        rw [formPairing, formPairing, ← integralForm_add
          (isDensity_zeroOne_mul (sub_mem hσ (sum_mem fun i _ => hterm i)) hθ)
          (isDensity_zeroOne_mul (sum_mem fun i _ => hterm i) hθ), formPairing]
        congr 1
        funext e z
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      linear_combination hadd - hsum
  refine ⟨a, u, hu, hdu, fun i => ?_⟩
  have hexp : a = ∑ l, F (B l) • R (B.coord l) := by
    rw [ha]
    conv_lhs => rw [← B.sum_dual_apply_smul_coord F]
    simp only [map_sum, map_smul]
  rw [hexp, Finset.sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, F, hf]
  rw [mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun i => ‖R (B.coord l) i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i))
    (Finset.single_le_sum (f := fun j => ‖formPairing σ (B j).1‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ l)) (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)

/-- **Finitely many Cauchy integrals separate the holomorphic forms.**  For charts centred at
points which meet every component, some number of Cauchy integrals of the coefficients on fixed
circles detects every holomorphic form. -/
theorem exists_separating_circleIntegrals {κ : Type*} {x : κ → X}
    (hx : ∀ y, ∃ j, x j ∈ connectedComponent y) {r : κ → ℝ} (hr : ∀ j, 0 < r j)
    (hsub : ∀ j, closedBall (chartAt ℂ (x j) (x j)) (r j) ⊆ (chartAt ℂ (x j)).target) :
    ∃ n : ℕ, ∀ θ ∈ holomorphicOneForms X,
      (∀ j, ∀ i < n, (∮ z in C(chartAt ℂ (x j) (x j), r j),
        ((z - chartAt ℂ (x j) (x j)) ^ (i + 1))⁻¹ * θ (chartMem (x j)) z) = 0) → θ = 0 := by
  set c : κ → ℂ := fun j => chartAt ℂ (x j) (x j) with hc
  let V := holomorphicOneForms X
  have : Module.Finite ℂ V := finite_holomorphicOneForms
  have hci : ∀ (j : κ) (i : ℕ) (θ : V), CircleIntegrable
      (fun z => ((z - c j) ^ (i + 1))⁻¹ * θ.1 (chartMem (x j)) z) (c j) (r j) := fun j i θ => by
    refine ContinuousOn.circleIntegrable (hr j).le (ContinuousOn.mul
      (ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow _) fun z hz => ?_)
      ((θ.2 _ (chartMem (x j))).1.continuousOn.mono (sphere_subset_closedBall.trans (hsub j))))
    refine pow_ne_zero _ (sub_ne_zero.2 fun h => ?_)
    rw [mem_sphere, h, dist_self] at hz
    exact (hr j).ne hz
  let W : ℕ → Submodule ℂ V := fun n =>
    { carrier := {θ | ∀ j, ∀ i < n,
        (∮ z in C(c j, r j), ((z - c j) ^ (i + 1))⁻¹ * θ.1 (chartMem (x j)) z) = 0}
      add_mem' := fun {θ θ'} h h' j i hi => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        rw [circleIntegral.integral_add (hci j i θ) (hci j i θ'), h j i hi, h' j i hi, add_zero]
      zero_mem' := fun j i _ => by simp [circleIntegral]
      smul_mem' := fun a θ h j i hi => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        simp only [mul_left_comm _ a]
        rw [circleIntegral.integral_const_mul, h j i hi, mul_zero] }
  have hanti : Antitone W := fun m n hmn θ h j i hi => h j i (hi.trans_le hmn)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨fun m => OrderDual.toDual (W m), fun a b hab => hanti hab⟩ : ℕ →o (Submodule ℂ V)ᵒᵈ)
  refine ⟨n, fun θ hθ hzero => ?_⟩
  have hall : ∀ m, (⟨θ, hθ⟩ : V) ∈ W m := fun m => by
    rcases le_total m n with h | h
    · exact hanti h hzero
    · have heq : W n = W m := OrderDual.toDual.injective (hn m h)
      exact heq ▸ hzero
  have hfam := isMeromorphicFamily_of_mem hθ
  -- the form is zero near each of the points
  have htop : ∀ j, formOrder θ (x j) = ⊤ := by
    intro j
    have hd : DiffContOnCl ℂ (θ (chartMem (x j))) (ball (c j) (r j)) :=
      ((hθ _ (chartMem (x j))).1.mono (by
        rw [closure_ball _ (hr j).ne']; exact hsub j)).diffContOnCl
    set ρ : ℝ≥0 := ⟨r j, (hr j).le⟩
    have hp : HasFPowerSeriesOnBall (θ (chartMem (x j)))
        (cauchyPowerSeries (θ (chartMem (x j))) (c j) (r j)) (c j) ρ :=
      hd.hasFPowerSeriesOnBall (R := ρ) (show (0 : ℝ≥0) < ρ from hr j)
    have hcoef : cauchyPowerSeries (θ (chartMem (x j))) (c j) (r j) = 0 := by
      funext i
      have hzero' := hall (i + 1) j i (Nat.lt_succ_self i)
      ext
      simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
        FormalMultilinearSeries.zero_apply, zero_apply, smul_eq_mul]
      rw [show (∮ z in C(c j, r j), (z - c j)⁻¹ ^ i * ((z - c j)⁻¹ * θ (chartMem (x j)) z)) = 0 by
        rw [← hzero']
        refine circleIntegral.integral_congr (hr j).le fun z _ => ?_
        simp only [pow_succ, mul_inv, inv_pow, mul_assoc]]
      simp
    rw [formOrder, meromorphicOrderAt_eq_top_iff]
    refine nhdsWithin_le_nhds ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hr j))] with z hz
    rw [hcoef] at hp
    exact (hp.hasSum_sub (y := z) (by
      rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
      exact hz)).unique (by simp)
  -- so it is zero on every component
  have hopen : IsOpen {y | formOrder θ y = ⊤} :=
    isOpen_iff_mem_nhds.2 fun y hy => (hfam.eventually_formOrder y).1 hy
  have hclosed : IsClosed {y | formOrder θ y = ⊤} :=
    ⟨isOpen_iff_mem_nhds.2 fun y hy => ((hfam.eventually_formOrder y).2 hy).mono fun z hz hzy => by
      rcases eq_or_ne z y with rfl | hne
      · exact hy hzy
      · simp [hz hne] at hzy⟩
  funext e z
  by_cases hz : z ∈ e.1.target
  · obtain ⟨j, hj⟩ := hx (e.1.symm z)
    have hy : formOrder θ (e.1.symm z) = ⊤ :=
      (IsClopen.connectedComponent_subset (⟨hclosed, hopen⟩ : IsClopen {y | formOrder θ y = ⊤})
        (htop j)) (connectedComponent_eq hj ▸ mem_connectedComponent)
    rw [formOrder, meromorphicOrderAt_eq_top_iff] at hy
    set y := e.1.symm z with hydef
    have h0 : θ (chartMem y) (chartAt ℂ y y) = 0 :=
      tendsto_nhds_unique ((((hθ (chartMem y) (chartMem y)).1.continuousOn.continuousAt
        ((chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {chartAt ℂ y y}ᶜ)))
        ((tendsto_const_nhds (x := (0 : ℂ))).congr' (hy.mono fun w hw => hw.symm))
    have hsrc : z ∈ (e.1.symm.trans (chartMem y).1).source := ⟨hz, mem_chart_source ℂ y⟩
    rw [(hθ (chartMem y) e).2.2 z hsrc, show (e.1.symm.trans (chartMem y).1) z =
      chartAt ℂ y y from rfl, h0, zero_mul]
    rfl
  · exact (hθ e e).2.1 hz

end FarTopology.ConformalBlocks

end
