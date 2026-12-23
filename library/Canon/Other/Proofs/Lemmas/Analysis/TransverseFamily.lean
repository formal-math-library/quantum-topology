import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Parameters at which a transverse family of equations has a solution

If the equations `Φ (x, p) = 0` are submersive at each solution, the solutions form a manifold
whose dimension is that of the variables and parameters less the number of equations, so the
parameters with a solution have at most that Hausdorff dimension.
-/

noncomputable section

open Set Module Filter Topology
open scoped NNReal ENNReal

namespace Canon

variable {X P V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The parameters with a solution of equations that are submersive at each solution have at most
the dimension of the manifold of solutions. -/
theorem dimH_setOf_exists_eq_zero_le {O : Set (X × P)} (hO : IsOpen O) {Φ : X × P → V}
    (hΦ : ContDiffOn ℝ 1 Φ O)
    (hsurj : ∀ z ∈ O, Φ z = 0 → Function.Surjective (fderiv ℝ Φ z)) :
    dimH {p : P | ∃ x, (x, p) ∈ O ∧ Φ (x, p) = 0} ≤
      ((finrank ℝ X + finrank ℝ P - finrank ℝ V : ℕ) : ℝ≥0∞) := by
  let d := finrank ℝ X + finrank ℝ P - finrank ℝ V
  let Z : Set (X × P) := {z | z ∈ O ∧ Φ z = 0}
  suffices key : ∀ z₀ ∈ Z, ∃ W ∈ 𝓝 z₀, dimH (Prod.snd '' (W ∩ Z)) ≤ d by
    choose! W hW hWd using key
    obtain ⟨t, ht, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (fun z (hz : z ∈ Z) => mem_nhdsWithin_of_mem_nhds (hW z hz))
    calc dimH {p : P | ∃ x, (x, p) ∈ O ∧ Φ (x, p) = 0}
        ≤ dimH (⋃ y ∈ t, Prod.snd '' (W y ∩ Z)) := by
          refine dimH_mono fun p ⟨x, hx⟩ => ?_
          obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover (show (x, p) ∈ Z from hx))
          exact mem_iUnion₂.2 ⟨y, hy, (x, p), ⟨hxy, hx⟩, rfl⟩
      _ ≤ d := by
          rw [dimH_bUnion htc]
          exact iSup₂_le fun y hy => hWd y (ht hy)
  intro z₀ hz₀
  have hat : ContDiffAt ℝ 1 Φ z₀ := hΦ.contDiffAt (hO.mem_nhds hz₀.1)
  set L : X × P →L[ℝ] V := fderiv ℝ Φ z₀ with hL
  obtain ⟨π₀, hπ₀⟩ := L.ker.subtype.exists_leftInverse_of_injective L.ker.ker_subtype
  let π : X × P →L[ℝ] L.ker := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ w : L.ker, π w = w := fun w => LinearMap.congr_fun hπ₀ w
  -- the equations together with a projection to their kernel are coordinates
  let A : X × P →L[ℝ] V × L.ker := L.prod π
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun z hz => ?_
    simp only [A, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hz
    have := hπ ⟨z, hz.1⟩
    exact (congrArg Subtype.val (this.symm.trans hz.2) :)
  have hrank : finrank ℝ L.ker + finrank ℝ V = finrank ℝ X + finrank ℝ P := by
    have hr := (L : X × P →ₗ[ℝ] V).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj z₀ hz₀.1 hz₀.2), finrank_top, Module.finrank_prod] at hr
    omega
  let e : (X × P) ≃L[ℝ] V × L.ker := (LinearMap.linearEquivOfInjective (A : X × P →ₗ[ℝ] V × L.ker)
    hA (by rw [Module.finrank_prod, Module.finrank_prod]; omega)).toContinuousLinearEquiv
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
  refine ⟨{z | g (Θ z) = z ∧ Θ z ∈ Metric.ball (Θ z₀) ε}, hleft.and hcont, ?_⟩
  let s : Set L.ker := {w | ((0 : V), w) ∈ Metric.ball (Θ z₀) ε}
  have hs : Convex ℝ s :=
    (convex_ball (Θ z₀) ε).linear_preimage (LinearMap.inr ℝ V L.ker)
  let f : L.ker → P := fun w => (g (0, w)).2
  have hf : ContDiffOn ℝ 1 f s :=
    contDiff_snd.comp_contDiffOn (hgu.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      fun w hw => hball hw)
  have hsub : Prod.snd '' ({z | g (Θ z) = z ∧ Θ z ∈ Metric.ball (Θ z₀) ε} ∩ Z) ⊆ f '' s := by
    rintro _ ⟨z, ⟨⟨hzg, hzb⟩, -, hz0⟩, rfl⟩
    have he : ((0 : V), π z) = Θ z := by simp [Θ, hz0]
    exact ⟨π z, by show ((0 : V), π z) ∈ Metric.ball (Θ z₀) ε; rwa [he],
      by show (g (0, π z)).2 = z.2; rw [he, hzg]⟩
  refine (dimH_mono hsub).trans ((hf.dimH_image_le hs Subset.rfl).trans
    ((dimH_mono (subset_univ s)).trans ?_))
  rw [Real.dimH_univ_eq_finrank]
  exact Nat.cast_le.2 (by simp only [d]; omega)

end Canon
