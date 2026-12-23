import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Parameters that solve one of a family of affine equations

If finitely many variables range over fewer dimensions than the surjective affine equations
`A x p + b x = 0` have, then the parameters `p` that solve one of them are few.
-/

noncomputable section

open Set Module Topology
open scoped NNReal ENNReal

namespace Canon

variable {X P V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The parameters that solve a member of a `C¹` family of surjective affine equations in more
dimensions than the family has variables have smaller Hausdorff dimension than all parameters. -/
theorem dimH_setOf_exists_affine_eq_zero_lt {U : Set X} (hU : IsOpen U) {A : X → P →L[ℝ] V}
    {b : X → V} (hA : ContDiffOn ℝ 1 A U) (hb : ContDiffOn ℝ 1 b U)
    (hsurj : ∀ x ∈ U, Function.Surjective (A x)) (hdim : finrank ℝ X < finrank ℝ V)
    (hP : 0 < finrank ℝ P) :
    dimH {p : P | ∃ x ∈ U, A x p + b x = 0} < finrank ℝ P := by
  let d : ℕ := finrank ℝ X + finrank ℝ P - finrank ℝ V
  suffices key : ∀ x₀ ∈ U, ∃ W ∈ 𝓝 x₀, dimH {p : P | ∃ x ∈ W, A x p + b x = 0} ≤ d by
    choose! W hW hWd using key
    obtain ⟨t, ht, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (fun x hx => mem_nhdsWithin_of_mem_nhds (hW x hx))
    refine lt_of_le_of_lt (b := (d : ℝ≥0∞)) ?_ (Nat.cast_lt.2 (by omega))
    calc dimH {p : P | ∃ x ∈ U, A x p + b x = 0}
        ≤ dimH (⋃ y ∈ t, {p : P | ∃ x ∈ W y, A x p + b x = 0}) := by
          refine dimH_mono fun p ⟨x, hx, hp⟩ => ?_
          obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
          exact mem_iUnion₂.2 ⟨y, hy, x, hxy, hp⟩
      _ ≤ d := by
          rw [dimH_bUnion htc]
          exact iSup₂_le fun y hy => hWd y (ht hy)
  intro x₀ hx₀
  have hs : LinearMap.range (A x₀ : P →ₗ[ℝ] V) = ⊤ := LinearMap.range_eq_top.2 (hsurj x₀ hx₀)
  obtain ⟨R₀, hR₀⟩ := (A x₀ : P →ₗ[ℝ] V).exists_rightInverse_of_surjective hs
  let R : V →L[ℝ] P := LinearMap.toContinuousLinearMap R₀
  have hR : (A x₀).comp R = .id ℝ V := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hR₀ v
  let N : X → V →L[ℝ] V := fun x => (A x).comp R
  have hN : ContDiffOn ℝ 1 N U := hA.clm_comp contDiffOn_const
  have hunit : ∀ᶠ x in 𝓝 x₀, IsUnit (N x) :=
    (hN.continuousOn.continuousAt (hU.mem_nhds hx₀)).tendsto.eventually
      (Units.isOpen.mem_nhds (show IsUnit (N x₀) by
        simp only [N, hR]; exact isUnit_one))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hunit.and (hU.mem_nhds hx₀))
  refine ⟨Metric.ball x₀ ε, Metric.ball_mem_nhds x₀ hε, ?_⟩
  let K := LinearMap.ker (A x₀ : P →ₗ[ℝ] V)
  let Φ : X × K → P := fun z =>
    (z.2 : P) - R (Ring.inverse (N z.1) (A z.1 z.2 + b z.1))
  let s : Set (X × K) := Metric.ball x₀ ε ×ˢ univ
  have hsub : {p : P | ∃ x ∈ Metric.ball x₀ ε, A x p + b x = 0} ⊆ Φ '' s := by
    rintro p ⟨x, hx, hp⟩
    have hker : A x₀ (p - R (A x₀ p)) = 0 := by
      rw [map_sub, ← ContinuousLinearMap.comp_apply, hR]
      simp
    refine ⟨(x, ⟨p - R (A x₀ p), hker⟩), ⟨hx, trivial⟩, ?_⟩
    have h₁ : A x (p - R (A x₀ p)) + b x = - N x (A x₀ p) := by
      rw [map_sub, sub_add_eq_add_sub, hp, zero_sub]
      rfl
    show (p - R (A x₀ p)) - R (Ring.inverse (N x) (A x (p - R (A x₀ p)) + b x)) = p
    rw [h₁, map_neg, ← ContinuousLinearMap.comp_apply (Ring.inverse (N x)),
      show (Ring.inverse (N x)).comp (N x) = 1 from Ring.inverse_mul_cancel _ (hball x hx).1]
    simp
  have hΦ : ContDiffOn ℝ 1 Φ s := by
    have hm : MapsTo Prod.fst s U := fun z hz => (hball z.1 hz.1).2
    have hinv : ContDiffOn ℝ 1 (fun z : X × K => Ring.inverse (N z.1)) s := fun z hz => by
      have hu := (hball z.1 hz.1).1
      refine ((contDiffAt_ringInverse ℝ hu.unit).comp_contDiffWithinAt z
        (f := fun z : X × K => N z.1) ?_)
      exact (hN.comp contDiffOn_fst hm) z hz
    have hk : ContDiffOn ℝ 1 (fun z : X × K => (z.2 : P)) s :=
      (K.subtypeL.contDiff.comp contDiff_snd).contDiffOn
    exact hk.sub (R.contDiff.comp_contDiffOn
      (hinv.clm_apply (((hA.comp contDiffOn_fst hm).clm_apply hk).add
        (hb.comp contDiffOn_fst hm))))
  refine (dimH_mono hsub).trans ((hΦ.dimH_image_le ((convex_ball x₀ ε).prod convex_univ)
    Subset.rfl).trans ((dimH_mono (subset_univ s)).trans ?_))
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Nat.cast_le]
  have := (A x₀ : P →ₗ[ℝ] V).finrank_range_add_finrank_ker
  rw [hs, finrank_top] at this
  simp only [d, K]
  omega

end Canon
