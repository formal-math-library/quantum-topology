/-
The order one contributions of flat bundles over the quotients of the unit quaternions.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.LoopSum
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FibreFunction
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FlatQuotient
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionConstants
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.SelfLoopFrame

/-!
# The contributions of flat bundles over the quotients of the unit quaternions

Over the quotients by the binary dihedral groups, with Berger metrics, the graphs with an edge from
a vertex to itself contribute in order one minus a multiple of the square of a sine sum.

* `StatementNotions.Berger.isAcyclic_power`: the flat bundles are acyclic.
* `StatementNotions.Berger.exists_isLooplessContribution`: the contribution without self-loops exists.
* `StatementNotions.Berger.exists_excess`: the difference of the two contributions.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Filter Gauge Gauge.AxelrodSinger FurtherNotions.SelfLoops
  StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

instance (l : ℕ) [NeZero l] : Finite (dihedral l) := finite_dihedral (NeZero.ne l)

/-- The flat connection of the bundle. -/
abbrev connection (Γ : Subgroup S3) [Finite Γ] {u : S3 → S3} (hu : IsHolonomyMap Γ u) :
    (flatBundle Γ hu).bundle.flatConnections (𝓡 3) (𝓡 (flatBundle Γ hu).dim)
      (flatBundle Γ hu).isSmooth :=
  ⟨(flatBundle Γ hu).form, (flatBundle Γ hu).mem_connections, (flatBundle Γ hu).isFlat⟩

/-- The holonomy of a power map fixes no vector. -/
theorem isAcyclic_power {k l : ℕ} [NeZero l] (hk : Odd k)
    (h : Real.cos (Real.pi * k / l) ≠ 1) :
    IsAcyclic (connection (dihedral l) (isHolonomyMap_power hk l)) := by
  refine isAcyclic_flatBundle _ _ fun a ha => ?_
  have h1 := ha unitJ (unitJ_mem_dihedral l)
  have h2 := ha (circle (Real.pi / (2 * l))) (circle_mem_dihedral_iff.2 ⟨1, by
    have : (l : ℝ) ≠ 0 := NeZero.ne _
    push_cast
    field_simp⟩)
  rw [power_unitJ hk, turn_unitJ] at h1
  have h3 : a 0 = 0 := by
    have := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 0) h1
    simp at this
    linarith
  have h4 : a 2 = 0 := by
    have := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) h1
    simp at this
    linarith
  have h5 : a = a 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [h3, h4]
  have h6 : 2 * (k * (Real.pi / (2 * l))) = Real.pi * k / l := by ring
  rw [power_circle hk, h5, map_smul, turn_circle_one, h6] at h2
  have h7 : a 1 * Real.cos (Real.pi * k / l) = a 1 := by
    simpa using congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 1) h2
  rw [h5, (mul_right_eq_self₀.1 h7).resolve_left h, zero_smul]

/-- The contribution of the connected graphs without self-loops exists. -/
theorem exists_isLooplessContribution {Γ : Subgroup S3} [Finite Γ] {u : S3 → S3}
    (hu : IsHolonomyMap Γ u) (hΘ : IsAcyclic (connection Γ hu)) {g τ}
    (hτ : IsOrthonormalFraming g (quotientManifold Γ).orientation τ) :
    ∃ r, IsLooplessContribution (connection Γ hu) g (quotientManifold Γ).orientation bilin 1 r := by
  obtain ⟨L, ρ, hL, hp⟩ := exists_isPropagatorKernel_isPolarKernel bilin_props hΘ hτ
  obtain ⟨r, hr, -⟩ :=
    hp.existsUnique_isLooplessSum (o := (quotientManifold Γ).orientation) bilin_props 1
  exact ⟨r, hΘ, ⟨L, hL⟩, fun L' hL' => isLooplessSum_congr (fun p q h =>
    eq_of_isPropagatorKernel (fun _ _ hψ =>
      (existsUnique_isTwistedLaplacian bilin_props hΘ hψ).exists) hL hL' h) hr⟩

/-- **The difference of the contribution and the contribution without self-loops**, for the bundles
whose holonomy turns three times less often than the covering. -/
theorem exists_excess {t : ℝ} (ht : 0 < t) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 + f 1 = 2 * Real.pi⁻¹ * (t ^ 2 - 2) ∧
      ∀ {n : ℕ} (_ : n ≠ 0) (hk : Odd (4 * n + 1)) {V : ℝ},
        (∀ (β : (p : (quotientManifold (dihedral (12 * n + 3))).carrier) →
            TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ) (c : ℝ), Manifold.IsSmoothForm (𝓡 3) β →
              HasFrameValue (toQuotient (dihedral (12 * n + 3))) β c →
                Manifold.integral (𝓡 3) (quotientManifold (dihedral (12 * n + 3))).orientation β =
                  c * V) →
        ∀ {g τ}, IsOrthonormalFraming g (quotientManifold (dihedral (12 * n + 3))).orientation τ →
          (∀ x a, τ (toQuotient (dihedral (12 * n + 3)) x) a =
            mfderiv (𝓡 3) (𝓡 3) (toQuotient (dihedral (12 * n + 3))) x
              (rightFrame x (shrink t (turn x a)))) →
          ∀ {a r : ℝ}, IsLoopContribution
              (connection (dihedral (12 * n + 3)) (isHolonomyMap_power hk (12 * n + 3))) g
                (quotientManifold (dihedral (12 * n + 3))).orientation bilin 1 a →
            IsLooplessContribution
              (connection (dihedral (12 * n + 3)) (isHolonomyMap_power hk (12 * n + 3))) g
                (quotientManifold (dihedral (12 * n + 3))).orientation bilin 1 r →
            a - r = (∑ s ∈ Finset.Icc 1 (12 * n + 2), Real.sin (Real.pi * s / 3) *
              f (s / (12 * n + 3))) ^ 2 / 4 * V := by
  have h1 : Odd 1 := odd_one
  have hΘ : IsAcyclic (connection (dihedral 1) (isHolonomyMap_power h1 1)) :=
    isAcyclic_power h1 (by simp; norm_num)
  obtain ⟨g₁, τ₁, hτ₁, hτπ₁⟩ := exists_quotientMetric (dihedral 1) (preservesFibre_dihedral 1) ht
  obtain ⟨L₁, -, hL₁, -⟩ := exists_isPropagatorKernel_isPolarKernel bilin_props hΘ hτ₁
  have hd := isDevelopment_parallelLift (dihedral 1) (isHolonomyMap_power h1 1)
  have hρ : ∀ γ ∈ dihedral 1, power 1 γ = γ := fun γ hγ => power_eq_self (by norm_num) hγ
  obtain ⟨f, hf, hf0, hf1, hfL⟩ := exists_fibreFunction hd hρ hΘ hτ₁ ht hτπ₁ hL₁
  refine ⟨f, hf, by rw [hf0, hf1]; ring, fun {n} hn hk {V} hV {g τ} hτ hτπ {a r} ha hr => ?_⟩
  have hd' := isDevelopment_parallelLift (dihedral (12 * n + 3)) (isHolonomyMap_power hk _)
  obtain ⟨L, -, hL, -⟩ := exists_isPropagatorKernel_isPolarKernel bilin_props ha.2.1 hτ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hpi := Real.pi_pos
  have hrot : ∀ s : ℕ, power (4 * n + 1) (circle (Real.pi * s / (2 * (12 * n + 3 : ℕ)))) =
      circle (Real.pi * s / 6) := fun s => by
    rw [power_circle hk]
    congr 1
    push_cast
    field_simp
    ring
  have hm := fun x => hd.tendsto_fibreKernel_sub hρ hΘ (l := 12 * n + 3) (by omega) hd'
    (fun γ hγ => power_eq_self (by omega) hγ) hrot ha.2.1 hτ₁ hτπ₁ hτ hτπ hL₁ hL
    (hf.continuousOn.mono Ioo_subset_Icc_self) x fun s hs => hfL s hs x
  have hangle : 2 * (Real.pi / (2 * (12 * n + 3 : ℕ))) = Real.pi / (12 * n + 3) := by
    push_cast
    field_simp
  have hlt : Real.pi / (12 * n + 3) < Real.pi / 3 :=
    div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have hpos : 0 < Real.pi / (12 * n + 3) := by positivity
  have hcos : Real.cos (2 * (Real.pi / 6)) = 1 / 2 := by
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hα : 1 / 2 < Real.cos (2 * (Real.pi / (2 * (12 * n + 3 : ℕ)))) := by
    rw [hangle, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hlt
  obtain ⟨J, hJ, hJσ⟩ := exists_isBracketContraction_fibre hd' ha.2.1 hτ ht hτπ hL
    (α := Real.pi / (2 * (12 * n + 3 : ℕ))) (β := Real.pi / 6)
    (circle_mem_dihedral_iff.2 ⟨1, by push_cast; field_simp⟩) (by simpa using hrot 1)
    (fun h => hpos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1
      (hangle ▸ h))) (by rw [hcos]; norm_num) (by rw [hcos]; exact hα.ne') hm
  rw [loopContribution_sub_looplessContribution_of_fibre hd' (fun γ hγ => ?_) hV ha hr hL hJ hJσ]
  · push_cast
    ring
  · obtain ⟨ε, -, h⟩ := exists_sign_turn_power hk hγ
    exact ⟨ε, h⟩

end StatementNotions.Berger

end
