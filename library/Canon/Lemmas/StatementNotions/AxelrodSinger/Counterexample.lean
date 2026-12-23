/-
Graphs with self-loops are needed for the metric independence of perturbative Chern-Simons theory.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons
import Canon.Lemmas.StatementNotions.AxelrodSinger.Amplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DiagonalPart
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Excess
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.SineSum
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalInvariance
import Canon.Lemmas.StatementNotions.AxelrodSinger.ZeroContraction

/-!
# Without self-loops the perturbative Chern–Simons sum depends on the metric

The contribution of order one of the connected graphs without an edge from a vertex to itself does
not become an invariant by a multiple of the gravitational Chern–Simons integral.

## Main result

* `StatementNotions.Berger.not_exists_looplessContribution_invariant`.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger FurtherNotions.SelfLoops
  StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- **Without self-loops the perturbative Chern–Simons sum depends on the metric.**  For the group
of the unit quaternions no multiple of the gravitational Chern–Simons integral turns the
contribution of order one of the connected graphs without an edge from a vertex to itself into an
invariant of the framed manifold and the acyclic flat connection. -/
theorem not_exists_looplessContribution_invariant :
    ¬ ∃ c : ℝ, ∀ X : FramedFlatBundle (𝓡 3) S3,
      Manifold3.IsRationalHomologySphere (𝓡 3) X.manifold.carrier →
      IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ → ∀ g g' r r' s s',
        IsLooplessContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
          X.manifold.orientation bilin 1 r →
        IsLooplessContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g'
          X.manifold.orientation bilin 1 r' →
        Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s →
        Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s' →
          r + c * s = r' + c * s' := by
  rintro ⟨c, hc⟩
  have hfin : Module.Finite ℝ (GroupLieAlgebra (𝓡 3) S3) :=
    inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨c₀, h₀⟩ := exists_loopContribution_eq (𝔤 := GroupLieAlgebra (𝓡 3) S3) bilin 1
  replace h₀ := h₀ (EuclideanSpace ℝ (Fin 3)) S3 LieEquiv.refl bilin (fun _ _ => rfl) bilin_props
  obtain ⟨f, hf, hfs, hfe⟩ := exists_excess one_pos
  obtain ⟨f', hf', hfs', hfe'⟩ := exists_excess two_pos
  have key : ∀ n : ℕ, n ≠ 0 →
      (∑ s ∈ Finset.Icc 1 (12 * n + 2), Real.sin (Real.pi * s / 3) * f (s / (12 * n + 3))) ^ 2 =
        (∑ s ∈ Finset.Icc 1 (12 * n + 2), Real.sin (Real.pi * s / 3) *
          f' (s / (12 * n + 3))) ^ 2 := by
    intro n hn
    have hk : Odd (4 * n + 1) := ⟨2 * n, by ring⟩
    have hl : Odd (12 * n + 3) := ⟨6 * n + 1, by ring⟩
    have hn' : (12 * n + 3 : ℝ) ≠ 0 := by positivity
    obtain ⟨g, τ, hτ, hτπ⟩ := exists_quotientMetric (dihedral (12 * n + 3))
      (preservesFibre_dihedral _) one_pos
    obtain ⟨g', τ', hτ', hτπ'⟩ := exists_quotientMetric (dihedral (12 * n + 3))
      (preservesFibre_dihedral _) two_pos
    obtain ⟨V, hV0, hV⟩ := exists_integral_eq_mul hτ (surjective_toQuotient _)
      (A := fun x => (shrinkEquiv one_pos).toLinearMap ∘ₗ (turn x).toLinearMap) (fun x => by
        rw [LinearMap.det_comp, det_turn, mul_one]
        exact det_shrink_pos one_pos) hτπ
    have hX := isAcyclic_power (k := 4 * n + 1) (l := 12 * n + 3) hk (by
      have : Real.pi * (4 * n + 1 : ℕ) / (12 * n + 3 : ℕ) = Real.pi / 3 := by
        push_cast
        field_simp
        ring
      rw [this, Real.cos_pi_div_three]
      norm_num)
    have hY := isAcyclic_power (k := 12 * n + 3) (l := 12 * n + 3) hl (by
      rw [mul_div_assoc, div_self (by exact_mod_cast hn'), mul_one, Real.cos_pi]
      norm_num)
    have hM := isRationalHomologySphere_quotientManifold (dihedral (12 * n + 3))
    let X := flatBundle (dihedral (12 * n + 3)) (isHolonomyMap_power hk _)
    let Y := flatBundle (dihedral (12 * n + 3)) (isHolonomyMap_power hl _)
    have : ConnectedSpace X.manifold.carrier := hM.2.2.2.2.1
    have : ConnectedSpace Y.manifold.carrier := hM.2.2.2.2.1
    obtain ⟨a, ha, -⟩ := existsUnique_isLoopContribution X bilin_props hX g le_rfl
    obtain ⟨a', ha', -⟩ := existsUnique_isLoopContribution X bilin_props hX g' le_rfl
    obtain ⟨r, hr⟩ := exists_isLooplessContribution _ hX hτ
    obtain ⟨r', hr'⟩ := exists_isLooplessContribution _ hX hτ'
    obtain ⟨q, hq⟩ := exists_isLooplessContribution _ hY hτ
    obtain ⟨q', hq'⟩ := exists_isLooplessContribution _ hY hτ'
    obtain ⟨s, hs, -⟩ :=
      existsUnique_isGravitationalChernSimons X.manifold.orientation X.isLocalFrameOn_framing g
    obtain ⟨s', hs', -⟩ :=
      existsUnique_isGravitationalChernSimons X.manifold.orientation X.isLocalFrameOn_framing g'
    have hdY := isDevelopment_parallelLift (dihedral (12 * n + 3)) (isHolonomyMap_power hl _)
    have hz : ∀ {g τ q}, IsOrthonormalFraming g Y.manifold.orientation τ →
        IsLooplessContribution (connection (dihedral (12 * n + 3)) (isHolonomyMap_power hl _)) g
          Y.manifold.orientation bilin 1 q →
        IsLoopContribution (connection (dihedral (12 * n + 3)) (isHolonomyMap_power hl _)) g
          Y.manifold.orientation bilin 1 q := fun hτ hq => by
      obtain ⟨L, ρ, hL, hp⟩ := exists_isPropagatorKernel_isPolarKernel bilin_props hY hτ
      refine (isLoopContribution_iff_of_hasZeroContraction Y bilin_props hY hL hp
        (fun _ _ _ => rfl) fun b _ p v a => ?_).2 hq
      rw [hdY.diagonalPart_eq_zero hY hL (fun γ hγ => power_mem_dihedral_one hl dvd_rfl hγ) hp
        fun _ _ _ => rfl]
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => mul_zero _
    have e1 := h₀ X g g' a a' s s' ha ha' hs hs'
    have e2 := hc X hM hX g g' r r' s s' hr hr' hs hs'
    have e3 := hc Y hM hY g g' q q' s s' hq hq' hs hs'
    have e4 := h₀ Y g g' _ _ s s' (hz hτ hq) (hz hτ' hq') hs hs'
    have x1 := hfe hn hk hV hτ hτπ ha hr
    have x2 := hfe' hn hk hV hτ' hτπ' ha' hr'
    refine mul_right_cancel₀ hV0 ?_
    linarith
  have hlim := ((tendsto_sum_sin_mul hf).pow 2).congr' (by
    filter_upwards [eventually_ne_atTop 0] with n hn using key n hn)
  have h2 := tendsto_nhds_unique hlim ((tendsto_sum_sin_mul hf').pow 2)
  rw [hfs, hfs'] at h2
  have h3 : (Real.sqrt 3 / 2 * (2 * Real.pi⁻¹)) ^ 2 ≠ 0 := by positivity
  refine h3 ?_
  linear_combination (-1 / 3) * h2

end StatementNotions.Berger

end
