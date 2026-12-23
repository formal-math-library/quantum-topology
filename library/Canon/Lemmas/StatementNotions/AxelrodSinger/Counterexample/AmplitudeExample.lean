/-
A contribution that differs from that of the graphs without self-loops.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Amplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Excess
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.SineSum

/-!
# A contribution that differs from the contribution without self-loops

On a quotient of the three-sphere by a large binary dihedral group, the graphs of order one with an
edge from a vertex to itself contribute.

* `StatementNotions.Berger.exists_loopContribution_ne_looplessContribution`.
-/

open Metric Module Set Filter Gauge Gauge.AxelrodSinger FurtherNotions.SelfLoops
  StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- **Graphs with an edge from a vertex to itself contribute.** -/
theorem exists_loopContribution_ne_looplessContribution :
    ∃ (X : FramedFlatBundle (𝓡 3) S3)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (a r : ℝ),
      ConnectedSpace X.manifold.carrier ∧
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation bilin 1 a ∧
      IsLooplessContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation bilin 1 r ∧ a ≠ r := by
  by_contra hcon
  obtain ⟨f, hf, hfs, hfe⟩ := exists_excess one_pos
  have hne : √3 / 2 * (f 0 + f 1) ≠ 0 := by
    rw [hfs]
    norm_num
  obtain ⟨n, hn, hn0⟩ :=
    (((tendsto_sum_sin_mul hf).eventually_ne hne).and (eventually_ne_atTop 0)).exists
  have hk : Odd (4 * n + 1) := ⟨2 * n, by ring⟩
  obtain ⟨g, τ, hτ, hτπ⟩ := exists_quotientMetric (dihedral (12 * n + 3))
    (preservesFibre_dihedral _) one_pos
  obtain ⟨V, hV0, hV⟩ := exists_integral_eq_mul hτ (surjective_toQuotient _)
    (A := fun x => (shrinkEquiv one_pos).toLinearMap ∘ₗ (turn x).toLinearMap) (fun x => by
      rw [LinearMap.det_comp, det_turn, mul_one]
      exact det_shrink_pos one_pos) hτπ
  have hM := isRationalHomologySphere_quotientManifold (dihedral (12 * n + 3))
  let X := flatBundle (dihedral (12 * n + 3)) (isHolonomyMap_power hk _)
  have : ConnectedSpace X.manifold.carrier := hM.2.2.2.2.1
  have hX := isAcyclic_power (k := 4 * n + 1) (l := 12 * n + 3) hk (by
    have : Real.pi * (4 * n + 1 : ℕ) / (12 * n + 3 : ℕ) = Real.pi / 3 := by
      push_cast
      field_simp
      ring
    rw [this, Real.cos_pi_div_three]
    norm_num)
  obtain ⟨a, ha, -⟩ := existsUnique_isLoopContribution X bilin_props hX g le_rfl
  obtain ⟨r, hr⟩ := exists_isLooplessContribution _ hX hτ
  refine hcon ⟨X, g, a, r, this, ha, hr, fun h => ?_⟩
  have h1 := hfe hn0 hk hV hτ hτπ ha hr
  rw [h, sub_self, eq_comm] at h1
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hn) four_ne_zero) hV0 h1

end StatementNotions.Berger

end
