import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport

/-!
# Local classes near an interior point

Around an interior point of an oriented manifold with boundary one chain has the local orientation
class at all nearby points.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] (o : ManifoldOrientation I M)

/-- Around an interior point one chain has the local classes and misses its boundary. -/
theorem exists_nhds_hasLocalOrientationClass (hE : finrank ℝ E = m + 1) {x : M}
    (hx : I.IsInteriorPoint x) :
    ∃ W ∈ 𝓝 x, ∃ c : singularChains M (m + 1),
      IsCycleAway W c ∧ ∀ y ∈ W, HasLocalOrientationClass o y c := by
  set φ := extChartAt I x
  set p := φ x
  obtain ⟨b, ε, hε, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE
  let e : Fin (m + 1) → E := b.unitsSMul (Function.update 1 0 (Units.mk0 ε hε))
  have hdet : b.det e = ε := by
    rw [Basis.det_unitsSMul_self, ← Units.coe_prod,
      Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  let t₀ : stdSimplex ℝ (Fin (m + 2)) := ⟨fun _ ↦ ((m : ℝ) + 2)⁻¹, fun _ ↦ by positivity, by
    simp; field_simp⟩
  have ht₀ : ∀ k, 0 < t₀ k := fun _ ↦ show (0 : ℝ) < ((m : ℝ) + 2)⁻¹ by positivity
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1
    (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx))
  let v₀ : Fin (m + 2) → E := Fin.cons 0 e
  let a := straightSimplex v₀ t₀
  let v₁ : Fin (m + 2) → E := fun k ↦ p + (v₀ k - a)
  obtain ⟨C, hC⟩ := (finite_range fun k ↦ ‖v₁ k - p‖).bddAbove
  let r := ρ / (|C| + 1)
  have hr : 0 < r := by positivity
  let v : Fin (m + 2) → E := fun k ↦ p + r • (v₁ k - p)
  have hv : ∀ k, v k ∈ Metric.ball p ρ := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : ‖v₁ k - p‖ ≤ |C| := (hC ⟨k, rfl⟩).trans (le_abs_self C)
    nlinarith
  have hedge : simplexEdges v = fun k ↦ r • e k := funext fun k ↦ by
    simp [simplexEdges, v, v₁, v₀, smul_sub]
  have hdv : b.det (simplexEdges v) = r ^ (m + 1) * ε := by
    rw [hedge, ← hdet]
    simpa using b.det.toMultilinearMap.map_smul_univ (fun _ ↦ r) e
  have hpos : IsPositiveFrame (o.orient x) fun k ↦ simplexEdges v (Fin.cast hE k) := by
    rw [(hsign _).1, hdv, mul_left_comm]
    exact mul_pos (by positivity) (mul_self_pos.2 hε)
  have hind : LinearIndependent ℝ (simplexEdges v) :=
    linearIndependent_of_det_ne_zero b (by rw [hdv]; positivity)
  have hp : straightSimplex v t₀ = p := by
    show straightSimplex (fun k ↦ p + r • (v₁ k - p)) t₀ = p
    rw [straightSimplex_homothety]
    have : straightSimplex v₁ t₀ = p := by
      simp only [v₁, a, straightSimplex_apply, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul, sub_self,
        add_zero]
    rw [this, sub_self, smul_zero, add_zero]
  let σ : SingularSimplex M (m + 1) :=
    (chartInverse x hB).comp (straightSimplexIn (convex_ball p ρ) v hv)
  have hopen := eventually_exists_straightSimplex_eq hE hind ht₀
  rw [hp] at hopen
  refine ⟨_, inter_mem (inter_mem (inter_mem (extChartAt_source_mem_nhds (I := I) x)
    (o.eventually_preserves' x))
    ((I.isOpen_interior (M := M) one_ne_zero).mem_nhds hx))
    ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds hopen),
    σ.toChain, ?_, ?_⟩
  · rw [isCycleAway_succ, ← ContinuousMap.comp_id σ, ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ ?_ (singularBoundary_id_mem_simplexFrontier m)
    rintro t ht ⟨⟨-, -⟩, t₁, ht₁, ht₁'⟩
    refine straightSimplex_ne_of_interior hind ht₁ ht ?_
    rw [ht₁']
    exact (φ.right_inv (hB (straightSimplex_mem (convex_ball _ _) hv t))).symm
  · rintro y ⟨⟨⟨hy, hoy⟩, hyi⟩, t₁, ht₁, ht₁'⟩
    exact hasLocalOrientationClass_chartSimplex hE hy hyi hoy
      ((convexHull_min (range_subset_iff.2 hv) (convex_ball p ρ)).trans hB) (fun t ↦ rfl) hpos
      ht₁ ht₁'

end Canon

end
