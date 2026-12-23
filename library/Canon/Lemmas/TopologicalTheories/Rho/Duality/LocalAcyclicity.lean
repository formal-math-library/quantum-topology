/-
Small cycles of a metric manifold bound small chains.
-/
import Canon.Lemmas.SingularHomology.Bounded.ConvexCone
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# Small cycles bound small chains

In a compact metric space covered by charts to a Euclidean space a singular cycle inside a small
ball, in degree zero with coefficient sum zero, is the boundary of a chain inside a ball of
prescribed size: it lies in a cell, and cones in the convex image of the cell bound it.

## Main definitions

* `FarTopology.Rho.Duality.IsNear x η c`: the simplices of the chain `c` lie in the ball at `x`.

## Main results

* `FarTopology.Rho.Duality.exists_radius_bounds`: small cycles bound small chains.
-/

open Set Finsupp SingularSubdivision TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho.Duality

section Near

variable {X : Type*} [PseudoMetricSpace X] {n k : ℕ}

/-- The simplices of the chain `c` lie in the open ball of radius `η` about `x`. -/
def IsNear (x : X) (η : ℝ) (c : SChain X n) : Prop :=
  SmallSupp {Metric.ball x η} c

/-- A chain near a point stays so for larger balls. -/
theorem IsNear.mono {x y : X} {η η' : ℝ} {c : SChain X n} (h : IsNear x η c)
    (hxy : dist x y + η ≤ η') : IsNear y η' c := by
  intro τ hτ
  obtain ⟨U, rfl, hU⟩ := h τ hτ
  refine ⟨_, rfl, fun p hp => ?_⟩
  have := Metric.mem_ball.1 (hU hp)
  rw [Metric.mem_ball]
  linarith [dist_triangle p x y]

/-- A chain with all points of all simplices near is near. -/
theorem isNear_of_forall {x : X} {η : ℝ} {c : SChain X n}
    (h : ∀ τ ∈ c.support, ∀ t, dist (τ t) x < η) : IsNear x η c := fun τ hτ =>
  ⟨_, rfl, by rintro _ ⟨t, rfl⟩; exact Metric.mem_ball.2 (h τ hτ t)⟩

/-- The value of a linear map on a finite chain is the sum over its support. -/
theorem linearMap_apply_eq_sum {ι M : Type*} [AddCommGroup M] (f : (ι →₀ ℤ) →ₗ[ℤ] M)
    (c : ι →₀ ℤ) : f c = ∑ i ∈ c.support, c i • f (single i 1) := by
  conv_lhs => rw [← c.sum_single]
  rw [map_finsuppSum]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, smul_single_one]

end Near

section Cone

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Φ : OpenPartialHomeomorph X E) (K : Set X) (x₀ : X) {n : ℕ}

open Classical in
/-- The cone from `x₀` over a simplex in `K`, read through the chart `Φ`; a constant simplex
outside the case of use. -/
def chartCone (σ : C(Splx n, X)) : C(Splx (n + 1), X) :=
  if h : ∃ hcont : Continuous (Φ ∘ σ),
      ∀ t, convexCone (Φ x₀) (⟨Φ ∘ σ, hcont⟩ : C(Splx n, E)) t ∈ Φ.target
  then ⟨fun t => Φ.symm (convexCone (Φ x₀) (⟨Φ ∘ σ, h.1⟩ : C(Splx n, E)) t),
    Φ.continuousOn_symm.comp_continuous (ContinuousMap.continuous _) h.2⟩
  else ContinuousMap.const _ x₀

variable {Φ K x₀} (hK : K ⊆ Φ.source) (hc : Convex ℝ (Φ '' K)) (hx₀ : x₀ ∈ K)
include hK hc hx₀

omit [NormedSpace ℝ E] hc hx₀ in
/-- The chart is continuous on a simplex in `K`. -/
theorem continuous_chart_comp {σ : C(Splx n, X)} (hσ : range σ ⊆ K) : Continuous (Φ ∘ σ) :=
  Φ.continuousOn.comp_continuous σ.continuous fun t => hK (hσ ⟨t, rfl⟩)

/-- The cone in the chart stays in the image of `K`. -/
theorem convexCone_mem_image {σ : C(Splx n, X)} (hσ : range σ ⊆ K) (t : Splx (n + 1)) :
    convexCone (Φ x₀) (⟨Φ ∘ σ, continuous_chart_comp hK hσ⟩ : C(Splx n, E)) t ∈ Φ '' K :=
  convexCone_mem hc (mem_image_of_mem _ hx₀)
    (by rintro _ ⟨s, rfl⟩; exact mem_image_of_mem _ (hσ ⟨s, rfl⟩)) ⟨t, rfl⟩

/-- The value of the cone over a simplex in `K`. -/
theorem chartCone_apply {σ : C(Splx n, X)} (hσ : range σ ⊆ K) (t : Splx (n + 1)) :
    chartCone Φ x₀ σ t =
      Φ.symm (convexCone (Φ x₀) (⟨Φ ∘ σ, continuous_chart_comp hK hσ⟩ : C(Splx n, E)) t) := by
  have h : ∀ s, convexCone (Φ x₀) (⟨Φ ∘ σ, continuous_chart_comp hK hσ⟩ : C(Splx n, E)) s ∈
      Φ.target := fun s => by
    obtain ⟨p, hp, e⟩ := convexCone_mem_image hK hc hx₀ hσ s
    exact e ▸ Φ.map_source (hK hp)
  rw [chartCone, dif_pos ⟨continuous_chart_comp hK hσ, h⟩]
  rfl

/-- The cone stays in `K`. -/
theorem range_chartCone {σ : C(Splx n, X)} (hσ : range σ ⊆ K) :
    range (chartCone Φ x₀ σ) ⊆ K := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨p, hp, e⟩ := convexCone_mem_image hK hc hx₀ hσ t
  rw [chartCone_apply hK hc hx₀ hσ, ← e, Φ.left_inv (hK hp)]
  exact hp

/-- The zeroth face of the cone is the simplex. -/
theorem chartCone_comp_face_zero {σ : C(Splx n, X)} (hσ : range σ ⊆ K) :
    (chartCone Φ x₀ σ).comp (face n 0) = σ := by
  ext t
  rw [ContinuousMap.comp_apply, chartCone_apply hK hc hx₀ hσ]
  have h := DFunLike.congr_fun
    (convexCone_comp_face_zero (Φ x₀) ⟨Φ ∘ σ, continuous_chart_comp hK hσ⟩) t
  rw [ContinuousMap.comp_apply] at h
  rw [h]
  exact Φ.left_inv (hK (hσ ⟨t, rfl⟩))

/-- The other faces of the cone are cones over the faces. -/
theorem chartCone_comp_face_succ {σ : C(Splx (n + 1), X)} (hσ : range σ ⊆ K) (i : Fin (n + 2)) :
    (chartCone Φ x₀ σ).comp (face (n + 1) i.succ) = chartCone Φ x₀ (σ.comp (face n i)) := by
  ext t
  rw [ContinuousMap.comp_apply, chartCone_apply hK hc hx₀ hσ,
    chartCone_apply hK hc hx₀ (range_comp_subset hσ _)]
  have h := DFunLike.congr_fun
    (convexCone_comp_face_succ (Φ x₀) ⟨Φ ∘ σ, continuous_chart_comp hK hσ⟩ i) t
  rw [ContinuousMap.comp_apply] at h
  rw [h]
  rfl

/-- The last face of the cone over a point is the apex. -/
theorem chartCone_comp_face_one {σ : C(Splx 0, X)} (hσ : range σ ⊆ K) :
    (chartCone Φ x₀ σ).comp (face 0 1) = ContinuousMap.const _ x₀ := by
  ext t
  rw [ContinuousMap.comp_apply, chartCone_apply hK hc hx₀ hσ, ContinuousMap.const_apply]
  have h0 : face 0 1 t 0 = 1 := by
    have h1 : face 0 1 t 0 + face 0 1 t 1 = 1 := by
      rw [← Fin.sum_univ_two fun i => face 0 1 t i]
      exact (face 0 1 t).2.2
    have h2 : face 0 1 t 1 = 0 := by
      simp [face, FunOnFinite.linearMap_apply_apply]
    linarith
  change Φ.symm (face 0 1 t 0 • Φ x₀ + (1 - face 0 1 t 0) • _) = x₀
  rw [h0, one_smul, sub_self, zero_smul, add_zero, Φ.left_inv (hK hx₀)]

/-- **A cycle in a cell bounds in it.** -/
theorem exists_sbdry_eq_of_cell {c : SChain X n} (hcK : SmallSupp {K} c)
    (h0 : n = 0 → (c.sum fun _ a => a) = 0)
    (hz : ∀ m (h : n = m + 1), SingularSubdivision.sbdry X m (h ▸ c) = 0) :
    ∃ b : SChain X (n + 1), SmallSupp {K} b ∧ SingularSubdivision.sbdry X n b = c := by
  classical
  let C : ∀ m, SChain X m →ₗ[ℤ] SChain X (m + 1) := fun m =>
    linearCombination ℤ fun σ => single (chartCone Φ x₀ σ) 1
  have hmem : ∀ τ ∈ c.support, range τ ⊆ K := fun τ hτ => by
    obtain ⟨U, rfl, hU⟩ := hcK τ hτ
    exact hU
  refine ⟨C n c, ?_, ?_⟩
  · rw [linearMap_apply_eq_sum]
    refine smallSupp_sum _ _ fun τ hτ => SmallSupp.zsmul ?_ _
    simp only [C, linearCombination_single, one_smul]
    exact smallSupp_single (𝒰 := {K}) ⟨K, rfl, range_chartCone hK hc hx₀ (hmem τ hτ)⟩ 1
  · rw [linearMap_apply_eq_sum (C n) c, map_sum]
    simp only [map_smul, C, linearCombination_single, one_smul, sbdry_single]
    cases n with
    | zero =>
      have key : ∀ τ ∈ c.support, (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
          single ((chartCone Φ x₀ τ).comp (face 0 i)) (1 : ℤ)) =
          single τ 1 - single (ContinuousMap.const _ x₀) 1 := fun τ hτ => by
        rw [Fin.sum_univ_two, chartCone_comp_face_zero hK hc hx₀ (hmem τ hτ),
          chartCone_comp_face_one hK hc hx₀ (hmem τ hτ)]
        simp [sub_eq_add_neg]
      rw [Finset.sum_congr rfl fun τ hτ => congrArg (c τ • ·) (key τ hτ)]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_single_one]
      rw [← Finsupp.single_finsetSum, show (∑ τ ∈ c.support, c τ) = 0 from h0 rfl, single_zero,
        sub_zero]
      exact c.sum_single
    | succ n =>
      have key : ∀ τ ∈ c.support, (∑ i : Fin (n + 3), ((-1 : ℤ) ^ (i : ℕ)) •
          single ((chartCone Φ x₀ τ).comp (face (n + 1) i)) (1 : ℤ)) =
          single τ 1 - C n (SingularSubdivision.sbdry X n (single τ 1)) := fun τ hτ => by
        rw [Fin.sum_univ_succ, chartCone_comp_face_zero hK hc hx₀ (hmem τ hτ), sbdry_single,
          map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [chartCone_comp_face_succ hK hc hx₀ (hmem τ hτ)]
          simp [C, pow_succ]
      rw [Finset.sum_congr rfl fun τ hτ => congrArg (c τ • ·) (key τ hτ)]
      simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, smul_single_one]
      rw [← Finsupp.sum, c.sum_single, hz n rfl, map_zero, sub_zero]

end Cone

/-- **Small cycles bound small chains.** -/
theorem exists_radius_bounds {X : Type} [MetricSpace X] [CompactSpace X] {d : ℕ}
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)), x ∈ Φ.source)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (x : X) (n : ℕ) (c : SChain X n), IsNear x δ c →
      (n = 0 → (c.sum fun _ a => a) = 0) →
      (∀ m (h : n = m + 1), SingularSubdivision.sbdry X m (h ▸ c) = 0) →
      ∃ b : SChain X (n + 1), IsNear x η b ∧ SingularSubdivision.sbdry X n b = c := by
  obtain ⟨δ, hδ, hcell⟩ := exists_cell_superset hX hη
  refine ⟨δ / 2, by positivity, fun x n c hc h0 hz => ?_⟩
  obtain ⟨K, ⟨-, -, Φ, hKs, hconv⟩, hBK, hKd⟩ := hcell (Metric.ball x (δ / 2))
    ⟨x, Metric.mem_ball_self (by positivity)⟩ fun a ha b hb => by
      linarith [dist_triangle_right a b x, Metric.mem_ball.1 ha, Metric.mem_ball.1 hb]
  have hx : x ∈ K := hBK (Metric.mem_ball_self (by positivity))
  have hcK : SmallSupp {K} c := fun τ hτ =>
    let ⟨U, hU, h⟩ := hc τ hτ
    ⟨K, rfl, (h.trans (Set.mem_singleton_iff.1 hU).subset).trans hBK⟩
  obtain ⟨b, hb, e⟩ := exists_sbdry_eq_of_cell hKs hconv hx hcK h0 hz
  refine ⟨b, fun τ hτ => ⟨_, rfl, ?_⟩, e⟩
  obtain ⟨U, rfl, h⟩ := hb τ hτ
  exact h.trans fun p hp => Metric.mem_ball.2 (hKd p hp x hx)

end FarTopology.Rho.Duality

end
