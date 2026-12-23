/-
Near the sutures the edges of a region in normal position are graphs over the depth.
-/
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.FirstStage.Collars

/-!
# The ends of the edges

An edge of a region in normal position is neat at the sutures: near each of its end points it is
the graph of a function of the depth in the coordinates of the collars, and it has finitely many
end points on each suture.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.exists_edgeEnds`: the graphs.
* `Sutured.BalancedDiagram.IsAdaptedTo.disjoint_closure_edgeA_edgeB`: edges of the two kinds end at
  different points.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

namespace SutureGraph

variable (G : D.SutureGraph)

theorem root_zero (i : Fin γ.numAnnuli) (θ : ℝ) : G.root i (0, θ) = 0 := by
  refine ((G.root_iff i 0 ⟨le_rfl, G.depth_pos.le⟩ θ 0
    ⟨by linarith [G.width_pos], G.width_pos.le⟩).1 ?_).symm
  show D.height _ = 0
  rw [γ.collarPoint_zero G.collar_zero]
  exact D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i _

theorem point_zero (i : Fin γ.numAnnuli) (θ : ℝ) :
    G.point i (0, θ) = γ.collar i (Circle.exp θ, 0) := by
  rw [point, G.root_zero, γ.collarPoint_zero G.collar_zero]

theorem continuousOn_point (i : Fin γ.numAnnuli) :
    ContinuousOn (G.point i) (Icc 0 G.depth ×ˢ univ) :=
  (γ.contMDiffOn_collarPoint G.isLocalDiffeomorph.contMDiff i).continuousOn.comp
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk (G.continuousOn_root i)))
    fun _ hw => hw.1.1

theorem point_periodic (i : Fin γ.numAnnuli) {r : ℝ} (hr : r ∈ Icc 0 G.depth) (θ : ℝ) (n : ℤ) :
    G.point i (r, θ + n * (2 * Real.pi)) = G.point i (r, θ) :=
  (G.point_eq_iff hr hr).2 ⟨rfl, rfl, Circle.exp_eq_exp.2 ⟨n, rfl⟩⟩

end SutureGraph

/-- A set closed in the surface is recovered from its closure in the manifold. -/
theorem mem_of_mem_closure_image {E : Set D.Surface} (hE : IsClosed E) {q : M}
    (hq : q ∈ closure (D.inclusion '' E)) (hr : q ∈ range D.inclusion) :
    q ∈ D.inclusion '' E := by
  obtain ⟨p, rfl⟩ := hr
  have h : p ∈ D.inclusion ⁻¹' closure (D.inclusion '' E) := hq
  rw [← D.isEmbedding.isInducing.closure_eq_preimage_closure_image, hE.closure_eq] at h
  exact mem_image_of_mem _ h

namespace IsAdaptedTo

/-- Edges of the two kinds end at different points. -/
theorem disjoint_closure_edgeA_edgeB (ha : D.IsAdaptedTo C S) :
    Disjoint (closure (D.inclusion '' C.edgeA)) (closure (D.inclusion '' C.edgeB)) := by
  refine disjoint_left.2 fun q hA hB => ?_
  obtain ⟨O, φ, -, hO, hqO, hφ, hiff, -⟩ := ha.edge_smooth _ (.inl rfl) q hA
  obtain ⟨_, hy, p, hp, rfl⟩ := mem_closure_iff.1 hB O hO hqO
  have hpA : p ∉ C.edgeA := fun h => disjoint_left.1 C.disjoint_edges h hp
  -- near an edge of the first kind the frontier of the region is that edge
  have hint : p ∈ interior C.region := by
    refine mem_interior.2 ⟨D.inclusion ⁻¹' O ∩ {x | 0 < φ (D.inclusion x)}, fun x hx => ?_, ?_,
      hy, ?_⟩
    · exact (hiff x hx.1).2.2 (le_of_lt hx.2)
    · exact (hφ.continuousOn.comp
        D.isEmbedding.continuous.continuousOn fun x hx => hx).isOpen_inter_preimage
          (hO.preimage D.isEmbedding.continuous) isOpen_Ioi
    · exact lt_of_le_of_ne ((hiff p hy).2.1 (C.edgeB_subset hp))
        (fun h => hpA ((hiff p hy).1.2 h.symm))
  have := ha.frontier_eq.superset (Or.inr hp : p ∈ C.edgeA ∪ C.edgeB)
  exact this.2 hint

/-- Near an end point of an edge, the edge is a graph over the depth. -/
theorem exists_edgeGraph (ha : D.IsAdaptedTo C S) (G : D.SutureGraph) {E : Set D.Surface}
    (hE : E = C.edgeA ∨ E = C.edgeB) (i : Fin γ.numAnnuli) {θ₀ : ℝ}
    (hθ₀ : G.point i (0, θ₀) ∈ closure (D.inclusion '' E)) :
    ∃ (η : ℝ) (τ : ℝ → ℝ), 0 < η ∧ η < G.depth ∧ τ 0 = θ₀ ∧ ContinuousOn τ (Icc 0 η) ∧
      (∀ r ∈ Ioo 0 η, ContDiffAt ℝ ∞ τ r) ∧
      (∀ r ∈ Icc 0 η, ∀ θ ∈ Icc (θ₀ - η) (θ₀ + η),
        G.point i (r, θ) ∈ closure (D.inclusion '' E) ↔ θ = τ r) := by
  set q := G.point i (0, θ₀) with hq
  have hq' : q = γ.collar i (Circle.exp θ₀, 0) := G.point_zero i θ₀
  obtain ⟨O, φ, v, hO, hqO, hφ, hiff, hv, hout, hpos⟩ := ha.edge_smooth E hE q hθ₀
  have hbd : q ∈ (𝓡∂ 3).boundary M := hq' ▸ γ.collar_subset i (mem_range_self _)
  have hv0 := SuturedManifold.apply_zero_of_not_isOutwardPointing hbd (hout hbd).1 (hout hbd).2
  have hcpc := (γ.contMDiffOn_collarPoint G.isLocalDiffeomorph.contMDiff i)
  -- a box that the coordinates map into the domain of the function
  set x₀ : ℝ × ℝ × ℝ := (0, θ₀, 0) with hx₀
  have hx₀q : γ.collarPoint G.collar i x₀ = q := by rw [hq, SutureGraph.point, G.root_zero]
  obtain ⟨b, hb, hbO⟩ : ∃ b > 0, ∀ x, dist x x₀ < b → 0 ≤ x.1 →
      γ.collarPoint G.collar i x ∈ O := by
    have h := (hcpc.continuousOn x₀ (show (0 : ℝ) ≤ 0 from le_rfl)).preimage_mem_nhdsWithin
      (hO.mem_nhds (by rw [hx₀q]; exact hqO))
    obtain ⟨b, hb, hbsub⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨b, hb, fun x hx hx0 => hbsub ⟨hx, hx0⟩⟩
  set K : Set (ℝ × ℝ × ℝ) := Ico 0 b ×ˢ Ioo (θ₀ - b) (θ₀ + b) ×ˢ Ioo (-b) b
  have hKu : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Ico 0 b).prod ((uniqueDiffOn_Ioo _ _).prod (uniqueDiffOn_Ioo _ _))
  have hKd : K ⊆ depthDomain := fun x hx => hx.1.1
  have hKO : ∀ x ∈ K, γ.collarPoint G.collar i x ∈ O := fun x ⟨h1, h2, h3⟩ =>
    hbO x (by
      simp only [hx₀, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith [h1.1], h1.2⟩, ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h3⟩⟩) h1.1
  set Φ : ℝ × ℝ × ℝ → ℝ := fun x => φ (γ.collarPoint G.collar i x)
  set H := D.coordinateHeight G.collar i
  have hΦ : ContDiffOn ℝ ∞ Φ K := (hφ.comp (hcpc.mono hKd) hKO).contDiffOn
  have hH : ContDiffOn ℝ ∞ H depthDomain :=
    D.contDiffOn_coordinateHeight G.isLocalDiffeomorph.contMDiff i
  set Pθ := fun x => fderivWithin ℝ Φ K x (0, 1, 0)
  set Pt := fun x => fderivWithin ℝ Φ K x (0, 0, 1)
  set Hθ := fun x => fderivWithin ℝ H depthDomain x (0, 1, 0)
  set Ht := fun x => fderivWithin ℝ H depthDomain x (0, 0, 1)
  set lift : ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.1, w.2, G.root i w)
  set ψ : ℝ × ℝ → ℝ := fun w => φ (G.point i w)
  have hHt : ∀ r ∈ Icc 0 G.depth, ∀ θ, 0 < Ht (lift (r, θ)) := fun r hr θ => by
    show 0 < fderivWithin ℝ H depthDomain (r, θ, G.root i (r, θ)) (0, 0, 1)
    rw [← (D.hasDerivAt_coordinateHeight G.isLocalDiffeomorph.contMDiff i hr.1 θ _).deriv]
    exact G.deriv_pos i r hr θ _ (Ioo_subset_Icc_self (G.root_mem i r hr θ))
  -- the derivative along the angle
  have hderiv : ∀ r ∈ Ico 0 G.depth, ∀ θ, lift (r, θ) ∈ K → HasDerivAt (fun s => ψ (r, s))
      (Pθ (lift (r, θ)) + Pt (lift (r, θ)) * (-(Hθ (lift (r, θ)) / Ht (lift (r, θ))))) θ := by
    intro r hr θ hK
    obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun s => G.root i (r, s)) d θ := by
      rcases hr.1.eq_or_lt with rfl | hr0
      · refine ⟨0, ?_⟩
        simp only [G.root_zero]
        exact hasDerivAt_const θ (0 : ℝ)
      · exact ⟨_, (((G.contDiffAt_root i (w := (r, θ)) ⟨hr0, hr.2⟩).differentiableAt
          (by simp)).comp θ ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt⟩
    have hl : HasDerivAt (fun s => lift (r, s)) ((0 : ℝ), (1 : ℝ), d) θ :=
      (hasDerivAt_const θ r).prodMk ((hasDerivAt_id θ).prodMk hd)
    have hsplit : ∀ A : ℝ × ℝ × ℝ →L[ℝ] ℝ, A (0, 1, d) = A (0, 1, 0) + A (0, 0, 1) * d := fun A => by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    have hmemK : ∀ᶠ s in 𝓝 θ, lift (r, s) ∈ K := by
      filter_upwards [hl.continuousAt.preimage_mem_nhds
        ((isOpen_Iio.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
          (⟨hK.1.2, hK.2⟩ : lift (r, θ) ∈ Iio b ×ˢ Ioo (θ₀ - b) (θ₀ + b) ×ˢ Ioo (-b) b))] with s hs
      exact ⟨⟨hr.1, hs.1⟩, hs.2⟩
    have h1 : HasDerivAt (fun s => Φ (lift (r, s))) (fderivWithin ℝ Φ K (lift (r, θ)) (0, 1, d)) θ :=
      ((hΦ _ hK).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivAt_of_eq θ hl
        hmemK rfl
    have h2 : HasDerivAt (fun s => H (lift (r, s)))
        (fderivWithin ℝ H depthDomain (lift (r, θ)) (0, 1, d)) θ :=
      ((hH _ (show 0 ≤ r from hr.1)).differentiableWithinAt (by simp)).hasFDerivWithinAt
        |>.comp_hasDerivAt_of_eq θ hl (Eventually.of_forall fun _ => hr.1) rfl
    have h0 : (fun s => H (lift (r, s))) = fun _ => 0 :=
      funext fun s => G.height_point i (w := (r, s)) ⟨hr.1, hr.2.le⟩
    rw [h0, hsplit] at h2
    have hd' : d = -(Hθ (lift (r, θ)) / Ht (lift (r, θ))) := by
      have hsum : Hθ (lift (r, θ)) + Ht (lift (r, θ)) * d = 0 :=
        h2.unique (hasDerivAt_const θ (0 : ℝ))
      have := hHt r ⟨hr.1, hr.2.le⟩ θ
      field_simp
      linarith
    rw [hsplit, hd'] at h1
    exact h1
  -- its value at the end point
  set Q : ℝ × ℝ → ℝ := fun w =>
    Pθ (lift w) + Pt (lift w) * (-(Hθ (lift w) / Ht (lift w)))
  have hl0 : lift (0, θ₀) = x₀ := by simp [lift, hx₀, G.root_zero]
  have hx₀K : x₀ ∈ K := ⟨⟨le_rfl, hb⟩, ⟨by linarith, by linarith⟩, ⟨neg_lt_zero.2 hb, hb⟩⟩
  have hQ0 : Q (0, θ₀) ≠ 0 := by
    have hd := hderiv 0 ⟨le_rfl, G.depth_pos⟩ θ₀ (by rw [hl0]; exact hx₀K)
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q
    set c : ℝ → M := fun s => γ.collar i (Circle.exp θ₀ * Circle.exp s, 0)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c := (γ.collar i).contMDiff.comp
      ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const)
    have hc0 : c 0 = q := by simp [c, hq']
    have h1 : HasDerivAt (φ ∘ c) (Q (0, θ₀)) 0 := by
      have h := HasDerivAt.comp_const_add θ₀ 0 (by rw [add_zero]; exact hd)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show φ (c s) = φ (G.point i (0, θ₀ + s))
      rw [G.point_zero, Circle.exp_add]
    have h2 := mfderiv_comp_apply (0 : ℝ)
      (((hφ (c 0) (hc0 ▸ hqO)).contMDiffAt (hO.mem_nhds (hc0 ▸ hqO))).mdifferentiableAt (by simp))
      ((hc 0).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h2
    have h3 : (show ℝ from fderiv ℝ (φ ∘ c) 0 1) = Q (0, θ₀) := by
      rw [fderiv_apply_one_eq_deriv]
      exact h1.deriv
    have h4 : L (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) = Q (0, θ₀) := by
      rw [← h3]
      refine Eq.trans ?_ h2.symm
      rw [hc0]
      rfl
    rw [← h4]
    exact D.apply_velocity_ne_zero i (Circle.exp θ₀) L hv0 (by rw [← hq']; exact hv) (ne_of_gt hpos)
  have hQc : ContinuousWithinAt Q ({w | 0 ≤ w.1} ∩ lift ⁻¹' K) (0, θ₀) := by
    have hl : ContinuousWithinAt lift ({w | 0 ≤ w.1} ∩ lift ⁻¹' K) (0, θ₀) := by
      refine (continuousWithinAt_fst.prodMk (continuousWithinAt_snd.prodMk ?_))
      refine ((G.continuousOn_root i) (0, θ₀) ⟨⟨le_rfl, G.depth_pos.le⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
        ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_fst.tendsto ((0 : ℝ), θ₀)).eventually
        (Iic_mem_nhds G.depth_pos)), self_mem_nhdsWithin] with w hw hw'
      exact ⟨⟨hw'.1, hw⟩, mem_univ _⟩
    have hK' : MapsTo lift ({w | 0 ≤ w.1} ∩ lift ⁻¹' K) K := fun w hw => hw.2
    have hP : ∀ u, ContinuousWithinAt (fun w => fderivWithin ℝ Φ K (lift w) u)
        ({w | 0 ≤ w.1} ∩ lift ⁻¹' K) (0, θ₀) := fun u =>
      ((((hΦ.continuousOn_fderivWithin hKu (by simp)).clm_apply continuousOn_const)
        x₀ hx₀K).comp_of_eq hl hK' hl0 :)
    have hHc : ∀ u, ContinuousWithinAt (fun w => fderivWithin ℝ H depthDomain (lift w) u)
        ({w | 0 ≤ w.1} ∩ lift ⁻¹' K) (0, θ₀) := fun u =>
      ((((hH.continuousOn_fderivWithin uniqueDiffOn_depthDomain (by simp)).clm_apply
        continuousOn_const) x₀ (hKd hx₀K)).comp_of_eq hl (hK'.mono_right hKd) hl0 :)
    exact (hP _).add ((hP _).mul (((hHc _).div (hHc _)
      (hHt 0 ⟨le_rfl, G.depth_pos.le⟩ θ₀).ne').neg))
  -- a sign that is kept on a box
  obtain ⟨s, hs, η, hη, hηd, hbox⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ η > 0, η < G.depth ∧
      ∀ r ∈ Icc 0 η, ∀ θ ∈ Icc (θ₀ - η) (θ₀ + η), lift (r, θ) ∈ K ∧ 0 < s * Q (r, θ) := by
    obtain ⟨s, hs, hsQ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * Q (0, θ₀) := by
      rcases hQ0.lt_or_gt with h | h
      · exact ⟨-1, .inr rfl, by linarith⟩
      · exact ⟨1, .inl rfl, by linarith⟩
    have hKev : ∀ᶠ w in 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0, θ₀), lift w ∈ K := by
      have hl : ContinuousWithinAt lift (Icc 0 G.depth ×ˢ univ) (0, θ₀) :=
        continuousWithinAt_fst.prodMk (continuousWithinAt_snd.prodMk
          (G.continuousOn_root i _ ⟨⟨le_rfl, G.depth_pos.le⟩, mem_univ _⟩))
      have h := hl.preimage_mem_nhdsWithin ((isOpen_Iio.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
        (show lift (0, θ₀) ∈ Iio b ×ˢ Ioo (θ₀ - b) (θ₀ + b) ×ˢ Ioo (-b) b by
          rw [hl0]; exact ⟨hb, hx₀K.2⟩))
      have h' : Icc 0 G.depth ×ˢ (univ : Set ℝ) ∈ 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0, θ₀) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_fst.tendsto ((0 : ℝ), θ₀)).eventually
          (Iic_mem_nhds G.depth_pos)), self_mem_nhdsWithin] with w hw hw'
        exact ⟨⟨hw', hw⟩, mem_univ _⟩
      filter_upwards [nhdsWithin_le_of_mem h' h, self_mem_nhdsWithin] with w hw hw'
      exact ⟨⟨hw', hw.1⟩, hw.2⟩
    have hev : ∀ᶠ w in 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0, θ₀), lift w ∈ K ∧ 0 < s * Q w :=
      hKev.and ((((continuousWithinAt_const.mul hQc).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hKev)).eventually (Ioi_mem_nhds hsQ)))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨s, hs, min (δ / 2) (G.depth / 2), lt_min (by linarith) (by linarith [G.depth_pos]),
      (min_le_right _ _).trans_lt (by linarith [G.depth_pos]), fun r hr θ hθ => hsub ⟨?_, hr.1⟩⟩
    have h1 := min_le_left (δ / 2) (G.depth / 2)
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by linarith [hθ.1], by linarith [hθ.2]⟩
  have hrd : ∀ r ∈ Icc 0 η, r ∈ Ico 0 G.depth := fun r hr => ⟨hr.1, hr.2.trans_lt hηd⟩
  have hmono : ∀ r ∈ Icc 0 η,
      StrictMonoOn (fun θ => s * ψ (r, θ)) (Icc (θ₀ - η) (θ₀ + η)) := fun r hr =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun θ hθ =>
      (((hderiv r (hrd r hr) θ (hbox r hr θ hθ).1).const_mul s)).continuousAt.continuousWithinAt)
      fun θ hθ => by
        rw [((hderiv r (hrd r hr) θ (hbox r hr θ (interior_subset hθ)).1).const_mul s).deriv]
        exact (hbox r hr θ (interior_subset hθ)).2
  have hψc : ContinuousOn (fun w => s * ψ w) (Icc 0 η ×ˢ Icc (θ₀ - η) (θ₀ + η)) :=
    continuousOn_const.mul (hφ.continuousOn.comp
      ((G.continuousOn_point i).mono fun w hw => ⟨⟨hw.1.1, hw.1.2.trans hηd.le⟩, mem_univ _⟩)
      fun w hw => hKO _ (hbox w.1 hw.1 w.2 hw.2).1)
  have hψ0 : ψ (0, θ₀) = 0 := by
    show φ q = 0
    by_contra h0
    obtain ⟨_, hy, p, hp, rfl⟩ := mem_closure_iff.1 hθ₀ (O ∩ φ ⁻¹' {(0 : ℝ)}ᶜ)
      (hφ.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton) ⟨hqO, h0⟩
    exact hy.2 ((hiff p hy.1).1.1 hp)
  -- the two ends stay of opposite sign for small depths
  obtain ⟨η', hη', hηη, hends⟩ : ∃ η' > 0, η' ≤ η ∧ ∀ r ∈ Icc 0 η',
      s * ψ (r, θ₀ - η) < 0 ∧ 0 < s * ψ (r, θ₀ + η) := by
    have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
    have ha : s * ψ (0, θ₀ - η) < 0 := by
      have := hmono 0 h0 (a := θ₀ - η) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        (show θ₀ - η < θ₀ by linarith)
      simpa [hψ0] using this
    have hb' : 0 < s * ψ (0, θ₀ + η) := by
      have := hmono 0 h0 (b := θ₀ + η) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (show θ₀ < θ₀ + η by linarith)
      simpa [hψ0] using this
    have hl : ∀ θ ∈ Icc (θ₀ - η) (θ₀ + η),
        ContinuousWithinAt (fun r => s * ψ (r, θ)) (Icc 0 η) 0 := fun θ hθ =>
      hψc.comp (f := fun r => (r, θ)) (continuousOn_id.prodMk continuousOn_const)
        (fun r hr => ⟨hr, hθ⟩) 0 h0
    have hev := ((hl _ ⟨le_rfl, by linarith⟩).eventually (Iio_mem_nhds ha)).and
      ((hl _ ⟨by linarith, le_rfl⟩).eventually (Ioi_mem_nhds hb'))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min η (δ / 2), lt_min hη (by linarith), min_le_left _ _, fun r hr => hsub ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2.trans (min_le_right _ _)]
    · exact ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  obtain ⟨τ, hτc, hτ⟩ := MonotoneRoot.exists_continuousOn_root (P := Icc 0 η')
    (show θ₀ - η < θ₀ + η by linarith) (f := fun r θ => s * ψ (r, θ))
    (hψc.mono (prod_mono_left (Icc_subset_Icc_right hηη)))
    (fun r hr => hmono r ⟨hr.1, hr.2.trans hηη⟩) (fun r hr => (hends r hr).1)
    fun r hr => (hends r hr).2
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hzero : ∀ r ∈ Icc 0 η', ∀ θ ∈ Icc (θ₀ - η) (θ₀ + η), ψ (r, θ) = 0 ↔ θ = τ r :=
    fun r hr θ hθ => by
      rw [← (hτ r hr).2 θ hθ]
      simp [hs0]
  have hsub : Icc (θ₀ - η') (θ₀ + η') ⊆ Icc (θ₀ - η) (θ₀ + η) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨η', τ, hη', hηη.trans_lt hηd, ?_, hτc, fun r hr => ?_, fun r hr θ hθ => ?_⟩
  · exact ((hzero 0 ⟨le_rfl, hη'.le⟩ θ₀ ⟨by linarith, by linarith⟩).1 hψ0).symm
  · have hr' : r ∈ Icc 0 η' := Ioo_subset_Icc_self hr
    have hw : (r, τ r).1 ∈ Ioo 0 G.depth := ⟨hr.1, hr.2.trans (hηη.trans_lt hηd)⟩
    have hθr := (hτ r hr').1
    have hbx := hbox r ⟨hr.1.le, hr'.2.trans hηη⟩ (τ r) (Ioo_subset_Icc_self hθr)
    have hψs : ContDiffAt ℝ ∞ (fun w => s * ψ w) (r, τ r) := by
      have hl : ContDiffAt ℝ ∞ lift (r, τ r) :=
        contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (G.contDiffAt_root i hw))
      have hKn : K ∈ 𝓝 (lift (r, τ r)) :=
        prod_mem_nhds (Ico_mem_nhds hr.1 hbx.1.1.2)
          (prod_mem_nhds (Ioo_mem_nhds hbx.1.2.1.1 hbx.1.2.1.2)
            (Ioo_mem_nhds hbx.1.2.2.1 hbx.1.2.2.2))
      exact contDiffAt_const.mul ((hΦ.contDiffAt hKn).comp (r, τ r) hl)
    refine MonotoneRoot.contDiffAt_of_root hψs ?_ ((hτc r hr').continuousAt
      (Icc_mem_nhds hr.1 hr.2)) ?_
    · have hd := ((hψs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (τ r)
        ((hasDerivAt_const (τ r) r).prodMk (hasDerivAt_id (τ r)))).unique
        ((hderiv r (hrd r ⟨hr.1.le, hr'.2.trans hηη⟩) (τ r) hbx.1).const_mul s)
      rw [show fderiv ℝ (fun w => s * ψ w) (r, τ r) (0, 1) = _ from hd]
      exact hbx.2.ne'
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
      show s * ψ (u, τ u) = 0
      rw [(hzero u (Ioo_subset_Icc_self hu) _
        (Ioo_subset_Icc_self (hτ u (Ioo_subset_Icc_self hu)).1)).2 rfl, mul_zero]
  · have hO' : G.point i (r, θ) ∈ O := hKO _ (hbox r ⟨hr.1, hr.2.trans hηη⟩ θ (hsub hθ)).1
    rw [← hzero r hr θ (hsub hθ)]
    refine ⟨fun hcl => ?_, fun h0 => ?_⟩
    · show φ _ = 0
      by_contra h0
      obtain ⟨_, hy, p, hp, rfl⟩ := mem_closure_iff.1 hcl (O ∩ φ ⁻¹' {(0 : ℝ)}ᶜ)
        (hφ.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton) ⟨hO', h0⟩
      exact hy.2 ((hiff p hy.1).1.1 hp)
    · rcases hr.1.eq_or_lt with rfl | hr0
      · have h' : θ = θ₀ := by
          rw [(hzero 0 hr θ (hsub hθ)).1 h0]
          exact ((hzero 0 hr θ₀ ⟨by linarith, by linarith⟩).1 hψ0).symm
        rw [h']
        exact hθ₀
      · obtain ⟨p, hp⟩ := G.point_mem_range i (w := (r, θ))
          ⟨hr0, hr.2.trans (hηη.trans hηd.le)⟩
        rw [← hp] at hO'
        refine subset_closure ⟨p, (hiff p hO').1.2 ?_, hp⟩
        rw [hp]
        exact h0

/-- **The ends of the edges.**  On each suture an edge set has finitely many end points, and near
the sutures it is made of graphs over the depth through them. -/
theorem exists_edgeEnds (ha : D.IsAdaptedTo C S) (G : D.SutureGraph)
    {K : Surface.EndCollars D.Surface (Fin γ.numAnnuli)} {σ : Fin γ.numAnnuli → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hK : ∀ i, ∀ z ∈ Surface.collarStrip,
      D.inclusion (K.map i z) = G.point i (G.depth * z.re, σ i * z.im))
    {E : Set D.Surface} (hE : E = C.edgeA ∨ E = C.edgeB) :
    ∃ (e : Fin γ.numAnnuli → Finset ℝ) (g : Fin γ.numAnnuli → ℝ → ℝ → ℝ),
      ∃ ε ∈ Ioo (0 : ℝ) 1, (∀ i, InjOn Circle.exp (e i : Set ℝ)) ∧
      (∀ i, ∀ a ∈ e i, G.point i (0, σ i * a) ∈ closure (D.inclusion '' E) ∧ g i a 0 = a ∧
        ContinuousOn (g i a) (Icc 0 ε) ∧ ∀ r ∈ Ioo 0 ε, ContDiffAt ℝ ∞ (g i a) r) ∧
      ∀ i, ∀ z : ℂ, z.re ∈ Ioo 0 ε →
        (K.map i z ∈ E ↔ ∃ a ∈ e i, Circle.exp z.im = Circle.exp (g i a z.re)) := by
  classical
  have hEc : IsClosed E := by
    rcases hE with rfl | rfl
    exacts [C.isClosed_edgeA, C.isClosed_edgeB]
  set cl := closure (D.inclusion '' E)
  -- the end points
  set X : Fin γ.numAnnuli → Set ℝ := fun i =>
    {θ | θ ∈ Ico 0 (2 * Real.pi) ∧ G.point i (0, θ) ∈ cl}
  have h0d : (0 : ℝ) ∈ Icc 0 G.depth := ⟨le_rfl, G.depth_pos.le⟩
  have hred : ∀ θ : ℝ, ∃ n : ℤ, θ + n * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := fun θ => by
    have hn1 := Int.floor_le (θ / (2 * Real.pi))
    have hn2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hn1
    rw [div_lt_iff₀ Real.two_pi_pos] at hn2
    refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_, ?_⟩ <;> push_cast <;> linarith
  have hfin : ∀ i, (X i).Finite := fun i => by
    have hloc : ∀ θ₀ ∈ Icc 0 (2 * Real.pi), ∃ U ∈ 𝓝 θ₀, (U ∩ X i).Finite := by
      intro θ₀ _
      by_cases h : G.point i (0, θ₀) ∈ cl
      · obtain ⟨η, τ, hη, -, hτ0, -, -, hτ⟩ := ha.exists_edgeGraph G hE i h
        refine ⟨Icc (θ₀ - η) (θ₀ + η), Icc_mem_nhds (by linarith) (by linarith),
          (finite_singleton θ₀).subset fun θ hθ => ?_⟩
        rw [mem_singleton_iff, ← hτ0]
        exact (hτ 0 ⟨le_rfl, hη.le⟩ θ hθ.1).1 hθ.2.2
      · have hc : Continuous fun θ => G.point i (0, θ) :=
          continuousOn_univ.1 ((G.continuousOn_point i).comp (continuousOn_const.prodMk continuousOn_id)
            fun θ _ => ⟨h0d, mem_univ _⟩)
        exact ⟨_, hc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h),
          (finite_empty).subset fun θ hθ => (hθ.1 hθ.2.2).elim⟩
    choose! U hU hUf using hloc
    obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover U hU
    refine (t.finite_toSet.biUnion fun θ₀ h => hUf θ₀ (ht θ₀ h)).subset fun θ hθ => ?_
    obtain ⟨θ₀, h0, hθU⟩ := mem_iUnion₂.1 (hcov (Ico_subset_Icc_self hθ.1))
    exact mem_iUnion₂.2 ⟨θ₀, h0, hθU, hθ⟩
  choose! η τ hη hηd hτ0 hτc hτs hτ using fun i θ (h : G.point i (0, θ) ∈ cl) =>
    ha.exists_edgeGraph G hE i h
  have hσσ : ∀ i (x : ℝ), σ i * (σ i * x) = x := fun i x => by
    rcases hσ i with h | h <;> simp [h]
  have hexp : ∀ i (a b : ℝ), Circle.exp (σ i * a) = Circle.exp (σ i * b) ↔
      Circle.exp a = Circle.exp b := fun i a b => by
    rcases hσ i with h | h <;> simp [h, Circle.exp_neg]
  -- small depths
  have hev : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), r < G.depth ∧ (∀ θ₀ ∈ X i, r < η i θ₀ ∧
      G.point i (r, τ i θ₀ r) ∈ cl) ∧
      ∀ θ ∈ Icc 0 (2 * Real.pi), G.point i (r, θ) ∈ cl →
        ∃ θ₀ ∈ X i, Circle.exp θ = Circle.exp (τ i θ₀ r) := by
    intro i
    refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds G.depth_pos)).and
      ((((hfin i).eventually_all).2 fun θ₀ h => ?_).and ?_)
    · have hc : ContinuousWithinAt (τ i θ₀) (Ioi 0) 0 :=
        ((hτc i θ₀ h.2) 0 ⟨le_rfl, (hη i θ₀ h.2).le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT (hη i θ₀ h.2)) Ioo_subset_Icc_self)
      have hin : ∀ᶠ r in 𝓝[>] (0 : ℝ), τ i θ₀ r ∈ Icc (θ₀ - η i θ₀) (θ₀ + η i θ₀) :=
        hc.eventually (by
          rw [hτ0 i θ₀ h.2]
          exact Icc_mem_nhds (by linarith [hη i θ₀ h.2]) (by linarith [hη i θ₀ h.2]))
      filter_upwards [Ioo_mem_nhdsGT (hη i θ₀ h.2), hin] with r hr hrin
      exact ⟨hr.2, (hτ i θ₀ h.2 r (Ioo_subset_Icc_self hr) _ hrin).2 rfl⟩
    · have hloc : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ᶠ w in 𝓝 ((0 : ℝ), θ), 0 < w.1 → w.1 < G.depth →
          G.point i w ∈ cl → ∃ θ₀ ∈ X i, Circle.exp w.2 = Circle.exp (τ i θ₀ w.1) := by
        intro θ _
        by_cases h : G.point i (0, θ) ∈ cl
        · obtain ⟨n, hn⟩ := hred θ
          set θ₁ := θ + n * (2 * Real.pi) with hθ₁
          have h1 : G.point i (0, θ₁) ∈ cl := by rwa [G.point_periodic i h0d]
          have hc : Continuous fun w : ℝ × ℝ => (w.1, w.2 + n * (2 * Real.pi)) := by fun_prop
          filter_upwards [(hc.tendsto ((0 : ℝ), θ)).eventually
            ((isOpen_Iio.prod isOpen_Ioo).mem_nhds (show ((0 : ℝ), θ₁) ∈
              Iio (η i θ₁) ×ˢ Ioo (θ₁ - η i θ₁) (θ₁ + η i θ₁) from
              ⟨hη i θ₁ h1, by constructor <;> linarith [hη i θ₁ h1]⟩))] with w hw hw0 hwd hwcl
          refine ⟨θ₁, ⟨hn, h1⟩, ?_⟩
          rw [← (hτ i θ₁ h1 w.1 ⟨hw0.le, hw.1.le⟩ _ (Ioo_subset_Icc_self hw.2)).1
            (by rwa [G.point_periodic i ⟨hw0.le, hwd.le⟩])]
          exact Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩
        · have hpc := G.continuousOn_point i ((0 : ℝ), θ) ⟨h0d, mem_univ _⟩
          filter_upwards [eventually_nhdsWithin_iff.1
            (hpc.eventually (isClosed_closure.isOpen_compl.mem_nhds h))] with w hw hw0 hwd hwcl
          exact absurd hwcl (hw ⟨⟨hw0.le, hwd.le⟩, mem_univ _⟩)
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1
        (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun r θ => 0 < r → r < G.depth →
          G.point i (r, θ) ∈ cl → ∃ θ₀ ∈ X i, Circle.exp θ = Circle.exp (τ i θ₀ r)) hloc)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ G.depth_pos)] with r hr θ hθ
      exact hsub (y := r) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans_le (min_le_left _ _))
        θ hθ hr.1 (hr.2.trans_le (min_le_right _ _))
  obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ i, ∀ r ∈ Ioc (0 : ℝ) ε, r < G.depth ∧ (∀ θ₀ ∈ X i, r < η i θ₀ ∧
      G.point i (r, τ i θ₀ r) ∈ cl) ∧
      ∀ θ ∈ Icc 0 (2 * Real.pi), G.point i (r, θ) ∈ cl →
        ∃ θ₀ ∈ X i, Circle.exp θ = Circle.exp (τ i θ₀ r) := by
    obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_all.2 hev)
    exact ⟨ε, hε, fun i r hr => h hr i⟩
  set ε' := min (ε / G.depth) (1 / 2)
  have hε' : ε' ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (div_pos hε0 G.depth_pos) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hdep : ∀ r ∈ Ioc (0 : ℝ) ε', G.depth * r ∈ Ioc 0 ε := fun r hr =>
    ⟨mul_pos G.depth_pos hr.1, by
      rw [mul_comm, ← le_div_iff₀ G.depth_pos]; exact hr.2.trans (min_le_left _ _)⟩
  refine ⟨fun i => (hfin i).toFinset.image (σ i * ·),
    fun i a r => σ i * τ i (σ i * a) (G.depth * r), ε', hε', fun i a ha' b hb hab => ?_,
    fun i a ha' => ?_, fun i z hz => ?_⟩
  · simp only [Finset.coe_image, Set.Finite.coe_toFinset, mem_image] at ha' hb
    obtain ⟨u, hu, rfl⟩ := ha'
    obtain ⟨v, hv, rfl⟩ := hb
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hexp i u v).1 hab)
    have hlt : |(n : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hu.1.1, hu.1.2, hv.1.1, hv.1.2, Real.two_pi_pos]
    rw [show n = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)] at hn
    simp [hn]
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset] at ha'
    obtain ⟨u, hu, rfl⟩ := ha'
    simp only [hσσ]
    refine ⟨hu.2, by rw [mul_zero, hτ0 i u hu.2], ?_, fun r hr => ?_⟩
    · refine continuousOn_const.mul ((hτc i u hu.2).comp (continuous_const.mul continuous_id).continuousOn
        fun r hr => ⟨mul_nonneg G.depth_pos.le hr.1, ?_⟩)
      exact (mul_le_mul_of_nonneg_left hr.2 G.depth_pos.le).trans
        ((hε i _ (hdep ε' ⟨hε'.1, le_rfl⟩)).2.1 u hu).1.le
    · have hr' := hdep r (Ioo_subset_Ioc_self hr)
      exact contDiffAt_const.mul ((hτs i u hu.2 _ ⟨hr'.1, ((hε i _ hr').2.1 u hu).1⟩).comp r
        (contDiffAt_const.mul contDiffAt_id))
  · have hz' : z ∈ Surface.collarStrip := ⟨hz.1, hz.2.trans hε'.2⟩
    obtain ⟨hd, hτr, hpts⟩ := hε i _ (hdep z.re (Ioo_subset_Ioc_self hz))
    have hd' : G.depth * z.re ∈ Icc 0 G.depth := ⟨(mul_pos G.depth_pos hz.1).le, hd.le⟩
    constructor
    · intro hmem
      obtain ⟨n, hn⟩ := hred (σ i * z.im)
      obtain ⟨θ₀, hθ₀, he⟩ := hpts _ (Ico_subset_Icc_self hn) (by
        rw [G.point_periodic i hd', ← hK i z hz']
        exact subset_closure (mem_image_of_mem _ hmem))
      refine ⟨σ i * θ₀, Finset.mem_image.2 ⟨θ₀, (hfin i).mem_toFinset.2 hθ₀, rfl⟩, ?_⟩
      simp only [hσσ]
      refine (hexp i _ _).1 ?_
      rw [hσσ, ← he]
      exact Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩
    · rintro ⟨a, ha', he⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha'
      rw [Set.Finite.mem_toFinset] at hu
      simp only [hσσ] at he
      have hpt : G.point i (G.depth * z.re, σ i * z.im) = G.point i (G.depth * z.re,
          τ i u (G.depth * z.re)) := by
        refine (G.point_eq_iff hd' hd').2 ⟨rfl, rfl, ?_⟩
        rw [← hexp i, hσσ] at he
        exact he
      have hcl : D.inclusion (K.map i z) ∈ cl := by
        rw [hK i z hz', hpt]
        exact (hτr u hu).2
      obtain ⟨p, hp, hpe⟩ := mem_of_mem_closure_image hEc hcl (mem_range_self _)
      rwa [← D.isEmbedding.injective hpe]

end IsAdaptedTo

end Sutured.BalancedDiagram
