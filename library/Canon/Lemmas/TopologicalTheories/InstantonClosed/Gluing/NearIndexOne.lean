/-
Sections over a path of value one that solve the equation near it have one line of kernel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalNear

/-!
# Small sections keep the index

Let the solutions of index one between two classes be those of value one, the difference of two
potentials plus eight times the drop of the functional.  A small section over a path of value one
that solves the equation near the path gives a solution, whose end is a gauge image of the class
near that of the path, so of the same value of the functional.  So the solution has index one and
the linearised operator at the sum of path and section one line of kernel.

* `FarTopology.InstantonClosed.exists_radius_kernelLine`: one line of kernel.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **One line of kernel near a path of value one**, with one radius for all paths of one bound. -/
theorem exists_radius_kernelLine (H : Homotopy P π P' π') {d : OrientationData P π}
    {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} {f f' : Form M → ℝ}
    (hindex : ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        (IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w ↔
          f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1))
    (ha : IsConnection (d.rep a)) (hc : d'.rep c ∈ criticalSet P' π') {g₀ : M → ℍ[ℝ]}
    (hg₀ : g₀ ∈ gaugeGroup M)
    (hone : f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' g₀ (d'.rep c))) = 1)
    {δ : ℝ} (hδ : 0 < δ) (Ha : ℝ) :
    ∃ ρ₀ > 0, ∀ A : ℝ → Form M, (∀ t, IsConnection (A t)) → IsSmoothPath A →
      IsExpSmall e (Iic 0) (fun t => (0, A t - d.rep a)) →
      IsExpSmall e (Ici 0) (fun t => (0, A t - gaugeTransform e' g₀ (d'.rep c))) →
      (∀ t i x, ‖A t i x‖ ≤ Ha) → ∀ v ∈ sections e, ∀ ρ ≤ ρ₀,
        (∀ t x, ‖(v t).1 x‖ ≤ ρ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v t).1 x‖ ≤ ρ * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ρ) →
        (∀ t i x, deriv (fun s => A s i x) t -
          pathField e H.frame H.baseGradient t (A t) i x + (H.linearizedOperator A v t).2 i x -
            (pathRemainder e H.frame H.baseGradient t (A t) (v t)).2 i x = 0) →
        ∃ k ∈ sections e, k ≠ 0 ∧ H.linearizedOperator (fun t => A t + (v t).2) k +
            timeBracket (fun t => (v t).1) k = 0 ∧
          ∀ w ∈ sections e, H.linearizedOperator (fun t => A t + (v t).2) w +
            timeBracket (fun t => (v t).1) w = 0 → ∃ r : ℝ, w = r • k := by
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) H.smooth_frame (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := Λ) hδ
  obtain ⟨r, hr, hsame⟩ := exists_radius_perturbedChernSimons_eq P' π'
  set K := C * (2 + |Ha|) + 1 with hK
  refine ⟨min 1 (r / K), lt_min one_pos (by positivity),
    fun A hA hAs hAα hAβ hAb v hv ρ hρ hsize heq => ?_⟩
  have hγs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hγre : ∀ t x, ((v t).1 x).re = 0 := fun t x => (hv.2.2.1 t x).1
  obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hγs hv.2.1).1 hv.2.2.2
  obtain ⟨u, g, hu, hug, hg, hud, hlim, hflow⟩ := exists_homotopy_isFlowLine_of_section H ha
    (isConnection_gaugeTransform e' hg₀ hc.1) hA hAs hAα hAβ hv heq
  refine (kernelLine_temporal_iff H (fun t => (hA t).add fun i =>
      ⟨contMDiff_slice (F := fun s => (v s).2 i) (hv.2.1 i) t, fun x => (hv.2.2.1 t x).2 i⟩)
    hγre hu hug (isFamilyBounded_temporalGauge hv hu hud) hud).2 ?_
  rw [← gaugeTransform_mul e' hg₀ hg] at hflow
  refine ((hindex _ (mul_mem_gaugeGroup hg₀ hg) _ hflow).2 ?_).2
  rw [← hsame (d'.rep c) hc g₀ hg₀ _ (mul_mem_gaugeGroup hg₀ hg) fun i x => ?_]
  · exact hone
  have hend := hflow.2.2.2.2
  have hlimA := tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hAβ i x
  have hlimB := tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hend i x
  refine le_of_tendsto (hlimA.sub hlimB).norm (Eventually.of_forall fun t => ?_)
  have hb : ‖(v t).2 i x‖ ≤ ρ := ((hsize t x).2 i).2
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hb
  have h := hnear _ u ρ hγs hu hγre hug hud hlim
    (fun j y => tendsto_deriv_of_temporalGauge hγs hγre hδ' (fun n => (hvb n).1) hud hlim j y)
    (fun s y => (hsize s y).1) (fun j s y => ((hsize s y).2 j).1) (H.frame t) (A t + (v t).2) t i x
    fun j => hΛ t i j x
  have hρ1 : ρ ≤ 1 := hρ.trans (min_le_left _ _)
  have hAv : ‖(A t + (v t).2) i x‖ ≤ |Ha| + 1 :=
    (norm_add_le _ _).trans (add_le_add ((hAb t i x).trans (le_abs_self Ha)) (hb.trans hρ1))
  have hρr : ρ * K ≤ r := (le_div_iff₀ (by positivity)).1 (hρ.trans (min_le_right _ _))
  calc ‖A t i x - gaugeTransform (H.frame t) (u t) (A t + (v t).2) i x‖
      = ‖gaugeTransform (H.frame t) (u t) (A t + (v t).2) i x - (A t + (v t).2) i x +
          (v t).2 i x‖ := by
        rw [norm_sub_rev]
        congr 1
        simp only [Pi.add_apply]
        abel
    _ ≤ C * ρ * (1 + ‖(A t + (v t).2) i x‖) + ρ := (norm_add_le _ _).trans (add_le_add h hb)
    _ ≤ C * ρ * (2 + |Ha|) + ρ := by
        have h' := mul_le_mul_of_nonneg_left hAv (mul_nonneg hC hρ0)
        linarith
    _ ≤ r := le_trans (le_of_eq (by rw [hK]; ring)) hρr

end FarTopology.InstantonClosed

end
