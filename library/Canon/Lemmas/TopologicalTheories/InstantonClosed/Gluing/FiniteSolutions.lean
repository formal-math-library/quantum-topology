/-
Finitely many solutions of index zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit

/-!
# Finitely many solutions of index zero

When every sequence of solutions of index zero between two classes has a subsequence whose
velocities decay with all derivatives at one exponential rate, as it has when nothing breaks, a
subsequence converges with all derivatives uniformly on the line to a solution between the same
classes.  If each solution is isolated in this topology among such sequences there are finitely
many.

## Main results

* `FarTopology.InstantonClosed.finite_fst_indexZeroSolutions_of_decay`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- A uniform limit of gauge transforms of a connection is a gauge transform of it. -/
theorem exists_gauge_eq_of_tendstoUniformly {B : Form M} (hB : IsConnection B)
    {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) {γ : Form M} (hγ : IsConnection γ)
    (h : ∀ i, TendstoUniformly (fun n => gaugeTransform e' (g n) B i) (γ i) atTop) :
    ∃ k ∈ gaugeGroup M, gaugeTransform e' k B = γ := by
  refine exists_gauge_of_point_eq hB hγ (eq_of_forall_dist_le fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (h i) ε hε).exists
  rw [← GaugeSpace.point_gaugeTransform hB (hg n)]
  exact GaugeSpace.dist_point_le _ _ hε.le fun i x => by
    rw [← dist_eq_norm, dist_comm]; exact (hn i x).le

/-- **Finitely many solutions of index zero.**  Uniform exponential decay along subsequences and
isolation give finitely many solutions from a class to another. -/
theorem finite_fst_indexZeroSolutions_of_decay (a : IrreducibleCriticalClass P π)
    (b : IrreducibleCriticalClass P' π')
    (hdec : ∀ A : ℕ → ℝ → Form M,
      (∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|))
    (hiso : ∀ g ∈ gaugeGroup M, ∀ L,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep b)) L →
      ∀ A : ℕ → ℝ → Form M, (∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b) →
        (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) →
        (∀ j w i, TendstoUniformly
          (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
          (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) →
        ∀ᶠ n in atTop, A n = L) :
    (Prod.fst '' H.indexZeroSolutions d d' a b).Finite := by
  refine not_infinite.1 fun hinf => ?_
  set A : ℕ → ℝ → Form M := fun n => (hinf.natEmbedding _ n).1
  have hA : ∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b := fun n =>
    (hinf.natEmbedding _ n).2
  have hinj : Function.Injective A := Subtype.val_injective.comp (hinf.natEmbedding _).injective
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec A hA
  choose p hp hpA using fun n => hA (φ n)
  have hb := isConnection_rep d' b
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e' (p n).2 (d'.rep b)) (A (φ n)) :=
    fun n => hpA n ▸ (hp n).2.1
  obtain ⟨ψ, L, γ, hψ, hγ, hL, hend, huni⟩ := exists_subseq_isFlowLine_of_decay H
    (isConnection_rep d a) hline hδ hC
  obtain ⟨g, hg, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hb (fun n => (hp (ψ n)).1) hγ hend
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hiso g hg L hL (fun n => A (φ (ψ n))) (fun n => hA _) ⟨δ, hδ, C, fun n => hC (ψ n)⟩ huni)
  exact (hψ N.lt_succ_self).ne (hφ.injective (hinj ((hN N le_rfl).trans (hN _ N.le_succ).symm)))

end FarTopology.InstantonClosed

end
