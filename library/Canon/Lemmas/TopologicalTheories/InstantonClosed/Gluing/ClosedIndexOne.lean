/-
Limits of solutions of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.DecayLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# Limits of solutions of index one

The solutions of index one from a class to a class are those whose index, the difference of two
potentials plus eight times the drop of the functional, is one.  Uniformly convergent solutions
have uniformly convergent ends, so the drops at the ends are eventually those of the limit, whose
index is then one as well.

## Main results

* `FarTopology.InstantonClosed.isIndexOneSolution_of_tendstoUniformly`: the limit has index one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {e : OrientedFrame o}

/-- **Gauge transforms of a critical point that are uniformly near have the same value.** -/
theorem exists_radius_perturbedChernSimons_eq (P : PerturbationFamily e) (π : P.Element) :
    ∃ r > 0, ∀ b ∈ criticalSet P π, ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M,
      (∀ i x, ‖gaugeTransform e g b i x - gaugeTransform e h b i x‖ ≤ r) →
        perturbedChernSimons P π (gaugeTransform e g b) =
          perturbedChernSimons P π (gaugeTransform e h b) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  refine ⟨1 / (2 * K + 1), by positivity, fun b hb g hg h hh hd => ?_⟩
  have hzero : ∀ k ∈ gaugeGroup M, ∀ i x, ‖vectorField P π (gaugeTransform e k b) i x‖ ≤ 0 :=
    fun k hk i x => by
      rw [norm_vectorField_gaugeTransform P π hb.1 hk i x, hb.2, Pi.zero_apply, Pi.zero_apply,
        norm_zero]
  have hr : 1 / (2 * K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hlt : |perturbedChernSimons P π (gaugeTransform e g b) -
      perturbedChernSimons P π (gaugeTransform e h b)| < 1 := by
    refine (hK _ _ 0 _ (isConnection_gaugeTransform e hh hb.1) (isConnection_gaugeTransform e hg
      hb.1) le_rfl (by positivity) (hzero h hh) (hzero g hg) hd).trans_lt ?_
    have h2 : K * (1 + 0 + (1 / (2 * K + 1)) ^ 2) ≤ 2 * K := by
      nlinarith [pow_le_one₀ (n := 2) (by positivity) hr]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    exact lt_add_one (2 * K)
  obtain ⟨i, hi⟩ := exists_int_gaugeDegree_eq (e := e) hg
  obtain ⟨j, hj⟩ := exists_int_gaugeDegree_eq (e := e) hh
  rw [perturbedChernSimons_gaugeTransform P π hb.1 hg, perturbedChernSimons_gaugeTransform P π
    hb.1 hh, hi, hj, add_sub_add_left_eq_sub, ← Int.cast_sub, ← Int.cast_abs] at hlt
  have hij : i = j := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hlt))
  rw [perturbedChernSimons_gaugeTransform P π hb.1 hg, perturbedChernSimons_gaugeTransform P π
    hb.1 hh, hi, hj, hij]

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **A limit of solutions of index one has index one**, where the solutions of index one are
those with difference of the potentials plus eight times the drop equal to one. -/
theorem isIndexOneSolution_of_tendstoUniformly (H : Homotopy P π P' π') (d : OrientationData P π)
    (d' : OrientationData P' π') (a : IrreducibleCriticalClass P π)
    (c : IrreducibleCriticalClass P' π') {f f' : Form M → ℝ}
    (hindex : ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        (IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w ↔
          f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1))
    {A : ℕ → ℝ → Form M} {B : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hA : ∀ n, ∃ g ∈ gaugeGroup M,
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n))
    (hB : H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) B)
    (huni : ∀ i, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 i p.2) (fun p => B p.1 i p.2)
      atTop) :
    IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) B := by
  choose k hk hAk using hA
  obtain ⟨r, hr, heq⟩ := exists_radius_perturbedChernSimons_eq P' π'
  have hends : ∀ i, TendstoUniformly (fun n => gaugeTransform e' (k n) (d'.rep c) i)
      (gaugeTransform e' g (d'.rep c) i) atTop :=
    tendstoUniformly_end (e := e) (S := Ici 0) (s := fun m : ℕ => (m : ℝ))
      (fun m => mem_Ici.2 m.cast_nonneg) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      (fun n => (hAk n).1.2.2.2.2) hB.2.2.2.2 fun ε hε => by
        filter_upwards [eventually_all.2 fun i =>
          Metric.tendstoUniformly_iff.1 (huni i) ε hε] with n hn m i x
        rw [dist_comm]
        exact hn i ((m : ℝ), x)
  obtain ⟨n, hn⟩ :=
    (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hends i) r hr).exists
  refine (hindex g hg B hB).2 ?_
  have h := (hindex (k n) (hk n) _ (hAk n).1).1 (hAk n)
  rwa [heq _ (rep_mem_criticalSet d' c) _ (hk n) _ hg fun i x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn i x).le] at h

end FarTopology.InstantonClosed

end
