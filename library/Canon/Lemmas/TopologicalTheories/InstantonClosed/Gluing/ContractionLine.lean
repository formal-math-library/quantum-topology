/-
The line of kernel of limits in the moduli space of a contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionCompactness

/-!
# The line of kernel of limits

Where the solutions along a contraction with one line of kernel in the parameter and the path are
those whose index, the difference of two potentials plus eight times the drop of the functional, is
a given number, limits of points of the moduli space with uniformly converging values have one
line of kernel: the ends converge uniformly, so the drops are eventually those of the limit.

## Main results

* `FarTopology.InstantonClosed.exists_line_of_tendstoUniformly`: the line of a limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  [MeasurableSpace M] [BorelSpace M] {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

/-- **A limit of points of the moduli space has one line of kernel**, where the solutions with one
line are those of index `N`. -/
theorem exists_line_of_tendstoUniformly {f : Form M → ℝ} {N : ℝ}
    (hindex : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) B →
      ((∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e F (contractionGradient H K T c) r B τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e,
            parametrisedLinearization e F (contractionGradient H K T c) r B τ u = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔
        f (d.rep a) - f (d.rep z) + 8 * (perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P π (gaugeTransform e g (d.rep z))) = N))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {L : ℝ → Form M}
    (hL : IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
      (gaugeTransform e g (d.rep z)) L)
    (v : ℕ → parametrisedModuli H K T c F d a z)
    (huni : ∀ j w i, TendstoUniformly
      (fun n (q : ℝ × M) => e.iteratedDeriv w
        (formVelocity^[j] (fun t i x => (v n).1.2 (t, x) i) q.1 i) q.2)
      (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) :
    ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
      parametrisedLinearization e F (contractionGradient H K T c) r L τ₀ v₀ = 0 ∧
      ∀ τ, ∀ u ∈ sections e,
        parametrisedLinearization e F (contractionGradient H K T c) r L τ u = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀ := by
  choose B k hk hsol hker hB using fun n => (v n).2.2
  obtain rfl : B = fun n t i x => (v n).1.2 (t, x) i :=
    funext fun n => funext fun t => funext fun i => funext fun x => (hB n t x i).symm
  obtain ⟨ε, hε, heq⟩ := exists_radius_perturbedChernSimons_eq P π
  have hends : ∀ i, TendstoUniformly (fun n => gaugeTransform e (k n) (d.rep z) i)
      (gaugeTransform e g (d.rep z) i) atTop :=
    tendstoUniformly_end (e := e) (S := Ici 0) (s := fun m : ℕ => (m : ℝ))
      (fun m => mem_Ici.2 m.cast_nonneg) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      (fun n => (hsol n).2.2.2.2) hL.2.2.2.2 fun δ hδ => by
        filter_upwards [eventually_all.2 fun i =>
          Metric.tendstoUniformly_iff.1 (huni 0 [] i) δ hδ] with n hn m i x
        have h := hn i ((m : ℝ), x)
        rw [dist_comm] at h
        exact h
  obtain ⟨n, hn⟩ :=
    (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hends i) ε hε).exists
  refine (hindex r hr g hg L hL).2 ?_
  have h := (hindex _ (v n).2.1 _ (hk n) _ (hsol n)).1 (hker n)
  rwa [heq _ (rep_mem_criticalSet d z) _ (hk n) _ hg fun i x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn i x).le] at h

end FarTopology.InstantonClosed

end
