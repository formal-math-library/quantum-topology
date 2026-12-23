/-
The dynamics of commuting interactions of finite range.
-/
import Canon.Lemmas.LatticeDynamics.InfiniteVolume
import Canon.Lemmas.Quantum.CommutingProjector.Locality
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The dynamics of commuting terms

When the terms of an interaction commute and every finite set meets the nonzero terms of a finite
set only, the evolutions of a local element by the volumes are eventually constant, so they define
a dynamics of the quasi-local algebra, and its averages against a filter are those of a finite
volume.

* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isDynamics`: the dynamics exists.
* `Quantum.Lattice.IsQuasiLocalAlgebra.eventually_filteredEvolution_eq`: its averages.
-/

open Filter Topology LatticeDynamics

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ∀ X : Finset V, VolumeOp d X} (hc : ∀ X Y, Commute (ι X (Φ X)) (ι Y (Φ Y)))
  (hrange : ∀ X : Finset V, ∃ N, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0)
include hι hc hrange

/-- **The dynamics of commuting terms.** Commuting self-adjoint terms of finite range on a
countable lattice have a dynamics. -/
theorem exists_isDynamics [Countable V] (hsa : ∀ X, IsSelfAdjoint (Φ X)) :
    ∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ := by
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset V))
  set H : ℕ → A := fun n => ι (Λ n) (volumeHamiltonian Φ (Λ n))
  have hH : ∀ n, IsSelfAdjoint (H n) := fun n => by
    simp only [H, hι.apply_volumeHamiltonian]
    exact Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
      fun X _ => (hsa X).map (ι X)
  set U : ℕ → ℝ → ℝ → A := fun n s t => expPropagator (H n) (t - s) with hU
  have hconj : ∀ n (s t : ℝ) a, star (U n s t) * a * U n s t = heisenberg (H n) (t - s) a :=
    fun n s t a => (heisenberg_eq_conj (hH n) _ a).symm
  -- on a local element the evolutions are eventually those of one volume
  have hev : ∀ (X : Finset V) (a : VolumeOp d X), ∃ N : Finset V, ∀ᶠ n in atTop, ∀ t,
      heisenberg (H n) t (ι X a) = heisenberg (ι N (volumeHamiltonian Φ N)) t (ι X a) := by
    intro X a
    obtain ⟨N, hN⟩ := hrange X
    exact ⟨N, (hΛ.eventually (eventually_ge_atTop N)).mono fun n hn t =>
      hι.heisenberg_volumeHamiltonian_eq hc hN hn a t⟩
  obtain ⟨α, hlim, hα0, hαm, hαc⟩ := exists_limit_automorphisms (S := Set.univ) (U := U)
    (fun n s _ t _ => expPropagator_mem_unitary (hH n) _) (fun n s _ => by simp [hU])
    (fun n r _ s _ t _ => by
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      simp only [hU, expPropagator]
      rw [← NormedSpace.exp_add_of_commute
        ((((Commute.refl (H n)).smul_left _).smul_right _).neg_left.neg_right),
        ← neg_add, ← add_smul, ← mul_add, ← Complex.ofReal_add, sub_add_sub_cancel])
    (fun n => by
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      exact (NormedSpace.exp_continuous.comp (by fun_prop)).continuousOn)
    (D := ⋃ X, Set.range (ι X)) hι.dense (fun a ha => by
      obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 ha
      obtain ⟨N, hN⟩ := hev X a
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
      refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ⟨n₀, fun m hm n hn p _ => ?_⟩
      rw [hconj, hconj, hn₀ m hm, hn₀ n hn, dist_self]
      exact hε)
  have htend : ∀ (s t : ℝ) (a : A),
      Tendsto (fun n => heisenberg (H n) (t - s) a) atTop (𝓝 (α s t a)) := fun s t a =>
    ((hlim a).tendsto_at (x := (s, t)) ⟨trivial, trivial⟩).congr fun n => hconj n s t a
  refine ⟨fun t => α 0 t, hι, hsa, fun s t a => ?_, fun a => ?_, fun t X a => ?_⟩
  · have hshift : α s (s + t) a = α 0 t a := tendsto_nhds_unique (htend s (s + t) a)
      ((htend 0 t a).congr fun n => by rw [sub_zero, add_sub_cancel_left])
    rw [hαm s trivial 0 trivial (s + t) trivial a, hshift]
  · exact (hαc a).comp_continuous (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
      fun _ => ⟨trivial, trivial⟩
  · obtain ⟨N, hN⟩ := hrange X
    have h0 : α 0 t (ι X a) = heisenberg (ι N (volumeHamiltonian Φ N)) t (ι X a) :=
      tendsto_nhds_unique (htend 0 t (ι X a)) (tendsto_const_nhds.congr'
        ((hΛ.eventually (eventually_ge_atTop N)).mono fun n hn => by
          rw [sub_zero]; exact (hι.heisenberg_volumeHamiltonian_eq hc hN hn a t).symm))
    change Tendsto _ atTop (𝓝 (α 0 t (ι X a)))
    rw [h0]
    exact hι.tendsto_heisenberg_volumeHamiltonian hc hN a t

/-- The average of the dynamics against a filter, on a local element, is that of a large
volume. -/
theorem eventually_filteredEvolution_eq {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
    (W : ℝ → ℝ) (X : Finset V) (a : VolumeOp d X) :
    ∀ᶠ Λ in atTop, filteredEvolution τ W (ι X a) =
      smearedEvolution W (ι Λ (volumeHamiltonian Φ Λ)) (ι X a) := by
  obtain ⟨N, hN⟩ := hrange X
  refine (eventually_ge_atTop N).mono fun Λ hΛ => ?_
  have hval : ∀ t, τ t (ι X a) = heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t (ι X a) := fun t =>
    (tendsto_nhds_unique (hτ.tendsto t X a)
      (hι.tendsto_heisenberg_volumeHamiltonian hc hN a t)).trans
      (hι.heisenberg_volumeHamiltonian_eq hc hN hΛ a t).symm
  simp only [filteredEvolution, smearedEvolution, hval, Complex.coe_smul]

end Quantum.Lattice.IsQuasiLocalAlgebra
