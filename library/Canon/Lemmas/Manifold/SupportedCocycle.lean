/-
Values of cocycles with support in the interior on chains which represent the orientation.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycle

/-!
# Values of supported cocycles

Let `K` be a compact set of interior points of an oriented manifold.  Two chains whose boundaries
miss `K` and which represent the orientation at every point of `K` differ, up to a boundary, by a
chain which misses `K`, so every cocycle which vanishes off `K` has the same value on both.

## Main result

* `Manifold.linearCombination_eq_of_forall_isLocalCycleAt`.
-/

open Module AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]

/-- A cocycle supported in a compact set `K` of interior points has the same value on all chains
with boundary off `K` which represent the orientation at the points of `K`. -/
theorem linearCombination_eq_of_forall_isLocalCycleAt {o : Orientation I M} {n : ℕ}
    (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K) (hKi : ∀ x ∈ K, I.IsInteriorPoint x)
    {z z' : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1))
    (hz' : singularChainBoundary M n z' ∈ singularChainsIn M Kᶜ (n - 1))
    (h : ∀ x ∈ K, IsLocalCycleAt o z x) (h' : ∀ x ∈ K, IsLocalCycleAt o z' x)
    {Φ : singularCochain M A n} (hΦ : singularCoboundary R M A n Φ = 0)
    (hΦK : IsVanishingOn Φ Kᶜ) :
    Finsupp.linearCombination ℤ Φ z = Finsupp.linearCombination ℤ Φ z' := by
  have hloc : ∀ x ∈ K, HomologousRel {x}ᶜ (z' - z) 0 := fun x hx => by
    obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hn (hKi x hx) (h x hx) (h' x hx)
    exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  obtain ⟨e, u, hu, he⟩ := (isLocallyDetected_of_isInteriorPoint hn hK hKi).2 (z' - z)
    (by rw [map_sub]; exact Submodule.sub_mem _ hz' hz) hloc
  have h1 : Finsupp.linearCombination ℤ Φ (singularChainBoundary M (n + 1) e) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := R), hΦ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  rw [he, map_sub, map_sub, map_zero, map_sub, hΦK.linearCombination_eq_zero hu, sub_zero,
    zero_sub, neg_eq_zero, sub_eq_zero] at h1
  exact h1.symm

end Manifold

end
