/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.GermCongr

/-!
# The static part of a family which moves in one fibre chart

A family of band germs in a fibred manifold moves only over a disc of a chart of the base if
every parameter of a core is stationary or has its core point over the disc at all times.
Outside the disc such a family does not move at all: what holds there at the time `0` holds at
all times.

## Main results

* `Skein.Fibred.eventually_stationary_of_local`: a parameter whose core point is not over the
  disc at some time is stationary, with all parameters near it;
* `Skein.Fibred.isRegularGermOver_compl_of_local`: a family of band germs which moves only over
  a disc and is regular at the time `0` is regular over the complement of the disc at all times.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- In a family of band germs which moves only over a disc, a parameter whose core point is not
over the disc at some time is stationary, and so are all parameters near it. -/
theorem eventually_stationary_of_local [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG0 : IsBandGerm I (G 0)) {r : ℝ}
    (hloc : ∀ i s, (∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s, t) = G 0 i (s, t)) ∨
      ∀ u, p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 r)
    {v : ℝ} {i : Fin n} {s : ℝ} (hs : p (G v i (s, 0)) ∉ e.symm '' Metric.closedBall 0 r) :
    ∀ᶠ s' in 𝓝 s, ∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s', t) = G 0 i (s', t) := by
  have hclosed : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 r)).isClosed
  have hstat : ∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s, t) = G 0 i (s, t) :=
    (hloc i s).resolve_right fun h => hs (h v)
  have hs0 : p (G 0 i (s, 0)) ∉ e.symm '' Metric.closedBall 0 r := by
    rw [← (hstat v).self_of_nhds]
    exact hs
  have hcont : Continuous fun s' : ℝ => p (G 0 i (s', 0)) :=
    hp.continuous_comp ((hG0.1 i).continuous.comp (by fun_prop)) fun s' => hG0.2.2.2.2 i s'
  filter_upwards [hcont.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hs0)] with s' hs'
  exact (hloc i s').resolve_right fun h => hs' (h 0)

/-- **A family which moves only over a disc is regular outside it, if it is regular
at one time.**  Let `G u` be band germs for all times `u` such that every parameter of a core is
stationary (as a germ along the core) or has its core point over the closed disc of radius `r`
of the base chart at all times.  If `G 0` is regular, every `G u` is regular over the complement
of the disc. -/
theorem isRegularGermOver_compl_of_local [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hGb : ∀ u, IsBandGerm I (G u)) {r : ℝ}
    (hloc : ∀ i s, (∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s, t) = G 0 i (s, t)) ∨
      ∀ u, p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 r)
    (h0 : IsRegularGerm o p (G 0)) (u : ℝ) :
    IsRegularGermOver o p (G u) (e.symm '' Metric.closedBall 0 r)ᶜ := by
  have hreg : IsRegularGermOver o p (G 0) (e.symm '' Metric.closedBall 0 r)ᶜ :=
    ⟨h0.2.1.mono (Set.subset_univ _), fun e' ψ' hψ' i s _ hsrc => h0.2.2 e' ψ' hψ' i s hsrc⟩
  -- the parameters outside the disc are stationary, with the parameters near them
  exact hreg.congr_of_eventually fun i s hs =>
    (eventually_stationary_of_local hp hψ (hGb 0) hloc hs).mono fun s' hs' => hs' u

end Skein.Fibred
