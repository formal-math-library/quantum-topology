/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.JoinBands

/-!
# Families of band germs which move in one fibre chart

A smooth family of band germs in a fibred manifold is cut into families which move only over a
small disc of the surface (`Skein.Fibred.exists_chain_local_of_isBandGerm`).  This file gives the
notion of such a family, for band germs and for their cores.

## Main definitions

* `Skein.Fibred.IsLocalFamily`: the family of maps of the strip moves only over the disc of
  radius `r` of a chart of the base: every parameter of a core is stationary, as a germ along the
  core, or has its core point over the disc at all times;
* `Skein.Fibred.IsLocalCoreFamily`: the same for a family of systems of curves;
* `Skein.Fibred.IsClosedPicture`: a family of systems of closed plane curves which shows the
  shadows of a family of systems of curves over a disc of a chart of the base.

## Main results

* `Skein.Fibred.IsLocalFamily.isLocalCoreFamily`: the cores of a family moving only over a disc
  move only over this disc;
* `Skein.Fibred.IsGermFamily.isCoreFamily`: the cores of a smooth family of band germs form a
  smooth family of core systems.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F]

/-- The family `G u`, `0 ≤ u ≤ 1`, of maps of the strip **moves only over the disc of radius
`r`** of the chart `e` of the base: every parameter `(i, s)` of a core either is stationary, in
the sense that the maps `t ↦ G u i (s, t)` agree with `t ↦ G 0 i (s, t)` near `t = 0` for all
`u`, or has its core point over the closed disc of radius `r` about the origin of the chart for
all `u`. -/
def IsLocalFamily (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M) : Prop :=
  ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s, t) = G 0 i (s, t)) ∨
    ∀ u ∈ Set.Icc (0 : ℝ) 1, p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 r

/-- The family `C u`, `0 ≤ u ≤ 1`, of systems of curves **moves only over the disc of radius
`r`** of the chart `e` of the base: every parameter `(i, s)` either is stationary or has its
point over the closed disc of radius `r` about the origin of the chart for all `u`. -/
def IsLocalCoreFamily (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (r : ℝ) {n : ℕ} (C : ℝ → Fin n → ℝ → M) : Prop :=
  ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, C u i s = C 0 i s) ∨
    ∀ u ∈ Set.Icc (0 : ℝ) 1, p (C u i s) ∈ e.symm '' Metric.closedBall 0 r

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The cores of a family which moves only over a disc of a chart of the base move only over
this disc. -/
theorem IsLocalFamily.isLocalCoreFamily {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (h : IsLocalFamily p e r G) :
    IsLocalCoreFamily p e r fun u i s => G u i (s, 0) := by
  intro i s
  rcases h i s with h1 | h2
  · exact Or.inl fun u hu => (h1 u hu).self_of_nhds
  · exact Or.inr h2

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A family which moves only over a disc of a chart of the base moves only over every larger
disc. -/
theorem IsLocalFamily.mono {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {r r' : ℝ} {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M} (h : IsLocalFamily p e r G) (hr : r ≤ r') :
    IsLocalFamily p e r' G := fun i s =>
  (h i s).imp_right fun h2 u hu =>
    Set.image_mono (Metric.closedBall_subset_closedBall hr) (h2 u hu)

/-- The cores of a smooth family of band germs form a smooth family of core systems. -/
theorem IsGermFamily.isCoreFamily [IsManifold I ∞ M] {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : IsGermFamily I G) : IsCoreFamily I fun u i s => G u i (s, 0) := by
  refine ⟨fun i => ?_, fun u hu => (hG.2 u hu).isCoreSystem⟩
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  exact (hG.1 i).comp h1.contMDiff

/-- The family `K` of systems of closed plane curves of period `2π` is a **closed picture of
radius `ρ`** of the family `C` of systems of curves of `M`, in the chart `e` of the base: it is
jointly smooth; at every time, at the parameters whose point lies over the closed disc of radius
`ρ` of the chart the curves `K u i` are the shadows of the curves `C u i`, read in the chart and
with the parameter rescaled; and at all other parameters they are outside this disc. -/
structure IsClosedPicture (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} (C : ℝ → Fin n → ℝ → M) (K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    Prop where
  /-- The family is jointly smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 i q.2
  /-- The curves are closed, of period `2π`. -/
  periodic : ∀ u i, Function.Periodic (K u i) (2 * Real.pi)
  /-- Over the closed disc the curves are the shadows. -/
  eq_of_mem : ∀ u i s, p (C u i s) ∈ e.symm '' Metric.closedBall 0 ρ →
    K u i (2 * Real.pi * s) = e (p (C u i s))
  /-- The other parameters are mapped outside the closed disc. -/
  lt_of_notMem : ∀ u i s, p (C u i s) ∉ e.symm '' Metric.closedBall 0 ρ →
    ρ < ‖K u i (2 * Real.pi * s)‖

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A parameter at which a closed picture is in the closed disc has its point over the disc. -/
theorem IsClosedPicture.mem_of_norm_le {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {C : ℝ → Fin n → ℝ → M}
    {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hK : IsClosedPicture p e C K ρ)
    {u : ℝ} {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ ≤ ρ) :
    p (C u i s) ∈ e.symm '' Metric.closedBall 0 ρ := by
  by_contra hcon
  exact absurd (hK.lt_of_notMem u i s hcon) (not_lt.2 h)

end Skein.Fibred
