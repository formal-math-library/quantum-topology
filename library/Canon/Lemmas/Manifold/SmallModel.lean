/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Manifold.FundamentalCycle

/-!
# Manifolds with the same charts in different universes

Let a homeomorphism `e : M ≃ₜ N` of manifolds, which may live in different universes, carry the
preferred chart at `e x` to the one at `x`, as it does when the charts of `M` are pulled back
along `e`.  Then `e` and its inverse have the identity as differential in these charts,
orientations pull back along `e`, and fundamental cycles correspond.  A compact manifold of any
universe so has a model in the lowest universe.

## Main results

* `Manifold.hasMFDerivAt_of_chartAt_eq`, `Manifold.contMDiff_of_chartAt_eq`,
  `Manifold.preservesAt_of_chartAt_eq`: the map itself; by `Manifold.chartAt_eq_symm` they apply to
  the inverse too.
* `Manifold.exists_orientation_comp`: the orientation pulled back.
* `Manifold.isFundamentalCycle_transfer_iff`: fundamental cycles correspond.
-/

open Set Filter Module AlgebraicTopology CategoryTheory Opposite
open scoped Manifold Topology Simplicial

noncomputable section

universe u v

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace H N] (e : M ≃ₜ N)

variable (hchart : ∀ x, chartAt H x = e.toOpenPartialHomeomorph.trans (chartAt H (e x)))
include hchart

theorem extChartAt_apply_of_chartAt_eq (x y : M) :
    extChartAt I x y = extChartAt I (e x) (e y) := by
  simp [extChartAt, hchart x]

theorem extChartAt_symm_apply_of_chartAt_eq (x : M) (q : E) :
    (extChartAt I x).symm q = e.symm ((extChartAt I (e x)).symm q) := by
  simp [extChartAt, hchart x]

theorem extChartAt_target_of_chartAt_eq (x : M) :
    (extChartAt I x).target = (extChartAt I (e x)).target := by
  simp [extChartAt, hchart x]

theorem isInteriorPoint_iff_of_chartAt_eq (x : M) :
    I.IsInteriorPoint x ↔ I.IsInteriorPoint (e x) := by
  rw [I.isInteriorPoint_iff, I.isInteriorPoint_iff, extChartAt_apply_of_chartAt_eq e hchart,
    extChartAt_target_of_chartAt_eq e hchart]

theorem boundary_eq_of_chartAt_eq : I.boundary M = e ⁻¹' I.boundary N := by
  rw [← I.compl_interior, ← I.compl_interior]
  ext x
  exact not_congr (isInteriorPoint_iff_of_chartAt_eq e hchart x)

/-- A homeomorphism that carries charts to charts has the identity as differential in them. -/
theorem hasMFDerivAt_of_chartAt_eq (x : M) :
    HasMFDerivAt I I e x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨e.continuous.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [extChartAt_target_mem_nhdsWithin x] with q hq
    rw [extChartAt_target_of_chartAt_eq e hchart] at hq
    simp only [writtenInExtChartAt, Function.comp_apply,
      extChartAt_symm_apply_of_chartAt_eq e hchart, e.apply_symm_apply,
      (extChartAt I (e x)).right_inv hq, id_eq]
  · simp only [writtenInExtChartAt, Function.comp_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x), id_eq]
    exact (extChartAt_apply_of_chartAt_eq e hchart x x).symm

/-- The inverse of a homeomorphism that carries charts to charts carries them back. -/
theorem chartAt_eq_symm (y : N) :
    chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y)) := by
  ext <;> simp [hchart]

/-- A homeomorphism that carries charts to charts is smooth. -/
theorem contMDiff_of_chartAt_eq {n : WithTop ℕ∞} : ContMDiff I I n e := by
  intro x
  refine contMDiffAt_iff.2 ⟨e.continuous.continuousAt,
    contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [extChartAt_target_mem_nhdsWithin x] with q hq
    rw [extChartAt_target_of_chartAt_eq e hchart] at hq
    simp only [Function.comp_apply, extChartAt_symm_apply_of_chartAt_eq e hchart,
      e.apply_symm_apply, (extChartAt I (e x)).right_inv hq, id_eq]
  · simp only [Function.comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x), id_eq]
    exact (extChartAt_apply_of_chartAt_eq e hchart x x).symm

/-- A homeomorphism that carries charts to charts and the one orientation to the other preserves
orientation. -/
theorem preservesAt_of_chartAt_eq [IsManifold I 1 M] [IsManifold I 1 N] {o : Orientation I M}
    {o' : Orientation I N} {x : M}
    (ho : (o.toFun x : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o'.toFun (e x)) :
    o.PreservesAt o' e x := by
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [(hasMFDerivAt_of_chartAt_eq e hchart x).mfderiv]
    rfl
  · have h : ∀ z : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
        _root_.Orientation.reindex ℝ E (finCongr rfl)
          (_root_.Orientation.map _ (LinearEquiv.refl ℝ E) z) = z := fun z => by
      simp only [finCongr_refl, _root_.Orientation.reindex_refl, _root_.Orientation.map_refl]
      rfl
    exact (h (o.toFun x)).trans ho

/-- Orientations pull back along a homeomorphism that carries charts to charts. -/
theorem exists_orientation_comp [IsManifold I 1 M] [IsManifold I 1 N] (o : Orientation I N) :
    ∃ o' : Orientation I M,
      ∀ x, (o'.toFun x : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun (e x) := by
  refine ⟨⟨fun x => o.toFun (e x), fun x₀ => ?_⟩, fun x => rfl⟩
  filter_upwards [e.continuous.continuousAt.eventually (o.locally_const (e x₀))] with x hx
  obtain ⟨A, hA, hAo⟩ := hx
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have h : extChartAt I (e x₀) ∘ (extChartAt I (e x)).symm =
      extChartAt I x₀ ∘ (extChartAt I x).symm := funext fun q => by
    simp only [Function.comp_apply, extChartAt_apply_of_chartAt_eq e hchart,
      extChartAt_symm_apply_of_chartAt_eq e hchart, e.apply_symm_apply]
  rw [tangentCoordChange_def, tangentCoordChange_def, h, extChartAt_apply_of_chartAt_eq e hchart]

omit hchart in
/-- A chain corresponds to one carried by a set when it is carried by the preimage. -/
theorem singularChainEquivOfHomeomorph_mem_iff {n : ℕ} (z : singularChain M n) (S : Set N) :
    singularChainEquivOfHomeomorph e n z ∈ singularChainsIn N S n ↔
      z ∈ singularChainsIn M (e ⁻¹' S) n := by
  have hsupp : ∀ σ, simplexEquivOfHomeomorph e n σ ∈
      (singularChainEquivOfHomeomorph e n z).support ↔ σ ∈ z.support := fun σ => by
    simp [singularChainEquivOfHomeomorph, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply]
  rw [mem_singularChainsIn_iff, mem_singularChainsIn_iff]
  exact (simplexEquivOfHomeomorph e n).forall_congr_right.symm.trans
    (forall_congr' fun σ => imp_congr (hsupp σ) Iff.rfl)

/-- Fundamental cycles correspond under a homeomorphism that carries charts to charts and the one
orientation to the other. -/
theorem isFundamentalCycle_transfer_iff [IsManifold I 1 M] [IsManifold I 1 N]
    {o : Orientation I M} {o' : Orientation I N}
    (ho : ∀ x, (o.toFun x : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o'.toFun (e x))
    {n : ℕ} (z : singularChain M n) :
    IsFundamentalCycle o' (singularChainEquivOfHomeomorph e n z) ↔ IsFundamentalCycle o z := by
  have hbd : singularChainBoundary N n (singularChainEquivOfHomeomorph e n z) ∈
      singularChainsIn N (I.boundary N) (n - 1) ↔
        singularChainBoundary M n z ∈ singularChainsIn M (I.boundary M) (n - 1) := by
    rw [singularChainBoundary_singularChainEquivOfHomeomorph,
      singularChainEquivOfHomeomorph_mem_iff, boundary_eq_of_chartAt_eq e hchart]
  have hsingle : ∀ {k : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) (c : ℤ),
      singularChainEquivOfHomeomorph e k (Finsupp.single τ c) =
        Finsupp.single (simplexEquivOfHomeomorph e k τ) c := fun τ c => by
    simp [singularChainEquivOfHomeomorph]
  have hmem : ∀ (x : M) (u : singularChain M n),
      singularChainEquivOfHomeomorph e n u ∈ singularChainsIn N {e x}ᶜ n ↔
        u ∈ singularChainsIn M {x}ᶜ n := fun x u => by
    rw [singularChainEquivOfHomeomorph_mem_iff, preimage_compl,
      show e ⁻¹' {e x} = {x} from Set.ext fun y => e.injective.eq_iff]
  refine and_congr_right fun _ => and_congr hbd ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ :=
      h (e x) ((isInteriorPoint_iff_of_chartAt_eq e hchart x).1 hx)
    refine ⟨a, b, t₀, (simplexEquivOfHomeomorph e n).symm τ,
      (singularChainEquivOfHomeomorph e (n + 1)).symm w,
      (singularChainEquivOfHomeomorph e n).symm u, c, hb, ?_, ht₀, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (ho x).symm ▸ hor
    · exact hp.trans (extChartAt_apply_of_chartAt_eq e hchart x x).symm
    · exact (extChartAt_target_of_chartAt_eq (I := I) e hchart x).symm ▸ (hτ t).1
    · exact (congrArg e.symm (hτ t).2).trans
        (extChartAt_symm_apply_of_chartAt_eq (I := I) e hchart x _).symm
    · exact (hmem x _).1 (by rwa [LinearEquiv.apply_symm_apply])
    · apply (singularChainEquivOfHomeomorph e n).injective
      have h1 := singularChainBoundary_singularChainEquivOfHomeomorph e (n + 1)
        ((singularChainEquivOfHomeomorph e (n + 1)).symm w)
      rw [LinearEquiv.apply_symm_apply, hw] at h1
      rw [map_sub, map_sub, hsingle, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact h1.symm
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ :=
      h x ((isInteriorPoint_iff_of_chartAt_eq e hchart x).2 hy)
    refine ⟨a, b, t₀, simplexEquivOfHomeomorph e n τ, singularChainEquivOfHomeomorph e (n + 1) w,
      singularChainEquivOfHomeomorph e n u, c, hb, ?_, ht₀, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact ho x ▸ hor
    · exact hp.trans (extChartAt_apply_of_chartAt_eq e hchart x x)
    · exact extChartAt_target_of_chartAt_eq (I := I) e hchart x ▸ (hτ t).1
    · refine (congrArg e (hτ t).2).trans ?_
      rw [extChartAt_symm_apply_of_chartAt_eq e hchart, e.apply_symm_apply]
    · exact (hmem x u).2 hu
    · rw [singularChainBoundary_singularChainEquivOfHomeomorph, ← hsingle, ← map_sub, ← map_sub]
      exact congrArg _ hw

end Manifold

end
