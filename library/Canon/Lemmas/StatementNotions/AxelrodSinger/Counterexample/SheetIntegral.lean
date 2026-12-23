/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Topology/Covering/Basic.lean
  Copyright (c) 2022 Thomas Browning. Authors: Thomas Browning
-/
/-
Integrals over a finite covering of a compact Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Global.Integral
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic

/-!
# Integrals over the sheets of a covering

A local diffeomorphism of compact manifolds is a finite covering.  If it is a local isometry, the
integral of a function over the preimage of an evenly covered open set is the integral over this
set of the sum over the sheets.

## Main results

* `StatementNotions.AxelrodSinger.exists_sheets`: the sheets over a small open set.
* `StatementNotions.AxelrodSinger.integral_eq_setIntegral_sum_sheets`: the integral.
-/

open Set MeasureTheory Filter Riemannian
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {φ : M → N}

/-- **The sheets of a finite covering.**  Over a small open set around `y` a local diffeomorphism
of compact manifolds is a disjoint union of homeomorphisms, one through each point over `y`. -/
theorem exists_sheets [T2Space M] [CompactSpace M] [T2Space N]
    (hφ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ) {y : N} (hne : (φ ⁻¹' {y}).Nonempty) {V : Set N}
    (hV : IsOpen V) (hy : y ∈ V) :
    Finite (φ ⁻¹' {y}) ∧
    ∃ (W : Set N) (e : φ ⁻¹' {y} → OpenPartialHomeomorph M N), W ⊆ V ∧ IsOpen W ∧ y ∈ W ∧
      (∀ i, (e i).target = W) ∧ (∀ i, EqOn (e i) φ (e i).source) ∧ (∀ i, i.1 ∈ (e i).source) ∧
      Pairwise (Function.onFun Disjoint fun i => (e i).source) ∧
      φ ⁻¹' W = ⋃ i, (e i).source := by
  have hc : IsEvenlyCovered φ y (φ ⁻¹' {y}) :=
    isLocalHomeomorph_iff_isCoveringMap.1 hφ.isLocalHomeomorph y
  have : Nonempty (φ ⁻¹' {y}) := hne.to_subtype
  have hd : DiscreteTopology (φ ⁻¹' {y}) := hc.1
  set t := hc.toTrivialization.restrOpen V hV with ht
  have hyt : y ∈ t.baseSet := ⟨hc.mem_toTrivialization_baseSet, hy⟩
  let slice : φ ⁻¹' {y} → OpenPartialHomeomorph (N × φ ⁻¹' {y}) N := fun i =>
    { toFun := fun p => p.1
      invFun := fun p => (p, i)
      source := t.baseSet ×ˢ {i}
      target := t.baseSet
      open_source := t.open_baseSet.prod (isOpen_discrete _)
      open_target := t.open_baseSet
      map_source' := fun p => And.left
      map_target' := fun p hp => ⟨hp, rfl⟩
      left_inv' := fun p hp => Prod.ext rfl hp.2.symm
      right_inv' := fun p _ => rfl
      continuousOn_toFun := continuousOn_fst
      continuousOn_invFun := by fun_prop }
  have hsrc : ∀ i x, x ∈ (t.toOpenPartialHomeomorph.trans (slice i)).source ↔
      φ x ∈ t.baseSet ∧ (t x).2 = i := fun i x => by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨fun h => ⟨t.mem_source.1 h.1, h.2.2⟩, fun h => ⟨t.mem_source.2 h.1, ?_, h.2⟩⟩
    show (t x).1 ∈ t.baseSet
    rw [t.coe_fst' h.1]
    exact h.1
  refine ⟨((isClosed_singleton.preimage hφ.contMDiff.continuous).isCompact.finite ⟨hd⟩).to_subtype,
    t.baseSet, fun i => t.toOpenPartialHomeomorph.trans (slice i), inter_subset_right,
    t.open_baseSet, hyt, fun i => ?_, fun i x hx => t.coe_fst' ((hsrc i x).1 hx).1, fun i => ?_,
    fun i j hij => disjoint_left.2 fun x hx hx' => hij ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]
    refine inter_eq_left.2 fun p hp => ?_
    show (p, i) ∈ t.target
    rw [t.target_eq]
    exact ⟨hp, mem_univ _⟩
  · refine (hsrc i _).2 ⟨by rw [show φ i.1 = y from i.2]; exact hyt, ?_⟩
    obtain ⟨x, rfl⟩ := i
    exact hc.toTrivialization_apply
  · exact ((hsrc i x).1 hx).2.symm.trans ((hsrc j x).1 hx').2
  · ext x
    simp only [mem_preimage, mem_iUnion, hsrc]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

variable [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  [T2Space M] [CompactSpace M] [CompactSpace N] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N]

/-- **The integral over the sheets.**  The integral of a function that vanishes outside the
preimage of an evenly covered open set is the integral of the sum over the sheets. -/
theorem integral_eq_setIntegral_sum_sheets (hφ : ContMDiff (𝓡 n) (𝓡 n) ∞ φ)
    (hg : ∀ x v w, h.inner (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x v) (mfderiv (𝓡 n) (𝓡 n) φ x w) =
      g.inner x v w) {ι : Type*} [Finite ι] {W : Set N} {e : ι → OpenPartialHomeomorph M N}
    (ht : ∀ i, (e i).target = W) (he : ∀ i, EqOn (e i) φ (e i).source)
    (hd : Pairwise (Function.onFun Disjoint fun i => (e i).source))
    (hc : φ ⁻¹' W = ⋃ i, (e i).source) {f : M → ℝ} (hf : Continuous f)
    (h0 : ∀ x, φ x ∉ W → f x = 0) :
    ∫ x, f x ∂Riemannian.volumeMeasure g =
      ∫ y in W, ∑ᶠ i, f ((e i).symm y) ∂Riemannian.volumeMeasure h := by
  cases nonempty_fintype ι
  have hsm : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e i) (e i).source := fun i =>
    hφ.contMDiffOn.congr (he i)
  have hiso : ∀ i, ∀ x ∈ (e i).source, ∀ v w, h.inner (e i x) (mfderiv (𝓡 n) (𝓡 n) (e i) x v)
      (mfderiv (𝓡 n) (𝓡 n) (e i) x w) = g.inner x v w := fun i x hx v w => by
    rw [((he i).eventuallyEq_of_mem ((e i).open_source.mem_nhds hx)).mfderiv_eq, he i hx]
    exact hg x v w
  have hf' : Integrable f (Riemannian.volumeMeasure g) := Global.integrable_of_continuous g hf
  have hint : ∀ i, IntegrableOn (fun y => f ((e i).symm y)) W (Riemannian.volumeMeasure h) :=
    fun i => by
      have h1 := Global.map_restrict_volumeMeasure (hsm i) (hiso i)
      rw [ht] at h1
      refine Integrable.comp_aemeasurable (f := (e i).symm) (by rw [h1]; exact hf'.restrict) ?_
      rw [← ht i]
      exact (e i).continuousOn_symm.aemeasurable (e i).open_target.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ ⁻¹' W) fun x hx => h0 x hx, hc,
    integral_iUnion_fintype (fun i => (e i).open_source.measurableSet) hd fun i => hf'.restrict]
  simp only [finsum_eq_sum_of_fintype]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Global.setIntegral_target_eq (hsm i) (hiso i) hf, ht]

end StatementNotions.AxelrodSinger

end
