/-
Images of fundamental cycles under maps that are one to one off a thin set.
-/
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fundamental cycles under maps one to one off a thin set

A map that preserves orientation and is one to one over a dense set of interior points, and
carries the boundary of a fundamental cycle into the boundary, carries the cycle to a fundamental
cycle: at the other points the local class is that of nearby ones.  A smooth image of a closed
manifold of smaller dimension is such a thin set.

## Main results

* `Manifold.IsFundamentalCycle.push_of_dense`: the image is a fundamental cycle.
* `Manifold.mem_closure_compl_range_of_finrank_lt`: smooth images of smaller dimension are thin.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Set Module

noncomputable section

namespace Manifold

section Dense

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map that carries the boundary of a fundamental cycle into the boundary and that preserves
orientation and is one to one over a dense set of interior points carries the cycle to a
fundamental cycle. -/
theorem IsFundamentalCycle.push_of_dense {o : Orientation I M} {o' : Orientation I' M'} {n : ℕ}
    (hn : finrank ℝ E = n) {z : singularChain M' n} (hz : IsFundamentalCycle o' z) (f : C(M', M))
    (hb : singularChainBoundary M n (singularChainPush n f z) ∈
      singularChainsIn M (I.boundary M) (n - 1))
    {S : Set M} (hS : ∀ y, I.IsInteriorPoint y → y ∈ closure S)
    (hf : ∀ y ∈ S, I.IsInteriorPoint y → ∃ x, f x = y ∧ I'.IsInteriorPoint x ∧
      MDifferentiableAt I' I f x ∧ o'.PreservesAt o f x ∧ ∀ x', f x' = y → x' = x) :
    IsFundamentalCycle o (singularChainPush n f z) := by
  obtain ⟨hn', -, hloc⟩ := isFundamentalCycle_iff.1 hz
  refine isFundamentalCycle_iff.2 ⟨hn, hb, fun y hy => ?_⟩
  set Ω := connectedComponentIn (I.interior M) y with hΩ
  have hΩo : IsOpen Ω := (I.isOpen_interior (n := ∞) (by simp)).connectedComponentIn
  have hyΩ : y ∈ Ω := mem_connectedComponentIn hy
  have hΩi : ∀ p ∈ Ω, I.IsInteriorPoint p := fun p hp =>
    connectedComponentIn_subset (I.interior M) y hp
  obtain ⟨p, hpΩ, hpS⟩ := mem_closure_iff.1 (hS y hy) Ω hΩo hyΩ
  obtain ⟨x, rfl, hx, hfd, ho, hfx⟩ := hf p hpS (hΩi p hpΩ)
  refine IsLocalCycleAt.of_isPreconnected hn hΩo isPreconnected_connectedComponentIn hΩi
    (singularChainsIn_mono ?_ _ hb) hpΩ hyΩ
    (IsLocalCycleAt.push hn' f hx (hΩi _ hpΩ) hfd ho hfx (hloc x hx))
  exact fun q hq hqΩ => (I.isInteriorPoint_iff_not_isBoundaryPoint q).1 (hΩi q hqΩ) hq

end Dense

section Thin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [CompactSpace N]

/-- An interior point is a limit of points outside the smooth image of a compact manifold of
smaller dimension. -/
theorem mem_closure_compl_range_of_finrank_lt (hk : k < finrank ℝ E) {g : N → M}
    (hg : ContMDiff (𝓡 k) I ∞ g) {x : M} (hx : I.IsInteriorPoint x) :
    x ∈ closure (range g)ᶜ := by
  rw [closure_compl]
  intro hin
  set φ := extChartAt I x with hφ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun a : N => (extChartAt (𝓡 k) a).source) (fun a => isOpen_extChartAt_source a)
    (fun a _ => mem_iUnion.2 ⟨a, mem_extChartAt_source a⟩)
  let D : t → Set (EuclideanSpace ℝ (Fin k)) := fun a =>
    (extChartAt (𝓡 k) a.1).target ∩ (g ∘ (extChartAt (𝓡 k) a.1).symm) ⁻¹' φ.source
  let F : t → EuclideanSpace ℝ (Fin k) → E := fun a => φ ∘ (g ∘ (extChartAt (𝓡 k) a.1).symm)
  have himg : φ '' (range g ∩ φ.source) ⊆ ⋃ a, F a '' D a := by
    rintro _ ⟨_, ⟨⟨p, rfl⟩, hps⟩, rfl⟩
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    have hl := (extChartAt (𝓡 k) a).left_inv hpa
    refine mem_iUnion.2 ⟨⟨a, ha⟩, extChartAt (𝓡 k) a p,
      ⟨(extChartAt (𝓡 k) a).map_source hpa, ?_⟩, ?_⟩
    · show g ((extChartAt (𝓡 k) a).symm (extChartAt (𝓡 k) a p)) ∈ φ.source
      rwa [hl]
    · show φ (g ((extChartAt (𝓡 k) a).symm (extChartAt (𝓡 k) a p))) = φ (g p)
      rw [hl]
  have hle : ∀ a, dimH (F a '' D a) ≤ (k : ENNReal) := by
    intro a
    have hsm : ContMDiffOn (𝓡 k) I ∞ (g ∘ (extChartAt (𝓡 k) a.1).symm)
        (extChartAt (𝓡 k) a.1).target :=
      hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm a.1)
    have hTo : IsOpen (extChartAt (𝓡 k) a.1).target := isOpen_extChartAt_target a.1
    have hDo : IsOpen (D a) :=
      hsm.continuousOn.isOpen_inter_preimage hTo (isOpen_extChartAt_source x)
    have hF : ContDiffOn ℝ ∞ (F a) (D a) := by
      refine contMDiffOn_iff_contDiffOn.1 ?_
      refine ContMDiffOn.comp (t := φ.source) ?_ (hsm.mono inter_subset_left) fun q hq => hq.2
      rw [hφ, extChartAt_source]
      exact contMDiffOn_extChartAt
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
    · have hat : ContDiffAt ℝ 1 (F a) q :=
        ((hF q hq).contDiffAt (hDo.mem_nhds hq)).of_le (by simp)
      obtain ⟨K, s, hs, hlip⟩ := hat.exists_lipschitzOnWith
      exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hlip⟩
    · calc dimH (D a) ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin k))) := dimH_mono (subset_univ _)
        _ = finrank ℝ (EuclideanSpace ℝ (Fin k)) := Real.dimH_univ_eq_finrank _
        _ = k := by simp
  have htarget : φ.target ∈ 𝓝 (φ x) := by
    have h1 : φ.target ∈ 𝓝[range I] (φ x) := extChartAt_target_mem_nhdsWithin x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at h1
  have hsymm : φ.symm ⁻¹' interior (range g) ∈ 𝓝 (φ x) := by
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    rwa [extChartAt_to_inv]
  have hsub : φ.target ∩ φ.symm ⁻¹' interior (range g) ⊆ φ '' (range g ∩ φ.source) :=
    fun y hy => ⟨φ.symm y, ⟨interior_subset hy.2, φ.map_target hy.1⟩, φ.right_inv hy.1⟩
  have hfin : (finrank ℝ E : ENNReal) ≤ k := by
    rw [← Real.dimH_of_mem_nhds (Filter.inter_mem htarget hsymm)]
    refine (dimH_mono (hsub.trans himg)).trans ?_
    rw [dimH_iUnion]
    exact iSup_le hle
  have : finrank ℝ E ≤ k := by exact_mod_cast hfin
  omega

end Thin

end Manifold
