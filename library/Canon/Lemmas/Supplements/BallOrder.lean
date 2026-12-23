/-
An order of small balls that cover an open manifold in which each ball meets a later one.
-/
import Canon.Lemmas.Supplements.LaterNeighbour
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.ShrinkingLemma

/-!
# Balls in an open manifold

A manifold without compact components is covered by balls, finitely many near each point, which can
be numbered so that each contains a point of a ball with a larger number.  These points lie on none
of the spheres that bound the balls.

## Main results

* `Supplements.exists_ballOrder`: the balls and the points.
-/

open scoped Manifold ContDiff Topology
open Set Metric Topology

namespace Supplements

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Balls in an open manifold.**  A manifold in which no set but the empty one is compact and open
is covered by balls `φ a '' ball 0 1`, within the sets of a given open cover and finitely many near
each point, with numbers `ν a`, so that each contains a point `q a` of a ball with a larger number,
and these points lie on none of the spheres. -/
theorem exists_ballOrder (L : V ≃L[ℝ] E) (hK : ∀ K : Set M, IsCompact K → IsOpen K → K = ∅)
    {κ : Type*} {O : κ → Set M} (hO : ∀ k, IsOpen (O k)) (hcov : ∀ x, ∃ k, x ∈ O k) :
    ∃ (α : Type u) (ν : α → ℕ) (k : α → κ) (φ : α → V → M) (q : α → M), Function.Injective ν ∧
      (∀ a, IsOpenEmbedding (φ a) ∧ ContMDiff 𝓘(ℝ, V) I ∞ (φ a) ∧ range (φ a) ⊆ O (k a)) ∧
      LocallyFinite (fun a => φ a '' ball 0 1) ∧ (∀ x, ∃ a, x ∈ φ a '' ball 0 1) ∧
      (∀ a, q a ∈ φ a '' ball 0 1 ∧ ∃ b, ν a < ν b ∧ q a ∈ φ b '' ball 0 1) ∧
      ∀ a b, q a ∉ φ b '' sphere 0 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have := L.symm.toLinearEquiv.finiteDimensional
  have := FiniteDimensional.proper_real V
  choose c hc using hcov
  have hφ : ∀ x : M, ∃ φ : V → M, IsOpenEmbedding φ ∧ ContMDiff 𝓘(ℝ, V) I ∞ φ ∧ φ 0 = x ∧
      range φ ⊆ O (c x) := fun x => by
    obtain ⟨e, h1, h2, h3, h4, -, h5, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) ((hO _).mem_nhds (hc x))
    refine ⟨e.symm, e.symm.isOpenEmbedding h4, h5, by rw [← h2, e.left_inv h1], ?_⟩
    rintro _ ⟨u, rfl⟩
    exact h3 (e.map_target (h4 ▸ mem_univ u))
  choose φ hφ hφs hφ0 hφO using hφ
  obtain ⟨α, x, ρ, hρ, hcov, hfin⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis
    (p := fun _ ρ => 0 < ρ) (B := fun x ρ => φ x '' ball 0 ρ) fun x => by
      have h := (nhds_basis_ball (x := (0 : V))).map (φ x)
      rwa [(hφ x).map_nhds_eq, hφ0] at h
  -- smaller sets that still cover
  obtain ⟨v, hvcov, hvo, hvc⟩ := exists_iUnion_eq_closure_subset
    (fun a => (hφ (x a)).isOpenMap _ isOpen_ball) hfin.point_finite hcov
  have hvK : ∀ a, IsCompact (closure (v a)) := fun a =>
    ((isCompact_closedBall (0 : V) (ρ a)).image (hφ (x a)).continuous).of_isClosed_subset
      isClosed_closure ((hvc a).trans (image_mono ball_subset_closedBall))
  have hvfin : LocallyFinite v := hfin.subset fun a => subset_closure.trans (hvc a)
  let A := {a : α // (v a).Nonempty}
  have hAfin : LocallyFinite fun a : A => v a := hvfin.comp_injective Subtype.coe_injective
  have hAcov : ∀ y, ∃ a : A, y ∈ v a := fun y => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hvcov ▸ mem_univ y)
    exact ⟨⟨a, y, ha⟩, ha⟩
  have : Countable A := countable_univ_iff.1 (hAfin.countable_univ fun a => a.2)
  have : Std.Symm fun a b : A => (v a ∩ v b).Nonempty := ⟨fun a b h => by rwa [inter_comm]⟩
  obtain ⟨ν, hν, hnext⟩ := exists_later_neighbour (r := fun a b : A => (v a ∩ v b).Nonempty)
    (fun a => (hAfin.finite_nonempty_inter_compact (hvK a)).subset fun b hb =>
      hb.mono fun y hy => ⟨hy.2, subset_closure hy.1⟩)
    fun C hC hne => by
      by_contra! h
      have hu : ⋃ a ∈ C, v a = (⋃ b ∈ Cᶜ, v b)ᶜ := by
        ext y
        simp only [mem_iUnion, mem_compl_iff, exists_prop, not_exists, not_and]
        refine ⟨fun ⟨a, ha, hy⟩ b hb hy' => (h a ha b hb).le ⟨hy, hy'⟩, fun h' => ?_⟩
        obtain ⟨a, ha⟩ := hAcov y
        exact ⟨a, by_contra fun h1 => h' a h1 ha, ha⟩
      obtain ⟨a, ha⟩ := hne
      obtain ⟨y, hy⟩ := a.2
      have hopen : ∀ D : Set A, IsOpen (⋃ a ∈ D, v a) := fun D =>
        isOpen_biUnion fun a _ => hvo a
      have h0 := hK (⋃ a ∈ C, v a) ((hC.isCompact_biUnion fun a _ => hvK a).of_isClosed_subset
        (hu ▸ (hopen Cᶜ).isClosed_compl) (iUnion₂_mono fun a _ => subset_closure)) (hopen C)
      exact (h0 ▸ mem_iUnion₂.2 ⟨a, ha, hy⟩ : y ∈ (∅ : Set M))
  choose p hp hνp using hnext
  choose q hq using hp
  -- radii for which the points lie on none of the spheres
  have hr : ∀ a : A, ∃ r : ℝ, 0 < r ∧ r < ρ a ∧ v a ⊆ φ (x a) '' ball 0 r ∧
      ∀ b u, φ (x a) u = q b → ‖u‖ ≠ r := fun a => by
    obtain ⟨s, hs, hvs⟩ := exists_pos_lt_subset_ball (hρ a)
      (isClosed_closure.preimage (hφ (x a)).continuous) fun u hu => by
        obtain ⟨w, hw, h⟩ := hvc a hu
        exact (hφ (x a)).injective h ▸ hw
    obtain ⟨r, hr, hr1, hr2⟩ := ((((countable_range q).preimage_of_injOn
      (hφ (x a)).injective.injOn).image norm).dense_compl ℝ).exists_between hs.2
    refine ⟨r, hs.1.trans hr1, hr2, fun y hy => ?_, fun b u hu h => hr ⟨u, ⟨b, hu.symm⟩, h⟩⟩
    obtain ⟨u, -, rfl⟩ := hvc a (subset_closure hy)
    exact ⟨u, ball_subset_ball hr1.le (hvs (subset_closure hy)), rfl⟩
  choose r hr0 hrρ hvr hqr using hr
  have hball : ∀ (a : A) u, r a • u ∈ ball (0 : V) (r a) ↔ u ∈ ball 0 1 := fun a u => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr0 a).le,
      mul_lt_iff_lt_one_right (hr0 a)]
  have himage : ∀ a : A, φ (x a) '' ball 0 (r a) ⊆ (fun u => φ (x a) (r a • u)) '' ball 0 1 := by
    rintro a _ ⟨u, hu, rfl⟩
    have h1 := smul_inv_smul₀ (hr0 a).ne' u
    exact ⟨(r a)⁻¹ • u, (hball a _).1 (h1.symm ▸ hu), congrArg (φ (x a)) h1⟩
  refine ⟨A, ν, fun a => c (x a), fun a u => φ (x a) (r a • u), q, hν, fun a => ⟨?_, ?_, ?_⟩,
    (hfin.comp_injective Subtype.coe_injective).subset ?_, fun y => ?_,
    fun a => ⟨himage a (hvr a (hq a).1), p a, hνp a, himage _ (hvr _ (hq a).2)⟩, ?_⟩
  · exact (hφ (x a)).comp (Homeomorph.smulOfNeZero (r a) (hr0 a).ne').isOpenEmbedding
  · exact (hφs (x a)).comp (contDiff_const_smul (r a)).contMDiff
  · exact (range_comp_subset_range _ _).trans (hφO (x a))
  · rintro a _ ⟨u, hu, rfl⟩
    exact ⟨_, ball_subset_ball (hrρ a).le ((hball a u).2 hu), rfl⟩
  · obtain ⟨a, ha⟩ := hAcov y
    exact ⟨a, himage a (hvr a ha)⟩
  · rintro a b ⟨u, hu, h⟩
    refine hqr b a _ h ?_
    rw [norm_smul, Real.norm_of_nonneg (hr0 b).le, mem_sphere_zero_iff_norm.1 hu, mul_one]

end Supplements
