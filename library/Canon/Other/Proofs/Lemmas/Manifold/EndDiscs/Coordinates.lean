import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Coordinates at the ends of a surface of finite type

A surface that is a closed topological surface without finitely many points has coordinates at its
ends, with disjoint images, which extend to plane charts of the closed surface at the points.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold

namespace Canon

/-- Plane charts with disjoint images, in a given open set around finitely many points of a closed
surface, give coordinates at the ends of the complement. -/
theorem exists_endCoordinates {F S : Type*} [TopologicalSpace F] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S] {V : Finset S}
    (h : F ≃ₜ ((V : Set S)ᶜ : Set S)) {O : Set S} (hO : IsOpen O) (hVO : (V : Set S) ⊆ O) :
    ∃ (c : ↥V → ℂ → S) (q : ↥V → {z : ℂ // z ≠ 0} → F), (∀ v, IsOpenEmbedding (c v)) ∧
      (∀ v, c v 0 = v) ∧ Pairwise (Disjoint on fun v => range (c v)) ∧
      (∀ v, IsEndCoordinate (q v)) ∧ (∀ v, range (c v) ⊆ O) ∧
      ∀ v z, (h (q v z) : S) = c v z := by
  obtain ⟨U, hU, hUd⟩ := V.finite_toSet.t2_separation
  have hchart : ∀ v : ↥V, ∃ c : ℂ → S, IsOpenEmbedding c ∧ c 0 = v ∧ range c ⊆ U v ∩ O :=
      fun v => by
    let e := chartAt (EuclideanSpace ℝ (Fin 2)) (v : S)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (e.isOpen_image_of_subset_source
      (e.open_source.inter ((hU (v : S)).2.inter hO)) inter_subset_left) (e v)
      ⟨v, ⟨mem_chart_source _ _, (hU (v : S)).1, hVO v.2⟩, rfl⟩
    let w : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
    let b := OpenPartialHomeomorph.univBall (e v) r
    have hb : ∀ z, b (w z) ∈ ball (e v) r := fun z => by
      have := b.map_source (x := w z) (by simp [b])
      rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
    have hsrc : ∀ z, b (w z) ∈ e.target := fun z => by
      obtain ⟨y, hy, hyb⟩ := hsub (hb z)
      exact hyb ▸ e.map_source hy.1
    let T := w.toOpenPartialHomeomorph ≫ₕ b ≫ₕ e.symm
    have hT : T.source = univ := by
      ext z
      simp [T, b, hsrc z]
    refine ⟨fun z => e.symm (b (w z)), T.isOpenEmbedding hT, ?_, ?_⟩
    · show e.symm (b (w 0)) = v
      rw [show w 0 = 0 by simp [w], OpenPartialHomeomorph.univBall_apply_zero]
      exact e.left_inv (mem_chart_source _ _)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨y, hy, hyb⟩ := hsub (hb z)
      show e.symm (b (w z)) ∈ U v ∩ O
      rw [← hyb, e.left_inv hy.1]
      exact hy.2
  choose c hc hc0 hcU using hchart
  have hd : Pairwise (Disjoint on fun v => range (c v)) := fun v w hvw =>
    (hUd v.2 w.2 (Subtype.coe_ne_coe.2 hvw)).mono ((hcU v).trans inter_subset_left)
      ((hcU w).trans inter_subset_left)
  have hmem : ∀ v (z : {z : ℂ // z ≠ 0}), c v z ∈ (V : Set S)ᶜ := fun v z hz => by
    let w : ↥V := ⟨c v z, hz⟩
    by_cases hvw : v = w
    · exact z.2 ((hc v).injective ((congrArg Subtype.val hvw).symm.trans (hc0 v).symm))
    · exact disjoint_left.1 (hd hvw) (mem_range_self _) ⟨0, hc0 w⟩
  refine ⟨c, fun v z => h.symm ⟨c v z, hmem v z⟩, hc, hc0, hd, fun v => ⟨?_, fun R => ?_⟩,
    fun v => (hcU v).trans inter_subset_right, fun v z => by simp⟩
  · refine h.symm.isOpenEmbedding.comp ?_
    exact IsOpenEmbedding.of_comp _ V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
      ((hc v).comp isOpen_ne.isOpenEmbedding_subtypeVal)
  · have heq : (fun z : {z : ℂ // z ≠ 0} => h.symm ⟨c v z, hmem v z⟩) ''
        {z | ‖(z : ℂ)‖ ≤ R} =
        h ⁻¹' (Subtype.val ⁻¹' (c v '' closedBall 0 R)) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_closedBall_zero_iff.2 hz, by simp⟩
      · rintro ⟨z, hz, hzx⟩
        have hz0 : z ≠ 0 := fun h0 => (h x).2 (hzx ▸ h0 ▸ (hc0 v).symm ▸ v.2)
        exact ⟨⟨z, hz0⟩, mem_closedBall_zero_iff.1 hz,
          h.injective (Subtype.ext (by simpa using hzx))⟩
    rw [heq]
    exact ((((isCompact_closedBall 0 R).image (hc v).continuous).isClosed.preimage
      continuous_subtype_val).preimage h.continuous)

end Canon
