import Canon.NormalSurfaces.BallJoins.Proofs.BallUnion
import Canon.Published3.Manifold3.BallUnion

/-!
# Disjoint unions of balls in a closed 3-manifold

The proofs about crushing use finite unions of disjoint balls, each with a homeomorphism to the
standard ball. In a closed 3-manifold these are the official disjoint unions of balls: by invariance
of domain the open balls are open.
-/

open BallCut Metric Set Topology

namespace Published3.Links.BallUnion

/-- **Disjoint unions of balls** in a closed 3-manifold are the official ones. -/
theorem isBallUnion_iff {M : Type*} [TopologicalSpace M] (hM : TopManifold.IsClosedManifold 3 M)
    {S : Set M} : NormalSurfaces.IsBallUnion S ↔ IsDisjointUnionOfBalls 3 S := by
  constructor
  · rintro ⟨ι, _, B, hd, hB, rfl⟩
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    choose T a ha using hB
    have hr (i) : range (fun y => ((a i).symm y : M)) = B i := by
      rw [range_comp' Subtype.val, (a i).symm.surjective.range_eq, image_univ,
        Subtype.range_coe]
    have hin (i) : (fun y => ((a i).symm y : M)) '' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1} =
        interior (B i) := by
      rw [← self_sdiff_frontier, ← NormalSurfaces.inter_eq_frontier_of_isBallPair hM ⟨a i, ha i⟩,
        sdiff_self_inter]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨((a i).symm y).2, fun h => hy.ne (by simpa using (ha i _).1 h)⟩
      · rintro ⟨hx, hT⟩
        exact ⟨a i ⟨x, hx⟩, (mem_closedBall_zero_iff.1 (a i ⟨x, hx⟩).2).lt_of_ne
          fun h => hT ((ha i ⟨x, hx⟩).2 h), by simp⟩
    refine ⟨k, fun i y => (a (e.symm i)).symm y,
      fun i => ⟨.comp .subtypeVal (a _).symm.isEmbedding, hin _ ▸ isOpen_interior⟩,
      fun i j hij => ?_, ?_⟩
    · simpa only [hr] using hd (e.symm.injective.ne hij)
    · simpa only [hr] using e.symm.surjective.iUnion_comp B
  · rintro ⟨k, f, hf, hd, rfl⟩
    refine ⟨Fin k, inferInstance, fun i => range (f i), hd, fun i =>
      ⟨f i '' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1}, (hf i).1.toHomeomorph.symm,
        fun x => ?_⟩, rfl⟩
    obtain ⟨y, rfl⟩ := (hf i).1.toHomeomorph.surjective x
    rw [Homeomorph.symm_apply_apply]
    exact (hf i).1.injective.mem_set_image

end Published3.Links.BallUnion
