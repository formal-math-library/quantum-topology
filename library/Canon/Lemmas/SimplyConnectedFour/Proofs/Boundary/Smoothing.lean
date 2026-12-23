/-
A homeomorphism of closed three-manifolds is isotopic to a diffeomorphism.
-/
import Canon.Bordism.Basic
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Port.Topology.Shrinking
import Canon.Lemmas.Topology.AlexanderStar
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# A homeomorphism of closed three-manifolds is isotopic to a diffeomorphism

The straightening of a homeomorphism of compact smooth three-manifolds takes finitely many steps,
each of which composes it with a homeomorphism supported in a ball.  By the Alexander trick such a
step is isotopic to the identity, so the diffeomorphism obtained is isotopic to the homeomorphism
one started with, and it preserves orientation if that did.

## Main results

* `SimplyConnectedFour.isotopicB_refl_of_supported_ball`: the Alexander trick in a ball.
* `SimplyConnectedFour.exists_diffeomorph_isotopicB`: the diffeomorphism.
* `SimplyConnectedFour.exists_preserves_diffeomorph_isotopicB`: the same for smooth copies of two
  oriented manifolds with an orientation-preserving homeomorphism between them.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SimplyConnectedFour

open Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The Alexander trick in a ball of a space**: a homeomorphism which, read through an open
embedding of a normed space, rests outside the unit ball, and rests outside the image of that
ball, is isotopic to the identity. -/
theorem isotopicB_refl_of_supported_ball {X V : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {ι : V → X} (hι : IsOpenEmbedding ι)
    (T : X ≃ₜ X) (τ : V ≃ₜ V) (hτ : ∀ y, 1 ≤ ‖y‖ → τ y = y) (hTι : ∀ y, T (ι y) = ι (τ y))
    (hT : ∀ p ∉ ι '' closedBall 0 1, T p = p) : (Homeomorph.refl X).IsotopicB T := by
  classical
  obtain ⟨F, h0, h1, hF, hout⟩ := Homeomorph.exists_isotopy_of_starConvex_zero
    ((convex_closedBall (0 : V) 1).starConvex (mem_closedBall_self zero_le_one))
    isBounded_closedBall τ fun z hz => hτ z (le_of_lt (by simpa using hz))
  let ψ := (hι.toOpenPartialHomeomorph ι).symm
  have hG : Continuous fun z : I × X =>
      if z.2 ∈ ψ.source then ψ.symm (F (z.1, ψ z.2)) else z.2 :=
    ψ.continuous_extend_id (isCompact_closedBall 0 1) (subset_univ _)
      (G := fun t y => F (t, y)) F.continuous (fun t p hp => hout t p hp) fun t p hp => by
        by_contra h
        exact h (by rwa [(hF t).injective (hout t _ h)])
  have hrange : ψ.source = range ι := by simp [ψ]
  have hval : ∀ t y, (fun z : I × X => if z.2 ∈ ψ.source then ψ.symm (F (z.1, ψ z.2)) else z.2)
      (t, ι y) = ι (F (t, y)) := fun t y => by
    have h : ψ (ι y) = y := hι.toOpenPartialHomeomorph_left_inv
    simp [h, ψ]
  have hoff : ∀ t, ∀ x ∉ range ι,
      (fun z : I × X => if z.2 ∈ ψ.source then ψ.symm (F (z.1, ψ z.2)) else z.2) (t, x) = x :=
    fun t x hx => if_neg (by rwa [hrange])
  refine Homeomorph.isotopic_iff.2 ⟨⟨_, hG⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      exact (hval 0 y).trans (congrArg ι (h0 y))
    · exact hoff 0 x hx
  · by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      exact (hval 1 y).trans ((congrArg ι (h1 y)).trans (hTι y).symm)
    · exact (hoff 1 x hx).trans (hT x fun h => hx (image_subset_range ι _ h)).symm
  · let e : V ≃ₜ V := (hF t).homeomorph
    obtain ⟨Ψ, hΨ, hΨout⟩ := Port.exists_homeomorph_extend hι e (isCompact_closedBall (0 : V) 1)
      fun y hy => hout t y hy
    convert Ψ.isHomeomorph using 1
    funext x
    by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      exact (hval t y).trans (hΨ y).symm
    · exact (hoff t x hx).trans (hΨout x fun h => hx (image_subset_range ι _ h)).symm

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- **A homeomorphism of compact smooth three-manifolds is isotopic to a diffeomorphism.** -/
theorem exists_diffeomorph_isotopicB [T2Space M] [CompactSpace M] (h : M ≃ₜ N) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Φ.toHomeomorph.IsotopicB h := by
  classical
  choose ι hι hιd hι0 using fun x : M => exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  suffices key : ∀ t : Finset M, ∃ T : M ≃ₜ M, (Homeomorph.refl M).IsotopicB T ∧
      ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans h) by
    obtain ⟨T, hT, hreg⟩ := key t
    have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.trans h) := fun x =>
      hreg (iUnion₂_mono (fun a _ => image_mono ball_subset_closedBall) (ht (mem_univ x)))
    exact ⟨hloc.diffeomorphOfBijective (T.trans h).bijective,
      hT.symm.trans_homeomorph (.refl h)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, .refl _, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨T, hT, hreg⟩ := ih
    obtain ⟨S, τ, hτ, hSι, hS, -, hreg'⟩ := exists_regular_union (hι a) (hιd a) (T.trans h)
      (t.finite_toSet.isClosed_biUnion fun x _ =>
        ((isCompact_closedBall _ _).image (hι x).continuous).isClosed) hreg
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨S.trans T,
      (isotopicB_refl_of_supported_ball (hι a) S τ hτ hSι hS).trans_homeomorph hT, ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hreg'

/-- A diffeomorphism isotopic to an orientation-preserving homeomorphism of connected closed
three-manifolds preserves orientation. -/
theorem preserves_of_isotopicB {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {h : M ≃ₜ N} (hh : o.HomeomorphPreserves o' h)
    (hi : Φ.toHomeomorph.IsotopicB h) : o.Preserves o' Φ :=
  have : T2Space N := h.t2Space
  (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves Φ).2
    (Manifold.Orientation.HomeomorphPreserves.of_homotopic (m := 2) one_le_two hh
      hi.symm.homotopic)

/-- **Smoothing the boundary homeomorphism.**  Let `e` and `e'` identify two oriented
three-manifolds of class `C¹` with smooth closed oriented ones.  An orientation-preserving
homeomorphism `h` between them, the first connected, read through `e` and `e'`, is isotopic to an
orientation-preserving diffeomorphism. -/
theorem exists_preserves_diffeomorph_isotopicB {M M' : Type} [TopologicalSpace M]
    [PreconnectedSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
    {oM : Manifold.Orientation (𝓡 3) M} {oM' : Manifold.Orientation (𝓡 3) M'}
    {P P' : BordismB.ClosedOrientedManifold 3} {e : M ≃ₘ^1⟮𝓡 3, 𝓡 3⟯ P.carrier}
    {e' : M' ≃ₘ^1⟮𝓡 3, 𝓡 3⟯ P'.carrier} (he : oM.Preserves P.orientation e)
    (he' : oM'.Preserves P'.orientation e') {h : M ≃ₜ M'} (hh : oM.HomeomorphPreserves oM' h) :
    ∃ Φ : P.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P'.carrier, P.orientation.Preserves P'.orientation Φ ∧
      Φ.toHomeomorph.IsotopicB ((e.toHomeomorph.symm.trans h).trans e'.toHomeomorph) := by
  obtain ⟨Φ, hΦ⟩ :=
    exists_diffeomorph_isotopicB ((e.toHomeomorph.symm.trans h).trans e'.toHomeomorph)
  have := e.toHomeomorph.surjective.denseRange.preconnectedSpace e.continuous
  refine ⟨Φ, preserves_of_isotopicB Φ ?_ hΦ, hΦ⟩
  exact (((Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => e.mdifferentiable one_ne_zero x) fun x _ => he x).symm_of_isInteriorPoint
      fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint hh
        fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
    (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (h := e'.toHomeomorph) (fun x _ => e'.mdifferentiable one_ne_zero x) fun x _ => he' x)
    fun _ _ => BoundarylessManifold.isInteriorPoint

end SimplyConnectedFour

end
