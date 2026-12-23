/-
Open embeddings of three-manifolds made smooth on a compact set.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.MovedWithin
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Topology.AlexanderStar
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Open embeddings of three-manifolds made smooth

A homeomorphism of a smooth three-manifold onto an open part of a space is made regular on a compact
set by an isotopy with compact support: each step of the torus trick moves one ball, and so it is
isotopic to the identity.  An open embedding which is regular on a closed set agrees there with a
smooth one with the same image.

## Main results

* `Supplements.RegularNeighbourhood.isMovedWithin_closedBall`: the Alexander trick.
* `Supplements.RegularNeighbourhood.exists_isMovedWithin_regular`
* `Supplements.RegularNeighbourhood.exists_isLocalDiffeomorph_eqOn`
-/

open Set Filter Topology Function Metric TopologicalSpace
open LowDimensionalTopology (IsMovedWithin)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The Alexander trick.**  A homeomorphism that rests outside the unit ball is isotopic to the
identity within the ball. -/
theorem isMovedWithin_closedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (τ : V ≃ₜ V) (hτ : ∀ y, 1 ≤ ‖y‖ → τ y = y) :
    IsMovedWithin (closedBall (0 : V) 1) τ := by
  obtain ⟨F, h0, h1, hF, hout⟩ := Homeomorph.exists_isotopy_of_starConvex_zero
    ((convex_closedBall (0 : V) 1).starConvex (mem_closedBall_self zero_le_one))
    isBounded_closedBall τ fun z hz => hτ z (le_of_lt (by simpa using hz))
  exact ⟨fun t => (hF t).homeomorph, closedBall 0 1, isCompact_closedBall 0 1, Subset.rfl,
    F.continuous, Homeomorph.ext h0, Homeomorph.ext h1, hout⟩

variable {Y N M : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M]

/-- A homeomorphism of smooth three-manifolds, the second an open part of a space, is made regular
on a compact set by an isotopy of the space with compact support in this part. -/
theorem exists_isMovedWithin_regular (F : Y ≃ₜ N) {j : N → M} (hj : IsOpenEmbedding j) {K : Set Y}
    (hK : IsCompact K) :
    ∃ (T : Y ≃ₜ Y) (h : M ≃ₜ M), IsMovedWithin (range j) h ∧ (∀ y, h (j (F y)) = j (F (T y))) ∧
      K ⊆ Canon.Smoothing.regularSet (T.trans F) := by
  classical
  choose ι hι hιd hι0 using fun x : Y => Canon.Smoothing.exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  suffices key : ∀ t : Finset Y, ∃ (T : Y ≃ₜ Y) (h : M ≃ₜ M), IsMovedWithin (range j) h ∧
      (∀ y, h (j (F y)) = j (F (T y))) ∧
      ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2) ⊆ Canon.Smoothing.regularSet (T.trans F) by
    obtain ⟨T, h, hh, hhT, hreg⟩ := key t
    exact ⟨T, h, hh, hhT, (ht.trans
      (iUnion₂_mono fun a _ => image_mono ball_subset_closedBall)).trans hreg⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl Y, Homeomorph.refl M, ⟨fun _ => Homeomorph.refl M, ∅, isCompact_empty,
      empty_subset _, continuous_snd, rfl, rfl, fun _ _ _ => rfl⟩, fun _ => rfl, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨T, h, hh, hhT, hreg⟩ := ih
    obtain ⟨R, τ, hτ, hRι, hR, -, hreg'⟩ := Canon.Smoothing.exists_regular_union (hι a) (hιd a)
      (T.trans F) (t.finite_toSet.isClosed_biUnion fun x _ =>
        ((isCompact_closedBall _ _).image (hι x).continuous).isClosed) hreg
      (show (1 / 2 : ℝ) < 1 by norm_num)
    -- the new motion of the manifold, carried over to the space
    have hκ : IsOpenEmbedding (j ∘ (T.trans F) ∘ ι a) :=
      hj.comp ((T.trans F).isOpenEmbedding.comp (hι a))
    obtain ⟨k, hk, hkτ⟩ := (isMovedWithin_closedBall τ hτ).exists_of_isOpenEmbedding hκ
      (mapsTo_image _ _)
    refine ⟨R.trans T, h.trans k, hh.trans (hk.mono ?_), fun y => ?_, ?_⟩
    · exact (image_subset_range _ _).trans (range_comp_subset_range _ _)
    · rw [Homeomorph.trans_apply, hhT, Homeomorph.trans_apply]
      by_cases hy : y ∈ ι a '' closedBall 0 1
      · obtain ⟨z, -, rfl⟩ := hy
        rw [hRι]
        exact hkτ z
      · rw [hR y hy]
        refine hk.apply_eq ?_
        rintro ⟨z, hz, he⟩
        exact hy ⟨z, hz, (T.trans F).injective (hj.injective he)⟩
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hreg'

omit [T2Space M] in
/-- An open embedding of smooth three-manifolds which is regular at the points of a closed set
agrees there with a smooth one with the same image. -/
theorem exists_isLocalDiffeomorph_eqOn [SecondCountableTopology Y] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {G : Y → M} (hG : IsOpenEmbedding G) {P : Set Y}
    (hP : IsClosed P) (hreg : ∀ y ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G y) :
    ∃ Φ : Y → M, IsOpenEmbedding Φ ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ ∧ range Φ = range G ∧
      EqOn Φ G P := by
  let N : Opens M := ⟨range G, hG.isOpen_range⟩
  let F : Y ≃ₜ N := hG.isEmbedding.toHomeomorph
  have hF : ∀ y, (F y : M) = G y := fun _ => rfl
  obtain ⟨Ψ, hΨ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn F hP fun y hy =>
    IsLocalDiffeomorphAt.of_comp_left F.continuous.continuousAt
      (N.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) (F y)) (hreg y hy)
  refine ⟨fun y => (Ψ y : M), N.isOpen.isOpenEmbedding_subtypeVal.comp
    Ψ.toHomeomorph.isOpenEmbedding, fun y => ?_, ?_, fun y hy => ?_⟩
  · exact (Ψ.isLocalDiffeomorph y).comp (𝓡 3) M (N.isLocalDiffeomorph_val (Ψ y))
  · have h1 : range (fun y => (Ψ y : M)) = Subtype.val '' range Ψ := range_comp _ _
    rw [h1, show range (Ψ : Y → N) = univ from Ψ.toEquiv.range_eq_univ, image_univ,
      Subtype.range_val]
    rfl
  · exact (congrArg Subtype.val (hΨ hy)).trans (hF y)

end Supplements.RegularNeighbourhood
