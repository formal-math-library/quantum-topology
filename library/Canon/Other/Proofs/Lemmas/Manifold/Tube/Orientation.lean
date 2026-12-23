import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery

/-!
# The orientation of a tube in any model

A tube is oriented when it preserves orientations in coordinates, whatever the model of the
three-manifold, so a local diffeomorphism preserving orientations carries oriented tubes to
oriented tubes.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {K : Set M}
  {τ : Circle × ℂ → M}

/-- A map of space which sends the coordinate frame to a positive one preserves orientations. -/
theorem preservesOrientationAt_of_isPositiveFrame_single {f : EuclideanSpace ℝ (Fin 3) → M}
    {v : EuclideanSpace ℝ (Fin 3)} {h : finrank ℝ E = 3}
    (hv : IsPositiveFrame (o.orient (f v)) fun i =>
      differential (𝓡 3) I f v (EuclideanSpace.single (Fin.cast h i) 1)) :
    PreservesOrientationAt (standardOrientation 3) o f v := by
  unfold PreservesOrientationAt
  set A := (differential (𝓡 3) I f v).toLinearMap with hA
  change PreservesOrientation A (euclideanOrientation 3) _
  generalize o.orient (f v) = p at hv
  induction p using Module.Ray.ind with | h g hg =>
  rw [isPositiveFrame_rayOfNeZero] at hv
  rw [euclideanOrientation, Basis.orientation, preservesOrientation_rayOfNeZero_iff _ hg
    (h.trans finrank_euclideanSpace_fin.symm)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)),
    Basis.det_self, one_mul]
  refine lt_of_lt_of_eq hv (congrArg g (funext fun i => ?_))
  simp [frameMap, hA]

/-- A tube in coordinates preserves orientations. -/
theorem IsOrientedTube.preservesOrientationAt_coord (hτ : IsOrientedTube o K τ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) o (τ ∘ solidTorusCoord) v :=
  let ⟨_, hv⟩ := hτ.orientation v
  preservesOrientationAt_of_isPositiveFrame_single hv

/-- A tube is smooth in coordinates. -/
theorem IsOrientedTube.mdifferentiableAt_coord (hτ : IsOrientedTube o K τ)
    (v : EuclideanSpace ℝ (Fin 3)) : MDifferentiableAt (𝓡 3) I (τ ∘ solidTorusCoord) v := by
  have e : τ ∘ solidTorusCoord = (τ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
  rw [e]
  exact (((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))).comp _
    ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
      |>.differentiableAt.mdifferentiableAt)

/-- An oriented tube inside an open set is carried to an oriented tube by a map which is injective
on the set and a local diffeomorphism preserving orientations there. -/
theorem IsOrientedTube.comp_of_range_subset (hτ : IsOrientedTube o K τ) {U : Set M} {ψ : M → N}
    (hU : range τ ⊆ U) (hinj : InjOn ψ U) (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt I J ∞ ψ p)
    (ho : ∀ p ∈ U, PreservesOrientationAt o o' ψ p) :
    IsOrientedTube o' (Set.range fun z : Circle => (ψ ∘ τ) (z, 0)) (ψ ∘ τ) := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (ψ ∘ τ) := fun p =>
    (hτ.isLocalDiffeomorph p).comp _ _ (hψ _ (hU (mem_range_self p)))
  refine ⟨.of_continuous_injective_isOpenMap hl.contMDiff.continuous (fun p q h =>
    hτ.isOpenEmbedding.injective (hinj (hU (mem_range_self p)) (hU (mem_range_self q)) h))
    hl.isOpenMap, hl, rfl, fun v => ?_⟩
  obtain ⟨hd, h⟩ := (ho _ (hU (mem_range_self (solidTorusCoord v)))).comp
    (f := τ ∘ solidTorusCoord) (hτ.preservesOrientationAt_coord v)
    ((hψ _ (hU (mem_range_self (solidTorusCoord v)))).mdifferentiableAt (by simp))
    (hτ.mdifferentiableAt_coord v)
  refine ⟨hd.trans finrank_euclideanSpace_fin, (h fun i =>
    EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_⟩
  show IsPositiveFrame (euclideanOrientation 3) _
  convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
  all_goals first | rfl | (funext i; simp)

end Canon
