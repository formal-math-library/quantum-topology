/-
Lemmas only: families of branes.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.MovingField

/-!
# Families of branes

* `SkeinsOnBranes.isProperMap_slice`: maps at one time in a proper family are proper.
* `SkeinsOnBranes.BraneFamily.injective_map`: the Lagrangian at one time is embedded.
* `SkeinsOnBranes.BraneFamily.finrank_eq_three`: it is a threefold.
* `SkeinsOnBranes.BraneFamily.isTransverseAt_of_subsingleton`: over a point the field has transverse
  zeros and the chain is transverse to the Lagrangian.

This file contains lemmas only.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes

/-- A map of `P × Z` over `P` which is proper is proper at each point of `P`. -/
theorem isProperMap_slice {P Y Z : Type*} [TopologicalSpace P] [T1Space P] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : P → Z → Y} (h : IsProperMap fun p : P × Z => (p.1, f p.1 p.2))
    (s : P) : IsProperMap (f s) := by
  have h1 : IsProperMap fun z : Z => (s, z) :=
    Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkRight s, by
      convert (isClosed_singleton (x := s)).prod (isClosed_univ (X := Z))
      ext ⟨t, z⟩
      simp [eq_comm]⟩
  exact isProperMap_of_comp_of_inj ((continuous_snd.comp h.continuous).comp h1.continuous)
    (g := fun y => (s, y)) (by fun_prop) (h.comp h1) (Prod.mk_right_injective s)

namespace BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily σ IM M)

/-- The Lagrangian at one time is embedded. -/
theorem injective_map (s : P) : Function.Injective (B.map s) :=
  (B.isLagrangian s).1.isEmbedding.injective

include B in
/-- The Lagrangians are threefolds. -/
theorem finrank_eq_three : Module.finrank ℝ F = 3 := by
  obtain ⟨h, -⟩ := B.isBoundary.2.2.2.2
  rw [finrank_euclideanSpace_fin] at h
  omega

/-- The brane at `s` is **transverse**: its field has transverse zeros, and its chain is transverse to
the Lagrangian off its boundary. -/
def IsTransverseAt (s : P) : Prop :=
  Manifold.Transverse IM IM IM.tangent (fun m => (⟨m, B.vectorField s m⟩ : TangentBundle IM M))
    (fun m => ⟨m, 0⟩) ∧ ∀ w ∉ range B.boundaryParam, ∀ m, B.chainMap s w = B.map s m →
    Function.Surjective (Manifold.sumDeriv (𝓡∂ 4) IM 𝓘(ℝ, E) (B.chainMap s) (B.map s) w m)

/-- **Over a point** the brane is transverse. -/
theorem isTransverseAt_of_subsingleton [Subsingleton P] (s : P) : B.IsTransverseAt s :=
  ⟨transverse_zeroSection_of_track B.contMDiff_vectorField (B.transverse_vectorField s),
    fun w hw m h => surjective_sumDeriv_of_track (B.contMDiff_chainMap.mdifferentiable (by simp) _)
    (B.contMDiff_map.mdifferentiable (by simp) _) (B.isTransverse s w hw m h)⟩

end BraneFamily

end SkeinsOnBranes
