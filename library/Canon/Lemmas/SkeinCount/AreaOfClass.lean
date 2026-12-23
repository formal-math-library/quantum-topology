/-
Lemmas only: the symplectic area of a curve is a homomorphism on the relative classes.
-/
import Canon.Lemmas.Manifold.OpenRetraction
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# The area as a homomorphism

The symplectic area of a map to `X` with boundary on a Lagrangian `L` depends on its class in
`H₂(X, L)` only, and it is additive in the class.

## Main results

* `SkeinsOnBranes.NodalMap.exists_area_hom`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- **The symplectic area is a homomorphism on the relative classes**: the maps of a class `A` all
have the area `a A`. -/
theorem exists_area_hom [T2Space X] [SigmaCompactSpace X] [BoundarylessManifold IM M] [Nonempty M]
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M) (s : ℝ) :
    ∃ a : B.RelativeClass →+ ℝ, ∀ (u : NodalMap E X) (A : B.RelativeClass),
      u.HasClass B s A → u.area (σ s) = a A := by
  have : Nonempty X := ⟨B.map s (Classical.arbitrary M)⟩
  have hc := B.isClosedEmbedding_map.comp
    (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight s) (isClosedMap_prodMk_left s))
  have := hc.isEmbedding.t2Space
  have := hc.sigmaCompactSpace
  let φ := Manifold.OverVectorSpace.diffeomorph IM M ∞
  have := φ.toHomeomorph.symm.isEmbedding.t2Space
  have := φ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨N, e, O, ρ, he, -, -, hO, hρ, hmem, h⟩ :=
    Manifold.exists_retraction_of_sigmaCompact (E := E) X
  obtain ⟨N', e', O', ρ', he', -, -, hO', hρ', hmem', h'⟩ :=
    Manifold.exists_retraction_of_sigmaCompact (E := F) (Manifold.OverVectorSpace IM M)
  exact StatementNotions.CurveArea.exists_area_hom_of_retraction he hO hρ hmem h
    (he'.comp φ.contMDiff) hO' (φ.symm.contMDiff.comp_contMDiffOn hρ') (fun x => hmem' (φ x))
    (fun x => (congrArg φ.symm (h' (φ x))).trans (φ.symm_apply_apply x)) B s

end SkeinsOnBranes.NodalMap
