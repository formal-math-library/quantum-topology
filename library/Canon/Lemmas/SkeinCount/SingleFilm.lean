/-
Films of single branes in a family.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.SkeinCount.SingleBrane

/-!
# Films of single branes

* `SkeinsOnBranes.BraneFamily.Film.single`: a member of a family of films, as a film of the single
  brane.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.BraneFamily.Film

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} (φ : B.Film)

/-- The film at `s`, over a point. -/
def single (s : P) (h : B.IsTransverseAt s) : (B.single s h).Film where
  chainComponent := φ.chainComponent
  chainComponent_boundaryParam := φ.chainComponent_boundaryParam
  carrier := φ.carrier
  orientation := φ.orientation
  weight := φ.weight
  component := φ.component
  toFun _ := φ.toFun s
  contMDiff_toFun := φ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_snd)
  isProperMap_toFun := isProperMap_id.prodMap (isProperMap_slice φ.isProperMap_toFun s)
  exists_boundary_equiv _ := φ.exists_boundary_equiv s

end SkeinsOnBranes.BraneFamily.Film
