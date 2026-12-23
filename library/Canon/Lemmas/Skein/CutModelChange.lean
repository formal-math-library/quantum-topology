/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ModelChangeEmbedding
import Canon.Lemmas.Skein.ModelChangeLift
import Canon.Lemmas.Skein.ModelChangeWallTransverse
import Canon.Lemmas.Skein.StripGluing

/-!
# A cut linear map passes through a change of model

Let `j : S₁ → S` be a map of oriented surfaces and `W` a subset of `S`.  A linear map of stated
skein modules has the *state sum property* for `j` and `W` when it sends the class of every
stated tangle transverse to the wall over `W` to the sum of the classes of its lifts along `j`.
This file shows that the property may be checked after the two surfaces are charted over
another model space (`Manifold.ModelChange`): the cut of a surface along a wall curve is proved
for surfaces charted over the half-plane, and is used for a product such as the strip
`[0, 1] × ℝ`.

## Main statements

* `Skein.StatedSkein.exists_linearMap_finsum_lifts_of_modelChange`: a linear map with the state
  sum property for the model-changed map gives one for the map itself.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace Skein

universe v w w'

variable {E H : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S₁ S : Type v} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {ψ : OpenPartialHomeomorph H H'} {h₁ : ∀ x : S₁, chartAt H x x ∈ ψ.source}
  {h : ∀ x : S, chartAt H x x ∈ ψ.source}
  [IsManifold I' ∞ (ModelChange ψ S₁ h₁)] [IsManifold I' ∞ (ModelChange ψ S h)]

/-- Let `j : S₁ → S` be a map of oriented surfaces and `W` a subset of `S`.  If, for the same
surfaces charted over another model, a linear map of the stated skein modules sends the class of
every stated tangle transverse to the wall over `W` to the sum of the classes of its lifts along
`j`, then so does a linear map of the stated skein modules of the surfaces themselves.

The map is the given one, preceded by the linear map of the identity of `S` onto its
model-changed copy and followed by the linear map of the identity back for `S₁`
(`Skein.StatedSkein.exists_linearMap_mapEmbedding`); transversality to the wall passes to the
image tangle, the lifts of the image tangle correspond to the lifts of the tangle
(`Skein.IsSplittingHom.bijOn_mapEmbedding_lifts`), and they are finitely many. -/
theorem StatedSkein.exists_linearMap_finsum_lifts_of_modelChange
    (hψ : ContMDiffOn I I' ∞ ψ ψ.source) (hψ' : ContMDiffOn I' I ∞ ψ.symm ψ.target)
    (o₁ : Manifold.Orientation I S₁) (o : Manifold.Orientation I S) (j : S₁ → S) (W : Set S)
    {R : Type*} [CommRing R] {r : Rˣ}
    (θ' : StatedSkein (ModelChange.orientation (h := h) (hψ.of_le ENat.LEInfty.out)
        (hψ'.of_le ENat.LEInfty.out) o) R r →ₗ[R]
      StatedSkein (ModelChange.orientation (h := h₁) (hψ.of_le ENat.LEInfty.out)
        (hψ'.of_le ENat.LEInfty.out) o₁) R r)
    (hθ' : ∀ T' : StatedSurfaceTangle I' (ModelChange ψ S h),
      T'.IsWallTransverse (ModelChange.equiv ψ S h '' W) →
      θ' (StatedSkein.mk _ R r T') =
        ∑ᶠ T₁' ∈ IsSplittingHom.lifts
            (fun x => ModelChange.equiv ψ S h (j ((ModelChange.equiv ψ S₁ h₁).symm x))) T',
          StatedSkein.mk _ R r T₁') :
    ∃ θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r,
      ∀ T : StatedSurfaceTangle I S, T.IsWallTransverse W →
        θ (StatedSkein.mk o R r T) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁ := by
  have he := isMarkedEmbedding_modelChange_equiv (h := h) hψ hψ' o
  have he₁ := isMarkedEmbedding_modelChange_equiv (h := h₁) hψ hψ' o₁
  have he₁' := isMarkedEmbedding_modelChange_equiv_symm (h := h₁) hψ hψ' o₁
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_linearMap_mapEmbedding R r he
  obtain ⟨φ₁, hφ₁⟩ := StatedSkein.exists_linearMap_mapEmbedding R r he₁'
  refine ⟨φ₁ ∘ₗ θ' ∘ₗ φ, fun T hT => ?_⟩
  have hfin : (IsSplittingHom.lifts
      (fun x => ModelChange.equiv ψ S h (j ((ModelChange.equiv ψ S₁ h₁).symm x)))
      (T.mapEmbedding he)).Finite :=
    (StatedTangle.finite_setOf_fst_eq _).subset fun T₁ hT₁ => hT₁.1 ()
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ,
    hθ' _ (hT.mapEmbedding_modelChange hψ hψ' he)]
  refine (AddMonoidHom.map_finsum_mem _ φ₁.toAddMonoidHom hfin).trans ?_
  exact finsum_mem_eq_of_bijOn (fun T₁' => T₁'.mapEmbedding he₁')
    (IsSplittingHom.bijOn_mapEmbedding_lifts he he₁ he₁' j T) fun T₁' _ => hφ₁ T₁'

end Skein
