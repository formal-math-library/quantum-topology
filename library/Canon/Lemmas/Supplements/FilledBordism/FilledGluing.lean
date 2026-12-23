/-
Filled cobordisms with a common filled surface are glued.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.Supplements.FilledBordism.GluedBounding
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.FurtherNotions.FilledBordism

/-!
# Gluing of filled cobordisms

Two filled cobordisms `(M, W)` and `(M', W')` with a common filled surface are glued: `M` and `M'`
along the surface, `W` and `W'` along its filling.

## Main definitions

* `Supplements.FilledSurface`: a closed surface with a filling.
* `Supplements.FilledCobordism`: a bordism between filled surfaces with a bounding 4-manifold.
* `Supplements.IsFilledGluing`: a filled cobordism is glued from two others.

## Main results

* `Supplements.exists_isFilledGluing`: two filled cobordisms can be glued.
-/

open Set Function BordismB FurtherNotions
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- A closed oriented surface with a compact oriented 3-manifold that fills it. -/
structure FilledSurface where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The filling, a bordism from the empty surface. -/
  filling : BordismB (ClosedOrientedManifold.empty ..) surface

/-- A bordism between two filled surfaces with a 4-manifold that bounds its union with the two
fillings. -/
structure FilledCobordism (N₀ N₁ : FilledSurface) where
  /-- The bordism between the surfaces. -/
  bordism : BordismB N₀.surface N₁.surface
  /-- The bounding 4-manifold. -/
  bounding : Bounding (𝓡∂ 3) (glue (glue N₀.filling bordism) N₁.filling.reverse).carrier
    (glue (glue N₀.filling bordism) N₁.filling.reverse).orientation

variable {N₀ N₁ N₂ : FilledSurface}

/-- The bounding 4-manifold has exactly one signature. -/
theorem FilledCobordism.existsUnique_isSignature (W : FilledCobordism N₀ N₁) :
    ∃! s : ℤ, Manifold.IsSignature 1 W.bounding.orientation s := by
  obtain ⟨w, hw⟩ := W.bounding.exists_isFundamentalCycle
  revert w
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) + 1 = 2 * 1 + 2 * 1 by simp]
  intro w hw
  obtain ⟨s, hs⟩ := Manifold.exists_isSignature_of_isFundamentalCycle hw
  exact ⟨s, hs, fun _ h => W.bounding.isSignature_unique h hs⟩

/-- The filling of the first surface in the boundary of the bounding 4-manifold. -/
def inFilling (W : FilledCobordism N₀ N₁) (x : N₀.filling.carrier) : W.bounding.carrier :=
  W.bounding.collar (halfLineMk 0, glueInl (glue N₀.filling W.bordism) N₁.filling.reverse
    (glueInl N₀.filling W.bordism x))

/-- The bordism in the boundary of the bounding 4-manifold. -/
def side (W : FilledCobordism N₀ N₁) (x : W.bordism.carrier) : W.bounding.carrier :=
  W.bounding.collar (halfLineMk 0, glueInl (glue N₀.filling W.bordism) N₁.filling.reverse
    (glueInr N₀.filling W.bordism x))

/-- The filling of the second surface in the boundary of the bounding 4-manifold. -/
def outFilling (W : FilledCobordism N₀ N₁) (x : N₁.filling.reverse.carrier) :
    W.bounding.carrier :=
  W.bounding.collar (halfLineMk 0, glueInr (glue N₀.filling W.bordism) N₁.filling.reverse x)

/-- The filled cobordism `V` is glued from `W` and `W'`: the bordisms along the common surface, the
bounding 4-manifolds along its filling. -/
structure IsFilledGluing (W : FilledCobordism N₀ N₁) (W' : FilledCobordism N₁ N₂)
    (V : FilledCobordism N₀ N₂) (j : W.bordism.carrier → V.bordism.carrier)
    (j' : W'.bordism.carrier → V.bordism.carrier) (k : W.bounding.carrier → V.bounding.carrier)
    (k' : W'.bounding.carrier → V.bounding.carrier) : Prop where
  isGluing : IsGluing W.bordism W'.bordism V.bordism j j'
  isPieceGluing : IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ 3)
    (W.bounding.collar ∘ Prod.map id (glueInr (glue N₀.filling W.bordism) N₁.filling.reverse))
    (W'.bounding.collar ∘ Prod.map id (glueInl (glue N₁.filling W'.bordism) N₂.filling.reverse ∘
      glueInl N₁.filling W'.bordism))
    W.bounding.orientation W'.bounding.orientation V.bounding.orientation k k'
  inFilling_eq : ∀ x, inFilling V x = k (inFilling W x)
  side_left : ∀ x, side V (j x) = k (side W x)
  side_right : ∀ x, side V (j' x) = k' (side W' x)
  outFilling_eq : ∀ x, outFilling V x = k' (outFilling W' x)

/-- **Two filled cobordisms with a common filled surface can be glued**, over every gluing of the
bordisms. -/
theorem exists_isFilledGluing (W : FilledCobordism N₀ N₁) (W' : FilledCobordism N₁ N₂)
    {M : BordismB N₀.surface N₂.surface} {j : W.bordism.carrier → M.carrier}
    {j' : W'.bordism.carrier → M.carrier} (hM : IsGluing W.bordism W'.bordism M j j') :
    ∃ (Z : Bounding (𝓡∂ 3) (glue (glue N₀.filling M) N₂.filling.reverse).carrier
        (glue (glue N₀.filling M) N₂.filling.reverse).orientation)
      (k : W.bounding.carrier → Z.carrier) (k' : W'.bounding.carrier → Z.carrier),
      IsFilledGluing W W' ⟨M, Z⟩ j j' k k' := by
  let H₀ := N₀.filling
  let H₁ := N₁.filling
  let H₂ := N₂.filling
  have g := isGluing_glue W'.bordism H₂.reverse
  have g₁ := isGluing_glue H₁ W'.bordism
  have g₁₂ := isGluing_glue (glue H₁ W'.bordism) H₂.reverse
  have g₀₂ := isGluing_glue (glue H₀ M) H₂.reverse
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_isGluing_assoc_symm (isGluing_glue H₀ W.bordism) hM
    (isGluing_glue H₀ M)
  obtain ⟨Z, k, k', hZ, hk, hk'⟩ := exists_glued_bounding
    (isGluing_glue (glue H₀ W.bordism) H₁.reverse) (g₁.assoc g g₁₂) (hu.assoc g g₀₂) W.bounding
    W'.bounding
  have hc : ∀ {y y'}, y = y' → Z.collar (halfLineMk 0, y') = Z.collar (halfLineMk 0, y) :=
    fun h => by rw [h]
  have hc' : ∀ {y y'}, y = y' → k' (W'.bounding.collar (halfLineMk 0, y)) =
      k' (W'.bounding.collar (halfLineMk 0, y')) := fun h => by rw [h]
  exact ⟨Z, k, k', hM, hZ,
    fun x => (hc (congrArg (glueInl (glue H₀ M) H₂.reverse) (hu₀ x))).trans (hk _),
    fun x => (hc (congrArg (glueInl (glue H₀ M) H₂.reverse) (hu₁ x))).trans (hk _),
    fun x => (hc (hu.assocMap_left g g₀₂ x)).trans
      ((hk' _).trans (hc' (g₁.assocMap_left g g₁₂ x))),
    fun x => (hc (hu.assocMap_right g g₀₂ x)).trans
      ((hk' _).trans (hc' (g₁.assocMap_right g g₁₂ x)))⟩

end Supplements
