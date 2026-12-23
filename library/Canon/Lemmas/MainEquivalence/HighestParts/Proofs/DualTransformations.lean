import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.ColourScalars
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations
import Canon.Lemmas.MainEquivalence.HighestParts.OppositeValues
import Canon.Lemmas.MainEquivalence.Reducible.DualMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Functors with dual values in one degree

Let functors take the graded representations of a reductive group to sheaves, and let contravariant
functors have the dual values.  Linear functors of these values are isomorphic on the
representations of one degree if they agree on the irreducible ones.

## Main result

* `MainEquivalence.nonempty_iso_of_areDual`
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory HopfAlgebra Opposite DerivedGeometry SatakeTheory
  SatakeTheory.MainEquivalence TensorCat LanglandsSpectral

namespace MainEquivalence

attribute [local instance] additiveColours

variable {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [IsLocallyFinite k (FDComod.{u, u} k A)] [IsSemisimple (FDComod.{u, u} k A)]
  {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {B B' : Prestack k}
  -- sheaves of representations
  {V : (levelRepresentations ψ).FullSubcategory ⥤ sheafColours B} [V.Additive]
  (hV : ∀ U (c : k), V.map (c • 𝟙 U) = (colourScalar B c).app _)
  {V' : (levelRepresentations ψ).FullSubcategory ⥤ sheafColours B'} [V'.Additive]
  (hV' : ∀ U (c : k), V'.map (c • 𝟙 U) = (colourScalar B' c).app _)
  -- their duals
  {U : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B} (hU : AreDual V U)
  {U' : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B'} (hU' : AreDual V' U')
  -- linear functors
  {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D] {F : sheafColours B ⥤ D} [F.Additive]
  (hF : ∀ M (c : k), F.map ((colourScalar B c).app M) = c • 𝟙 _) {F' : sheafColours B' ⥤ D}
  [F'.Additive] (hF' : ∀ M (c : k), F'.map ((colourScalar B' c).app M) = c • 𝟙 _) (n : ℕ)

include hV hV' hU hU' hF hF'

/-- **Linear functors of the duals of sheaves of representations** of one degree are isomorphic if
they agree on the irreducible ones. -/
theorem nonempty_iso_of_areDual
    (h : ∀ W : (ofDegreeProperty (boundedRepresentations ψ) n).FullSubcategory, Simple W.obj →
      Nonempty (F.obj (U.obj (op ((degreeInclusion _ n ⋙ ofBounded ψ).obj W))) ≅
        F'.obj (U'.obj (op ((degreeInclusion _ n ⋙ ofBounded ψ).obj W))))) :
    Nonempty ((degreeInclusion (boundedRepresentations ψ) n ⋙ ofBounded ψ).op ⋙ U ⋙ F ≅
      (degreeInclusion (boundedRepresentations ψ) n ⋙ ofBounded ψ).op ⋙ U' ⋙ F') := by
  have : MonoidalPreadditive (sheafColours B) := monoidalPreadditive_colours _
  have : MonoidalPreadditive (sheafColours B') := monoidalPreadditive_colours _
  let P := ofDegreeProperty (boundedRepresentations ψ) n
  let E : P.FullSubcategory ⥤ (levelRepresentations ψ).FullSubcategory :=
    degreeInclusion (boundedRepresentations ψ) n ⋙ ofBounded ψ
  have : E.Additive := ⟨rfl⟩
  have := hU.additive
  have := hU'.additive
  have hE (W : P.FullSubcategory) (c : k) : E.map (P.homMk (c • 𝟙 W.obj)) = c • 𝟙 (E.obj W) := rfl
  refine nonempty_iso_of_simple_op (k := k) (F := E.op ⋙ U ⋙ F) (G := E.op ⋙ U' ⋙ F') ?_ h
    (fun W c => ?_) fun W c => ?_
  · intro V W i r hir hV
    let f : ((⟨n⟩, W) : Discrete ℕ × FDComod.{u, u} k A) ⟶ (⟨n⟩, V) := (𝟙 _, i)
    have hi : Function.Injective (FDComod.Hom.toLinearMap i) :=
      Function.LeftInverse.injective (g := FDComod.Hom.toLinearMap r) fun x =>
        LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hir) x
    exact levelRepresentations_of_injective ((ofDegrees k A).map f) hi hV
  · have h₁ : U.map (E.map (P.homMk (c • 𝟙 W.obj))).op = (colourScalar B c).app _ :=
      hU.map_center (fun _ _ => colourScalar_whiskerRight _ _ c) (hV (E.obj W) c)
    exact (congrArg F.map h₁).trans (hF _ c)
  · have h₁ : U'.map (E.map (P.homMk (c • 𝟙 W.obj))).op = (colourScalar B' c).app _ :=
      hU'.map_center (fun _ _ => colourScalar_whiskerRight _ _ c) (hV' (E.obj W) c)
    exact (congrArg F'.map h₁).trans (hF' _ c)

end MainEquivalence

end
