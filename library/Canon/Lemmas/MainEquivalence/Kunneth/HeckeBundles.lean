import Canon.Lemmas.MainEquivalence.Isogeny.CollageElements
import Canon.Lemmas.MainEquivalence.Kunneth.CurveCoordinates
import Canon.Lemmas.MainEquivalence.Kunneth.RootedCrossBundles

/-!
# Chains of Hecke actions for a second group

Let bundles of a second group belong to those of a first and to points of affine space, as the
products with the members of a family of bundles of another group.  Then a chain over an operation
of Hecke actions with a point of affine space over its algebra gives one for the second group, over
the same operation and algebra.

## Main definitions

* `MainEquivalence.heckeBundleFunctor`: the chains of the second group.

## Main results

* `MainEquivalence.heckeBundleFunctor_toBase`: the operation and the algebra are kept.
* `MainEquivalence.elementsPrecomp_inclLeft_heckeBundleFunctor`,
  `MainEquivalence.elementsPrecomp_heckeBundleFunctor`: its values at chains on the curve and at
  chains over colours.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {ℓ : LineExtension.{u, u + 1} 𝓔 L₁ L₂} {d : DetExtension.{u, u + 1} 𝓔}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {χ₂ : RatioFamily.{u, u + 1} L₂} (hχ₁ : IsDetRatio χ₁)
  (hχ₂ : IsDetRatio χ₂) (s : RatioRoot ℓ d χ₁ χ₂)

omit [IsAlgClosed k] in
/-- Points of affine space move along maps of algebras. -/
theorem affinePoint_comp_eq {A B : CommAlgCat.{u} k} {z : ULift.{u + 1} (Fin n → A)}
    {z' : ULift.{u + 1} (Fin n → B)} {f : A ⟶ B} (h : (affineCoordinates k n).map f z = z') :
    affinePoint e z.down ≫ f = affinePoint e z'.down := by
  subst h
  exact affinePoint_comp e z.down f

variable (d) in
/-- The chains on discs over operations with a colour as output, with a point of affine space. -/
def colourBundleFunctor :
    (RootedColourChain.toPoint k H₁ X ⋙ chainCoordinates k H₁ X n).Elements ⥤
      RootedColourChain.{u, u + 1} k H₂ X where
  obj B := rootedColourBundles d (chainBundles 𝓔 B.1.point.chain (affinePoint e B.2.down))
  map {B C} f := rootedColourBundlesMap d (chainBundles 𝓔 B.1.point.chain (affinePoint e B.2.down))
    (chainBundles 𝓔 C.1.point.chain (affinePoint e C.2.down)) f.1 (affinePoint_comp_eq e f.2)
  map_id _ := RootedColourChain.Hom.ext' rfl (rootedBundlesMap_id d _ _)
  map_comp f g := RootedColourChain.Hom.ext' rfl (rootedBundlesMap_comp d _ _ _
    (RootedColourChain.Hom.point f.1) (RootedColourChain.Hom.point g.1) _ _ _)

variable (d) in
/-- They are the chains of the second group that belong to chains on discs. -/
theorem colourBundleFunctor_toPoint : colourBundleFunctor e d ⋙ RootedColourChain.toPoint k H₂ X =
    elementsPrecomp (RootedColourChain.toPoint k H₁ X) (chainCoordinates k H₁ X n) ⋙
      bundleFunctor e d :=
  rfl

/-- **The chains of Hecke actions of the second group** that belong to a chain of the first and a
point of affine space. -/
def heckeBundleFunctor : (globalCoordinates χ₁ hχ₁ n).Elements ⥤ HeckeChain χ₂ hχ₂ :=
  Collage.elementsFunctor _ (curveBundleFunctor e ℓ ⋙ Collage.inclLeft)
    (Functor.sumElements _ (colourBundleFunctor e d ⋙ Sum.inl_ _ _)
      (CategoryOfElements.π _ ⋙ Sum.inr_ _ _) ⋙ Collage.inclRight)
    (fun A B x h => match B, x, h with
      | ⟨.inl B, z⟩, x, h => rootedExtension (curveBundles 𝓔 A.1.chain (affinePoint e A.2.down))
          (chainBundles 𝓔 B.point.chain (affinePoint e z.down)) s hχ₂ x (affinePoint_comp_eq e h)
      | ⟨.inr _, _⟩, x, _ => x)
    (fun {A A'} f B x h h' => by
      rcases B with ⟨B | B, z⟩
      · exact rootedExtension_precomp _ _ _ s hχ₁ hχ₂ f.1 x _ _ _
      · rfl)
    (fun A {B B'} g x h h' => by
      rcases B with ⟨B | B, z⟩ <;> rcases B' with ⟨B' | B', z'⟩
      · exact rootedExtension_postcomp _ _ _ s hχ₁ hχ₂ x g.1.down _ _ _
      · exact PEmpty.elim g.1
      · exact PEmpty.elim g.1
      · rfl)

/-- The operation and the algebra are kept. -/
theorem heckeBundleFunctor_toBase : heckeBundleFunctor e hχ₁ hχ₂ s ⋙ HeckeChain.toBase χ₂ hχ₂ =
    CategoryOfElements.π _ ⋙ HeckeChain.toBase χ₁ hχ₁ := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨A | B | s, z⟩ <;> rfl
  · rintro ⟨A | B, z⟩ ⟨A' | B', z'⟩ f
    · rfl
    · rcases B' with B' | s <;> rfl
    · exact PEmpty.elim f.1
    · rcases B with B | B <;> rcases B' with B' | B'
      · rfl
      · exact PEmpty.elim f.1
      · exact PEmpty.elim f.1
      · rfl

/-- Chains on the curve go to the chains on the curve that belong to them. -/
theorem elementsPrecomp_inclLeft_heckeBundleFunctor :
    elementsPrecomp Collage.inclLeft (globalCoordinates χ₁ hχ₁ n) ⋙
      heckeBundleFunctor e hχ₁ hχ₂ s = curveBundleFunctor e ℓ ⋙ Collage.inclLeft :=
  rfl

/-- Chains over colours go to the chains over colours that belong to them. -/
theorem elementsPrecomp_heckeBundleFunctor :
    elementsPrecomp (Sum.inl_ _ _ ⋙ Collage.inclRight) (globalCoordinates χ₁ hχ₁ n) ⋙
      heckeBundleFunctor e hχ₁ hχ₂ s =
        colourBundleFunctor e d ⋙ Sum.inl_ _ _ ⋙ Collage.inclRight :=
  rfl

end MainEquivalence
