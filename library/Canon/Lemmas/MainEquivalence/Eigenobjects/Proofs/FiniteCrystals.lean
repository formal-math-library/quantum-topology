import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FiniteSections

/-!
# Crystals of families of local systems are finite along the curve

Let a functor carry sheaves over a product of an affine prestack with the de Rham prestack of the
curve to sheaves over a product with the curve, and be linear over the curve. The value of the
functor at a dualisable sheaf, as a family over the affine prestack, is finite along the curve over
the functions on the affine prestack.

## Main results

* `SatakeTheory.MainEquivalence.isFiniteAlong_of_exterior`: finiteness along the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Simplicial SSet InfinityCat Opposite
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor SatakeTheory.Tori LanglandsStatement
open DerivedGeometry.ClassicalPrestack (IsProductPoint pointFunctor pointSpec)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] sectionsAlgebra preadditiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {B : ClassicalPrestack k} {S : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {V V' : sheafColours (prod S (tuplesDeRham X (Labels.{u} 0)))} [ExactPairing V V']
  (hV : toSkeleton V ∈ connectiveClasses _) (hV' : toSkeleton V' ∈ connectiveClasses _)
  {G : StableHomotopy (isStableCategory_qcoh (prod S (tuplesDeRham X (Labels.{u} 0)))) ⥤
    StableHomotopy (isStableCategory_qcoh (B.prod (pointsStack X (Labels.{u} 0))).deRham)}
  [G.Additive] {c : SheafClasses B.deRham}
  {d : SheafClasses (B.prod (pointsStack X (Labels.{u} 0))).deRham}
  (α : hoPull (prod.snd S _) ⋙ G ≅ hoPull (Tori.tuplePart B _) ⋙ tensorClass
    (pullbackClass (bundlePart X B _) c))
  (β : hoPull (prod.snd S _) ⋙ tensorClass (toSkeleton V) ⋙ G ≅
    hoPull (Tori.tuplePart B _) ⋙ tensorClass d)
  {P : StableHomotopy (isStableCategory_qcoh S) ⥤
    StableHomotopy (isStableCategory_qcoh (B.prod (pointsStack X (Labels.{u} 0))).deRham)}
  (γ : hoPull (prod.fst S _) ⋙ tensorClass (toSkeleton V) ⋙ G ≅ P)
  {A : Type u} [CommRing A] [Algebra k A]
  {M : StableHomotopy (isStableCategory_qcoh (B.prod (pointsStack X (Labels.{u} 0))).deRham)}
  {δ : A →ₐ[k] End M} (θ : P.obj (unitObject S) ≅ M)
  (hδ : ∀ f : End (unitObject S), ∃ a, δ a = θ.inv ≫ P.map f ≫ θ.hom)

include hw hV hV' α β γ hδ in
/-- **Crystals of families are finite along the curve**, over the functions on the family. -/
theorem isFiniteAlong_of_exterior : Joint.IsFiniteAlong δ (openTuples X (Labels.{u} 0)) := by
  intro w' u hu Q m n _ _ _ h i j e e' l q x
  obtain ⟨W, hW, rfl⟩ := hu
  let T := pointsStack X (Labels.{u} 0)
  let r : (deRhamSpec k).obj (op (.of k ((B.prod T).p.obj Q))) ⟶ (B.prod T).deRham :=
    ClassicalPrestack.deRhamMap (pointFunctor _ (𝟙 (pointSpec Q)))
  have hr := (deRhamMap_pointFunctor_tuplePart (B := B) n (⟨0⟩ : Labels.{u} 0)).trans
    (congrArg (_ ≫ (schemeDeRham k).map ·) (functorValue_tupleEntry ⟨0⟩ _ _))
  have hc : pullbackClass r (pullbackClass (bundlePart X B _) c) =
      pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom (B.p.map m).hom).op)
        (pullbackClass (ClassicalPrestack.deRhamMap (pointFunctor B (𝟙 (pointSpec w')))) c) :=
    pullbackClass_bundlePart (X := X) m c
  obtain ⟨s, hs⟩ := exists_finset_exterior hw hV hV' α β γ θ hδ hW e e' h (r := r) hr hc (q := q) x
  exact ⟨s, fun r => hs _ _ (h.derivOperator_pow_apply e e' l r)⟩

end SatakeTheory.MainEquivalence

end
