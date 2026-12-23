import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.SkyscraperActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeenValues

/-!
# Half-twisted crystals at a point of the curve

Exterior products with the skyscraper crystal at a point of the curve embed the half-twisted
crystals on the stack of bundles into those on its product with the curve, compatibly with Hecke
actions.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointEmbedding`: these exterior products.
* `SatakeTheory.MainEquivalence.PointEmbedding.nonempty_action_iso`: Hecke actions.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {B : ClassicalPrestack k}

/-- **The exterior products** of half-twisted crystals with the skyscraper crystal at the point
`z`. -/
structure PointEmbedding (L : StackLine B) (z : point k ⟶ tuplesDeRham X (Labels.{u} 0)) where
  /-- The tensor product of crystals. -/
  tensor : _
  isTensorProduct : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham).IsTensorProduct tensor
  /-- The skyscraper crystal. -/
  crystal : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌
  /-- It is the image of the ground field. -/
  unit : 𝟙_ _ ⟶ (colourPullback z).obj ((toSheafColours _).obj (hoObj crystal))
  isUniversalArrowTo_unit : (colourPullback z).IsUniversalArrowTo unit
  /-- The tensor product with it. -/
  product : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))
  product_comp : product ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
    ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) _)).app _ crystal)) ≫ tensor

/-- The exterior product with the skyscraper crystal. -/
abbrev PointEmbedding.functor {L : StackLine B} {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (E : PointEmbedding L z) :
    HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) :=
  hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
    (isStableCategory_halfTwistedProd L _) E.product

end

theorem nonempty_pointEmbedding {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {B : ClassicalPrestack k}
    (L : StackLine B) (z : point k ⟶ tuplesDeRham X (Labels.{u} 0)) :
    Nonempty (PointEmbedding L z) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hm
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
  obtain ⟨N, θ, hθ⟩ := exists_universalSheaf (hm := hm) (isUniversallyLeftAdjointable_toTuples X z)
    (𝟙_ _)
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT₀ N
  exact ⟨⟨T₀, hT₀, N, θ, hθ, e, he⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)} (E : PointEmbedding L z)

/-- **Hecke actions at a point** become those over the curve. -/
theorem PointEmbedding.nonempty_action_iso (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS.1 hG b) (hz : deRhamMap (withConstant p (squareRootGerbe L)) ≫
      Tori.tuplePart (squareRootGerbe L) _ = toPoint _ ≫ z)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha : IsSheafAction hS.1 hG O a) :
    Nonempty (hoActionAtPoint b p O ⋙ E.functor ≅ E.functor ⋙ StableHomotopy.map _ _ a) :=
  nonempty_skyscraper_action_iso (hS := hS) hH hb hz E.isTensorProduct E.isUniversalArrowTo_unit
    E.product_comp ha

end SatakeTheory.MainEquivalence

end
