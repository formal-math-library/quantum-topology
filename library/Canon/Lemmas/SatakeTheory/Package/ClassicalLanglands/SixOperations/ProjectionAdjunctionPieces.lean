import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionParts
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ProjectionStarSmooth

/-!
# `p^* ⊣ p_*` for the projections, from factors of pure dimension

Holonomic complexes on `X × Y` are split by the parts `X_n × Y`, on which the projection to `Y` is
a projection again, with `p^*` and `p_*` followed, respectively preceded, by restriction and
extension.  So the adjunctions of the projections from products with factors of pure dimension
glue to the adjunction for any factor.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_starAdjunction`
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- Duality commutes with the direct image along `g`. -/
private def HasDualPush {U T : SmoothVariety k} (g : U ⟶ T) : Prop :=
  Nonempty (P.holDual U ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual T)

/-- The direct images along `g` and `p` compose. -/
private def HasPushComp {U T Y : SmoothVariety k} (g : U ⟶ T) (p : T ⟶ Y) (q : U ⟶ Y) : Prop :=
  Nonempty (P.holPush g ⋙ P.holPush p ≅ P.holPush q)

/-- `p^* ⊣ p_*`. -/
private def HasStarAdjunction {T Y : SmoothVariety k} (p : T ⟶ Y) : Prop :=
  Nonempty (P.holStar p ⊣ P.holPush p)

/-- The adjunction for a morphism from its restrictions to the parts of a finite disjoint cover. -/
private theorem hasStarAdjunction_of_parts {T Y : SmoothVariety k} (p : T ⟶ Y) {ι : Type*}
    [Finite ι] {U : ι → SmoothVariety k} (j : ∀ i, U i ⟶ T)
    [∀ i, IsOpenImmersion (toSchemeHom (j i))]
    (hdisj : Pairwise fun i i' =>
      (toSchemeHom (j i)).opensRange ⊓ (toSchemeHom (j i')).opensRange = ⊥)
    (hcov : ⨆ i, (toSchemeHom (j i)).opensRange = ⊤) (q : ∀ i, U i ⟶ Y) (hq : ∀ i, j i ≫ p = q i)
    (hdual : ∀ i, P.HasDualPush (j i)) (hcomp : ∀ i, P.HasPushComp (j i) p (j i ≫ p))
    (hadj : ∀ i, P.HasStarAdjunction (q i)) : P.HasStarAdjunction p := by
  have e : ∀ i, Nonempty (P.holStar p ⋙ P.holPull (j i) ⊣ P.holPush (j i) ⋙ P.holPush p) := by
    intro i
    obtain ⟨a⟩ := hadj i
    obtain ⟨eDir⟩ := hcomp i
    obtain ⟨eUp⟩ := P.nonempty_holPullComp (j i) p
    obtain ⟨eD⟩ := hdual i
    exact ⟨(a.ofNatIsoLeft
      (Functor.isoWhiskerLeft (P.holDual Y).rightOp
          (Functor.isoWhiskerRight
            (NatIso.op (eUp ≪≫ eqToIso (congrArg P.holPull (hq i)))) (P.holDual _) ≪≫
            Functor.isoWhiskerLeft (P.holPull p).op
              (P.holDualPullIso j hdisj hcov i eD).symm))).ofNatIsoRight
      (eDir ≪≫ eqToIso (congrArg P.holPush (hq i))).symm⟩
  exact ⟨(P.holSplitFamily j hdisj hcov).adjunctionOfParts' (P.holPush p) fun i => (e i).some⟩

/-- **`p^* ⊣ p_*` for every projection**, given that duality commutes with inverse image along
smooth maps of pure relative dimension and with direct image along closed immersions, and that
direct images compose along a closed immersion followed by a projection. -/
theorem nonempty_starAdjunction [IsAlgClosed k]
    (hA3 : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
      SmoothOfRelativeDimension d (toSchemeHom f) →
      Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
        (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))
    (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y))
    (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
      IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holPush g ⋙ P.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
        P.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))
    (X Y : SmoothVariety k) :
    Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      P.holPush (pullbackSnd (toPoint X) (toPoint Y))) :=
  have hdual {U T : SmoothVariety k} (g : U ⟶ T) (hg : IsClosedImmersion (toSchemeHom g)) :
      P.HasDualPush g := closedDual g hg
  have hcomp {U X Y : SmoothVariety k} (g : U ⟶ pullbackVariety (toPoint X) (toPoint Y))
      (hg : IsClosedImmersion (toSchemeHom g)) :
      P.HasPushComp g (pullbackSnd (toPoint X) (toPoint Y))
        (g ≫ pullbackSnd (toPoint X) (toPoint Y)) := graphComp g hg
  have hadj (n : ℕ) (X Y : SmoothVariety k) [SmoothOfRelativeDimension n X.obj.hom] :
      P.HasStarAdjunction (pullbackSnd (toPoint X) (toPoint Y)) :=
    P.nonempty_holStar_adj_holPush_of_pure hA3 n
  hasStarAdjunction_of_parts P (pullbackSnd (toPoint X) (toPoint Y))
    (fun i : PartIndex X => productPart X Y i) (pairwise_disjoint_productPart X Y)
    (iSup_opensRange_productPart X Y)
    (fun i => pullbackSnd (toPoint (dimensionPart X i)) (toPoint Y))
    (fun i => productPart_pullbackSnd X Y i)
    (fun i => hdual _ (isClosedImmersion_productPart X Y i))
    (fun i => hcomp _ (isClosedImmersion_productPart X Y i))
    (fun i => hadj i (dimensionPart X i) Y)

end SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation
