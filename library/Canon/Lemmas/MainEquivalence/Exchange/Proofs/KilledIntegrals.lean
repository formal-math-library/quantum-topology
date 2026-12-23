import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CurveCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.HalfTwistedIntegrals
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PointIntegrals
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.FixedPointValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.Representations

/-!
# Integrals of colours over the curve keep the crystals killed at a point

Consider the half-twisted crystals on the stack of bundles whose values of all representations at a
point of the curve are killed there by the Whittaker character.  The integrals of Hecke functors
over the curve keep them, if Hecke functors at other points keep the crystals killed at this point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.MainEquivalence.sheafClass_valuesAlong`: products with crystals on the curve.
* `SatakeTheory.MainEquivalence.killedAt_of_isColourIntegral`: integrals are killed.
* `SatakeTheory.MainEquivalence.killedAt_satakeAt_of_isColourIntegral`: so are their values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.CoarseFunctor
  MonoidalCategory CartesianMonoidalCategory HopfAlgebra
open CategoryTheory.Limits (IsZero)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh pullbackClass pullbackClass_sheafClass
  qcohMonoidal quasicategory_qcoh sheafClass)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- Values of colours along the curve, as crystals. -/
theorem ofHalfTwistedProd_map₂_obj {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
    {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k}
    (a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) (T : HoHalfTwisted L) :
    (ofHalfTwistedProd L _).obj (((StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) a).obj
        (hoObj O)).obj T) = (valuesAlong a O).obj T := by
  rw [StableHomotopy.map₂_obj]
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG a)

include hH ha

/-- **Values of products with crystals on the curve** are products. -/
theorem sheafClass_valuesAlong
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O' = pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O)
    (T : HoHalfTwisted L) : sheafClass ((valuesAlong a O').obj T).as.as =
      pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass N) *
        sheafClass ((valuesAlong a O).obj T).as.as := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT₀ N
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))).quasicategory
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham
  have h := (ha.areNaturallyEquivalent_tensor hS.2.1 hL hA hT₀ he hO).comp_right
    (halfTwistedProd L _).ι
  refine (sheafClass_app_eq h T.as.as).trans ((congrArg (fun f => sheafClass (f.app _
    ((lift (SSet.const O) (𝟙 _) ≫ a).app _ T.as.as))) he).trans
      ((Tori.sheafClass_lift_tensor hT₀ _ _ _).trans ?_))
  rw [const_app_zero, ← pullbackClass_sheafClass, mul_comm]
  rfl

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {y : testScheme (CommAlgCat.of k k) ⟶ X} {s : X.left.presheaf.stalk (ratPointImage (ratPoint y))}
  {hs : IsUniformizerAt (ratPoint y) s} {ι : Type u} [Finite ι] {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁]
  [AddCommGroup Λ₂] {D : CellDatum k H ι Λ₁ Λ₂} {b : D.P.Base} {m : ι → ℤ} {T T' : HoHalfTwisted L}

/-- **Integrals of colours are killed at a point** if the values there are killed and the values at
other points have no coefficients. -/
theorem killedAt_of_isColourIntegral
    (h₁ : ∀ (V : RepresentationSheaf X η) (P : OffPoint (hopfGroup k H) (pointCover hs))
      (_ : Algebra.Smooth k P.algebra) (z : testScheme P.algebra ⟶ X),
        ratPointImage (ratPoint y) ∉ Set.range z.left →
          HasNoCoefficientAt hs D b m ((valuesAlong a V.1).obj T) P z)
    (hT : ∀ V, killedAt L hs D b m ((satakeAt η a (fun _ => y) V).obj T))
    (h : IsColourIntegral η a T T') : killedAt L hs D b m T' := by
  intro P _ c hc
  obtain ⟨V, N, O, ζ, hO, hζ⟩ := h
  obtain ⟨ζ', hζ'⟩ := exists_isUniversalArrowTo_bundlePart hζ
  have hE := (congrArg (fun E => sheafClass E.as.as) (ofHalfTwistedProd_map₂_obj a O T)).trans
    (sheafClass_valuesAlong hH (hS := hS) ha hO T)
  have hF (i : CommAlgCat.of k k ⟶ (squareRootGerbe L).p.obj c.point) :
      haveI : Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj
        (rootWithPoint c.point (testHom i ≫ y))) := hc
      IsZero ((Joint.coefficient (rootWithPoint c.point (testHom i ≫ y))
        (toOrbit D b m 0 P.algebra ≫ c.hom.map).hom
          (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra))).obj ((valuesAlong a V.1).obj T)) := by
    obtain ⟨j⟩ := nonempty_actionAtPoint_chartRestriction_iso a V.1 y c.point i
    exact (hT V P _ c hc).of_iso (((Joint.moduleCrystal k ((squareRootGerbe L).p.obj c.point)).inv ⋙
      Joint.exponentialTwist (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra)) ⋙
        Joint.directImage (toOrbit D b m 0 P.algebra ≫ c.hom.map).hom).mapIso (j.app T).symm)
  have key := c.isZero_coefficient_integral hE hζ' hF (h₁ V)
  exact key

variable (hHd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)

include hHd hη in
/-- **Integrals of colours keep the crystals with all values at a point killed there**, if values of
killed crystals at other points have no coefficients. -/
theorem killedAt_satakeAt_of_isColourIntegral
    (h₁ : ∀ {F}, killedAt L hs D b m F → ∀ (V : RepresentationSheaf X η)
      (P : OffPoint (hopfGroup k H) (pointCover hs)) (_ : Algebra.Smooth k P.algebra)
      (z : testScheme P.algebra ⟶ X), ratPointImage (ratPoint y) ∉ Set.range z.left →
        HasNoCoefficientAt hs D b m ((valuesAlong a V.1).obj F) P z)
    (hT : ∀ V, killedAt L hs D b m ((satakeAt η a (fun _ => y) V).obj T))
    (h : IsColourIntegral η a T T') (V : RepresentationSheaf X η) :
    killedAt L hs D b m ((satakeAt η a (fun _ => y) V).obj T') :=
  killedAt_of_isColourIntegral hH (hS := hS) ha (h₁ (hT V)) (fun W P _ c _ => by
    obtain ⟨U, ⟨i⟩⟩ := exists_satakeAt_comp_iso hH hη (hS := hS) ha (fun _ => y) V W
    exact (hT U P _ c _).of_iso ((c.coefficient _).mapIso (i.app T).symm))
      (h.pointAction hH hHd hη (hS := hS) ha (fun _ => y) V.1)

end SatakeTheory.MainEquivalence

end
