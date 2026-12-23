import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ConstantFamilies
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HomotopicChains
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Families of sheaves along an isogeny and a point of affine space

Let a functor take chains of modifications with a point of affine space to chains of another group.
When it extends to a larger affine space, constant on the affine space of each chain over an
algebraically closed field and equal to an isogeny at the point zero, inverse images of families of
sheaves along it are those along the isogeny.

## Main definitions

* `MainEquivalence.coordinateChange`: changes of coordinates on the local Hecke spaces.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_coordinateMap_isogeny`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  LanglandsStatement DerivedGeometry AlgebraicGeometry HopfAlgebra SatakeTheory LanglandsTheory
  SatakeTheory.LocalHecke LanglandsSpectral LanglandsTheory.Hecke

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {X : Over (Spec (CommRingCat.of k))}
  {n m : ℕ}

section Coordinates

variable [IsProper X.hom]
  {b : (chainCoordinates k H₁ X m).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X}
  (hb : b ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X m))
  (S : chainCoordinates k H₁ X n ⟶ chainCoordinates k H₁ X m)

/-- **A change of coordinates** on the local Hecke spaces. -/
abbrev coordinateChange : (coordinateSpace k H₁ X n).left ⟶ (coordinateSpace k H₁ X m).left :=
  (elementsOverMap (automorphicPoints.toChains k H₁ X) S).left

theorem coordinateChange_hom : coordinateChange S ≫ (coordinateSpace k H₁ X m).hom =
    (coordinateSpace k H₁ X n).hom :=
  elementsOverMap_fst _ _

theorem coordinateChange_toOperation : (coordinateChange S ≫ coordinateMap hb) ≫
    automorphicPoints.toOperation k H₂ X = elementOperation _ := by
  rw [Category.assoc, coordinateMap_toOperation, ← Category.assoc, coordinateChange_hom]

theorem coordinateChange_toAlgebras : (coordinateChange S ≫ coordinateMap hb) ≫
    automorphicPoints.toAlgebras k H₂ X = elementAlgebras _ := by
  rw [Category.assoc, coordinateMap_toAlgebras, ← Category.assoc, coordinateChange_hom]

theorem coordinateChange_toChains : (coordinateChange S ≫ coordinateMap hb) ≫
    automorphicPoints.toChains k H₂ X =
      pullback.snd _ _ ≫ nerveMap (NatTrans.mapElements S ⋙ b) := by
  rw [Category.assoc, coordinateMap_toChains, ← Category.assoc, elementsOverMap_snd, Category.assoc]
  rfl

end Coordinates

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [IsSmoothProjectiveCurve X.hom]
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {b : (chainCoordinates k H₁ X n).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X}
  (hb : b ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X n))
  {b' : (chainCoordinates k H₁ X m).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X}
  (hb' : b' ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X m))
  (hc : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {E E' : RootedChainPoint.{u, u + 1} k H₁ X} (m : E ⟶ E')
    (_ : E.chain.algebra ≅ CommAlgCat.of k K) (x : E'.chain.algebra), IsIso m.chain.operation →
      BunUnipotent.IsFreeExtension m.chain.map (fun _ : Fin 1 => x) →
        ∀ z : (chainCoordinates k H₁ X _).obj E',
          ∃ φ : b'.obj ⟨E', z⟩ ⟶ b'.obj ((zeroElement k H₁ X _).obj E'),
            (RootedChainPoint.toBase k H₂ X).IsHomLift
              (𝟙 ((RootedChainPoint.toBase k H₁ X).obj E')) φ)
  (S : chainCoordinates k H₁ X n ⟶ chainCoordinates k H₁ X m) (β : NatTrans.mapElements S ⋙ b' ⟶ b)
  (hβ : ∀ A, (RootedChainPoint.toBase k H₂ X).IsHomLift
    (𝟙 ((elementBase (chainCoordinates k H₁ X n)).obj A)) (β.app A))
  {φ : H₂ →ₐc[k] H₁} (t : DetTransfer.{u, u + 1} φ)
  (α : zeroElement k H₁ X m ⋙ b' ⟶ rootedFunctor t X)
  (hα : ∀ A, (RootedChainPoint.toBase k H₂ X).IsHomLift
    (𝟙 ((RootedChainPoint.toBase k H₁ X).obj A)) (α.app A))

include hH₁ hH₂ hb' hc hβ hα

/-- **Inverse images of families of sheaves along an isogeny and a point of affine space** are
those along the isogeny. -/
theorem areNaturallyEquivalentOver_coordinateMap_isogeny :
    AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      (sheafFamily.pullback (coordinateMap hb) (coordinateMap_toOperation hb)
        (coordinateMap_toAlgebras hb))
      (localHeckePullback t X ≫ datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) := by
  have hL₂ := (leftFibrations_chains (X := X) hH₂).1
  have hq := (isChainDatum_coordinateSpace k H₁ X n).isCoCartesianFibration hH₁
  have := hq.1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH₁).1
  have hω : coordinateChange S ≫ elementOperation (chainCoordinates k H₁ X m) =
      elementOperation (chainCoordinates k H₁ X n) := by
    rw [← Category.assoc, coordinateChange_hom]
  have ha : coordinateChange S ≫ elementAlgebras (chainCoordinates k H₁ X m) =
      elementAlgebras (chainCoordinates k H₁ X n) := by
    rw [← Category.assoc, coordinateChange_hom]
  have e₁ : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      (sheafFamily.pullback (coordinateChange S ≫ coordinateMap hb')
        (coordinateChange_toOperation hb' S) (coordinateChange_toAlgebras hb' S))
      (sheafFamily.pullback (coordinateMap hb) (coordinateMap_toOperation hb)
        (coordinateMap_toAlgebras hb)) := by
    refine areNaturallyEquivalentOver_sheafPullback_of_natTrans hL₂
      (q := elementBase (chainCoordinates k H₁ X n)) (congrArg (NatTrans.mapElements S ⋙ ·) hb') hb
        β hβ (c := pullback.snd _ _) ?_ (coordinateChange_toChains hb' S)
          (coordinateMap_toChains hb) _ _ _ _
    rw [← comp_lift, Category.assoc]
    exact (congrArg ((coordinateSpace k H₁ X n).hom ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (RootedChainPoint.toBase k H₁ X
        : RootedChainPoint.{u, u + 1} k H₁ X ⥤ _)) pullback.condition).trans
          (Category.assoc _ _ _)))
  have e₂ : AreNaturallyEquivalentOver (sheafFamily.proj (automorphicPoints.toOperation k H₁ X)
        (automorphicPoints.toAlgebras k H₁ X))
      (sheafFamily.pullback (zeroMap hb') (zeroMap_toOperation hb') (zeroMap_toAlgebras hb'))
      (localHeckePullback t X) :=
    areNaturallyEquivalentOver_sheafPullback_of_natTrans hL₂
      (q := RootedChainPoint.toBase k H₁ X) (congrArg (zeroElement k H₁ X m ⋙ ·) hb')
        (rootedFunctor_toBase t X) α hα (c := automorphicPoints.toChains k H₁ X) pullback.condition
          (zeroMap_toChains hb') (pullback.lift_snd _ _ _) _ _ _ _
  have e₃ := CatTransfer.areNaturallyEquivalentOver_comp_right
    (r := datumSheaves.proj (coordinateSpace k H₁ X n).hom)
    (sheafFamily.pullback (coordinateChange S) hω ha) (sheafFamily.pullback_proj _ _ _)
    (areNaturallyEquivalentOver_coordinateMap hH₁ hb' hc hH₂)
  have e₄ : datumSheaves.fromChains (coordinateSpace k H₁ X m).hom ≫
      sheafFamily.pullback (coordinateChange S) hω ha =
      datumSheaves.fromChains (coordinateSpace k H₁ X n).hom :=
    sheafFamilyPullback_comp (coordinateChange_hom S) _ _ _ _ _ _
  rw [sheafFamilyPullback_comp rfl _ _ hω ha (coordinateChange_toOperation hb' S)
    (coordinateChange_toAlgebras hb' S), Category.assoc, e₄] at e₃
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq e₁)
    (CatTransfer.areNaturallyEquivalentOver_trans hq e₃
      (CatTransfer.areNaturallyEquivalentOver_comp_right
        (datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) (datumSheaves.fromChains_proj _)
          e₂))

/-- Half-twisted sheaves pulled back along an isogeny and a point of affine space. -/
theorem areNaturallyEquivalentOver_halfTwisted_isogeny {K : SSet.{u + 1}}
    (T : K ⟶ automorphicFamily k H₂ X) :
    AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      (T ≫ (automorphicFamily k H₂ X).ι ≫ sheafFamily.pullback (coordinateMap hb)
        (coordinateMap_toOperation hb) (coordinateMap_toAlgebras hb))
      ((T ≫ isogenyPullback t X) ≫ (automorphicFamily k H₁ X).ι ≫
        datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) :=
  CatTransfer.areNaturallyEquivalentOver_comp_left (T ≫ (automorphicFamily k H₂ X).ι)
    (areNaturallyEquivalentOver_coordinateMap_isogeny hH₁ hH₂ hb hb' hc S β hβ t α hα)

end MainEquivalence

end
