import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ValuePush
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# Actions of algebras on values of colours

Hecke colours act on half-twisted crystals by functors that are linear over the constants.  So an
algebra that acts on a crystal acts on the values of colours at it, along the curve and at points.

## Main results

* `SatakeTheory.MainEquivalence.exists_valueAction`: values along the curve.
* `SatakeTheory.MainEquivalence.exists_atConstantAction`: restrictions to points of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsTheory DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.Tori
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh underlyingPullback)

noncomputable section

/-- An algebra that acts on the value of a functor at an object by maps of the object acts on the
value of another functor, if a universal transformation leads there. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_action_of_natTrans {k A : Type*}
    [Field k] [CommRing A] [Algebra k A] {K C D E : Type*} [Category* K] [Category* C]
    [Category* D] [Category* E] [Preadditive C] [Preadditive D] [Preadditive E]
    [CategoryTheory.Linear k C] [CategoryTheory.Linear k D] [CategoryTheory.Linear k E]
    {T : K ⥤ C} {J : K ⥤ D} {Φ : C ⥤ E} [Φ.Additive] [Φ.Linear k]
    {Ψ : D ⥤ E} [Ψ.Additive] [Ψ.Linear k] (u : T ⋙ Φ ⟶ J ⋙ Ψ) {F : K}
    (hu : Ψ.IsUniversalArrowTo (u.app F)) (α : A →ₐ[k] End (T.obj F))
    (hα : ∀ a, ∃ g : F ⟶ F, T.map g = α a) :
    ∃ β : A →ₐ[k] End (J.obj F), ∀ a, ∃ g : F ⟶ F, T.map g = α a ∧ J.map g = β a := by
  obtain ⟨β, hβ⟩ := hu.exists_action ((Φ.mapEndAlgHom _).comp α)
  refine ⟨β, fun a => ?_⟩
  obtain ⟨g, hg⟩ := hα a
  refine ⟨g, hg, (hu _).1 ((u.naturality g).symm.trans (Eq.trans ?_ (hβ a)))⟩
  rw [Functor.comp_map, hg]
  rfl

namespace SatakeTheory.Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k] {W V U : ClassicalPrestack k} {K : SSet.{u + 1}}
  (hK : IsStableCategory K) {A : Type u} [CommRing A] [Algebra k A]

/-- **Algebras act on the values of universal transformations** out of tensor products. -/
theorem exists_action_of_isUniversalArrow {f : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {s : W.toBasedCategory ⥤ᵇ U.toBasedCategory} {B : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M : K ⟶ (QCoh U.deRham : SSet.{u + 1})} {P : K ⟶ (QCoh W.deRham : SSet.{u + 1})} {x pr t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj W.deRham)
      ![SSet.const B, M ≫ underlyingPullback (deRhamMap s)] x pr P t)
    {Q : K ⟶ (QCoh V.deRham : SSet.{u + 1})}
    {η : K ⊗ Δ[1] ⟶ (QCoh W.deRham : SSet.{u + 1})} (η₀ : ι₀ ≫ η = P)
    (η₁ : ι₁ ≫ η = Q ≫ underlyingPullback (deRhamMap f))
    (hη : ∀ v : K _⦋0⦌, IsUniversalArrow (underlyingPullback (deRhamMap f)) (d := Q.app _ v)
      (MapEdge.component η η₀ η₁ v)) {F : StableHomotopy hK}
    (α : A →ₐ[k] End ((StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M).obj F))
    (hα : ∀ a, ∃ g : F ⟶ F, (StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M).map g =
      α a) :
    ∃ β : A →ₐ[k] End ((StableHomotopy.map hK (isStableCategory_qcoh V.deRham) Q).obj F),
      ∀ a, ∃ g : F ⟶ F, (StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M).map g = α a ∧
        (StableHomotopy.map hK (isStableCategory_qcoh V.deRham) Q).map g = β a := by
  obtain ⟨i⟩ := nonempty_tensorLeft_iso hK h
  obtain ⟨θ, hθ⟩ := exists_natTrans_pull hK η₀ η₁ hη
  let e : ((StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M ⋙ ofStable U) ⋙ pull s) ⋙
      tensorLeft ((ofStable W).obj (hoObj B)) ≅
        StableHomotopy.map hK (isStableCategory_qcoh W.deRham) P ⋙ ofStable W :=
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pullIso s) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (eqToIso (StableHomotopy.map_comp _ _).symm) _) _ ≪≫ i
  have hu := (Functor.IsUniversalArrowTo.precomp_iff (e.hom.app F) _).2 (hθ F)
  have hu' : (ofStable V ⋙ pull f).IsUniversalArrowTo (e.hom.app F ≫ θ.app F) := fun N =>
    (hu ((ofStable V).obj N)).comp ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _)
  exact Functor.IsUniversalArrowTo.exists_action_of_natTrans
    (T := StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M)
    (J := StableHomotopy.map hK (isStableCategory_qcoh V.deRham) Q)
    (Φ := (ofStable U ⋙ pull s) ⋙ tensorLeft ((ofStable W).obj (hoObj B)))
    (Ψ := ofStable V ⋙ pull f) (e.hom ≫ θ) hu' α hα

end SatakeTheory.Transforms.Crystals

namespace SatakeTheory.MainEquivalence

section Restriction

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : ClassicalPrestack k} {L : StackLine W} {ι : Type u} {A : Type u} [CommRing A] [Algebra k A]

/-- **Algebras act on restrictions** to tuples of points of the curve. -/
theorem exists_atConstantAction (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X))
    {N : HoHalfTwistedProd L (pointsStack X ι)} (β : A →ₐ[k] End ((onGerbeProd L _).obj N)) :
    ∃ γ : A →ₐ[k] End ((onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L x)).obj N)), ∀ a, ∃ f : N ⟶ N,
      (onGerbeProd L _).map f = β a ∧ (onGerbe L).map ((StableHomotopy.map
        (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
          (atConstant L x)).map f) = γ a := by
  have := (isStableCategory_qcoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham).quasicategory
  have hfull : (onGerbeProd L (pointsStack X ι)).Full :=
    (OneLabel.full_faithful_fullSubcomplex_ι _).1
  let s := withConstant x (squareRootGerbe L)
  let R := StableHomotopy.map (isStableCategory_halfTwistedProd L (pointsStack X ι))
    (isStableCategory_halfTwisted L) (atConstant L x)
  have h : atConstant L x ≫ (halfTwisted L).ι = (halfTwistedProd L (pointsStack X ι)).ι ≫
      underlyingPullback (deRhamMap s) := negatedPullback_ι _ _
  let e : onGerbeProd L (pointsStack X ι) ⋙ Crystals.ofStable _ ⋙ Crystals.pull s ≅
      (R ⋙ onGerbe L) ⋙ Crystals.ofStable _ :=
    Functor.isoWhiskerLeft _ (Crystals.pullIso s) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso ((StableHomotopy.map_comp _ _).symm.trans
        ((congrArg (StableHomotopy.map _ _) h.symm).trans (StableHomotopy.map_comp _ _)))) _
  have hu : (Crystals.ofStable _).IsUniversalArrowTo (e.hom.app N) := fun N' =>
    (e.app N).symm.homFromEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _)
  exact Functor.IsUniversalArrowTo.exists_action_of_natTrans (J := R ⋙ onGerbe L) e.hom hu β
    fun a => (onGerbeProd L (pointsStack X ι)).map_surjective (β a)

end Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- **Algebras act on the values of a colour.** -/
theorem exists_valueAction (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) {F : HoHalfTwisted L}
    {A : Type u} [CommRing A] [Algebra k A] (α : A →ₐ[k] End ((onGerbe L).obj F)) :
    ∃ β : A →ₐ[k] End ((onGerbeProd L (pointsStack X (Labels.{u} 0))).obj
        ((StableHomotopy.map _ _ (lift (SSet.const O) (𝟙 _) ≫ b)).obj F)), ∀ a, ∃ f : F ⟶ F,
      (onGerbe L).map f = α a ∧ (onGerbeProd L _).map ((StableHomotopy.map _ _
        (lift (SSet.const O) (𝟙 _) ≫ b)).map f) = β a := by
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have hfull : (onGerbe L).Full := (OneLabel.full_faithful_fullSubcomplex_ι _).1
  obtain ⟨v₀, hv₀, h₀⟩ := exists_colourSection ((fibreMap S hS.choose _).app _
    ((fromSpreadSheaves X BG 0).app _ O))
  have hA : IsAction χ hχ (id : Fin (0 + 1) → Fin (0 + 1))
      (SSet.const ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)) :
        (halfTwisted L : SSet.{u + 1}) ⟶ _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (0 + 1))
      ((lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b) ≫
        crystalsToFibre hG (0 + 1)) := by
    have h := hb.isAction O
    rw [SSet.const_comp] at h
    exact h
  obtain ⟨P, η, η₀, η₁, ⟨x, pr, t, hP⟩, hη⟩ := exists_actionTransformation hG hv₀ hH h₀ hA
  have e₁ : (halfTwistedFst L (pointsStack X (Labels.{u} 0)) ≫ (halfTwistedProd L _).ι) ≫
      Prestack.underlyingPullback (deRhamMap (firstTuple L id)) =
        (halfTwisted L).ι ≫ Prestack.underlyingPullback (deRhamMap (HeckeSlices.firstRoot L)) := by
    rw [halfTwistedFst_ι, Category.assoc]
    refine congrArg ((halfTwisted L).ι ≫ ·) ((Prestack.underlyingPullback_comp _ _).symm.trans ?_)
    exact congrArg Prestack.underlyingPullback (deRhamMap_comp_eq _ _)
  rw [e₁] at hP
  have h := Crystals.exists_action_of_isUniversalArrow (isStableCategory_halfTwisted L) hP η₀ η₁ hη
    α fun a => (onGerbe L).map_surjective (α a)
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwistedProd L _)] at h
  exact h

end SatakeTheory.MainEquivalence

end
