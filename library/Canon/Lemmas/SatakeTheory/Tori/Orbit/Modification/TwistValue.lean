import Canon.Lemmas.SatakeTheory.Tori.Modification.DegreeShift
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.CharacterClass

/-!
# Values of Poincaré bundles at twisted bundles

Let `l` be a homomorphism from the multiplicative group to a commutative group `G`. Twisting a
`G`-bundle at a point of the curve along the translations through `l` multiplies the value of a
Poincaré bundle in the line bundle of a character `χ` by the value at the point of the universal
local system, to the power by which `l` followed by `χ` acts.

## Main results

* `SatakeTheory.Tori.familyClassAt_pointFunctor`: the values at the torsors at points of the curve.
* `SatakeTheory.Tori.familyClassAt_heckeTwist`: the values at twisted bundles.
* `SatakeTheory.Tori.familyClassAt_heckeModified`: the values along modifications that are twists.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.Operators AlgebraicGeometry AlgebraicGeometry.TrivialisedTorsor ClassicalLanglands
  DerivedGeometry LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

section Translation

variable {B : Scheme.{u}} {G G' G₁ : Over B} [GrpObj G] [GrpObj G₁] (l : G' ⟶ G)

/-- Translations through a homomorphism, followed by a character. -/
theorem translation_comp (χ : G ⟶ G₁) [IsMonHom χ] :
    lift (fst G G' ≫ χ) (snd G G' ≫ l ≫ χ) ≫ μ = translation l ≫ χ := by
  rw [← Hom.mul_def, translation, MonObj.mul_comp, Category.assoc]

end Translation

attribute [local instance] isMonHom_one

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z W : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Y : ClassicalPrestack k} (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
  (h : W ⟶ localSystems X Z) (T : W ⟶ Y.deRham) (D : OffDiagonal X (multiplicativeGroup k))

/-- **The values at the torsors at points of the curve** are powers of the universal local system
there. -/
theorem familyClassAt_pointFunctor
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) (hm : IsGroupTensorMap m)
    (y : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)
    {ω : multiplicativeGroup k ⟶ multiplicativeGroup k} [IsMonHom ω] {n n' : ℕ}
    (e : ω * 𝟙 _ ^ n' = 𝟙 _ ^ n) :
    familyClassAt hW h P T (y.comp D.pointFunctor) ω *
        universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap y) ^ n' =
      universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap y) ^ n := by
  have h₁ : familyClassAt hW h P T (y.comp D.pointFunctor) (𝟙 (multiplicativeGroup k)) =
      universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap y) := by
    obtain ⟨α⟩ := nonempty_hom_bunStackMap_id X (multiplicativeGroup k)
    have e₁ : ((y.comp D.pointFunctor).comp (BasedFunctor.id _)).comp (bunLineMap X) =
        y.comp (D.pointFunctor.comp (bunLineMap X)) :=
      (congrArg (BasedFunctor.comp · (bunLineMap X)) (BasedFunctor.comp_id _)).trans
        (BasedFunctor.comp_assoc _ _ _)
    exact (familyClass_deRhamMap_eq hW h T (BasedCategory.whiskerRight
      (BasedCategory.whiskerLeft (y.comp D.pointFunctor) α) (bunLineMap X))).symm.trans
        ((congrArg (fun F => familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F)) e₁).trans
          ((congrArg (familyClass hW h P) (deRhamMap_comp_assoc T y _)).trans
            (familyClass_abelJacobi hP hW h _)))
  have := isMonHom_mul_pow ω (𝟙 (multiplicativeGroup k)) n'
  rw [← h₁, ← familyClassAt_mul_pow hW h T _ hP hm ω (𝟙 _) n' rfl,
    familyClassAt_mul_pow hW h T _ hP hm 1 (𝟙 _) n ((one_mul _).trans e.symm),
    familyClassAt_one hW h T _ hP hm, one_mul]

variable [IsSeparated X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsCommMonObj G]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  (l : multiplicativeGroup k ⟶ G) [IsMonHom l]

/-- **The values at twisted bundles.** -/
theorem familyClassAt_heckeTwist (hP : HasPoincareLaws L a m P) (hm : IsGroupTensorMap m)
    (g : Y.toBasedCategory ⥤ᵇ (heckeStack X G PUnit.{u + 1}).toBasedCategory)
    (χ : G ⟶ multiplicativeGroup k) [IsMonHom χ] :
    familyClassAt hW h P T (g.comp (heckeTwist D (translation l))) χ =
      familyClassAt hW h P T (g.comp (heckeSource X G PUnit.{u + 1})) χ *
        familyClassAt hW h P T (g.comp ((heckePoint X G).comp D.pointFunctor)) (l ≫ χ) := by
  obtain ⟨α⟩ := nonempty_heckeSource_hom (X := X) (G := G) D
  obtain ⟨β⟩ := nonempty_heckePoint_hom (X := X) (G := G) D
  let E := g.comp (heckeProduct D)
  have h₀ : familyClassAt hW h P T (g.comp (heckeTwist D (translation l))) χ =
      familyClassAt hW h P T E (translation l ≫ χ) := by
    refine Eq.trans ?_ (familyClassAt_comp hW h P T E (translation l) χ rfl)
    exact congrArg (familyClassAt hW h P T · χ) (BasedFunctor.comp_assoc _ _ _).symm
  have h₁ : familyClassAt hW h P T (g.comp (heckeSource X G PUnit.{u + 1})) χ =
      familyClassAt hW h P T E (fst _ _ ≫ χ) := by
    refine (familyClassAt_eq_of_hom hW h P T (BasedCategory.whiskerLeft g α) χ).trans
      (Eq.trans ?_ (familyClassAt_comp hW h P T E (fst _ _) χ rfl))
    exact congrArg (familyClassAt hW h P T · χ) (BasedFunctor.comp_assoc _ _ _).symm
  have h₂ : familyClassAt hW h P T (g.comp ((heckePoint X G).comp D.pointFunctor)) (l ≫ χ) =
      familyClassAt hW h P T E (snd _ _ ≫ l ≫ χ) := by
    refine (familyClassAt_eq_of_hom hW h P T (BasedCategory.whiskerLeft g β) (l ≫ χ)).trans
      (Eq.trans ?_ (familyClassAt_comp hW h P T E (snd _ _) (l ≫ χ) rfl))
    exact congrArg (familyClassAt hW h P T · (l ≫ χ)) (BasedFunctor.comp_assoc _ _ _).symm
  rw [h₀, h₁, h₂]
  exact familyClassAt_mul hW h T E hP hm _ _ (translation_comp l χ)

/-- **The eigen property of Poincaré bundles along modifications that are twists**: the values at
the two bundles differ by powers of the universal local system at the point of the curve. -/
theorem familyClassAt_heckeModified {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
    [HopfAlgebra k H] [IsCommMonObj (hopfGroup k H)] [IsAffineHom (hopfGroup k H).hom]
    [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
    {Z W : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} {D : OffDiagonal X (multiplicativeGroup k)}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) (hm : IsGroupTensorMap m)
    {Y : ClassicalPrestack k} (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z) (T : W ⟶ Y.deRham) (l : multiplicativeGroup k ⟶ hopfGroup k H)
    [IsMonHom l]
    {g : Y.toBasedCategory ⥤ᵇ (heckeStack X (hopfGroup k H) PUnit.{u + 1}).toBasedCategory}
    (hg : ∀ a, _root_.IsReduced (Y.p.obj a) → IsTwist D (lift_id_one_translation l) (g.obj a))
    (χ : hopfGroup k H ⟶ multiplicativeGroup k) [IsMonHom χ] {n n' : ℕ}
    (e : (l ≫ χ) * 𝟙 _ ^ n' = 𝟙 _ ^ n) :
    familyClassAt hW h P T (g.comp (heckeModified X _ PUnit.{u + 1})) χ *
        universalClass hW L h
          (T ≫ ClassicalPrestack.deRhamMap (g.comp (heckePoint X (hopfGroup k H)))) ^ n' =
      familyClassAt hW h P T (g.comp (heckeSource X _ PUnit.{u + 1})) χ *
        universalClass hW L h
          (T ≫ ClassicalPrestack.deRhamMap (g.comp (heckePoint X (hopfGroup k H)))) ^ n := by
  obtain ⟨α, hα, hnat⟩ := exists_hom_of_isTwist D (lift_id_one_translation l) hg
  have e₁ : ∀ F : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap
        (F.comp ((bunStackMap X χ).comp (bunLineMap X)))) = familyClassAt hW h P T F χ :=
    fun F => congrArg (fun K => familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap K))
      (BasedFunctor.comp_assoc F (bunStackMap X χ) (bunLineMap X)).symm
  have h₀ := familyClass_eq_of_reduced hW h P T α hα hnat ((bunStackMap X χ).comp (bunLineMap X))
  rw [e₁, e₁, familyClassAt_heckeTwist hW h T D l hP hm g χ,
    ← BasedFunctor.comp_assoc g (heckePoint X (hopfGroup k H)) D.pointFunctor] at h₀
  rw [← h₀, mul_assoc]
  exact congrArg (_ * ·) (familyClassAt_pointFunctor hW h T D hP hm
    (g.comp (heckePoint X (hopfGroup k H))) e)

end SatakeTheory.Tori

end
