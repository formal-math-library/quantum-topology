import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorLineClass
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TorsorPointFunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalPushedFamily
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.TorsorOfLine

/-!
# The classes of a line bundle of the classifying stack at the torsors of schemes

A torsor of `𝔾ₘ` on a scheme gives a map from the stack of the scheme to the classifying stack.
The pullback of a line bundle along it is the class of a line bundle on the scheme that depends
only on the line of the torsor, naturally in the scheme, and is trivial for the trivial line.

## Main definitions

* `LanglandsSpectral.RankOne.IsTorsorMap`: a map classifying the torsors at the points.

## Main results

* `LanglandsSpectral.RankOne.exists_isTorsorMap`: it exists.
* `LanglandsSpectral.RankOne.exists_classifiedClasses`: the classes of its pullbacks.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Algebra.Smooth k (LaurentPolynomial k)]
  {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}

variable (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _) {Z : Prestack k}
  (ψt : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj)

/-- A map from the stack of a scheme that is the map of the torsors at the points. -/
abbrev IsTorsorMap {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (P : SchemeTorsor (multiplicativeGroup k) Y) (g : F.obj Y ⟶ Z) : Prop :=
  AreNaturallyEquivalentOver Z.obj.hom (η.app Y ≫ g.hom).left
    (nerveMap (pointTorsors P) ≫ ψt.left)

/-- **Every torsor has such a map.** -/
theorem exists_isTorsorMap (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (hZ : IsDerivedStack Z.obj) {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (P : SchemeTorsor (multiplicativeGroup k) Y) : ∃ g : F.obj Y ⟶ Z, IsTorsorMap η ψt P g := by
  have := animatedAlgebras.quasicategory k
  let t : (schemeOrdinaryPoints k).obj Y ⟶
      (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints :=
    Over.homMk (nerveMap (pointTorsors P)) ((Category.assoc _ _ _).symm.trans rfl)
  obtain ⟨g, hg⟩ :=
    ((hη Y).2.2 Z.obj Z.property hZ).exists_comp_areNaturallyEquivalentOver Z.property (t ≫ ψt)
  exact ⟨ObjectProperty.homMk g, hg⟩

variable {η ψt}

/-- Maps of torsors along a map of schemes give homotopic maps of the stacks. -/
theorem IsTorsorMap.pullbackClass_eq (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (hZ : IsDerivedStack Z.obj) {Y Y' : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {h : Y' ⟶ Y}
    {P : SchemeTorsor (multiplicativeGroup k) Y} {P' : SchemeTorsor (multiplicativeGroup k) Y'}
    (e : SchemeTorsor.MapOver h P' P) {g : F.obj Y ⟶ Z} {g' : F.obj Y' ⟶ Z}
    (hg : IsTorsorMap η ψt P g) (hg' : IsTorsorMap η ψt P' g') (c : SheafClasses Z) :
    pullbackClass g' c = pullbackClass (F.map h) (pullbackClass g c) := by
  have := animatedAlgebras.quasicategory k
  have hq := leftFibrations.isCoCartesianFibration Z.property
  have := Z.property.innerFibration
  obtain ⟨θ, hθ⟩ := exists_pointTorsors_natTrans e
  let d := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y')
  let ι := CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map h)
  have e₁ : AreNaturallyEquivalentOver Z.obj.hom
      ((nerveMap ι ≫ nerveMap (pointTorsors P)) ≫ ψt.left)
      (nerveMap (pointTorsors P') ≫ ψt.left) :=
    LanglandsStatement.ProjectiveLine.areNaturallyEquivalentOver_of_natTrans
      (LocallyTrivialTorsor.forget k _) Z.property ψt θ
      (d := d) rfl rfl (hθ.trans (eqToHom_refl _ rfl).symm)
  have e₂ : AreNaturallyEquivalentOver Z.obj.hom (η.app Y' ≫ (F.map h ≫ g).hom).left
      (η.app Y' ≫ g'.hom).left := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_
      (CatTransfer.areNaturallyEquivalentOver_symm hq hg')
    refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_ e₁
    have hn : nerveMap ι ≫ (η.app Y).left = (η.app Y').left ≫ (F.map h).hom.left :=
      congrArg CommaMorphism.left (η.naturality h)
    have hL : nerveMap ι ≫ (η.app Y ≫ g.hom).left = (η.app Y' ≫ (F.map h ≫ g).hom).left :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom.left) hn)).trans
        (Category.assoc _ _ _)
    have hR : nerveMap ι ≫ nerveMap (pointTorsors P) ≫ ψt.left =
        (nerveMap ι ≫ nerveMap (pointTorsors P)) ≫ ψt.left := (Category.assoc _ _ _).symm
    exact (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) hL hR).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap ι) hg)
  have e₃ := ((hη Y').2.2 Z.obj Z.property hZ).areNaturallyEquivalentOver Z.property e₂
  rw [pullbackClass_pullbackClass]
  exact (DFunLike.congr_fun
    (pullbackClass_eq_of_areNaturallyEquivalentOver (f := F.map h ≫ g) (g := g') e₃) c).symm

omit [CharZero k] [Algebra.Smooth k (LaurentPolynomial k)] in
/-- Torsors with lines of classes that agree after pullback have a map over the map of schemes. -/
theorem exists_mapOver_of_along_eq {Y Y' : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (f : Y' ⟶ Y)
    (P : SchemeTorsor (multiplicativeGroup k) Y) (P' : SchemeTorsor (multiplicativeGroup k) Y')
    (e : Scheme.LineClass.along f (Scheme.LineClass.mk _ P.isInvertible_characterLine) =
      Scheme.LineClass.mk _ P'.isInvertible_characterLine) :
    Nonempty (SchemeTorsor.MapOver f P' P) := by
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1
    ((Scheme.LineClass.pullback_mk f.left _).symm.trans e)
  let φ := (Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _ i.hom
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv
      P.characterLine P'.characterLine).symm φ) := by
    rw [Equiv.symm_apply_apply]
    infer_instance
  exact ⟨(SchemeTorsor.existsUnique_mapOver_of_lineHom φ).exists.choose⟩

/-- **The classes at torsors**: natural in the scheme and trivial at trivial lines. -/
theorem exists_classifiedClasses (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (hZ : IsDerivedStack Z.obj)
    {ψ : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
    (hψ : ∀ X, Function.Injective (ψ X))
    (hψs : ∀ (X : (qcsSchemes k).FullSubcategory)
      (N : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌),
      IsLineBundle (F.obj X.obj) N → ∃ a, ψ X a = sheafClass N)
    (hψn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
      ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Z L) :
    ∃ β : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass → X.obj.left.LineClass,
      (∀ (X : (qcsSchemes k).FullSubcategory) (P : SchemeTorsor (multiplicativeGroup k) X.obj)
        (g : F.obj X.obj ⟶ Z), IsTorsorMap η ψt P g →
          ψ X (β X (Scheme.LineClass.mk _ P.isInvertible_characterLine)) =
            pullbackClass g (sheafClass L)) ∧
      (∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
        β Y (Scheme.LineClass.along f.hom a) = Scheme.LineClass.along f.hom (β X a)) ∧
      ∀ X : (qcsSchemes k).FullSubcategory, β X 1 = 1 := by
  have hP : ∀ (X : (qcsSchemes k).FullSubcategory) (a : X.obj.left.LineClass),
      ∃ P : SchemeTorsor (multiplicativeGroup k) X.obj,
        Scheme.LineClass.mk _ P.isInvertible_characterLine = a := fun X a => by
    obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective a
    obtain ⟨P, ⟨i⟩⟩ := SchemeTorsor.exists_characterLine_iso hN
    exact ⟨P, Scheme.LineClass.mk_eq_mk_iff.2 ⟨i⟩⟩
  choose P hP using hP
  choose g hg using fun X a => exists_isTorsorMap η ψt hη hZ (P X a)
  choose β hβ using fun (X : (qcsSchemes k).FullSubcategory) (a : X.obj.left.LineClass) =>
    hψs X _ (hL.pullback (g X a))
  have key : ∀ {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) (a : X.obj.left.LineClass)
      (P' : SchemeTorsor (multiplicativeGroup k) Y.obj) (g' : F.obj Y.obj ⟶ Z),
      IsTorsorMap η ψt P' g' →
      Scheme.LineClass.along f.hom a = Scheme.LineClass.mk _ P'.isInvertible_characterLine →
      pullbackClass g' (sheafClass L) = ψ Y (Scheme.LineClass.along f.hom (β X a)) := by
    intro X Y f a P' g' hg' he
    obtain ⟨m⟩ := exists_mapOver_of_along_eq f.hom (P X a) P' ((hP X a).symm ▸ he)
    rw [hψn, hβ, (hg X a).pullbackClass_eq hη hZ m hg', pullbackClass_sheafClass (g X a)]
  have hnat : ∀ {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) (a : X.obj.left.LineClass),
      β Y (Scheme.LineClass.along f.hom a) = Scheme.LineClass.along f.hom (β X a) :=
    fun {X Y} f a => hψ Y (((hβ Y _).trans (pullbackClass_sheafClass _ _).symm).trans
      (key f a _ _ (hg Y _) (hP Y _).symm))
  refine ⟨β, fun X P' g' hg' => ?_, fun X Y f a => hnat f a, fun X => ?_⟩
  · have h := key (𝟙 X) (Scheme.LineClass.mk _ P'.isInvertible_characterLine) P' g' hg'
    rw [ObjectProperty.FullSubcategory.id_hom] at h
    simp only [Scheme.LineClass.along, Over.id_left, Scheme.LineClass.pullback_id] at h
    exact (h trivial).symm
  · let u : X ⟶ 𝟙_ (qcsSchemes k).FullSubcategory := toUnit X
    have : Subsingleton (𝟙_ (qcsSchemes k).FullSubcategory).obj.left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [← Scheme.LineClass.along_one u.hom, hnat u 1,
      Scheme.LineClass.eq_one_of_subsingleton (β _ 1), Scheme.LineClass.along_one]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
