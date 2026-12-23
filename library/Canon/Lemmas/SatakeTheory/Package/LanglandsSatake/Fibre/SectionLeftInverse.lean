import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.SectionPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit

/-!
# External products by a module of a point, restricted to a section

Let `B` be a module whose derived inverse image at a point `e` of `Z` is the functions in degree
`-1`, as `O[1/t]/O` on a line with coordinate `t`.  Then the derived inverse image along the
section over `e`, one degree down, undoes `- ⊠ B` naturally on all modules, hence on their
classes.

## Main results

* `LanglandsSatake.exists_iso_singleFunctor_of_homology`: functors into modules in one degree.
* `LanglandsSatake.nonempty_sectionPullback_leftInverse`: the left inverse.
-/

noncomputable section

universe w t v v' u u'

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory ClassicalLanglands
  Pretriangulated

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

section Concentrated

variable {C : Type u'} [Category.{v'} C] {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A] (T : C ⥤ DerivedCategory A) {G : C ⥤ A}
  (hT : ∀ M i, i ≠ (0 : ℤ) → IsZero ((homologyFunctor A i).obj (T.obj M)))
  (e : T ⋙ homologyFunctor A 0 ≅ G)

include hT e in
/-- **A functor to objects in degree zero is that of its cohomology**, naturally. -/
theorem exists_iso_singleFunctor_of_homology : Nonempty (T ≅ G ⋙ singleFunctor A 0) := by
  let s := singleFunctorCompHomologyFunctorIso A 0
  have hc : ∀ M, ∃ E : T.obj M ≅ (singleFunctor A 0).obj (G.obj M),
      (homologyFunctor A 0).map E.hom = e.hom.app M ≫ s.inv.app (G.obj M) := fun M => by
    have : (T.obj M).IsLE 0 := isLE_iff _ _ |>.2 fun i hi => hT M i (by omega)
    have : (T.obj M).IsGE 0 := isGE_iff _ _ |>.2 fun i hi => hT M i (by omega)
    obtain ⟨Y, ⟨E⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (T.obj M) 0
    let a : Y ≅ G.obj M :=
      (s.app Y).symm ≪≫ (homologyFunctor A 0).mapIso E.symm ≪≫ e.app M
    refine ⟨E ≪≫ (singleFunctor A 0).mapIso a, ?_⟩
    have hn := s.hom.naturality a.hom
    dsimp at hn
    rw [Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, ← cancel_mono (s.hom.app (G.obj M)),
      Category.assoc, Category.assoc, hn]
    simp [a, ← Functor.map_comp_assoc]
  choose E hE using hc
  refine ⟨NatIso.ofComponents E fun {M N} f => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, (singleFunctor A 0).map g = (E M).inv ≫ T.map f ≫ (E N).hom :=
    (singleFunctor A 0).map_surjective _
  suffices g = G.map f by
    subst this
    exact ((Iso.inv_comp_eq _).1 hg.symm)
  have hn := s.hom.naturality g
  dsimp at hn
  rw [← cancel_epi (s.hom.app (G.obj M)), ← hn, hg]
  simp only [Functor.map_comp, hE, ← Category.assoc]
  rw [← cancel_mono (s.inv.app (G.obj N))]
  have hM : (homologyFunctor A 0).map (E M).inv = s.hom.app (G.obj M) ≫ e.inv.app M := by
    rw [← cancel_epi ((homologyFunctor A 0).map (E M).hom), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, hE]
    simp
  have hf := e.hom.naturality f
  dsimp at hf
  simp [hM, reassoc_of% hf]

end Concentrated

/-- With the first argument fixed, a curried functor of pairs additive in the second argument
preserves zero objects. -/
theorem isZero_curryProd_flip_flip_obj {A B A' B' C : Type*} [Category A] [Category B] [Category A']
    [Category B'] [Category C] [Preadditive B] [Preadditive B'] [Preadditive C] (P : A ⥤ A')
    (Q : B ⥤ B') [Q.Additive] (F : A' × B' ⥤ C) (M : A) {Z : B} (hZ : IsZero Z)
    (h : ∀ (x : A') {y y' : B'} (g g' : y ⟶ y'),
      F.map ((𝟙 x, g + g') : (x, y) ⟶ (x, y')) =
        F.map ((𝟙 x, g) : (x, y) ⟶ (x, y')) + F.map ((𝟙 x, g') : (x, y) ⟶ (x, y'))) :
    IsZero (((Functor.curry.obj (P.prod Q ⋙ F)).flip.flip.obj M).obj Z) :=
  have := additive_curry_obj P Q F M h
  ((Functor.curry.obj (P.prod Q ⋙ F)).obj M).map_isZero hZ

variable {k : Type u} [Field k] [CharZero k] {X Z T : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] [Smooth T.hom] [IsIso T.hom] (e : T ⟶ Z)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Z)))]
  (B : SheafOfModules.{u} (differentialOperatorSheaf Z))
  (hB₁ : Nonempty ((homologyFunctor _ (-1 : ℤ)).obj
    ((derivedInverseImage e).obj ((singleFunctor _ 0).obj B)) ≅ structureModule T))
  (hB : ∀ i : ℤ, i ≠ -1 → IsZero ((homologyFunctor _ i).obj
    ((derivedInverseImage e).obj ((singleFunctor _ 0).obj B))))

omit [Smooth Z.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Z)))] in
/-- Inverse images to the scheme of itself and of the functions of the base, multiplied. -/
theorem nonempty_flip_structureModule_iso :
    Nonempty ((Functor.curry.obj ((modulePullback (𝟙 X)).prod
        (modulePullback (toBaseHom : X ⟶ T)) ⋙ tensorModules X)).flip.obj (structureModule T) ≅
      𝟭 _) := by
  let i : 𝟭 _ ≅ modulePullback (𝟙 X) :=
    NatIso.ofComponents
      (fun M => @asIso _ _ _ _ (transferPullbackIdHom M) (isIso_transferPullbackIdHom M))
      fun g => transferPullbackIdHom_naturality g
  exact ⟨curryProdFlipObjIso (modulePullback (𝟙 X)) (modulePullback (toBaseHom : X ⟶ T))
      (tensorModules X) (structureModule T) ≪≫
    Functor.isoWhiskerRight i.symm _ ≪≫ Functor.leftUnitor _ ≪≫
    (Functor.curry.obj (tensorModules X)).flip.mapIso
      (transferPullbackEvalIso (toBaseHom : X ⟶ T)) ≪≫ (tensorFunctorUnit (X := X)).symm⟩

include hB₁ hB in
/-- **The left inverse of `- ⊠ B`.** -/
theorem nonempty_sectionPullback_leftInverse :
    Nonempty ((externalProduct X Z).flip.obj B ⋙ singleFunctor _ 0 ⋙
        derivedInverseImage (baseSection e) ⋙ shiftFunctor _ (-1 : ℤ) ≅ singleFunctor _ 0) := by
  let F := (Functor.curry.obj ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙
    tensorModules X)).flip
  obtain ⟨u⟩ := nonempty_flip_structureModule_iso (X := X) (T := T)
  obtain ⟨b⟩ := hB₁
  obtain ⟨h₁⟩ := nonempty_homology_sectionPullback_iso (X := X) e B 1
  let sh := fun i : ℤ => (homologyFunctor
    (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).shiftIso (-1) i (i + -1) (by omega)
  refine (exists_iso_singleFunctor_of_homology ((externalProduct X Z).flip.obj B ⋙
    singleFunctor _ 0 ⋙ derivedInverseImage (baseSection e) ⋙ shiftFunctor _ (-1 : ℤ))
    (G := 𝟭 _) (fun M i hi => ?_) ?_).map fun E => E ≪≫ Functor.leftUnitor _
  · refine IsZero.of_iso ?_ ((sh i).app _)
    by_cases hpos : 0 < i + -1
    · exact ((isLE_iff _ _).1 (isLE_derivedInverseImage_single (baseSection e) _)) _ hpos
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -(n : ℤ) = i + -1 := ⟨(-(i + -1)).toNat, by omega⟩
    obtain ⟨h⟩ := nonempty_homology_sectionPullback_iso (X := X) e B n
    rw [← hn]
    refine IsZero.of_iso ?_ (h.app M)
    have hz := hB (-(n : ℤ)) (by omega)
    exact isZero_curryProd_flip_flip_obj (modulePullback (𝟙 X))
      (modulePullback (toBaseHom : X ⟶ T)) (tensorModules X) M hz
      (fun x _ _ g g' => tensorModules_map_add_right (𝟙 x) g g')
  · exact Functor.isoWhiskerLeft ((externalProduct X Z).flip.obj B ⋙
        singleFunctor _ 0 ⋙ derivedInverseImage (baseSection e)) (sh 0) ≪≫
      h₁ ≪≫ F.mapIso b ≪≫ u

end SatakePackage.LanglandsSatake

end
