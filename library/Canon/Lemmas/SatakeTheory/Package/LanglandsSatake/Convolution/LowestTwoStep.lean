import Canon.Lemmas.LanglandsSatake.Convolution.LowestDegreeImage
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations

/-!
# A direct image in the lowest degree in two steps

Let `π : S ⟶ T` and `g : T ⟶ Y` and modules on `S` whose direct images by `π` are in degrees at
least `a`, all their cohomology having direct image by `g` in degrees at least zero.  Then their
direct image by `π ≫ g` is in degrees at least `a`, and its cohomology in degree `a` is naturally
`H^0 g_* H^a π_*`; when the direct image of `H^a π_*` is in degree zero it is that complex.

## Main results

* `LanglandsSatake.nonempty_lowest_push_comp_iso`
* `LanglandsSatake.isGE_push_comp`
* `LanglandsSatake.nonempty_push_lowest_push_iso`
-/

universe w u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- Functors between subcategories that compose do so on the ambient categories. -/
private theorem nonempty_comp_iso_of_lift {C M A B D : Type*} [Category* C] [Category* M]
    [Category* A] [Category* B] [Category* D] {P : ObjectProperty A} {Q : ObjectProperty B}
    {R : ObjectProperty D} {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ D}
    {F' : P.FullSubcategory ⥤ Q.FullSubcategory} {G' : Q.FullSubcategory ⥤ R.FullSubcategory}
    {H' : P.FullSubcategory ⥤ R.FullSubcategory}
    (e : F' ⋙ G' ≅ H') (hF : F' ⋙ Q.ι ≅ P.ι ⋙ F) (hG : G' ⋙ R.ι ≅ Q.ι ⋙ G)
    (hH : H' ⋙ R.ι ≅ P.ι ⋙ H) {Φ : C ⥤ M} {s : M ⥤ A} {Φ' : C ⥤ P.FullSubcategory}
    (hΦ : Φ' ⋙ P.ι ≅ Φ ⋙ s) : Nonempty ((Φ ⋙ s ⋙ F) ⋙ G ≅ Φ ⋙ s ⋙ H) :=
  ⟨Functor.isoWhiskerRight hΦ.symm (F ⋙ G) ≪≫
    Functor.isoWhiskerLeft Φ' (Functor.isoWhiskerRight hF.symm G ≪≫
      Functor.isoWhiskerLeft F' hG.symm ≪≫ Functor.isoWhiskerRight e R.ι ≪≫ hH) ≪≫
    Functor.isoWhiskerRight hΦ H⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S T Y : SmoothVariety k} (π : S ⟶ T) (g : T ⟶ Y)
  {C : Type u'} [Category.{v'} C] (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c))

include I hΦ in
/-- The direct image by a composite, naturally in holonomic modules. -/
theorem nonempty_single_push_comp_iso :
    Nonempty ((Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom) ⋙ directImage g.hom ≅
      Φ ⋙ singleFunctor _ 0 ⋙ directImage (π ≫ g).hom) := by
  obtain ⟨e⟩ := I.nonempty_pushComp π g
  exact nonempty_comp_iso_of_lift e (ObjectProperty.liftCompιIso _ _ _)
    (ObjectProperty.liftCompιIso _ _ _) (ObjectProperty.liftCompιIso _ _ _)
    (ObjectProperty.liftCompιIso (holonomicComplexes S.obj) (Φ ⋙ singleFunctor _ 0)
      fun c => haveI := S.property.1; holonomicComplexes_single S.obj (hΦ c))

/-- The modules whose direct image is in degrees at least zero, up to isomorphism. -/
theorem isClosedUnderIsomorphisms_isGE_push (g : T ⟶ Y) :
    ObjectProperty.IsClosedUnderIsomorphisms
      fun M : SheafOfModules.{u} (differentialOperatorSheaf T.obj) =>
        ((directImage g.hom).obj ((singleFunctor _ 0).obj M)).IsGE 0 :=
  ⟨fun e h => @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((directImage g.hom).mapIso ((singleFunctor _ 0).mapIso e)) 0 h⟩

variable (a : ℤ) (hge : ∀ c, ((directImage π.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))).IsGE a)
  (hg : ∀ c n, a ≤ n → ((directImage g.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj
    ((directImage π.hom).obj ((singleFunctor _ 0).obj (Φ.obj c)))))).IsGE 0)

include I hΦ hge hg in
/-- **The lowest degree of a composite.** `H^0 g_* H^a π_*` is naturally `H^a (π ≫ g)_*`. -/
theorem nonempty_lowest_push_comp_iso :
    Nonempty ((Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom) ⋙ homologyFunctor _ a ⋙
        singleFunctor _ 0 ⋙ directImage g.hom ⋙ homologyFunctor _ 0 ≅
      Φ ⋙ singleFunctor _ 0 ⋙ directImage (π ≫ g).hom ⋙ homologyFunctor _ a) := by
  let G := directImage g.hom
  let Z : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf T.obj)) :=
    fun M => (G.obj ((singleFunctor _ 0).obj M)).IsGE 0
  have : Z.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_isGE_push g
  obtain ⟨e⟩ := nonempty_single_push_comp_iso I π g Φ hΦ
  obtain ⟨l⟩ := nonempty_lowest_image_iso G Z (fun _ h => h)
    (fun M hM => (isGE_iff _ _).2 fun i _ =>
      (homologyFunctor _ i).map_isZero (G.map_isZero ((singleFunctor _ 0).map_isZero hM)))
    (Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom) a
    (fun c => by rw [Functor.comp_obj, Functor.comp_obj]; exact hge c)
    (fun c => by
      rw [Functor.comp_obj, Functor.comp_obj]
      exact ((P.push π _ (haveI := S.property.1
        holonomicComplexes_single S.obj (hΦ c))).1).2)
    (fun c i hi => by rw [Functor.comp_obj, Functor.comp_obj]; exact hg c i hi.le)
  exact ⟨l ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ (Functor.associator _ _ _)⟩

include I hΦ hge hg in
/-- **The composite is in degrees at least `a`.** -/
theorem isGE_push_comp (c : C) :
    ((directImage (π ≫ g).hom).obj ((singleFunctor _ 0).obj (Φ.obj c))).IsGE a := by
  have := S.property.1
  obtain ⟨e⟩ := nonempty_single_push_comp_iso I π g Φ hΦ
  have := isClosedUnderIsomorphisms_isGE_push g
  obtain ⟨⟨-, b, hb⟩, -⟩ := P.push π _ (holonomicComplexes_single S.obj (hΦ c))
  have h := isGE_obj_of_single (directImage g.hom)
    (fun M => ((directImage g.hom).obj ((singleFunctor _ 0).obj M)).IsGE 0) (fun _ h => h)
    (hge c) hb fun i => by
      rcases lt_or_ge i a with hi | hi
      · exact (isGE_iff _ _).2 fun j _ => (homologyFunctor _ j).map_isZero
          ((directImage g.hom).map_isZero ((singleFunctor _ 0).map_isZero
            (haveI := hge c; isZero_of_isGE _ a i hi)))
      · exact hg c i hi
  rw [add_zero] at h
  exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ (e.app c) a h

include I hΦ hge hg in
/-- **The direct image in two steps.** When the direct image of the lowest cohomology is in degree
zero, it is naturally the lowest cohomology of the composite in degree zero. -/
theorem nonempty_push_lowest_push_iso
    (hle : ∀ c, ((directImage g.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ a).obj
      ((directImage π.hom).obj ((singleFunctor _ 0).obj (Φ.obj c)))))).IsLE 0) :
    Nonempty ((Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom ⋙ homologyFunctor _ a) ⋙
        singleFunctor _ 0 ⋙ directImage g.hom ≅
      (Φ ⋙ singleFunctor _ 0 ⋙ directImage (π ≫ g).hom ⋙ homologyFunctor _ a) ⋙
        singleFunctor _ 0) := by
  obtain ⟨e⟩ := nonempty_lowest_push_comp_iso I π g Φ hΦ a hge hg
  let L := Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom ⋙ homologyFunctor _ a
  obtain ⟨e₀⟩ := nonempty_iso_lowest_single (L ⋙ singleFunctor _ 0 ⋙ directImage g.hom) 0
    (fun c => by simpa only [L, Functor.comp_obj] using hg c a le_rfl)
    (fun c => by simpa only [L, Functor.comp_obj] using hle c)
  exact ⟨e₀ ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.associator L _ _ ≪≫ Functor.isoWhiskerLeft L (Functor.associator _ _ _) ≪≫
      (Functor.associator (Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom) (homologyFunctor _ a) _) ≪≫
      e) (singleFunctor _ 0)⟩

end SatakePackage.LanglandsSatake

end
