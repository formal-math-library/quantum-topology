import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.FinitePointClasses
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.FilteredCommasCofinal

/-!
# Affine points of finite type are right cofinal among the affine points

Let the values of a functor on algebras, and the equalities between them, come from subalgebras of
finite type, as for the points of a scheme locally of finite presentation.  The ways of factoring
an element of it through elements over algebras of finite type form a filtered category, so these
elements are right cofinal among all.

## Main results

* `DerivedGeometry.isRightCofinal_finiteTypeElements`: the criterion.
* `DerivedGeometry.isRightCofinal_finiteTypePoints`: points of schemes.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  SatakeTheory.RankOne.InfinityCat AlgebraicGeometry ReducedPoints

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

section Functor

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}
  (hF : ∀ {A : CommAlgCat.{u} k} (x : F.obj A),
    ∃ (S : FGSubalgebra A) (a : F.obj ((diagram A).obj S)), F.map ((cocone A).ι.app S) a = x)
  (hF' : ∀ {A : CommAlgCat.{u} k} {S : FGSubalgebra A} (a b : F.obj ((diagram A).obj S)),
    F.map ((cocone A).ι.app S) a = F.map ((cocone A).ι.app S) b →
      ∃ (T : FGSubalgebra A) (hST : S ≤ T),
        F.map ((diagram A).map (homOfLE hST)) a = F.map ((diagram A).map (homOfLE hST)) b)

include hF' in
/-- An element over a subalgebra of finite type and one through an algebra of finite type that
agree on the algebra agree over a larger subalgebra. -/
theorem exists_common_stage {A : CommAlgCat.{u} k} {B : (finiteTypeAlgebras k).FullSubcategory}
    (φ : B.obj ⟶ A) (b : F.obj B.obj) (S : FGSubalgebra A) (a : F.obj ((diagram A).obj S))
    (h : F.map φ b = F.map ((cocone A).ι.app S) a) :
    ∃ (T : FGSubalgebra A) (hST : S ≤ T) (φ' : B.obj ⟶ (diagram A).obj T),
      φ' ≫ (cocone A).ι.app T = φ ∧ F.map φ' b = F.map ((diagram A).map (homOfLE hST)) a := by
  have : Algebra.FiniteType k B.obj := B.property
  let U : FGSubalgebra A := ⟨S.1 ⊔ φ.hom.range, S.2.sup
    ((Subalgebra.fg_iff_finiteType _).2
      (Algebra.FiniteType.of_surjective φ.hom.rangeRestrict φ.hom.rangeRestrict_surjective))⟩
  have hSU : S ≤ U := Subtype.coe_le_coe.1 le_sup_left
  let φ₀ : B.obj ⟶ (diagram A).obj U :=
    CommAlgCat.ofHom (φ.hom.codRestrict U.1 fun x => le_sup_right (a := S.1) ⟨x, rfl⟩)
  have hφ₀ : φ₀ ≫ (cocone A).ι.app U = φ := rfl
  obtain ⟨T, hUT, hT⟩ := hF' (S := U) (F.map φ₀ b) (F.map ((diagram A).map (homOfLE hSU)) a) (by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hφ₀, (cocone A).w]
    exact h)
  refine ⟨T, hSU.trans hUT, φ₀ ≫ (diagram A).map (homOfLE hUT), rfl, ?_⟩
  rw [Functor.map_comp_apply, hT, ← Functor.map_comp_apply, ← Functor.map_comp, homOfLE_comp]

include hF hF'

/-- **The factorisations of an element through elements over algebras of finite type are
filtered.** -/
theorem isFiltered_costructuredArrow_elementsBaseMap (g : F.Elements) :
    IsFiltered (CostructuredArrow (elementsBaseMap (finiteTypeAlgebras k).ι F) g) := by
  obtain ⟨A, x, rfl⟩ : ∃ A x, g = F.elementsMk A x := ⟨g.1, g.2, rfl⟩
  let C := CostructuredArrow (elementsBaseMap (finiteTypeAlgebras k).ι F) (F.elementsMk A x)
  let obj : ∀ (S : FGSubalgebra A) (a : F.obj ((diagram A).obj S)),
      F.map ((cocone A).ι.app S) a = x → C := fun S a h =>
    CostructuredArrow.mk
      (Y := ((finiteTypeAlgebras k).ι ⋙ F).elementsMk
        ⟨(diagram A).obj S, finiteType_diagram A S⟩ a)
      (CategoryOfElements.homMk _ _ ((cocone A).ι.app S) h)
  obtain ⟨S₀, a₀, h₀⟩ := hF x
  have stage : ∀ (Y : C) (S : FGSubalgebra A) (a : F.obj ((diagram A).obj S))
      (_ : F.map ((cocone A).ι.app S) a = x),
      ∃ (T : FGSubalgebra A) (hST : S ≤ T)
        (h' : F.map ((cocone A).ι.app T) (F.map ((diagram A).map (homOfLE hST)) a) = x),
        Nonempty (Y ⟶ obj T (F.map ((diagram A).map (homOfLE hST)) a) h') := by
    intro Y S a h
    obtain ⟨T, hST, φ', hφ, hb⟩ := exists_common_stage hF' (B := Y.left.1) Y.hom.1 Y.left.2 S a
      (Y.hom.2.trans h.symm)
    refine ⟨T, hST, ?_,
      ⟨CostructuredArrow.homMk (CategoryOfElements.homMk _ _ (ObjectProperty.homMk φ') hb)
        (CategoryOfElements.ext F _ _ hφ)⟩⟩
    rw [← Functor.map_comp_apply, (cocone A).w]
    exact h
  refine { nonempty := ⟨obj S₀ a₀ h₀⟩, cocone_objs := fun Y Y' => ?_, cocone_maps := ?_ }
  · obtain ⟨S₁, h₀₁, h₁, ⟨u⟩⟩ := stage Y S₀ a₀ h₀
    obtain ⟨S₂, h₁₂, h₂, ⟨v⟩⟩ := stage Y' S₁ _ h₁
    refine ⟨obj S₂ _ h₂, u ≫ CostructuredArrow.homMk
      (CategoryOfElements.homMk _ _ (ObjectProperty.homMk ((diagram A).map (homOfLE h₁₂))) rfl)
      (CategoryOfElements.ext F _ _ ((cocone A).w (homOfLE h₁₂))), v, trivial⟩
  · intro Y Y' f f'
    obtain ⟨T, hT, h, ⟨w⟩⟩ := stage Y' S₀ a₀ h₀
    refine ⟨_, w, ?_⟩
    refine CostructuredArrow.hom_ext _ _ (Subtype.ext (ObjectProperty.hom_ext _
      (CommAlgCat.hom_ext (AlgHom.ext fun z => Subtype.val_injective ?_))))
    have e := congr((($(CostructuredArrow.w (f ≫ w))).1).hom z)
    have e' := congr((($(CostructuredArrow.w (f' ≫ w))).1).hom z)
    exact e.trans e'.symm

/-- **Elements over algebras of finite type are right cofinal among all.** -/
theorem isRightCofinal_finiteTypeElements :
    IsRightCofinal (nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι F)) :=
  isRightCofinal_nerveMap_of_isFiltered_costructuredArrow _
    (isFiltered_costructuredArrow_elementsBaseMap hF hF')

end Functor

/-- **Points of finite type are right cofinal among the affine points.** -/
theorem isRightCofinal_finiteTypePoints {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFinitePresentation X.hom] :
    IsRightCofinal (nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))) :=
  isRightCofinal_finiteTypeElements (fun x => Scheme.exists_subalgebra_point x)
    (fun a b h => Scheme.exists_subalgebra_point_eq a b h)

end SatakeTheory.RankOne.DerivedGeometry

end
