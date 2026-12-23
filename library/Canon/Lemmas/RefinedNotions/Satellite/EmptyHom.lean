/-
Maps from the empty collection of circles up to homotopy, and the homology of the field theory.
-/
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.FoamCategories.Kirby.LocalMove.TangleHomotopy
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank
import Canon.Lemmas.FoamCategories.Kirby.BlockHoms
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Maps from the empty collection of circles

Khovanov's field theory takes a collection of circles to the maps from the empty collection.  So,
for a complex of collections of circles, its homology is the module of the maps up to homotopy from
the empty collection, put in one degree.

## Main results

* `RefinedNotions.nonempty_homSingle_linearEquiv_homology`: the same for every linear category.
* `RefinedNotions.nonempty_emptyHom_linearEquiv_homology`: the statement for collections of circles.
-/

open CategoryTheory Opposite BarNatan FoamCat

noncomputable section

namespace RefinedNotions

section Linear

universe v u

variable {R : Type v} [CommRing R] {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]

section Single

variable [Limits.HasZeroObject V] (E : V) (K : CochainComplex V ℤ) (i : ℤ)

/-- A map from a complex concentrated in one degree is null-homotopic if and only if it factors
through the differential. -/
theorem nonempty_homotopy_zero_iff
    (f : (HomologicalComplex.single V (ComplexShape.up ℤ) i).obj E ⟶ K) :
    Nonempty (Homotopy f 0) ↔ ∃ g : E ⟶ K.X (i - 1),
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i E).inv ≫ f.f i =
        g ≫ K.d (i - 1) i := by
  constructor
  · rintro ⟨h⟩
    refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i E).inv ≫ h.hom i (i - 1), ?_⟩
    rw [h.comm i, dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp),
      HomologicalComplex.single_obj_d]
    simp
  · rintro ⟨g, hg⟩
    refine ⟨⟨fun n m => if h : n = i ∧ m = i - 1 then
      (HomologicalComplex.singleObjXIsoOfEq _ i E n h.1).hom ≫ g ≫ (K.XIsoOfEq h.2.symm).hom else 0,
      fun n m h => dif_neg fun ⟨hn, hm⟩ => h (by subst hn hm; simp), fun n => ?_⟩⟩
    by_cases hn : n = i
    · subst hn
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp),
        HomologicalComplex.single_obj_d, Limits.zero_comp, zero_add, HomologicalComplex.zero_f,
        add_zero, dif_pos ⟨rfl, rfl⟩, Category.assoc]
      refine (Iso.inv_comp_eq (HomologicalComplex.singleObjXSelf _ n E)).1 (hg.trans ?_)
      simp
    · exact (HomologicalComplex.isZero_single_obj_X _ i E n hn).eq_of_src _ _

variable (R) in
/-- Maps up to homotopy from a complex concentrated in one degree are the homology of the complex
of maps. -/
theorem nonempty_homSingle_linearEquiv_homology :
    Nonempty (((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single V (ComplexShape.up ℤ) i).obj E) ⟶
        (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj K) ≃ₗ[R]
      ((((linearCoyoneda R V).obj (op E)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology i) := by
  set P := (((linearCoyoneda R V).obj (op E)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let S := P.sc' (i - 1) i (i + 1)
  let e := ShortComplex.homologyMapIso (P.isoSc' (i - 1) i (i + 1) (by simp) (by simp)) ≪≫
    S.moduleCatHomologyIso
  let q : ((HomologicalComplex.single V (ComplexShape.up ℤ) i).obj E ⟶ K) →ₗ[R] _ :=
    (HomotopyCategory.quotient V (ComplexShape.up ℤ)).mapLinearMap R
  have hq : Function.Surjective q :=
    (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective
  let κ : ((HomologicalComplex.single V (ComplexShape.up ℤ) i).obj E ⟶ K) →ₗ[R]
      LinearMap.ker S.g.hom := LinearMap.codRestrict _
    { toFun := fun f => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i E).inv ≫ f.f i
      map_add' := fun f g => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c f => Linear.comp_smul _ _ _ _ _ _ } fun f => by
        refine LinearMap.mem_ker.2 ((Category.assoc _ _ _).trans ?_)
        rw [f.comm, HomologicalComplex.single_obj_d, Limits.zero_comp, Limits.comp_zero]
        rfl
  have hκ : Function.Surjective κ := fun ⟨g, hg⟩ =>
    ⟨HomologicalComplex.mkHomFromSingle g fun k hk => by
      obtain rfl : i + 1 = k := hk
      exact hg, Subtype.ext (by
        refine (congrArg (_ ≫ ·) (HomologicalComplex.mkHomFromSingle_f _ _)).trans ?_
        exact (Iso.inv_hom_id_assoc _ _))⟩
  let φ := (LinearMap.range S.moduleCatToCycles).mkQ ∘ₗ κ
  have hφ : Function.Surjective φ := (Submodule.mkQ_surjective _).comp hκ
  have hker : LinearMap.ker q = LinearMap.ker φ := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine (HomotopyCategory.quotient_map_eq_zero_iff f).trans
      ((nonempty_homotopy_zero_iff E K i f).trans
        (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm))
    exact ⟨fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg.symm⟩,
      fun ⟨g, hg⟩ => ⟨g, (congrArg Subtype.val hg).symm⟩⟩
  exact ⟨(q.quotKerEquivOfSurjective hq).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    φ.quotKerEquivOfSurjective hφ ≪≫ₗ e.symm.toLinearEquiv⟩

end Single

variable (R) in
/-- Maps from a formal sum with one summand are maps from the summand. -/
def embeddingCompCoyoneda (X : V) : Mat_.embedding V ⋙ (linearCoyoneda R (Mat_ V)).obj
    (op ((Mat_.embedding V).obj X)) ≅ (linearCoyoneda R V).obj (op X) :=
  NatIso.ofComponents (fun Y => LinearEquiv.toModuleIso
    { toFun := fun f => f PUnit.unit PUnit.unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g _ _ => g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun {Y Z} f => by
    ext g
    exact Fintype.sum_subsingleton (fun x : PUnit => g PUnit.unit x ≫ f) PUnit.unit

/-- The formal sum with one summand is the chain object of the complex with one summand. -/
def embeddingIsoX (r : ℤ) (X : V) :
    (Mat_.embedding V).obj X ≅ (oneSummand (ComplexShape.up ℤ) r X).X r where
  hom := fun _ _ => 𝟙 X
  inv := fun _ _ => 𝟙 X
  hom_inv_id := by
    ext x y
    rw [show x = y from Subsingleton.elim (α := PUnit) _ _, Mat_.id_apply_self]
    exact (Fintype.sum_subsingleton (fun _ : PLift (r = r) => 𝟙 X ≫ 𝟙 X) ⟨rfl⟩).trans
      (Category.id_comp (𝟙 X))
  inv_hom_id := by
    ext x y
    rw [show x = y from Subsingleton.elim (α := PLift (r = r)) _ _, Mat_.id_apply_self]
    exact (Fintype.sum_subsingleton (fun _ : PUnit => 𝟙 X ≫ 𝟙 X) PUnit.unit).trans
      (Category.id_comp (𝟙 X))

/-- The complex with one summand is the complex concentrated in its degree. -/
def singleIsoOneSummand (r : ℤ) (X : V) :
    (HomologicalComplex.single (Mat_ V) (ComplexShape.up ℤ) r).obj ((Mat_.embedding V).obj X) ≅
      oneSummand (ComplexShape.up ℤ) r X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => if h : n = r then HomologicalComplex.singleObjXIsoOfEq _ r _ n h ≪≫
      embeddingIsoX r X ≪≫ (oneSummand (ComplexShape.up ℤ) r X).XIsoOfEq h.symm
      else (HomologicalComplex.isZero_single_obj_X _ r _ n h).iso (isZero_oneSummand _ h))
    fun _ _ _ => by
      rw [HomologicalComplex.single_obj_d, Limits.zero_comp]
      exact Limits.comp_zero

end Linear

/-- **Maps from the empty smoothing up to homotopy are the homology of the field theory.** -/
theorem nonempty_emptyHom_linearEquiv_homology (R : Type) [CommRing R]
    (K : CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ) (i j : ℤ) :
    haveI : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
    Nonempty (((tangleClass R 0).obj (summandKom i (ShiftedDotted.emptyShifted R j)).1 ⟶
      (tangleClass R 0).obj K) ≃ₗ[R]
      ((((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology i)) := by
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  obtain ⟨e⟩ := nonempty_homSingle_linearEquiv_homology R
    ((Mat_.embedding _).obj (ShiftedDotted.emptyShifted R j)) K i
  let N := Mat_.liftUnique (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j)
    ((linearCoyoneda R (Mat_ (ShiftedDotted R 0))).obj
      (op ((Mat_.embedding _).obj (ShiftedDotted.emptyShifted R j))))
    (embeddingCompCoyoneda R (ShiftedDotted.emptyShifted R j))
  exact ⟨Linear.homCongr R ((tangleClass R 0).mapIso
    (singleIsoOneSummand i (ShiftedDotted.emptyShifted R j)).symm) (Iso.refl _) ≪≫ₗ e ≪≫ₗ
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).mapIso
        ((NatIso.mapHomologicalComplex N _).app K)).toLinearEquiv⟩

end RefinedNotions
