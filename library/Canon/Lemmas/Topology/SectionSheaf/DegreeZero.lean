/-
Morphisms from a sheaf to an object with cohomology in degree zero over the support of the sheaf.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Morphisms out of a sheaf in the derived category

Let `A` be a sheaf of modules with zero stalks off an open subspace, and `F` an object of the
derived category whose cohomology over this subspace is in degree zero.  Then the morphisms from
`A` to `F` are those from `A` to the cohomology sheaf of `F` in degree zero.

## Main results

* `DerivedCategory.homologyFunctor_map_bijective`
* `TopCat.Sheaf.Microlocal.bijective_homologyFunctor_map`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- Between objects with cohomology in degree zero only, the morphisms are those of the
cohomology. -/
theorem homologyFunctor_map_bijective (X Y : DerivedCategory A) [X.IsGE 0] [X.IsLE 0] [Y.IsGE 0]
    [Y.IsLE 0] : Function.Bijective ((homologyFunctor A 0).map : (X ⟶ Y) → _) := by
  obtain ⟨B, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  obtain ⟨C, ⟨e'⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
  refine ((homologyFunctor A 0).map_bijective_iff_of_iso e e').2 ?_
  have hs : Function.Bijective ((singleFunctor A 0).map : (B ⟶ C) → _) :=
    ⟨(singleFunctor A 0).map_injective, (singleFunctor A 0).map_surjective⟩
  refine (Function.Bijective.of_comp_iff _ hs).1 ?_
  have h : (homologyFunctor A 0).map ∘ ((singleFunctor A 0).map : (B ⟶ C) → _) =
      ((singleFunctorCompHomologyFunctorIso A 0).app B).symm.homCongr
        ((singleFunctorCompHomologyFunctorIso A 0).app C).symm := by
    funext f
    exact (NatIso.naturality_2 (singleFunctorCompHomologyFunctorIso A 0) f).symm
  rw [h]
  exact Equiv.bijective _

/-- An object in degree zero has no cohomology in other degrees. -/
theorem isZero_homologyFunctor_singleFunctor (B : A) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor A i).obj ((singleFunctor A 0).obj B)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact isZero_of_isGE _ 0 i h
  · exact isZero_of_isLE _ 0 i h

end DerivedCategory

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- A sheaf of modules with zero stalks is zero. -/
theorem isZero_of_forall_stalk {A : TopCat.Sheaf (ModuleCat.{u} R) X}
    (h : ∀ x, IsZero ((moduleStalk R x).obj A)) : IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  have : IsIso (0 : A ⟶ A) := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    exact fun x => ⟨0, (h x).eq_of_src _ _, (h x).eq_of_src _ _⟩
  rw [← IsIso.hom_inv_id (0 : A ⟶ A), zero_comp]

/-- A sheaf with zero stalks off a set has them in the derived category. -/
theorem hasStalksIn_singleFunctor {A : TopCat.Sheaf (ModuleCat.{u} R) X} {S : Set X}
    (h : ∀ x ∉ S, IsZero ((moduleStalk R x).obj A)) :
    HasStalksIn S ((DerivedCategory.singleFunctor _ 0).obj A) := fun x hx =>
  ((DerivedCategory.singleFunctor _ 0).map_isZero (h x hx)).of_iso
    (((moduleStalk R x).mapDerivedCategorySingleFunctor 0).app A)

variable {j : X ⟶ Y} (hj : IsOpenEmbedding j)
include hj

/-- Morphisms out of a sheaf with zero stalks off an open subspace are those of the
restrictions. -/
theorem pullback_map_bijective {A B : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (hA : ∀ y ∉ Set.range j, IsZero ((moduleStalk R y).obj A)) :
    Function.Bijective ((pullback (ModuleCat.{u} R) j).map : (A ⟶ B) → _) :=
  map_bijective_of_square ((pullback (ModuleCat.{u} R) j).mapDerivedCategorySingleFunctor 0).symm
    ⟨(DerivedCategory.singleFunctor _ 0).map_injective,
      (DerivedCategory.singleFunctor _ 0).map_surjective⟩
    (derivedPullback_map_bijective hj (hasStalksIn_singleFunctor hA))
    ⟨(DerivedCategory.singleFunctor _ 0).map_injective,
      (DerivedCategory.singleFunctor _ 0).map_surjective⟩

/-- Morphisms from a sheaf with zero stalks off an open subspace to an object whose cohomology over
the subspace is in degree zero are those to the cohomology sheaf in degree zero. -/
theorem bijective_homologyFunctor_map {A : TopCat.Sheaf (ModuleCat.{u} R) Y} {F : SheafDerived R Y}
    (hA : ∀ y ∉ Set.range j, IsZero ((moduleStalk R y).obj A))
    (hF : ∀ (x : X) (i : ℤ), i ≠ 0 →
      IsZero ((moduleStalk R (j x)).obj ((DerivedCategory.homologyFunctor _ i).obj F))) :
    Function.Bijective ((DerivedCategory.homologyFunctor _ 0).map :
      ((DerivedCategory.singleFunctor _ 0).obj A ⟶ F) → _) := by
  have key {G : SheafDerived R Y} (hG : ∀ (x : X) (i : ℤ), i ≠ 0 →
      IsZero ((moduleStalk R (j x)).obj ((DerivedCategory.homologyFunctor _ i).obj G))) :
      ((derivedPullback R j).obj G).IsGE 0 ∧ ((derivedPullback R j).obj G).IsLE 0 := by
    rw [DerivedCategory.isGE_iff, DerivedCategory.isLE_iff]
    exact ⟨fun i hi => isZero_of_forall_stalk fun x => (hG x i hi.ne).of_iso
        (MicrolocalSheaf.derivedPullbackHomologyStalkIso j x i G),
      fun i hi => isZero_of_forall_stalk fun x => (hG x i hi.ne').of_iso
        (MicrolocalSheaf.derivedPullbackHomologyStalkIso j x i G)⟩
  obtain ⟨_, _⟩ := key hF
  obtain ⟨_, _⟩ := key (G := (DerivedCategory.singleFunctor _ 0).obj A) fun x i hi =>
    (moduleStalk R (j x)).map_isZero
      (DerivedCategory.isZero_homologyFunctor_singleFunctor A hi)
  refine map_bijective_of_square
    ((pullback (ModuleCat.{u} R) j).mapDerivedHomologyIso 0).symm
    (derivedPullback_map_bijective hj (hasStalksIn_singleFunctor hA))
    (DerivedCategory.homologyFunctor_map_bijective _ _) (pullback_map_bijective hj fun y hy => ?_)
  exact (hA y hy).of_iso ((moduleStalk R y).mapIso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A))

end TopCat.Sheaf.Microlocal

end
