/-
Cohomology of the image of a map of the derived category under an exact functor.
-/
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact functors on maps of the derived category

An exact functor `F` carries a map of complexes in the derived category which is `φ` on the `j`-th
homology to one which is `F φ` there, under the comparison of homology with `F`.

## Main results

* `FarTopology.SkeinFloer.homologyFunctor_map_mapDerivedCategory`.
-/

universe w w' v v' u u'

open CategoryTheory Limits

noncomputable section

namespace FarTopology.SkeinFloer

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The homology of the image of a map of the derived category under an exact functor. -/
theorem homologyFunctor_map_mapDerivedCategory {K L : CochainComplex A ℤ}
    (u : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) (j : ℤ)
    (φ : K.homology j ⟶ L.homology j)
    (h : (DerivedCategory.homologyFunctor A j).map u ≫
        (DerivedCategory.homologyFunctorFactors A j).hom.app L =
      (DerivedCategory.homologyFunctorFactors A j).hom.app K ≫ φ) :
    (DerivedCategory.homologyFunctor B j).map
        (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map u ≫
          F.mapDerivedCategoryFactors.hom.app L) ≫
        (DerivedCategory.homologyFunctorFactors B j).hom.app _ =
      (DerivedCategory.homologyFunctorFactors B j).hom.app _ ≫
        ((K.sc j).mapHomologyIso F).hom ≫ F.map φ ≫ ((L.sc j).mapHomologyIso F).inv := by
  obtain ⟨X, s, hs, g, rfl⟩ := DerivedCategory.right_fac u
  have hφ : HomologicalComplex.homologyMap s j ≫ φ = HomologicalComplex.homologyMap g j := by
    refine (cancel_epi ((DerivedCategory.homologyFunctorFactors A j).hom.app X)).1 ?_
    refine (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ) (DerivedCategory.homologyFunctorFactors_hom_naturality s j).symm)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.symm))).trans ?_
    exact (Functor.map_comp_assoc _ _ _ _).symm.trans ((congrArg (fun a =>
      (DerivedCategory.homologyFunctor A j).map a ≫ _) (IsIso.hom_inv_id_assoc _ _)).trans
        (DerivedCategory.homologyFunctorFactors_hom_naturality g j))
  let s' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map s
  let g' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map g
  let w : DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
    F.mapDerivedCategoryFactors.inv.app K ≫
    F.mapDerivedCategory.map (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map g) ≫
      F.mapDerivedCategoryFactors.hom.app L
  have hs' : DerivedCategory.Q.map s' = F.mapDerivedCategoryFactors.inv.app X ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map s) ≫
        F.mapDerivedCategoryFactors.hom.app K :=
    (NatIso.naturality_1 F.mapDerivedCategoryFactors s).symm
  have : IsIso (DerivedCategory.Q.map s') := by rw [hs']; infer_instance
  have hw : DerivedCategory.Q.map s' ≫ w = DerivedCategory.Q.map g' := by
    refine Eq.trans ?_ (NatIso.naturality_1 F.mapDerivedCategoryFactors g)
    simp only [hs', w, Category.assoc, Iso.hom_inv_id_app_assoc,
      ← F.mapDerivedCategory.map_comp_assoc,
      IsIso.hom_inv_id_assoc]
    rfl
  change (DerivedCategory.homologyFunctor B j).map w ≫
      (DerivedCategory.homologyFunctorFactors B j).hom.app _ = _
  refine (cancel_epi ((DerivedCategory.homologyFunctor B j).map (DerivedCategory.Q.map s'))).1 ?_
  refine ((Functor.map_comp_assoc _ _ _ _).symm.trans ((congrArg (fun a =>
    (DerivedCategory.homologyFunctor B j).map a ≫ _) hw).trans
      (DerivedCategory.homologyFunctorFactors_hom_naturality g' j))).trans
        (Eq.trans ?_ ((congrArg (· ≫ _)
          (DerivedCategory.homologyFunctorFactors_hom_naturality s' j).symm).trans
            (Category.assoc _ _ _)))
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  have es : HomologicalComplex.homologyMap s' j ≫ ((K.sc j).mapHomologyIso F).hom =
      ((X.sc j).mapHomologyIso F).hom ≫ F.map (HomologicalComplex.homologyMap s j) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) j).map s) F
  have eg : HomologicalComplex.homologyMap g' j ≫ ((L.sc j).mapHomologyIso F).hom =
      ((X.sc j).mapHomologyIso F).hom ≫ F.map (HomologicalComplex.homologyMap g j) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) j).map g) F
  have key : ∀ {a b c a' b' c' : B} (p : a ⟶ b) (q : a ⟶ c) (iA : a ≅ a') (iB : b ≅ b')
      (iC : c ≅ c') (P : a' ⟶ b') (Φ : b' ⟶ c') (Q : a' ⟶ c'), p ≫ iB.hom = iA.hom ≫ P →
      q ≫ iC.hom = iA.hom ≫ Q → P ≫ Φ = Q → q = p ≫ iB.hom ≫ Φ ≫ iC.inv := by
    intro a b c a' b' c' p q iA iB iC P Φ Q e₁ e₂ e₃
    rw [reassoc_of% e₁, reassoc_of% e₃, ← reassoc_of% e₂, Iso.hom_inv_id, Category.comp_id]
  exact key _ _ _ _ _ _ _ _ es eg ((F.map_comp _ _).symm.trans (congrArg F.map hφ))

end FarTopology.SkeinFloer

end
