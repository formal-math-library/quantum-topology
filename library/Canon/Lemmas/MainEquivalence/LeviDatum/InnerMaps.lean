import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Inner automorphisms and classifying stacks

Conjugation by a point of a group is equivalent to the identity on the classifying stack.

## Main results

* `DerivedGeometry.ClassicalPrestack.areNaturallyEquivalentOver_animatedPointsMap`: transformations
  of maps of prestacks in groupoids.
* `MainEquivalence.isInducedClassifyingMap_comp_pointConjugationHom`: conjugate homomorphisms induce
  the same maps of classifying stacks.
-/

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- **Transformations** of maps of prestacks in groupoids, after a map to a prestack. -/
theorem areNaturallyEquivalentOver_animatedPointsMap (α : F ⟶ G) [∀ a, IsIso (α.toNatTrans.app a)]
    {Z : Prestack k} (η : Y.animatedPoints ⟶ Z.obj) : AreNaturallyEquivalentOver Z.proj
      ((animatedPointsMap F).left ≫ η.left) ((animatedPointsMap G).left ≫ η.left) := by
  have := (show leftFibrations Z.proj from Z.property).innerFibration
  refine areNaturallyEquivalentOver_of_transformation (nerveHomotopy α.toNatTrans ≫ η.left)
    (ι₀_nerveHomotopy_assoc _ _) (ι₁_nerveHomotopy_assoc _ _) ?_ fun a =>
      isInvertibleEdge_of_edge_eq ?_
        (((isInvertibleTransformation_nerveHomotopy_iff α.toNatTrans).2 inferInstance a).map η.left)
  · have h₁ : η.left ≫ Z.proj = Y.pointsProjection ≫ _ := Over.w η
    have h₂ : ((animatedPointsMap F).left ≫ η.left) ≫ Z.proj = X.pointsProjection ≫ _ :=
      Over.w (animatedPointsMap F ≫ η)
    refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy α.toNatTrans ≫ ·) h₁).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (nerveHomotopy_pointsProjection α)).trans ((Category.assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) h₂.symm)))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

end DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

open DerivedGeometry

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  {π : H →ₐc[k] A} {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- Conjugation on the points of a group. -/
theorem pointsPrecomp_pointConjugationHom (g : H →ₐ[k] k) (R : CommAlgCat.{u} k)
    (n : Points k H R) : pointsPrecomp (pointConjugationHom g) R n =
      constantPoint R g * n * (constantPoint R g)⁻¹ := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  have h₁ : pointsMap k H (pointHom n) (constantPoint H g) = constantPoint R g :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => (pointHom n).commutes _))
  have h₂ : pointsMap k H (pointHom n) (universalPoint k H) = n :=
    Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))
  refine (congrArg (pointHom n) (DFunLike.congr_fun (pointConjugation_eq g) a)).trans ?_
  rw [← h₁]
  nth_rw 3 [← h₂]
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

/-- **Conjugate homomorphisms** induce the same maps of classifying stacks. -/
theorem isInducedClassifyingMap_comp_pointConjugationHom {ηA : classifyingPoints k A ⟶ Z.obj}
    {f : Z ⟶ BG} (hf : IsInducedClassifyingMap π ηA η f) (g : H →ₐ[k] k) :
    IsInducedClassifyingMap (π.comp (pointConjugationHom g)) ηA η f := by
  let γ := fun R : CommAlgCat.{u} k => constantPoint R g
  have hγ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S), pointsMap k H f.hom (γ R) = γ S := fun f =>
    Units.ext (WithConv.ext (AlgHom.ext fun _ => f.hom.commutes _))
  let e : (classifyingFunctor π).toFunctor ≅
      (classifyingFunctor (π.comp (pointConjugationHom g))).toFunctor :=
    NatIso.ofComponents (fun a =>
      { hom := ⟨𝟙 a.base, γ a.base, rfl⟩
        inv := ⟨𝟙 a.base, (γ a.base)⁻¹, rfl⟩
        hom_inv_id := ActedFunctor.QuotientPoint.Hom.ext (Category.id_comp _)
          ((congrArg ((γ a.base)⁻¹ * ·) (hγ (𝟙 a.base))).trans (inv_mul_cancel _))
        inv_hom_id := ActedFunctor.QuotientPoint.Hom.ext (Category.id_comp _)
          ((congrArg (γ a.base * ·) ((map_inv (pointsMap k H (𝟙 a.base : a.base ⟶ _).hom) _).trans
            (congrArg _ (hγ (𝟙 a.base))))).trans (mul_inv_cancel _)) })
      fun {a b} p => ActedFunctor.QuotientPoint.Hom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) (by
          change γ b.base * pointsMap k H (𝟙 b.base : b.base ⟶ _).hom
              (pointsPrecomp π b.base p.elem) =
            pointsPrecomp (pointConjugationHom g) b.base (pointsPrecomp π b.base p.elem) *
              pointsMap k H p.base.hom (γ a.base)
          rw [hγ, pointsPrecomp_pointConjugationHom, inv_mul_cancel_right]
          rfl)
  let α : classifyingFunctor π ⟶ classifyingFunctor (π.comp (pointConjugationHom g)) :=
    { toNatTrans := e.hom
      isHomLift' := fun a => IsHomLift.map (ActedFunctor.QuotientPoint.forget _) (e.hom.app a) }
  have : ∀ a, IsIso (α.toNatTrans.app a) := fun a => inferInstanceAs (IsIso (e.hom.app a))
  have := (show leftFibrations BG.proj from BG.property).innerFibration
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.points := quasicategory_of_innerFibration BG.proj
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans hf
    (ClassicalPrestack.areNaturallyEquivalentOver_animatedPointsMap α η)

end MainEquivalence
