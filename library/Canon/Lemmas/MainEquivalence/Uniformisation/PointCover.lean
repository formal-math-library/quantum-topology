import Canon.Lemmas.MainEquivalence.Uniformisation.LiftPoint
import Canon.Lemmas.MainEquivalence.Uniformisation.OffPoint
import Canon.Lemmas.MainEquivalence.Uniformisation.PointDisc

/-!
# The covering of a curve by a disc and the complement of a point

A uniformiser at a rational point `x` of a smooth projective curve `X` over an algebraically closed
field gives the covering of the products `X × Spec A` by the part off `x` and the disc `Spec A⟦t⟧`.
Sections of a bundle on the disc lift along surjections of algebras with nilpotent kernel.

## Main definitions and results

* `ClassicalLanglands.pointCover`: the covering.
* `ClassicalLanglands.exists_lift_frame`: sections on the disc lift.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The covering of a curve by the complement of a rational point and the disc there. -/
def pointCover : DiscCover X where
  off :=
    { obj := fun A => Over.mk ((punctureAt x ((algSpec (.of k)).obj A)).ι ≫ (X ⊗ _).hom)
      map := fun f => punctureMap x ((algSpec (.of k)).map f)
      map_id := fun A => hom_ext_punctureAt (by
        rw [punctureMap_comp, CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp,
          Category.comp_id])
      map_comp := fun f g => hom_ext_punctureAt (by
        rw [Category.assoc, punctureMap_comp, punctureMap_comp, ← Category.assoc, punctureMap_comp,
          Functor.map_comp, whiskerLeft_comp, Category.assoc]) }
  disc :=
    { obj := fun A => discOver k A.unop
      map := fun f => discOverMap f.unop
      map_id := fun A => discOverMap_id A.unop
      map_comp := fun f g => discOverMap_comp g.unop f.unop }
  meet :=
    { obj := fun A => puncturedDiscOver k A.unop
      map := fun f => puncturedDiscOverMap f.unop
      map_id := fun A => puncturedDiscOverMap_id A.unop
      map_comp := fun f g => puncturedDiscOverMap_comp' g.unop f.unop }
  offMap :=
    { app := fun A => openInclusion (punctureAt x ((algSpec (.of k)).obj A))
      naturality := fun A B f => punctureMap_comp _ }
  discMap :=
    { app := fun A => discMapOver ht A.unop
      naturality := fun A B f => discOverMap_discMapOver ht f.unop }
  toOff :=
    { app := fun A => puncturedDiscMapOver A.unop ht
      naturality := fun A B f => hom_ext_punctureAt (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (puncturedDiscMapOver_comp ht B.unop)).trans ?_)
        refine Eq.trans ?_ ((congrArg (_ ≫ ·) (punctureMap_comp _)).symm.trans
          (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ ((congrArg (· ≫ X ◁ parameterMap f.unop)
          (puncturedDiscMapOver_comp ht A.unop).symm).trans (Category.assoc _ _ _))
        rw [← Category.assoc, puncturedDiscOverMap_comp, Category.assoc, discOverMap_discMapOver,
          Category.assoc]) }
  toDisc :=
    { app := fun A => puncturedDiscInclusion k A.unop
      naturality := fun A B f => puncturedDiscOverMap_comp f.unop }
  isPullback A := ht.isPullback_puncturedDiscMapOver A.unop
  hasGlueCharts A := ht.hasGlueCharts_discMapOver A.unop

/-- **Sections of a bundle on the disc lift along thickenings.** -/
theorem exists_lift_frame {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    {A K : CommAlgCat.{u} k} {φ : A ⟶ K} (hφ : Function.Surjective φ.hom)
    (hn : IsNilpotent (RingHom.ker φ.hom))
    (E : SchemeTorsor (LanglandsStatement.hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A)))
    {s₀ : (pointCover ht).disc.obj (op K) ⟶ E.tot}
    (hs₀ : s₀ ≫ E.proj = (pointCover ht).disc.map φ.op ≫ (pointCover ht).discMap.app (op A)) :
    ∃ s : (pointCover ht).disc.obj (op A) ⟶ E.tot,
      s ≫ E.proj = (pointCover ht).discMap.app (op A) ∧ (pointCover ht).disc.map φ.op ≫ s = s₀ :=
  SchemeTorsor.exists_lift_disc_point E hφ hn (discMapOver ht A) hs₀

end ClassicalLanglands

end
