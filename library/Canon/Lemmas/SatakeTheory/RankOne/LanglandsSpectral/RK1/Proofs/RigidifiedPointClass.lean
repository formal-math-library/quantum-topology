import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.RigidifiedSectionWeights

/-!
# The classes of rigidified local systems at the base point

A family of local systems with values in `pt/𝔾ₘ` that is rigidified at a rational point `p` is
evaluated at `p` to the trivial torsor up to the homotopy of the rigidification.  So the universal
bundle is trivial there, and so is a Poincaré bundle at every multiple of `p`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.pointSection_eq_baseSection_comp`: the section at a point.
* `LanglandsSpectral.RK1.pullbackClass_universalBundle_rigidified`: the bundle at the base point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands LanglandsStatement SatakeTheory.RankOne.LanglandsStatement

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The map of points of a rational point. -/
abbrev pointMapOf (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map p)

/-- **The section of a rational point** is the base point followed by the map of the point. -/
theorem pointSection_eq_baseSection_comp (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X) =
      BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (pointMapOf p) := by
  have key : BasePoint.pointFunctor k ⋙
      CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map p) = pointElements p :=
    elements_functor_ext (fun _ => rfl) rfl
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ rfl))))
  exact congrArg (fun G : CommAlgCat.{u} k ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ↦
      (animatedAlgebras.reducedPiZero k).app n s ⋙ G) key.symm

variable [CharZero k] {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- **The bundle of a rigidified family at its base point is trivial.** -/
theorem pullbackClass_universalBundle_rigidified (hL : Prestack.IsLineBundle Z L)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj) {S : Prestack k}
    (h : S.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e) :
    pullbackClass (Prestack.prod.lift
        (ObjectProperty.homMk (h ≫ pathFibreProduct.fst _ e) : S ⟶
          LanglandsStatement.localSystems X Z)
        (Prestack.toPoint S ≫
          (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X)))
      (sheafClass (universalBundle L)) = 1 := by
  let ev := mappingFibration.evalSection (pointSection p) Z.obj
  let e₀ : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  have heval := points_lift_toPoint_universalLocalSystem
    (ObjectProperty.homMk (h ≫ pathFibreProduct.fst _ e) : S ⟶ LanglandsStatement.localSystems X Z)
    (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X)
  have h₀ : ι₀ ≫ h.left ▷ Δ[1] ≫ pathFibreProduct.homotopy ev e =
      ((h ≫ pathFibreProduct.fst ev e) ≫ ev).left := by
    rw [ι₀_comp_assoc, pathFibreProduct.ι₀_homotopy]
    exact (Category.assoc _ _ _).symm
  have h₁ : ι₁ ≫ h.left ▷ Δ[1] ≫ pathFibreProduct.homotopy ev e =
      Prestack.Hom.points (Prestack.toPoint S ≫ e₀) := by
    rw [ι₁_comp_assoc, pathFibreProduct.ι₁_homotopy, InfinityCat.pathFibreProduct.snd_eq_hom,
      ← Category.assoc, Over.w h]
    rfl
  have hK : (h.left ▷ Δ[1] ≫ pathFibreProduct.homotopy ev e) ≫ Z.proj =
      fst _ _ ≫ S.proj := by
    rw [Category.assoc]
    erw [pathFibreProduct.homotopy_hom]
    rw [whiskerRight_fst_assoc, Over.w h]
  obtain ⟨i⟩ := Prestack.nonempty_iso_underlyingPullback_of_homotopy _ hK
    (h₀.trans heval.symm) h₁ L
  rw [universalBundle, ← Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_pullbackClass]
  refine ((Prestack.pullbackClass_sheafClass _ _).trans
    (Prestack.sheafClass_eq_iff.2 ⟨i⟩)).trans ?_
  rw [← Prestack.pullbackClass_sheafClass, ← Prestack.pullbackClass_pullbackClass,
    pullbackClass_point_eq_one hL, map_one]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
