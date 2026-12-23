import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ConstantTuples

/-!
# Slices at constant points as fibre products

Let the points of a prestack `W` in groupoids have an object of a stack `B` and a tuple of points of
the curve.  Those with a given constant tuple and a map from an object of `B` are the pairs of a
point of `W` and an object under the given one with the constant tuple.

## Main definitions and results

* `SatakeTheory.MainEquivalence.constantTupleAt`: the tuple at constant points is constant.
* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_constant`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite LanglandsStatement LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (prodLift elementsProj FiberProductPoint)
open SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) {B W : ClassicalPrestack k}
  (R : W.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (Q : W.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- The tuple at constant points is constant. -/
def constantTupleAt :
    ((elementsProj W (Q.toFunctor ⋙ coyoneda.obj (op (groundPoint x)))).comp R).comp
      (withConstant x B) ⟶ (elementsProj W _).comp (prodLift R Q) where
  app z := (constantCounitApp x B ⟨(prodLift R Q).obj z.1, z.2⟩).1
  naturality _ _ _ := hom_ext_tuple ((Category.comp_id _).trans (Category.id_comp _).symm)
  isHomLift' z := IsHomLift.of_fac' _ _ _ (R.w_obj z.1) (R.w_obj z.1)
    ((B.p.map_id _).trans ((eqToHom_refl _ rfl).symm.trans ((eqToHom_trans _ _).symm.trans
      (congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm))))

/-- The tuple at constant points is constant, and the point stays. -/
theorem fst_inv_constantAt (z) : FiberProductPoint.Hom.fst
    ((invTransformation (constantTupleAt x R Q)).toNatTrans.app z) = 𝟙 (R.obj z.1) := by
  have := isIso_transformation_app (constantTupleAt x R Q) z
  exact (Category.id_comp _).symm.trans (congrArg FiberProductPoint.Hom.fst
    (IsIso.hom_inv_id ((constantTupleAt x R Q).toNatTrans.app z)))

/-- **The chains under a bundle at constant points** are the pairs of a chain and a bundle under
the given one with the constant tuple. -/
theorem isPointEquivalence_pairLift_constant (b : B.obj) : IsPointEquivalence
    (pairLift ((elementsProj (sliceTotal Q (groundPoint x)) (((elementsProj W _).comp R).toFunctor ⋙
        coyoneda.obj (op b))).comp (elementsProj W _))
      (sliceMap ((elementsProj W _).comp R) b) (p := prodLift R Q)
      (q := (elementsProj B _).comp (withConstant x B))
      (BasedCategory.whiskerLeft (elementsProj (sliceTotal Q (groundPoint x)) _)
        (invTransformation (constantTupleAt x R Q)))) := by
  let c (z : (sliceTotal Q (groundPoint x)).obj) :
      (prodLift R Q).obj z.1 ⟶ (withConstant x B).obj (R.obj z.1) :=
    (invTransformation (constantTupleAt x R Q)).toNatTrans.app z
  have hc (z) : FiberProductPoint.Hom.fst (c z) = 𝟙 (R.obj z.1) := fst_inv_constantAt x R Q z
  refine ⟨fun z z' => ⟨fun m m' hm => ?_, fun m => ?_⟩, fun w => ?_⟩
  · have h₁ : m.1.1 = m'.1.1 := congrArg FiberProductPoint.Hom.fst hm
    exact CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ h₁)
  · let m₁ : z.1.1 ⟶ z'.1.1 := FiberProductPoint.Hom.fst m
    let m₂ : R.obj z.1.1 ⟶ R.obj z'.1.1 := (FiberProductPoint.Hom.snd m).1
    have hm₂ : z.2 ≫ m₂ = z'.2 := (FiberProductPoint.Hom.snd m).2
    have hw : (prodLift R Q).map m₁ ≫ c z'.1 = c z.1 ≫ (withConstant x B).map m₂ :=
      FiberProductPoint.Hom.w m
    have h₁ : R.map m₁ ≫ FiberProductPoint.Hom.fst (c z'.1) =
      FiberProductPoint.Hom.fst (c z.1) ≫ m₂ := congrArg FiberProductPoint.Hom.fst hw
    have h₂ : R.map m₁ = m₂ := by
      rw [hc, hc] at h₁
      exact (Category.comp_id _).symm.trans (h₁.trans (Category.id_comp _))
    refine ⟨⟨⟨m₁, groundPoint_hom_ext x _ _⟩, (congrArg (z.2 ≫ ·) h₂).trans hm₂⟩,
      FiberProductPoint.Hom.ext rfl (CategoryOfElements.ext _ _ _ h₂)⟩
  · obtain ⟨r, ⟨d, g⟩, i, hi⟩ := w
    let i₁ : (prodLift R Q).obj r ⟶ (withConstant x B).obj d := i.hom
    let i₂ : (withConstant x B).obj d ⟶ (prodLift R Q).obj r := i.inv
    let j : R.obj r ⟶ d := FiberProductPoint.Hom.fst i₁
    let j' : d ⟶ R.obj r := FiberProductPoint.Hom.fst i₂
    have e : j' ≫ j = 𝟙 d := congrArg FiberProductPoint.Hom.fst i.inv_hom_id
    let p : groundPoint x ⟶ ((withConstant x B).obj d).snd := constantMap fun _ => rfl
    let z : (sliceTotal ((elementsProj W (Q.toFunctor ⋙ coyoneda.obj (op (groundPoint x)))).comp R)
        b).obj := ⟨⟨r, p ≫ FiberProductPoint.Hom.snd i₂⟩, g ≫ j'⟩
    have h₁ : (g ≫ j') ≫ j = g :=
      (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) e).trans (Category.comp_id _))
    have h₃ : R.map (𝟙 r) ≫ j = FiberProductPoint.Hom.fst (c z.1) ≫ j :=
      congrArg (· ≫ j) ((R.map_id r).trans (hc z.1).symm)
    have h₂ : (prodLift R Q).map (𝟙 r) ≫ i₁ = c z.1 ≫ (withConstant x B).map j := hom_ext_tuple h₃
    exact ⟨z, ⟨𝟙 r, ⟨j, h₁⟩, h₂⟩, IsHomLift.of_fac' _ _ _ rfl rfl
      ((W.p.map_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩

end SatakeTheory.MainEquivalence

end
