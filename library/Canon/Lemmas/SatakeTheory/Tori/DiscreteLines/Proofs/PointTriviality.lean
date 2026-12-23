import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamSections
import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Line bundles with connections at a point

The de Rham prestack of a point is a point, and line bundles on a point are trivial.

## Main result

* `SatakeTheory.Tori.pullbackClass_point_eq_one`: line bundles with connections are trivial at a
  rational point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [Field k]

/-- The points of the spectrum of `k` are the algebras. -/
theorem π_comp_pointFunctor : CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))) ⋙ BasePoint.pointFunctor k = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun a => Functor.Elements.ext _ _ rfl
    (Over.mkIdTerminal.hom_ext _ _)) fun a b f => ?_
  obtain ⟨R, a⟩ := a
  obtain ⟨S, b⟩ := b
  obtain rfl : a = Over.mkIdTerminal.from _ := Over.mkIdTerminal.hom_ext _ _
  obtain rfl : b = Over.mkIdTerminal.from _ := Over.mkIdTerminal.hom_ext _ _
  rfl

/-- The de Rham prestack of the spectrum of a field is a point. -/
theorem toPoint_comp_baseSection :
    toPoint (LanglandsStatement.schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))) ≫
      BasePoint.baseSection k = 𝟙 _ := by
  let p := (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).pointsProjection
  let r := animatedAlgebras.reducedPiZero k
  have h : (fibreProduct p r).ι ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ p =
      ((fibreProduct p r).ι ≫ SemiCartesianMonoidalCategory.snd _ _) ≫ r :=
    (Category.assoc _ _ _).symm.trans (isPullback_fibreProduct p r).w
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono (fibreProduct p r).ι).1
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)))
  change ((fibreProduct p r).ι ≫ SemiCartesianMonoidalCategory.snd _ _) ≫ r ≫
    nerveMap (BasePoint.pointFunctor k) = (fibreProduct p r).ι ≫ _
  have h' : p ≫ nerveMap (BasePoint.pointFunctor k) = 𝟙 _ :=
    congrArg (fun F => nerveMap F) π_comp_pointFunctor
  rw [← Category.assoc _ r, ← h, Category.assoc, Category.assoc, h']
  exact congrArg (_ ≫ ·) (Category.comp_id _)

variable [CharZero k]

/-- Line bundles are trivial on the de Rham prestack of the spectrum of `k`. -/
theorem pullbackClass_eq_one {Z : Prestack k}
    (g : LanglandsStatement.schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶ Z)
    (c : (connectiveClasses Z)ˣ) : pullbackClass g c.val.1 = 1 := by
  obtain ⟨K, hK, hc⟩ := c.val.2
  obtain ⟨K', hK', hc'⟩ := c.inv.2
  have hL : IsLineBundle Z K := isLineBundle_iff_sheafClass.2 ⟨hK, K', hK', by
    rw [hc, hc']
    exact congrArg Subtype.val c.val_inv⟩
  rw [← hc, ← Category.id_comp g, ← toPoint_comp_baseSection, Category.assoc,
    ← pullbackClass_pullbackClass, pullbackClass_sheafClass, sheafClass_eq_iff.2
      (nonempty_iso_structureSheaf_point _ (hL.pullback _)), sheafClass_structureSheaf, map_one]

/-- **Line bundles with connections are trivial at a rational point.** -/
theorem pullbackClass_point_eq_one {X : Over (Spec (CommRingCat.of k))}
    (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (c : (connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ) :
    pullbackClass ((Prestack.schemeDeRham k).map x) c.val.1 = 1 := by
  have := LanglandsTheory.isIso_from_algSpec_self (k := k)
  let t := Over.mkIdTerminal.from (testScheme (CommAlgCat.of k k))
  let D := Prestack.schemeDeRham k
  have h : D.map x = D.map t ≫ D.map (inv t ≫ x) := by
    rw [← D.map_comp, IsIso.hom_inv_id_assoc]
  exact (congrArg (fun m => pullbackClass m c.val.1) h).trans
    ((pullbackClass_pullbackClass _ _ _).symm.trans
      ((congrArg _ (pullbackClass_eq_one _ c)).trans (map_one _)))

end SatakeTheory.Tori

end
