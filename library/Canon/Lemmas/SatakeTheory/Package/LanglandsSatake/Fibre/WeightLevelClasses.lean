import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairDetection

/-!
# Restrictions to closed subsets of the classes of a level

A class of one degree of the pushforward to the point restricts to zero on a closed subset when
its classes out of the functions, followed by those out of the restriction to the subset, vanish.
So a class of cohomology at a level restricts to zero there when its classes on the bottom window
of that level, followed by the inverse images of those, vanish.

## Main results

* `LanglandsSatake.deRhamRestriction_eq_zero_of_levelClasses`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z : Set X.left}
  (hZ : IsClosed Z)

/-- **A class restricts to zero where its classes out of the functions do.** -/
theorem deRhamRestriction_eq_zero_of_levelClasses {e : ℤ} (v : (pointPushforward X e).obj M)
    (hv : ∀ (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + e }) (i : ℕ) (hmi : m.1 + i = 2 * n)
      (ψ : Ext ((extendByZero hZ.isLocallyClosed).obj M) (structureModuleOfDim X n) i),
      (levelClasses (k := k) X
          (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e v) m.1).comp
        ((Ext.mk₀ (restrictToClosed M hZ)).comp ψ (zero_add i)) hmi = 0) :
    ((deRhamRestriction X hZ e).app M).hom v = 0 := by
  refine funext fun n => Subtype.ext (ofExt_eq_zero_of_forall _ (v n) fun m i hmi ψ => ?_)
  have h := (sectionsSupportedInι_comp_classesEquiv X
    (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e v) n e m).trans
      (componentPart_lof X n e m v)
  rw [← h, Ext.comp_assoc _ _ _ (zero_add m.1) hmi (by omega)]
  exact (congrArg (fun y => (Ext.mk₀ _).comp y (zero_add _)) (hv n m i hmi ψ)).trans
    (Ext.comp_zero _ _ _ _ _)

end SatakePackage.LanglandsSatake

end
