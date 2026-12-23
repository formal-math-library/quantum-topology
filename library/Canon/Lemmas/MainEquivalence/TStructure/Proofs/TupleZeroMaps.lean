import Canon.Lemmas.MainEquivalence.StackBundles.PointsCharts
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ZeroMaps
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections

/-!
# Maps to crystals in positive degrees on bundles with a tuple of points

On bundles with a root of a line and a tuple of points of the curve, crystals in degrees at most
zero have no maps to crystals in positive degrees.  The degrees are read where the tuple is smooth
over the power of the curve.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_smoothTuples`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement
open AlgebraicGeometry.BeilinsonDrinfeld (tuple power_hom_ext coord_comp coord_tuple)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Crystals in degrees at most zero have no maps to crystals in positive degrees** on bundles
with a root and a tuple of points, seen where the tuple is smooth over the power of the curve. -/
theorem eq_zero_of_smoothTuples (hH : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack X (hopfGroup k H))) {m : ℕ}
    {M N : StableHomotopy (isStableCategory_qcoh (rootedTuples L m).deRham)}
    (hM : ∀ (w : (rootedTuples L m).obj) (_ : Algebra.Smooth k ((rootedTuples L m).p.obj w)),
      Smooth (tuple w.snd.2).left → ∀ d : ℤ, 0 < d → IsZero ((chartModule w).obj (M⟦d⟧)))
    (hN : ∀ (w : (rootedTuples L m).obj) (_ : Algebra.Smooth k ((rootedTuples L m).p.obj w)),
      Smooth (tuple w.snd.2).left → ∀ d : ℤ, d ≤ 0 → IsZero ((chartModule w).obj (N⟦d⟧)))
    (f : M ⟶ N) : f = 0 := by
  obtain ⟨Λ, b, hb, hb', hb''⟩ := exists_tupleCharts (X := X) (ULift.{u} (Fin m))
  have := fun j => (hb j).1
  have key (w : (rootedTuples L m).obj) (j : Λ) (g : b j ⟶ w.snd)
      (hg : ((pointsStack X _).p.map g).hom.toRingHom.Smooth) : Smooth (tuple w.snd.2).left := by
    have h : Smooth ((algSpec (CommRingCat.of k)).map g.1.op).left :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).2 hg
    have e : tuple w.snd.2 = (algSpec (CommRingCat.of k)).map g.1.op ≫ tuple (b j).2 :=
      power_hom_ext fun i => (coord_tuple w.snd.2 i).trans ((congrFun g.2 i).symm.trans
        ((coord_comp _ _ i).trans (congrArg _ (coord_tuple (b j).2 i))).symm)
    rw [e]
    exact MorphismProperty.comp_mem @Smooth _ _ h (hb j).2
  exact eq_zero_of_productCharts (hasSmoothCharts_squareRootGerbe hH L) b hb' hb''
    (fun w hw j g hg => hM w hw (key w j g hg)) (fun w hw j g hg => hN w hw (key w j g hg)) f

end SatakeTheory.MainEquivalence

end
