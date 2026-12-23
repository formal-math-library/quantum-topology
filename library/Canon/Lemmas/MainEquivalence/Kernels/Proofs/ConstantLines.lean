import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CurvePoints
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFrames

/-!
# Line bundles with connection at a constant point of the curve

Let chains over the action of a Hecke colour with one label have a constant point of the curve.  The
discs of their colour have this point, so the map from the chains to the curve factors through the
point.  A line bundle with connection on the curve is trivial there, and its pullback to the chains
is trivial.

## Main results

* `SatakeTheory.MainEquivalence.pullbackClass_toFinal_eq_one`: line bundles at constant points.
* `SatakeTheory.MainEquivalence.pullbackClass_stepPoint_eq_one`: the pullback to the chains.
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor
  SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.Tori SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsLineBundle QCoh pullbackClass sheafClass toPoint)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- **Line bundles are trivial at constant points.** -/
theorem pullbackClass_toFinal_eq_one {k : Type u} [Field k] [CharZero k] {Y T : ClassicalPrestack k}
    {l : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (hl : IsLineBundle Y.deRham l)
    (c : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    pullbackClass (deRhamMap (T.toFinal.comp c)) (sheafClass l) = 1 := by
  let Z := (ClassicalPrestack.base k).deRham
  have : IsIso (ClassicalPrestack.base k).pointsProjection :=
    inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
  have : IsIso Z.proj :=
    (isPullback_fibreProduct (ClassicalPrestack.base k).pointsProjection
      (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  let i := inv Z.proj
  let s : Prestack.point k ⟶ Z := ObjectProperty.homMk (Over.homMk i (IsIso.inv_hom_id Z.proj))
  have hs : deRhamMap T.toFinal = toPoint _ ≫ s := by
    ext1
    ext1
    exact (cancel_mono Z.proj).1 ((Over.w (deRhamMap T.toFinal).hom).trans
      (Over.w (toPoint _ ≫ s).hom).symm)
  rw [Hecke.deRhamMap_comp, hs, Category.assoc, ← Prestack.pullbackClass_pullbackClass,
    Prestack.pullbackClass_sheafClass, Prestack.sheafClass_eq_iff.2
      (Prestack.nonempty_iso_structureSheaf_point _ (hl.pullback (s ≫ deRhamMap c))),
    Prestack.sheafClass_structureSheaf, map_one]

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- A rational point of the curve, as a point over every algebra. -/
def constantCurvePoint {ι : Type u} (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) (i : ι) :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
      (CrystalPoint.schemePrestack X).toBasedCategory :=
  ClassicalPrestack.toFunctor (W := ClassicalPrestack.base k) (fun A => groundTuple x A i)
    fun φ => testHom_groundTuple x φ i

variable {s : ℕ} {e : Fin 1 → Fin s}

/-- The point of the disc of the colour of a chain is that at the label of the colour. -/
theorem points_colourDisc (a : (actionFibre L e).obj) (i) :
    (colourDisc hG a).point.chain.points i = testHom (crossDisc hG a).chain.map ≫
      ((forgetCurveRoots L _).obj a).1.points (labelAt ((forgetCurveRoots L _).obj a) (e 0)) := by
  obtain ⟨hB, hx⟩ := operation_crossDisc hG a
  obtain ⟨j, rfl⟩ := exists_label_eq (colourDisc hG a).colourChain i
  exact ((crossDisc hG a).chain.points_eq j).trans (congrArg (fun j => _ ≫ _)
    (labelMap_of_heq ((forgetCurveRoots L _).obj a) _ hB hx j))

omit [Algebra.FiniteType k H] in
/-- The points of a chain whose tuple maps to a constant one. -/
theorem points_eq_groundTuple {a : (actionFibre L e).obj}
    {x : ULift.{u} (Fin s) → (testScheme (CommAlgCat.of k k) ⟶ X)} {b : (squareRootGerbe L).obj}
    (m : (lastTuple L e).obj a ⟶ (withConstant x (squareRootGerbe L)).obj b) [IsIso m] (i) :
    ((forgetCurveRoots L _).obj a).1.points (labelAt ((forgetCurveRoots L _).obj a) i) =
      groundTuple x _ ⟨i⟩ := by
  let n := inv ((ClassicalPrestack.fiberProductSnd (squareRootGerbe L).toFinal
    (pointsStack X _).toFinal).map m)
  exact (congrFun n.2 ⟨i⟩).symm.trans (testHom_groundTuple x n.1 ⟨i⟩)

variable {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)} {T : ClassicalPrestack k}

/-- The discs of the colour of chains at a constant point have this point. -/
theorem comp_stepPoint_eq
    (c : T.toBasedCategory ⥤ᵇ (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory)
    {y : T.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (β : c.comp (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ⟶
      y.comp (withConstant x (squareRootGerbe L))) :
    c.comp ((chainColour hG (id : Fin (0 + 1) → Fin (0 + 1))).comp
      ((discChain hL hG (0 + 1)).comp (stepPoint hL))) =
        T.toFinal.comp (constantCurvePoint x default) := by
  refine ClassicalPrestack.ext_of_valueAt fun t => ?_
  let m : (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))).obj (c.obj t) ⟶
    (withConstant x (squareRootGerbe L)).obj (y.obj t) := β.toNatTrans.app t
  have : IsIso m :=
    have := β.isHomLift' t
    BunPicard.isIso_of_isHomLift_id _ (R := T.p.obj t) (β.toNatTrans.app t)
  have h (i) := ((points_colourDisc hG (c.obj t) i).trans (congrArg (_ ≫ ·)
    (points_eq_groundTuple m (0 : Fin 1)))).trans (testHom_groundTuple x _ ⟨0⟩)
  exact (congrArg (testHom _ ≫ ·) (h _)).trans ((testHom_groundTuple x _ ⟨0⟩).trans
    (testHom_groundTuple x _ ⟨0⟩).symm)

/-- **A line bundle with connection on the curve is trivial on chains at a constant point.** -/
theorem pullbackClass_stepPoint_eq_one [CharZero k]
    {l : (QCoh (LanglandsStatement.schemeDeRham X) : SSet.{u + 1}) _⦋0⦌}
    (hl : IsLineBundle (LanglandsStatement.schemeDeRham X) l)
    (c : T.toBasedCategory ⥤ᵇ (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory)
    {y : T.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (β : c.comp (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ⟶
      y.comp (withConstant x (squareRootGerbe L))) :
    pullbackClass (deRhamMap (c.comp ((chainColour hG (id : Fin (0 + 1) → Fin (0 + 1))).comp
      ((discChain hL hG (0 + 1)).comp (stepPoint hL))))) (sheafClass l) = 1 := by
  rw [comp_stepPoint_eq hG hL c β]
  exact pullbackClass_toFinal_eq_one hl _

end Chains

end SatakeTheory.MainEquivalence

end
