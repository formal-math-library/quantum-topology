import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FramePoints

/-!
# The point of the curve of a colour

A Hecke colour with one label acts on the module at one of its labels.  The chain on the disc of the
colour has the point of the curve at that label.  So classes of crystals on the curve pull back
alike along both.

## Main definitions and results

* `SatakeTheory.Tori.curveLabelPoint`: the comparison of the points.
* `SatakeTheory.Tori.pullbackClass_curveDisc`: the comparison of the classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open LanglandsStatement.FactorisationOperation (Label)
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.Tori

variable {s : ℕ} {e : Fin 1 → Fin s}

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} (e : Fin 1 → Fin s)
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)

instance : Subsingleton (Label discOperation.{u}) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- **The point of the curve on the disc of the colour** is that at its label. -/
def curveLabelPoint :
    (tupleFunctor X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).comp
        (pointsStackMap X fun i : ULift.{u} (Fin 1) => ULift.up (e i.down)) ⟶
      (curveDisc hL hG e t).comp (labelPoint k H X discOperation) where
  app a := ⟨(crossDisc hG ((trivialRoots t _).obj a)).chain.map, funext fun i => by
    obtain ⟨hB, hx⟩ := operation_crossDisc hG ((trivialRoots t _).obj a)
    obtain ⟨j, hj⟩ := exists_label_eq (colourDisc hG ((trivialRoots t _).obj a)).colourChain 0
    have h := (crossDisc hG ((trivialRoots t _).obj a)).chain.points_eq j
    rw [hj] at h
    rw [Subsingleton.elim i ⟨0⟩]
    exact (h.trans (congrArg (fun j => _ ≫ a.1.points j) (labelMap_of_heq a _ hB hx j))).symm⟩
  naturality a b φ := by
    have h₁ : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain ((trivialRoots t _).map φ).1) =
        GlobalChain.Hom.map φ.1 :=
      congrArg (fun m => GlobalChain.Hom.map m.1) (forgetCurveRoots_map_trivialRoots t φ)
    have h : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain ((trivialRoots t _).map φ).1) ≫
        (crossDisc hG ((trivialRoots t _).obj b)).chain.map =
          (crossDisc hG ((trivialRoots t _).obj a)).chain.map ≫
            ChainPoint.Hom.map ((curveDisc hL hG e t).map φ).1 :=
      congrArg (fun x => x.chain.map) (crossDisc_naturality hG ((trivialRoots t _).map φ))
    exact Subtype.ext ((congrArg (· ≫ _) h₁).symm.trans h)
  isHomLift' a := by
    obtain ⟨h, hm⟩ := exists_map_crossDisc hG ((trivialRoots t _).obj a)
    exact IsHomLift.of_fac' _ _ _ rfl h.symm (hm.trans (by simp; rfl))

/-- **Classes on the curve at the label of the colour** are those at the point on its disc. -/
theorem pullbackClass_curveDisc {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
      (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory)
    (τ : Prestack.SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1)))) :
    Prestack.pullbackClass (ClassicalPrestack.deRhamMap
      (F.comp (tupleFunctor X (hopfGroup k H) _)) ≫ stackTuples X _)
        (Prestack.pullbackClass (tuplesDiagonal X fun i : ULift.{u} (Fin 1) => ULift.up (e i.down))
          τ) =
      Prestack.pullbackClass (ClassicalPrestack.deRhamMap (F.comp (curveDisc hL hG e t)))
        (Prestack.pullbackClass (ClassicalPrestack.deRhamMap (labelPoint k H X discOperation))
          (Prestack.pullbackClass (stackTuples X _) τ)) := by
  let c := Prestack.pullbackClass (stackTuples X (ULift.{u} (Fin 1))) τ
  let T : (curveFibre X (hopfGroup k H) _).toBasedCategory ⥤ᵇ
      (pointsStack X (ULift.{u} (Fin s))).toBasedCategory :=
    tupleFunctor X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))
  let φ : ULift.{u} (Fin 1) → ULift.{u} (Fin s) := fun i => ULift.up (e i.down)
  have h₁ : Prestack.pullbackClass (stackTuples X (ULift.{u} (Fin s)))
      (Prestack.pullbackClass (tuplesDiagonal X φ) τ) =
        Prestack.pullbackClass (ClassicalPrestack.deRhamMap (pointsStackMap X φ)) c := by
    rw [Prestack.pullbackClass_pullbackClass, ← pointsStackMap_stackTuples,
      ← Prestack.pullbackClass_pullbackClass]
  have h₂ : Prestack.pullbackClass (ClassicalPrestack.deRhamMap T)
      (Prestack.pullbackClass (ClassicalPrestack.deRhamMap (pointsStackMap X φ)) c) =
        Prestack.pullbackClass (ClassicalPrestack.deRhamMap (curveDisc hL hG e t))
          (Prestack.pullbackClass (ClassicalPrestack.deRhamMap
            (labelPoint k H X discOperation)) c) :=
    (pullbackClass_deRhamMap_comp T (pointsStackMap X φ) c).symm.trans ((DFunLike.congr_fun
      (pullbackClass_eq_of_natTrans (curveLabelPoint hL hG e t)) c).trans
        (pullbackClass_deRhamMap_comp (curveDisc hL hG e t) (labelPoint k H X discOperation) c))
  exact (Prestack.pullbackClass_pullbackClass _ _ _).symm.trans ((congrArg _ h₁).trans
    ((pullbackClass_deRhamMap_comp F T _).trans ((congrArg _ h₂).trans
      (pullbackClass_deRhamMap_comp F (curveDisc hL hG e t) _).symm)))

end SatakeTheory.Tori
