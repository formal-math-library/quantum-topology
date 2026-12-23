import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushoutSquare
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.BarRealisation

/-!
# The terms of the bar construction are powers of the group

The tensor power of `H` in degree `n + 1` is the coproduct of `H` and the tensor power in degree
`n`, along the last face and the last tautological point.  For flat `H` it is also the coproduct of
animated algebras, so the terms of the bar construction are the powers of `G = Spec H` among
prestacks.

## Main results

* `MainEquivalence.isPushout_barTerm`: tensor powers as coproducts of algebras.
* `MainEquivalence.isPushout_barSquare`: as coproducts of animated algebras.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry Limits WithConv MonoidalCategory

noncomputable section

namespace MainEquivalence

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The last tautological point of a tensor power of `H`. -/
def lastFactor (n : ℕ) : CommAlgCat.of k H ⟶ (barCosimplicialAlgebra k H).obj ⦋n + 1⦌ :=
  CommAlgCat.ofHom (tensorPowerPoint k H (Fin.last n)).ofConv

/-- The last face keeps the other tautological points. -/
theorem barMap_last_comp (n : ℕ) (i : Fin n) :
    (barMap k H (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom).comp
      (tensorPowerPoint k H i).ofConv = (tensorPowerPoint k H i.castSucc).ofConv := by
  refine (tensorPowerLift_comp_single _ i).trans (congrArg ofConv ?_)
  have h (j : Fin (n + 1)) :
      ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom j : ℕ) = j :=
    congrArg Fin.val (Fin.succAbove_last_apply j)
  rw [nervePullback, h, h]
  exact intervalProd_succ_self _ i.castSucc

/-- **A tensor power of `H` is the coproduct of `H` and the previous one.** -/
theorem isPushout_barTerm (n : ℕ) :
    CategoryTheory.IsPushout (CommAlgCat.ofHom (Algebra.ofId k H))
      (CommAlgCat.ofHom (Algebra.ofId k (tensorPower k H n))) (lastFactor k H n)
      ((barCosimplicialAlgebra k H).map (SimplexCategory.δ (Fin.last (n + 1)))) := by
  refine ⟨⟨CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk _ (fun s => CommAlgCat.ofHom (tensorPowerLift
    (Fin.snoc (fun i => toConv (s.inr.hom.comp (tensorPowerPoint k H i).ofConv))
      (toConv s.inl.hom)))) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_
  · refine CommAlgCat.hom_ext ((tensorPowerLift_comp_single _ (Fin.last n)).trans ?_)
    rw [Fin.snoc_last]
  · refine CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i => ?_)
    refine (congrArg (AlgHom.comp _) (barMap_last_comp k H n i)).trans
      ((tensorPowerLift_comp_single _ i.castSucc).trans ?_)
    rw [Fin.snoc_castSucc]
    rfl
  · refine CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i => ?_)
    refine Eq.trans ?_ (tensorPowerLift_comp_single _ i).symm
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact congrArg CommAlgCat.Hom.hom h₁
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact (congrArg (AlgHom.comp m.hom) (barMap_last_comp k H n i)).symm.trans
        (congrArg (fun f => AlgHom.comp f.hom (tensorPowerPoint k H i).ofConv) h₂)

/-- The square of the last face and the last tautological point, among animated algebras. -/
def barSquare (n : ℕ) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
  CoherentNerve.squareNerveMap (FoundationalLemmas.SigmaInfinity.squareOfMaps
    (CommAlgCat.ofHom (Algebra.ofId k H)) (CommAlgCat.ofHom (Algebra.ofId k (tensorPower k H n)))
    (lastFactor k H n) ((barCosimplicialAlgebra k H).map (SimplexCategory.δ (Fin.last (n + 1))))
    (isPushout_barTerm k H n).w.symm) ≫ animatedAlgebras.ofAlgebraFunctor k

/-- **For flat `H` the terms of the bar construction are the powers of `G` among prestacks**: each
tensor power is the coproduct of `H` and the previous one among animated algebras. -/
theorem isPushout_barSquare [Algebra ℚ k] [Module.Flat k H] (n : ℕ) :
    animatedAlgebras.IsPushout (barSquare k H n) :=
  isPushout_of_flat (isPushout_barTerm k H n) (RingHom.flat_algebraMap_iff.2 ‹_›)

end MainEquivalence

end
