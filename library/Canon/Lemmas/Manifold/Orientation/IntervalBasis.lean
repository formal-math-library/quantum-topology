/-
Positive bases at the points of a product of an interval and a three-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Positive bases of products with an interval

Let a map of the product of an interval and an oriented three-manifold to an oriented four-manifold
preserve the orientation.  The direction of the interval and a positive basis of the three-manifold
are mapped to a positive basis; so are the opposite direction and a negative basis.

## Main results

* `Manifold.Orientation.exists_basis_one`: the direction of increasing parameter is a positive
  basis of the tangent line of a segment.
* `Manifold.Orientation.exists_basis_icc`, `Manifold.Orientation.exists_basis_icc_neg`: the bases.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Orientation

/-- The direction of increasing parameter is a positive basis of the tangent line of a segment. -/
theorem exists_basis_one {s t : ℝ} [Fact (s < t)] (z : Icc s t) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) z),
      b.orientation = (icc s t).toFun z ∧ ∀ i, b i = 1 := by
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have he : ∀ i, e i = EuclideanSpace.single 0 1 := fun i => by simp [e, Fin.fin_one_eq_zero]
  let u : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) z)
  by_cases hz : (z : ℝ) < t
  · have hu : u 0 = 1 := (congrArg (fun L => L (1 : TangentSpace (𝓡∂ 1) z))
      (hasMFDerivAt_subtypeVal_Icc_of_lt s t hz).mfderiv).symm.trans (mfderiv_subtypeVal_Icc_one z)
    refine ⟨e, (icc_toFun_of_lt hz).symm, fun i => (he i).trans ?_⟩
    refine PiLp.ext fun k => ?_
    rw [Subsingleton.elim k 0]
    exact (by simp : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1).trans hu.symm
  · have hu : -u 0 = 1 := (congrArg (fun L => L (1 : TangentSpace (𝓡∂ 1) z))
      (hasMFDerivAt_subtypeVal_Icc_of_le s t (not_lt.1 hz)).mfderiv).symm.trans
        (mfderiv_subtypeVal_Icc_one z)
    refine ⟨e.map (LinearEquiv.neg ℝ), ?_, fun i => ?_⟩
    · rw [icc_toFun_of_le (not_lt.1 hz), ← map_neg_line]
      exact Basis.orientation_map _ _
    · refine (show e.map (LinearEquiv.neg ℝ) i = -e i by simp).trans ?_
      rw [he]
      refine PiLp.ext fun k => ?_
      rw [Subsingleton.elim k 0]
      exact (by simp : (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1).trans
        (neg_eq_iff_eq_neg.1 hu).symm

variable {V X : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oV : Orientation (𝓡 3) V} {oX : Orientation (𝓡∂ 4) X}
  {j : unitInterval × V → X} {r : unitInterval} {y : V}

/-- The direction of the interval and a positive basis of the three-manifold. -/
theorem exists_basis_icc (hj : ((icc 0 1).prod oV).PreservesAt oX j (r, y))
    (hjd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) j (r, y))
    {b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oV.toFun y) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j (r, y))),
      B 0 = mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) j (r, y)
        ((1 : TangentSpace (𝓡∂ 1) r), (0 : TangentSpace (𝓡 3) y)) ∧
      (∀ i : Fin 3, B i.succ = mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j (r, y)) y (b i)) ∧
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (j (r, y)) := by
  obtain ⟨c, hc, hc1⟩ := exists_basis_one r
  obtain ⟨B₁, hB₁, hl, hr⟩ := exists_basis_prod (icc 0 1) oV r y c hc _ hb
  obtain ⟨B₂, hB₂, h₂⟩ := hj.exists_basis (by simp) B₁ hB₁
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hd : ∀ v, mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j (r, y)) y v =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) j (r, y) ((0 : TangentSpace (𝓡∂ 1) r), v) := fun v =>
    (mfderiv_comp_apply (I' := (𝓡∂ 1).prod (𝓡 3)) y hjd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) v).trans
        (congrArg (fun L => mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) j (r, y) (L v)) mfderiv_prod_right)
  have h' : 4 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := by simp
  refine ⟨B₂.reindex (finCongr h4), ?_, fun i => ?_, ?_⟩
  · rw [Basis.reindex_apply]
    refine (h₂ (Fin.cast h' 0)).symm.trans (congrArg _ ?_)
    exact (hl (Fin.cast finrank_euclideanSpace_fin.symm 0) _ rfl).trans (congrArg (·, 0) (hc1 _))
  · rw [Basis.reindex_apply, hd]
    refine (h₂ (Fin.cast h' i.succ)).symm.trans (congrArg _ ?_)
    refine (hr (Fin.cast finrank_euclideanSpace_fin.symm i) _ (by simp [add_comm])).trans ?_
    rw [Basis.reindex_apply]
    rfl
  · rw [← hB₂]
    exact congrArg _ (Basis.eq_of_apply_eq fun i => by simp)

/-- The opposite direction of the interval and a negative basis of the three-manifold. -/
theorem exists_basis_icc_neg (hj : ((icc 0 1).prod oV).PreservesAt oX j (r, y))
    (hjd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) j (r, y))
    {b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = (-oV).toFun y) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j (r, y))),
      B 0 = -mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) j (r, y)
        ((1 : TangentSpace (𝓡∂ 1) r), (0 : TangentSpace (𝓡 3) y)) ∧
      (∀ i : Fin 3, B i.succ = mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j (r, y)) y (b i)) ∧
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (j (r, y)) := by
  have hj' : ((icc 0 1).prod (-oV)).PreservesAt (-oX) j (r, y) := by
    rw [prod_neg]
    exact Orientation.preservesAt_neg_neg_iff.2 hj
  obtain ⟨B, h0, h1, hB⟩ := exists_basis_icc hj' hjd hb
  refine ⟨B.unitsSMul (Function.update 1 0 (-1)), ?_, fun i => ?_, ?_⟩
  · simp [Basis.unitsSMul_apply, h0]
  · simp [Basis.unitsSMul_apply, h1]
  · rw [Basis.orientation_reindex, Basis.orientation_neg_single, _root_.Orientation.reindex_neg,
      ← Basis.orientation_reindex, hB]
    exact _root_.Orientation.neg_neg_eq _

end Manifold.Orientation
