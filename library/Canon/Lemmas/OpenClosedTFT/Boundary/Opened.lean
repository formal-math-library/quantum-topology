/-
The opened surface of a marked surface: its orientation and its boundary.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Basic
import Canon.Lemmas.OpenClosedTFT.Smoothing.Orientation
import Canon.Lemmas.OpenClosedTFT.Boundary.Edge
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Interval

/-!
# The opened surface of a marked surface

The opening `z ↦ -cos (π z)` of the corners carries the product orientation of the collar of the
unit interval, half line first, to the standard orientation of the half plane.  So the opened
surface of a marked surface carries the orientation in which all its half plane charts preserve
orientation.  Its boundary is the boundary of the marked surface, and the marked intervals are
the segments `[-1, 1]` of the edges of these charts.

## Main results

* `OpenClosedTFT.preservesAt_stripHomeomorph`: the sign of the opening.
* `OpenClosedTFT.MarkedSurface.exists_orientation_opened`: the orientation.
* `OpenClosedTFT.MarkedSurface.toOpened_mem_boundary_iff`: the boundary.
* `OpenClosedTFT.MarkedSurface.opened_edgePoint`: the marked intervals on the edges.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT

/-- The middle of the bottom of the collar of the unit interval. -/
def stripMiddle : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 :=
  (Manifold.halfLineMk 0, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The middle of the bottom is no corner. -/
theorem stripMiddle_notMem : stripMiddle ∉ stripCorners := by
  rintro (h | h) <;> exact absurd (congrArg Complex.re h) (by simp [stripMiddle, stripCoord])

/-- At the middle of the bottom the opening of the corners carries the product orientation of
the half line and the interval to the standard orientation of the half plane. -/
theorem preservesAt_stripHomeomorph :
    (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).PreservesAt planeOrientation
      stripHomeomorph stripMiddle := by
  set p := stripMiddle with hp
  let E1 := EuclideanSpace ℝ (Fin 1)
  let pr : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (1 : Fin 2)).prod (EuclideanSpace.proj (0 : Fin 2)))
  have hv : (p.2 : ℝ) < 1 := by norm_num [hp, stripMiddle]
  -- the differentials of the coordinates
  have hs : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) stripCoord p
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((pr.comp (ContinuousLinearMap.snd ℝ E1 E1)).prod
          (pr.comp (ContinuousLinearMap.fst ℝ E1 E1)))) := by
    have h1 := (Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hv).comp p
      (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) p)
    have h2 := (Manifold.hasMFDerivAt_halfLineCoord p.1).comp p
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) p)
    exact ⟨continuous_stripCoord.continuousAt,
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt _
        (h1.2.prodMk h2.2)⟩
  have hpl : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) planeCoord (stripHomeomorph p) K :=
    K.hasMFDerivAt.comp (stripHomeomorph p) (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2))
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) stripHomeomorph p :=
    (contMDiff_stripHomeomorph p).mdifferentiableAt (by simp)
  have hc : stripCoord p = 1 / 2 := by
    refine Complex.ext ?_ ?_ <;> simp [hp, stripMiddle, stripCoord, Manifold.halfLineMk]
  have hoc : HasFDerivAt openCorners
      ((Real.pi : ℝ) • ContinuousLinearMap.id ℝ ℂ) (stripCoord p) := by
    refine ((hasStrictDerivAt_openCorners _).hasStrictFDerivAt.restrictScalars ℝ
      ).hasFDerivAt.congr_fderiv ?_
    ext v
    rw [hc]
    rw [show (Real.pi : ℂ) * (1 / 2) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
    simp [mul_comm]
  have hcomm : planeCoord ∘ stripHomeomorph = openCorners ∘ stripCoord :=
    funext fun q => planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem q))
  set L : E1 × E1 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) stripHomeomorph p with hLdef
  have key : ∀ v : E1 × E1, K (L v) =
        (Real.pi : ℝ) • (Complex.equivRealProdCLM.symm (v.2 0, v.1 0)) := by
    intro v
    have hA := (hpl.comp p hd.hasMFDerivAt).mfderiv
    have hB := (hoc.hasMFDerivAt.comp p hs).mfderiv
    rw [hcomm] at hA
    exact DFunLike.congr_fun (hA.symm.trans hB) v
  -- the determinant
  have hE : finrank ℝ E1 = 1 := finrank_euclideanSpace_fin
  have hn : finrank ℝ (E1 × E1) = 2 := by rw [Module.finrank_prod, hE]
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  set e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis with he
  let b : Basis (Fin 2) ℝ (E1 × E1) := (e.prod e).reindex finSumFinEquiv
  have h0 : b 0 = (e 0, 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_zero e e
  have h1 : b 1 = (0, e 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_one e e
  have hb : (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).toFun p =
      (b.reindex (finCongr hn.symm)).orientation := by
    rw [Manifold.Orientation.prod_toFun, Manifold.Orientation.icc_toFun_of_lt hv]
    exact _root_.Orientation.prod_orientation_of_finrank_eq_one hE hE hn e e b h0 h1
  have hb' : planeOrientation.toFun (stripHomeomorph p) =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr hn'.symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn' b _ hb hb' ?_
  have hL : ∀ v : E1 × E1, L v 0 = Real.pi * v.1 0 ∧ L v 1 = Real.pi * v.2 0 := fun v =>
    ⟨(congrArg Complex.im (key v)).trans (by simp),
      (congrArg Complex.re (key v)).trans (by simp)⟩
  show 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i => L (b i)
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rw [(hL _).1, (hL _).2, (hL _).1, (hL _).2, h0, h1]
  simp [he, Real.pi_pos]

namespace MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α) [Finite α]

/-- **The orientation of the opened surface.**  The opened surface of a marked surface carries an
orientation which agrees with that of the marked surface away from the corners and which all
half plane charts preserve. -/
theorem exists_orientation_opened :
    ∃ o' : Manifold.Orientation (𝓡∂ 2) M.openings.Opened,
      (∀ z, z ∈ M.openings.regular → M.orientation.PreservesAt o' M.openings.toOpened z) ∧
      ∀ a, planeOrientation.Preserves o' (M.openings.opened a) := by
  obtain ⟨o', s, hs, hreg, hpres, hsg⟩ := M.openings.exists_orientation M.orientation
  refine ⟨o', hreg, fun a => ?_⟩
  rcases hs a with h | h
  · exact h ▸ hpres a
  exfalso
  set y := stripHomeomorph stripMiddle with hy
  have hsym : stripHomeomorph.symm y = stripMiddle := Homeomorph.symm_apply_apply _ _
  have hmem : M.openings.ofOpened (M.openings.opened a y) ∈ M.openings.regular := by
    refine (M.openings.opened_mem_regular_iff a y).2 (not_or.1 fun h' => stripMiddle_notMem ?_)
    have e : openCorners (stripCoord stripMiddle) = planeCoord y :=
      (planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem _))).symm
    exact (openCorners_mem_pair_iff (stripCoord_mem _)).1 (e ▸ h')
  have hg := hsg a y hmem
  rw [h] at hg
  have hg' : planeOrientation.PreservesAt (-M.orientation)
      (M.openings.ofOpened ∘ M.openings.opened a) y :=
    Manifold.Orientation.PreservesAt.of_neg_left hg
  have hcomp := hg'.comp preservesAt_stripHomeomorph
    ((M.openings.isLocalDiffeomorphAt_opened_regular hmem).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_stripHomeomorph _).mdifferentiableAt (by simp))
  exact (M.preserves_intervalCollar a stripMiddle).not_neg
    (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun q => congrArg (M.intervalCollar a)
      (stripHomeomorph.symm_apply_apply q)))

/-- **The boundary of the opened surface is the boundary.** -/
theorem toOpened_mem_boundary_iff (z : M.carrier) :
    M.openings.toOpened z ∈ (𝓡∂ 2).boundary M.openings.Opened ↔
      z ∈ Manifold.quarterPlane.boundary M.carrier := by
  by_cases hz : z ∈ M.openings.regular
  · exact ((M.openings.isLocalDiffeomorphAt_toOpened hz).isBoundaryPoint_iff (by simp)).symm
  · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hz)
    have h0 : p.1.1 0 = 0 := by
      rcases hp with h | h <;> exact congrArg Complex.im h
    refine iff_of_true ?_ ?_
    · rw [← M.openings.opened_stripHomeomorph a p]
      refine ((M.openings.isLocalDiffeomorph_opened a _).isBoundaryPoint_iff (by simp)).1 ?_
      have him : (stripHomeomorph p).1 0 = 0 := by
        have e := planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem p))
        refine (congrArg Complex.im e).trans ?_
        rw [openCorners_im, show (stripCoord p).im = 0 from h0]
        simp
      rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
      simp only [extChartAt, mfld_simps, Set.mem_ofPred_eq]
      exact him.symm
    · refine ((M.isLocalDiffeomorph_intervalCollar a p).isBoundaryPoint_iff (by simp)).1 ?_
      show p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _
      rw [ModelWithCorners.boundary_prod]
      refine Or.inr ⟨?_, mem_univ _⟩
      show (𝓡∂ 1).IsBoundaryPoint p.1
      rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
      simp only [extChartAt, mfld_simps, Set.mem_ofPred_eq]
      exact h0.symm

omit [Finite α] in
/-- The marked interval lies on the edge of its half plane chart, `s` at `-cos (π s)`. -/
theorem opened_edgePoint (a : α) (s : Icc (0 : ℝ) 1) :
    M.openings.opened a (edgePoint (-Real.cos (Real.pi * s))) =
      M.openings.toOpened (M.intervalEnd a s) := by
  have e : stripHomeomorph (Manifold.halfLineMk 0, s) = edgePoint (-Real.cos (Real.pi * s)) := by
    have hz : stripCoord (Manifold.halfLineMk 0, s) = ((s : ℝ) : ℂ) :=
      Complex.ext rfl (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    show planePoint (openCorners (stripCoord (Manifold.halfLineMk 0, s))) = _
    apply Subtype.ext
    ext k
    fin_cases k
    · simp [planePoint, edgePoint, hz, openCorners_im]
    · simp [planePoint, edgePoint, hz, openCorners_re]
  rw [← e, CornerOpenings.opened_stripHomeomorph]
  rfl

end MarkedSurface

end OpenClosedTFT
