/-
A smooth positive orthonormal frame over every chart of an oriented Riemannian manifold.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Star
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Positive orthonormal frames over the charts

The coordinate vectors of a chart, made orthonormal by Gram-Schmidt and with the sign of the
coordinates on the first vector, form a positive orthonormal frame over the whole domain of the
chart. It is read in the coordinates as a linear map that depends smoothly on the point.

## Main definitions

* `Manifold.positiveFrameMap g o c x`: the frame at a point, as a map from `ℝⁿ`.
* `Manifold.positiveFrameInChart g o c z`: the same in the coordinates of the chart.

## Main results

* `Manifold.isPosOrthoFrame_positiveFrameMap`: the frame is orthonormal and positive.
* `Manifold.contDiffOn_positiveFrameInChart`: it is smooth.
-/

open Module Set Filter InnerProductSpace
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

omit [NeZero n] in
/-- The coordinate vectors of the chart at `c`, indexed by `Fin n`. -/
def coordinateVec (c x : M) (i : Fin n) : TangentSpace (𝓡 n) x :=
  chartFrame (𝓡 n) c x (Fin.cast finrank_euclideanSpace_fin.symm i)

/-- The Gram-Schmidt frame of the coordinate vectors, with the sign of the coordinates. -/
def positiveFrameVec (c x : M) (i : Fin n) : TangentSpace (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  (if i = 0 then frameSign (o.toFun x) (chartFrame (𝓡 n) c x) else 1) •
    gramSchmidtNormed ℝ (coordinateVec c x) i

/-- The frame at a point as a linear map from `ℝⁿ`. -/
def positiveFrameMap (c x : M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x :=
  LinearMap.toContinuousLinearMap ((FormCoeff.stdBasis n).constr ℝ (positiveFrameVec g o c x))

/-- The frame read in the coordinates of the chart at `c`. -/
def positiveFrameInChart (c : M) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) c).symm z) c ((extChartAt (𝓡 n) c).symm z)).comp
    (positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm z))

variable {g o}

/-- The frame map on the standard basis. -/
theorem positiveFrameMap_stdBasis (c x : M) (i : Fin n) :
    positiveFrameMap g o c x (FormCoeff.stdBasis n i) = positiveFrameVec g o c x i :=
  (FormCoeff.stdBasis n).constr_basis ℝ _ i

omit [NeZero n] in
/-- The coordinate vectors form a basis on the domain of the chart. -/
theorem exists_basis_coordinateVec {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    ∃ b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x), ⇑b = coordinateVec c x ∧
      ⇑(b.reindex (finCongr finrank_euclideanSpace_fin.symm)) = chartFrame (𝓡 n) c x := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x :=
    LinearEquiv.ofLinearMap (tangentCoordChange (𝓡 n) c x x).toLinearMap
      (tangentCoordChange (𝓡 n) x c x).toLinearMap
      (LinearMap.ext fun v => (tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source x)))
      (LinearMap.ext fun v => (tangentCoordChange_comp
        ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans (tangentCoordChange_self hx))
  refine ⟨((finBasis ℝ (EuclideanSpace ℝ (Fin n))).map e).reindex
    (finCongr finrank_euclideanSpace_fin), funext fun i => ?_, funext fun i => ?_⟩
  · rw [Basis.reindex_apply, Basis.map_apply]
    rfl
  · rw [Basis.reindex_apply, Basis.reindex_apply, Basis.map_apply]
    rfl

/-- **The frame is orthonormal and positive on the domain of the chart.** -/
theorem isPosOrthoFrame_positiveFrameMap {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    IsPosOrthoFrame g o x (positiveFrameMap g o c x) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  obtain ⟨b, hb, hb'⟩ := exists_basis_coordinateVec hx
  obtain ⟨b₁, hb₁, hb₁v⟩ := exists_basis_lineMap_gramSchmidtNormed b zero_le_one le_rfl
  simp only [sub_self, zero_smul, one_smul, zero_add] at hb₁v
  set hE : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hsig : frameSign (o.toFun x) (chartFrame (𝓡 n) c x) = 1 ∧
      (b₁.reindex (finCongr hE)).orientation = o.toFun x ∨
      frameSign (o.toFun x) (chartFrame (𝓡 n) c x) = -1 ∧
      (b₁.reindex (finCongr hE)).orientation = -o.toFun x := by
    have h1 : (b₁.reindex (finCongr hE)).orientation = (b.reindex (finCongr hE)).orientation := by
      rw [Basis.orientation_reindex, Basis.orientation_reindex, hb₁]
    rw [h1]
    by_cases h : ∃ b' : Basis _ ℝ (TangentSpace (𝓡 n) x),
        ⇑b' = chartFrame (𝓡 n) c x ∧ b'.orientation = o.toFun x
    · obtain ⟨b', hb'', ho⟩ := h
      refine Or.inl ⟨by rw [frameSign, if_pos ⟨b', hb'', ho⟩], ?_⟩
      rw [← ho]
      exact congrArg Basis.orientation (DFunLike.coe_injective (hb'.trans hb''.symm))
    · refine Or.inr ⟨by rw [frameSign, if_neg h], ?_⟩
      refine ((b.reindex (finCongr hE)).orientation.eq_or_eq_neg (o.toFun x)
        (Fintype.card_fin _)).resolve_left fun ho => h ⟨_, hb', ho⟩
  rcases hsig with ⟨hs, ho⟩ | ⟨hs, ho⟩
  · refine ⟨b₁, fun i => ?_, fun i j => ?_, ho⟩
    · rw [positiveFrameMap_stdBasis, hb₁v, positiveFrameVec, hs, ite_self, one_smul, hb]
    · rw [hb₁v, hb₁v]
      exact orthonormal_iff_ite.1 (gramSchmidtNormed_orthonormal b.linearIndependent) i j
  · refine ⟨b₁.unitsSMul (Function.update 1 0 (-1)), fun i => ?_, fun i j => ?_, ?_⟩
    · rw [positiveFrameMap_stdBasis, Basis.unitsSMul_apply, hb₁v, positiveFrameVec, hs, hb,
        Function.update_apply]
      split_ifs <;> simp
    · have h := orthonormal_iff_ite.1 (gramSchmidtNormed_orthonormal b.linearIndependent) i j
      simp only [Basis.unitsSMul_apply, hb₁v, Function.update_apply]
      show inner ℝ (E := TangentSpace (𝓡 n) x) _ _ = _
      simp only [Units.smul_def, real_inner_smul_left, real_inner_smul_right, h]
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp
      · simp [hij]
    · rw [Basis.orientation_reindex, Basis.orientation_neg_single, _root_.Orientation.reindex_neg,
        ← Basis.orientation_reindex, ho]
      exact neg_neg (o.toFun x)

/-- The frame at a point from its reading in the chart. -/
theorem positiveFrameMap_eq {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    positiveFrameMap g o c x =
      (tangentCoordChange (𝓡 n) c x x).comp
        (positiveFrameInChart g o c (extChartAt (𝓡 n) c x)) := by
  rw [positiveFrameInChart, (extChartAt (𝓡 n) c).left_inv hx]
  exact ContinuousLinearMap.ext fun v => ((tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source x))).symm

/-- The frame in the coordinates is invertible. -/
theorem isInvertible_positiveFrameInChart {c : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (positiveFrameInChart g o c z).IsInvertible := by
  have hx := (extChartAt (𝓡 n) c).map_target hz
  obtain ⟨B, hLB, -, -⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx
  refine ⟨(LinearEquiv.ofInjectiveEndo (positiveFrameInChart g o c z).toLinearMap
    ?_).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩
  have h1 : Function.Injective (positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm z)) := by
    refine fun v w h => ((FormCoeff.stdBasis n).equiv B (Equiv.refl _)).injective ?_
    have : ∀ u, (FormCoeff.stdBasis n).equiv B (Equiv.refl _) u =
        positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm z) u :=
      LinearMap.congr_fun ((FormCoeff.stdBasis n).ext
        (f₁ := ((FormCoeff.stdBasis n).equiv B (Equiv.refl _)).toLinearMap)
        (f₂ := (positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm z)).toLinearMap) fun i => by
          rw [LinearEquiv.coe_coe, Basis.equiv_apply]
          exact (hLB i).symm)
    rw [this, this, h]
  refine fun v w h => h1 ?_
  rw [positiveFrameMap_eq hx, (extChartAt (𝓡 n) c).right_inv hz]
  exact congrArg (fun u => tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
    ((extChartAt (𝓡 n) c).symm z) u) h

/-- **The frame is smooth in the coordinates.** -/
theorem contDiffOn_positiveFrameInChart (c : M) :
    ContDiffOn ℝ ∞ (positiveFrameInChart g o c) (extChartAt (𝓡 n) c).target := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  set t := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) c
  have hb : t.baseSet = (extChartAt (𝓡 n) c).source := by rw [extChartAt_source]; rfl
  have hsec : ∀ i, ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x => (⟨x, coordinateVec c x i⟩ : TangentBundle (𝓡 n) M)) t.baseSet := fun i => by
    refine t.contMDiffOn_section_baseSet_iff.2 ?_
    refine (contMDiffOn_const (c := finBasis ℝ (EuclideanSpace ℝ (Fin n))
      (Fin.cast finrank_euclideanSpace_fin.symm i))).congr fun x hx => ?_
    have hs : x ∈ (extChartAt (𝓡 n) c).source := hb ▸ hx
    exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source x⟩, hs⟩).trans
      (tangentCoordChange_self hs)
  have hli : ∀ x ∈ t.baseSet, LinearIndependent ℝ (fun i => coordinateVec c x i) := fun x hx => by
    obtain ⟨b, hb', -⟩ := exists_basis_coordinateVec (c := c) (x := x) (hb ▸ hx)
    exact hb' ▸ b.linearIndependent
  have hvec : ∀ i, ContDiffOn ℝ ∞
      (fun z => positiveFrameInChart g o c z (FormCoeff.stdBasis n i))
      (extChartAt (𝓡 n) c).target := fun i => by
    have h1 := contMDiffOn_gramSchmidtNormed hsec hli i
    have h2 : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun x => (⟨x, positiveFrameVec g o c x i⟩ : TangentBundle (𝓡 n) M)) t.baseSet := by
      refine ContMDiffOn.smul_section ?_ h1
      by_cases hi : i = 0
      · simp only [hi, if_true]
        intro x hx
        refine ((contMDiffAt_const
          (c := frameSign (o.toFun x) (chartFrame (𝓡 n) c x))).congr_of_eventuallyEq
            ?_).contMDiffWithinAt
        exact frameSign_chartFrame_eventuallyEq (𝓡 n) o (hb ▸ hx)
      · simp only [hi, if_false]
        exact contMDiffOn_const
    have h3 := (t.contMDiffOn_section_baseSet_iff.1 h2).comp (contMDiffOn_extChartAt_symm c)
      fun z hz => hb.symm ▸ (extChartAt (𝓡 n) c).map_target hz
    refine h3.contDiffOn.congr fun z _ => ?_
    show tangentCoordChange (𝓡 n) _ c _ (positiveFrameMap g o c _ _) = _
    rw [positiveFrameMap_stdBasis]
    rfl
  refine contDiffOn_clm_apply.2 fun v => ?_
  have he : EqOn (fun z => positiveFrameInChart g o c z v)
      (fun z => ∑ i, (FormCoeff.stdBasis n).repr v i •
        positiveFrameInChart g o c z (FormCoeff.stdBasis n i)) (extChartAt (𝓡 n) c).target :=
    fun z _ => by
      simp only
      conv_lhs => rw [← (FormCoeff.stdBasis n).sum_repr v]
      simp only [map_sum, map_smul]
  exact ((ContDiffOn.sum (s := Finset.univ) fun i _ =>
    (hvec i).const_smul ((FormCoeff.stdBasis n).repr v i)).congr fun z hz => he hz)

end Manifold

end
