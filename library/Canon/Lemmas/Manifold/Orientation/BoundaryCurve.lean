/-
The boundary orientation of an oriented surface, and the orientation behaviour of collars.
-/
import Canon.Bordism.HalfLine
import Canon.Manifold.Orientation.Prod
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Form
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The boundary orientation of an oriented surface

The boundary of a surface `F` is a curve, charted by the restrictions of the charts of `F` with
the first coordinate forgotten.  At a boundary point the derivative of a change of charts of `F`
keeps the line `{v₀ = 0}` and sends the inward vector `e₀` to a vector with positive first
coordinate, so its determinant is a positive multiple of the determinant of the change of charts
of the boundary.  Hence the signs of an orientation of `F`, read in charts along the boundary,
give an orientation of the boundary; with the signs reversed it is the boundary orientation in
the convention *outward normal first*.  A collar `c : [0, ∞) × ∂F → F`, whose first direction is
inward, then reverses orientation.

## Main results

* `Manifold.exists_det_tangentCoordChange_boundary`: comparison of the determinants of the
  changes of coordinates of the surface and of its boundary.
* `Manifold.exists_orientation_boundary_of_sign`: the boundary orientation, described in charts.
* `Manifold.Orientation.preservesAt_collar_bottom`: the orientation behaviour of a collar at a
  point of the bottom.
* `Manifold.exists_orientation_boundary_reverses`: the boundary of an oriented surface has an
  orientation for which every collar reverses orientation.
-/

open scoped Manifold ContDiff Topology
open Module Manifold.BoundaryStatement Manifold.BoundaryChartChange

noncomputable section

namespace Manifold

/-- The determinant of a linear endomorphism of the plane which maps the second basis vector to
a vector with vanishing first coordinate is the product of its two diagonal coefficients. -/
theorem det_plane_eq_mul_of_apply_single_one_zero
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : T (EuclideanSpace.single 1 1) 0 = 0) :
    T.det = T (EuclideanSpace.single 0 1) 0 * T (EuclideanSpace.single 1 1) 1 := by
  have h1 := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  rw [ContinuousLinearMap.det, ← h1, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h]

/-- The determinant of a linear endomorphism of the line is its coefficient. -/
theorem det_line_eq_apply_single_zero
    (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    T.det = T (EuclideanSpace.single 0 1) 0 := by
  have h1 := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
  rw [ContinuousLinearMap.det, ← h1, Matrix.det_fin_one]
  simp [LinearMap.toMatrix_apply]

/-- In the plane, `z ↦ (0, z)` sends the basis vector of the line to the second basis vector. -/
theorem insertZero_two_single :
    insertZero 2 (EuclideanSpace.single 0 1) =
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [insertZero]


section Boundary

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  [cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F)]
  [IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F)]

/-- At a boundary point of a surface, the determinant of the change of coordinates of the
tangent bundle of the surface is a positive multiple of the determinant of the change of
coordinates of the tangent bundle of the boundary curve, for restricted charts. -/
theorem exists_det_tangentCoordChange_boundary (hcs : ChartsRestrict (n := 2) cs)
    {y₀ y : (𝓡∂ 2).boundary F} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) y₀).source) :
    ∃ a : ℝ, 0 < a ∧ (tangentCoordChange (𝓡∂ 2) y₀.1 y.1 y.1).det =
      a * (tangentCoordChange (𝓡 1) y₀ y y).det := by
  have hy' : y.1 ∈ (chartAt (EuclideanHalfSpace 2) y₀.1).source :=
    (BoundaryForm.mem_boundaryChart_source (m := 1) hcs).1 hy
  have h1 := BoundaryForm.insertZero_tangentCoordChange_boundary (m := 1) hcs hy
    (EuclideanSpace.single 0 1)
  rw [insertZero_two_single] at h1
  have h2 : tangentCoordChange (𝓡∂ 2) y₀.1 y.1 y.1 (EuclideanSpace.single 1 1) 0 = 0 := by
    rw [← h1]
    exact insertZero_apply_zero (n := 2) _
  have h3 : tangentCoordChange (𝓡∂ 2) y₀.1 y.1 y.1 (EuclideanSpace.single 1 1) 1 =
      (tangentCoordChange (𝓡 1) y₀ y y).det := by
    rw [← h1, det_line_eq_apply_single_zero]
    simp [insertZero]
  refine ⟨_, tangentCoordChange_single_zero_pos hy' (mem_chart_source _ y.1) y.2, ?_⟩
  rw [det_plane_eq_mul_of_apply_single_one_zero _ h2, h3]


/-- The signs of an orientation of a surface, restricted to the boundary curve and reversed,
satisfy the continuity condition of an orientation of the boundary curve. -/
theorem eventually_neg_sign_mul_det_boundary_pos (hcs : ChartsRestrict (n := 2) cs)
    (o : Orientation (𝓡∂ 2) F)
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (x₀ : (𝓡∂ 2).boundary F) :
    ∀ᶠ x in 𝓝 x₀, 0 < -o.sign w x.1 * -o.sign w x₀.1 *
      (tangentCoordChange (𝓡 1) x x₀ x).det := by
  have h1 : ∀ᶠ x in 𝓝 x₀, 0 < o.sign w x.1 * o.sign w x₀.1 *
      (tangentCoordChange (𝓡∂ 2) x.1 x₀.1 x.1).det :=
    continuous_subtype_val.continuousAt.eventually (o.eventually_sign_mul_det_pos w x₀.1)
  have h2 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).open_source.mem_nhds (mem_chart_source _ x₀)
  filter_upwards [h1, h2] with x hx hxs
  obtain ⟨a, ha, hdet⟩ := exists_det_tangentCoordChange_boundary hcs hxs
  have hxs' : x.1 ∈ (chartAt (EuclideanHalfSpace 2) x₀.1).source :=
    (BoundaryForm.mem_boundaryChart_source (m := 1) hcs).1 hxs
  have h3 := det_tangentCoordChange_mul_det (I := 𝓡∂ 2) (mem_chart_source _ x.1) hxs'
  have h4 := det_tangentCoordChange_mul_det (I := 𝓡 1) (mem_chart_source _ x) hxs
  have h5 : (tangentCoordChange (𝓡 1) x x₀ x).det =
      a * (tangentCoordChange (𝓡∂ 2) x.1 x₀.1 x.1).det := by
    calc (tangentCoordChange (𝓡 1) x x₀ x).det
        = (tangentCoordChange (𝓡 1) x x₀ x).det *
            ((tangentCoordChange (𝓡∂ 2) x₀.1 x.1 x.1).det *
              (tangentCoordChange (𝓡∂ 2) x.1 x₀.1 x.1).det) := by rw [h3, mul_one]
      _ = a * (tangentCoordChange (𝓡∂ 2) x.1 x₀.1 x.1).det *
            ((tangentCoordChange (𝓡 1) x₀ x x).det *
              (tangentCoordChange (𝓡 1) x x₀ x).det) := by rw [hdet]; ring
      _ = a * (tangentCoordChange (𝓡∂ 2) x.1 x₀.1 x.1).det := by rw [h4, mul_one]
  rw [h5]
  have h6 := mul_pos ha hx
  calc (0 : ℝ) < a * (o.sign w x.1 * o.sign w x₀.1 *
      (tangentCoordChange (𝓡∂ 2) x.1 x₀.1 x.1).det) := h6
    _ = _ := by ring

/-- **The boundary orientation of an oriented surface**, outward normal first.  With respect to
orientations `w` of the plane and `w'` of the line, the boundary curve of a surface with the
orientation `o` has an orientation which is `-w'` at the boundary points where `o` is `w`, and
`w'` at the boundary points where `o` is `-w`. -/
theorem exists_orientation_boundary_of_sign (hcs : ChartsRestrict (n := 2) cs)
    (o : Orientation (𝓡∂ 2) F)
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (w' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
    ∃ oM : Orientation (𝓡 1) ((𝓡∂ 2).boundary F), ∀ b : (𝓡∂ 2).boundary F,
      (@Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _) (o.toFun b.1) w →
        @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) _) (oM.toFun b) (-w')) ∧
      (¬ @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _) (o.toFun b.1) w →
        @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) _) (oM.toFun b) w') := by
  obtain ⟨oM, hoM⟩ := Orientation.exists_of_sign (I := 𝓡 1) w'
    (fun b : (𝓡∂ 2).boundary F => -o.sign w b.1)
    (eventually_neg_sign_mul_det_boundary_pos hcs o w)
  refine ⟨oM, fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hoM b, Orientation.sign_of_eq h, if_neg (by norm_num)]
  · rw [hoM b, Orientation.sign_of_ne h, if_pos (by norm_num)]


/-- A map `c` from the product of the half line with the boundary curve of a surface to the
surface, which is the inclusion on the bottom and has inward velocity at `(0, b)`, preserves
orientation at `(0, b)` when the product has there the product of the standard orientations of
two lines and the surface has at `b` the standard orientation of the plane. -/
theorem Orientation.preservesAt_collar_bottom (hcs : ChartsRestrict (n := 2) cs)
    {oP : Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F)}
    {oF : Orientation (𝓡∂ 2) F} {c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F}
    (b : (𝓡∂ 2).boundary F)
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b))
    (hc0 : ∀ b, c (halfLineMk 0, b) = b)
    (hpos : 0 < EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
      (halfLineMk 0, b) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1)))))
    (hP : oP.toFun (halfLineMk 0, b) = _root_.Orientation.prod
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation)
    (hF : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _) (oF.toFun b.1)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation) :
    oP.PreservesAt oF c (halfLineMk 0, b) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, hE]
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  set e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis with he
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (e.prod e).reindex finSumFinEquiv
  have hB0 : B 0 = (e 0, 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_zero e e
  have hB1 : B 1 = (0, e 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_one e e
  have hb : oP.toFun (halfLineMk 0, b) = (B.reindex (finCongr hn.symm)).orientation :=
    hP.trans (_root_.Orientation.prod_orientation_of_finrank_eq_one hE hE hn e e B hB0 hB1)
  have hb' : ∀ y : F, y = b.1 → @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _)
      (oF.toFun y) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr hn'.symm)).orientation := by
    rintro y rfl
    exact hF
  -- the differential along the boundary is the differential of the inclusion
  have hcomp : (c ∘ fun b' : (𝓡∂ 2).boundary F => (halfLineMk 0, b')) = Subtype.val :=
    funext hc0
  have hd := mfderiv_comp (I := 𝓡 1) (I' := (𝓡∂ 1).prod (𝓡 1)) (I'' := 𝓡∂ 2) b hc
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
      MDifferentiableAt (𝓡 1) ((𝓡∂ 1).prod (𝓡 1))
        (fun b' : (𝓡∂ 2).boundary F => (halfLineMk 0, b')) b)
  rw [hcomp, mfderiv_prod_right] at hd
  have hd1 : ∀ w : EuclideanSpace ℝ (Fin 1),
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b) (0, w) = insertZero 2 w := by
    intro w
    rw [← BoundaryChart.mfderiv_subtypeVal (n := 2) cs hcs b w, hd]
    rfl
  have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b) (0, e 0) =
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    rw [hd1, he, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      insertZero_two_single]
  have key : ∀ v : Fin 2 → EuclideanSpace ℝ (Fin 2), 0 < v 0 0 →
      v 1 = EuclideanSpace.single 1 1 → 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v := by
    intro v h0 h1
    rw [Basis.det_apply, Matrix.det_fin_two]
    simpa [Basis.toMatrix_apply, h1] using h0
  refine Orientation.preservesAt_of_basis_det_pos hn hn' B
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hb (hb' _ (hc0 b)) ?_
  refine key (fun i => mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b) (B i)) ?_ ?_
  · change 0 < EuclideanSpace.proj (0 : Fin 2)
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b) (B 0))
    rw [hB0, he, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hpos
  · change mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b) (B 1) = _
    rw [hB1]
    exact h1


/-- **The boundary orientation, for restricted charts.**  The boundary curve of an oriented
surface, with charts restricted from the surface, has an orientation for which every collar
reverses orientation. -/
theorem exists_orientation_boundary_reverses_of_chartsRestrict
    (hcs : ChartsRestrict (n := 2) cs) (o : Orientation (𝓡∂ 2) F) :
    ∃ oM : Orientation (𝓡 1) ((𝓡∂ 2).boundary F),
      ∀ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F,
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c →
        (∀ b, c (halfLineMk 0, b) = b) →
        (∀ b, 0 < EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
          (halfLineMk 0, b) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin 1))))) →
        (BordismB.halfLine.prod oM).Reverses o c := by
  set w₁ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation with hw₁
  set w₂ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation with hw₂
  obtain ⟨oM, hoM⟩ := exists_orientation_boundary_of_sign hcs o w₂ w₁
  refine ⟨oM, fun c hc hc0 hpos p => ?_⟩
  have hmd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, p.2) :=
    (hc _).mdifferentiableAt (by simp)
  have key : ∀ τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))), τ = -w₁ →
      -_root_.Orientation.prod w₁ τ = _root_.Orientation.prod w₁ w₁ := by
    rintro τ rfl
    rw [_root_.Orientation.prod_neg_right, _root_.Orientation.neg_neg_eq]
  have key' : ∀ τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))), τ ≠ w₂ → -τ = w₂ := by
    intro τ hτ
    rcases _root_.Orientation.eq_or_eq_neg τ w₂ (Fintype.card_fin _) with h' | h'
    · exact absurd h' hτ
    · rw [h', _root_.Orientation.neg_neg_eq]
  have h0 : (BordismB.halfLine.prod oM).PreservesAt (-o) c (halfLineMk 0, p.2) := by
    by_cases h : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _) (o.toFun p.2.1) w₂
    · exact Orientation.preservesAt_neg_left_iff.1
        (Orientation.preservesAt_collar_bottom hcs p.2 hmd hc0 (hpos p.2)
          (key _ ((hoM p.2).1 h)) h)
    · exact Orientation.preservesAt_collar_bottom hcs p.2 hmd hc0 (hpos p.2)
        (congrArg (_root_.Orientation.prod (F := EuclideanSpace ℝ (Fin 1)) w₁) ((hoM p.2).2 h))
        (key' _ h)
  have hU : IsPreconnected (Set.range fun q : EuclideanHalfSpace 1 => (q, p.2)) :=
    isPreconnected_range (Continuous.prodMk_left p.2)
  exact h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU (fun x _ => hc x)
    ⟨halfLineMk 0, rfl⟩ ⟨p.1, rfl⟩

end Boundary

/-- **The boundary orientation of an oriented surface.**  The boundary of an oriented surface,
with the restricted charts `Manifold.BoundaryChart.boundaryChartedSpace`, has an orientation for
which every collar reverses orientation: every local diffeomorphism `c : [0, ∞) × ∂F → F` with
`c (0, b) = b` and inward velocity at time `0` carries the product orientation (half line first)
to the opposite of the orientation of `F` (outward normal first). -/
theorem exists_orientation_boundary_reverses {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
      Manifold.BoundaryChart.boundaryChartedSpace 2 F
    haveI : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) :=
      Manifold.BoundaryChart.isManifold_boundary 2 F
    ∃ oM : Manifold.Orientation (𝓡 1) ((𝓡∂ 2).boundary F),
      ∀ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F,
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c →
        (∀ b, c (halfLineMk 0, b) = b) →
        (∀ b, 0 < EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
          (halfLineMk 0, b) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin 1))))) →
        (BordismB.halfLine.prod oM).Reverses o c := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) :=
    Manifold.BoundaryChart.isManifold_boundary 2 F
  exact exists_orientation_boundary_reverses_of_chartsRestrict
    (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 F) o

end Manifold
