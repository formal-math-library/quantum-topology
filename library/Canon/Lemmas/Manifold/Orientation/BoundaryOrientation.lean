/-
The oriented boundary of an oriented manifold modelled on a half-space exists.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Form
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.OrientedBoundary

/-!
# The boundary of an oriented manifold is oriented

The boundary of a manifold modelled on the closed half-space of `ℝᵐ⁺¹` is charted by restricting
its charts to the hyperplane of vanishing first coordinate.  A change of charts keeps this
hyperplane and sends the inward unit vector to a vector with positive first coordinate, so its
determinant is a positive multiple of that of the change of charts of the boundary.  The signs
of an orientation along the boundary, reversed, therefore give the boundary orientation, outward
normal first.

## Main results

* `Manifold.det_cons_insertZero`: the determinant of a vector followed by vectors of the
  hyperplane.
* `Manifold.Orientation.exists_isBoundary_subtypeVal`: the boundary, with restricted charts, has
  an orientation that makes it the oriented boundary.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold.BoundaryStatement Manifold.BoundaryChartChange

noncomputable section

namespace Manifold

/-- The determinant of a vector followed by vectors of the hyperplane of vanishing first
coordinate is the first coordinate of that vector times the determinant in the hyperplane. -/
theorem det_cons_insertZero {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1)))
    (u : Fin m → EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det
        (Fin.cons v fun i => insertZero (m + 1) (u i)) =
      v 0 * (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det u := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by simp [Basis.toMatrix_apply]]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  congr 1

/-- The inward unit vector reversed, followed by a basis of the hyperplane, is a basis of the
standard orientation exactly when the basis of the hyperplane is not. -/
theorem exists_basis_neg_single_cons {m : ℕ}
    (hN : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)
    (hn : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (m + 1))),
      c (Fin.cast h 0) = -EuclideanSpace.single 0 1 ∧
      (∀ i, c (Fin.cast h i.succ) = insertZero (m + 1) (b i)) ∧
      (c.orientation =
          ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex
            (finCongr hN.symm)).orientation ↔
        b.orientation ≠
          ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex
            (finCongr hn.symm)).orientation) := by
  set e := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis with he
  set e' := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis with he'
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun i => b (Fin.cast hn.symm i)
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.cons (-EuclideanSpace.single 0 1) fun i => insertZero (m + 1) (u i)
  have hv : e.det v = -e'.det u := by
    rw [det_cons_insertZero]
    simp [he']
  have hu0 : e'.det u ≠ 0 := by
    have h' : e'.det u = e'.det (b.reindex (finCongr hn)) := by
      congr 1
      funext i
      simp [u]
    exact h' ▸ (e'.isUnit_det _).ne_zero
  have hv0 : e.det v ≠ 0 := hv ▸ neg_ne_zero.2 hu0
  let c₀ : Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    Basis.mk (v := v) (e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hv0)).1
      (e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hv0)).2.ge
  refine ⟨c₀.reindex (finCongr hN.symm), ?_, fun i => ?_, ?_⟩
  · simp [c₀, v]
  · have : Fin.cast hN (Fin.cast h i.succ) = (Fin.cast hn i).succ := Fin.ext rfl
    simp [c₀, v, u, this]
  · rw [eq_comm, ne_eq, @eq_comm _ b.orientation, Basis.orientation_eq_iff_det_pos,
      Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.det_reindex]
    have h1 : (⇑(c₀.reindex (finCongr hN.symm)) ∘ ⇑(finCongr hN.symm)) = v := by
      funext i
      simp [c₀]
    have h2 : (⇑b ∘ ⇑(finCongr hn.symm)) = u := by
      funext i
      simp [u]
    rw [h1, h2, hv]
    constructor
    · intro h; linarith
    · intro h; have := lt_of_le_of_ne (not_lt.1 h) hu0; linarith

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W)]
  [IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W)]

omit [NeZero m] in
/-- At a boundary point the determinant of a change of coordinates of the manifold is a positive
multiple of that of the change of coordinates of the boundary, for restricted charts. -/
theorem exists_pos_det_tangentCoordChange_boundary_eq (hcs : ChartsRestrict (n := m + 1) cs)
    {y₀ y : (𝓡∂ (m + 1)).boundary W}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) y₀).source) :
    ∃ a : ℝ, 0 < a ∧ (tangentCoordChange (𝓡∂ (m + 1)) y₀.1 y.1 y.1).det =
      a * (tangentCoordChange (𝓡 m) y₀ y y).det := by
  have hy' : y.1 ∈ (chartAt (EuclideanHalfSpace (m + 1)) y₀.1).source :=
    (BoundaryForm.mem_boundaryChart_source hcs).1 hy
  refine ⟨_, tangentCoordChange_single_zero_pos hy' (mem_chart_source _ y.1) y.2, ?_⟩
  set T := tangentCoordChange (𝓡∂ (m + 1)) y₀.1 y.1 y.1
  set S := tangentCoordChange (𝓡 m) y₀ y y
  have hdet : ∀ {k : ℕ} (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)), L.det =
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det
        fun i => L (EuclideanSpace.single i 1) := fun {k} L => by
    have h := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det_comp L.toLinearMap
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    rw [Basis.det_self, mul_one] at h
    rw [ContinuousLinearMap.det, ← h]
    congr 1
    funext i
    simp
  rw [hdet T, hdet S, ← det_cons_insertZero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
  · rw [Fin.cons_succ, BoundaryForm.insertZero_tangentCoordChange_boundary hcs hy]
    congr 1
    ext l
    refine Fin.cases ?_ (fun l => ?_) l <;> simp [insertZero]

/-- **The boundary orientation.**  The boundary of an oriented manifold modelled on a half-space,
with restricted charts, has an orientation for which it is the oriented boundary by the
inclusion, outward normal first. -/
theorem Orientation.exists_isBoundary_subtypeVal (hcs : ChartsRestrict (n := m + 1) cs)
    (o : Orientation (𝓡∂ (m + 1)) W) :
    ∃ oM : Orientation (𝓡 m) ((𝓡∂ (m + 1)).boundary W), oM.IsBoundary Subtype.val o := by
  have hN : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  set e := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis with he
  set e' := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis with he'
  set w := (e.reindex (finCongr hN.symm)).orientation with hw
  set w' := (e'.reindex (finCongr hn.symm)).orientation with hw'
  have hcont : ∀ x₀ : (𝓡∂ (m + 1)).boundary W, ∀ᶠ x in 𝓝 x₀, 0 < -o.sign w x.1 *
      -o.sign w x₀.1 * (tangentCoordChange (𝓡 m) x x₀ x).det := by
    intro x₀
    filter_upwards [continuous_subtype_val.continuousAt.eventually
        (o.eventually_sign_mul_det_pos w x₀.1),
      (chartAt (EuclideanSpace ℝ (Fin m)) x₀).open_source.mem_nhds (mem_chart_source _ x₀)]
      with x hx hxs
    obtain ⟨a, ha, hdet⟩ := exists_pos_det_tangentCoordChange_boundary_eq hcs hxs
    have h3 := det_tangentCoordChange_mul_det (I := 𝓡∂ (m + 1)) (mem_chart_source _ x.1)
      ((BoundaryForm.mem_boundaryChart_source hcs).1 hxs)
    have h4 := det_tangentCoordChange_mul_det (I := 𝓡 m) (mem_chart_source _ x) hxs
    rw [hdet] at h3
    have h5 : (tangentCoordChange (𝓡 m) x x₀ x).det =
        a * (tangentCoordChange (𝓡∂ (m + 1)) x.1 x₀.1 x.1).det := by
      have hne : (tangentCoordChange (𝓡 m) x₀ x x).det ≠ 0 := left_ne_zero_of_mul_eq_one h4
      apply mul_left_cancel₀ hne
      linear_combination h4 - h3
    rw [h5]
    calc (0 : ℝ) < a * (o.sign w x.1 * o.sign w x₀.1 *
        (tangentCoordChange (𝓡∂ (m + 1)) x.1 x₀.1 x.1).det) := mul_pos ha hx
      _ = _ := by ring
  obtain ⟨oM, hoM⟩ := Orientation.exists_of_sign (I := 𝓡 m) w'
    (fun x : (𝓡∂ (m + 1)).boundary W => -o.sign w x.1) hcont
  have hval : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞
      (Subtype.val : (𝓡∂ (m + 1)).boundary W → W) :=
    BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
  refine ⟨oM, Orientation.IsBoundary.of_forall_exists_basis (hval.of_le (by simp))
    Topology.IsEmbedding.subtypeVal Subtype.range_coe (by rw [hn, hN]) (fun x b hb => ?_)
    fun h0 => absurd (hn ▸ h0) (NeZero.ne m)⟩
  have hbd : (𝓡∂ (m + 1)).IsBoundaryPoint x.1 := x.2
  obtain ⟨c, hc0, hci, hcor⟩ := exists_basis_neg_single_cons hN hn b (by rw [hn, hN])
  refine ⟨c, ?_, ?_, fun i => ?_⟩
  · have hx := hoM x
    have key : ∀ τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))), τ = o.toFun x.1 →
        ∀ τ' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))), τ' = b.orientation →
        (τ = w → τ' = -w') → (τ ≠ w → τ' = w') → c.orientation = τ := by
      intro τ _ τ' hτ' h1 h2
      subst hτ'
      rcases _root_.Orientation.eq_or_eq_neg τ w (Fintype.card_fin _) with h | h
      · rw [h]
        exact hcor.2 fun hb' => Module.Ray.ne_neg_self w' (hb'.symm.trans (h1 h))
      · have hτ : τ ≠ w := h ▸ fun h' => Module.Ray.ne_neg_self w h'.symm
        rw [h]
        rcases _root_.Orientation.eq_or_eq_neg c.orientation w (Fintype.card_fin _) with hc | hc
        · exact absurd (h2 hτ) (hcor.1 hc)
        · exact hc
    refine key _ rfl _ rfl (fun h => ?_) fun h => ?_
    · rw [Orientation.sign_of_eq h, if_neg (by norm_num)] at hx
      exact hb.trans hx
    · rw [Orientation.sign_of_ne h, if_pos (by norm_num)] at hx
      exact hb.trans hx
  · refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbd, ?_⟩
    erw [hc0]
    simp
  · exact (hci i).trans (BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs x (b i)).symm

end Manifold
