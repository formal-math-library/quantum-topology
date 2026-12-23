import Canon.Lemmas.Topology.CWComplex.Homeomorph
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A CW structure on the spheres

The one-point compactification of `ℝⁿ` has a CW structure with two cells: the point at infinity
and one cell of dimension `n`, whose characteristic map stretches the open unit ball radially onto
`ℝⁿ` and sends the bounding sphere to the point at infinity.  Carried along the stereographic
homeomorphism, it is a CW structure on the unit sphere of `ℝⁿ⁺¹`.

## Main results

* `OnePoint.radialCell`: the characteristic map of the cell of dimension `n`.
* `OnePoint.cwComplex`: the CW structure on the one-point compactification of `ℝⁿ`.
* `EuclideanSpace.nonempty_cwComplex_sphere`: the unit sphere of `ℝⁿ⁺¹` has a CW structure.
-/

open Metric Set Topology

namespace OnePoint

/-- The norm of the radial stretch `(1 - ‖y‖)⁻¹ • y` of a point of the open unit ball. -/
theorem norm_stretch {n : ℕ} {y : Fin n → ℝ} (hy : ‖y‖ < 1) :
    ‖(1 - ‖y‖)⁻¹ • y‖ = ‖y‖ / (1 - ‖y‖) := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), div_eq_inv_mul]

/-- The map of `ℝⁿ` to the one-point compactification of `ℝⁿ` that stretches the open unit ball
radially onto `ℝⁿ`, by `y ↦ (1 - ‖y‖)⁻¹ • y`, and sends every other point to the point at
infinity; its inverse on `ℝⁿ` is `x ↦ (1 + ‖x‖)⁻¹ • x`. -/
noncomputable def radialCell (n : ℕ) : PartialEquiv (Fin n → ℝ) (OnePoint (Fin n → ℝ)) where
  toFun y := if ‖y‖ < 1 then (((1 - ‖y‖)⁻¹ • y : Fin n → ℝ) : OnePoint (Fin n → ℝ)) else ∞
  invFun p := p.elim 0 fun x => (1 + ‖x‖)⁻¹ • x
  source := ball 0 1
  target := {∞}ᶜ
  map_source' y hy := by
    rw [mem_ball_zero_iff] at hy
    rw [if_pos hy]
    exact coe_ne_infty _
  map_target' p hp := by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe x =>
      rw [mem_ball_zero_iff]
      change ‖(1 + ‖x‖)⁻¹ • x‖ < 1
      have h : 0 < 1 + ‖x‖ := by positivity
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_lt_iff₀ h]
      linarith
  left_inv' y hy := by
    rw [mem_ball_zero_iff] at hy
    have h : 0 < 1 - ‖y‖ := by linarith
    rw [if_pos hy]
    change (1 + ‖(1 - ‖y‖)⁻¹ • y‖)⁻¹ • (1 - ‖y‖)⁻¹ • y = y
    rw [norm_stretch hy, smul_smul]
    have e : (1 + ‖y‖ / (1 - ‖y‖))⁻¹ * (1 - ‖y‖)⁻¹ = 1 := by
      field_simp
      ring
    rw [e, one_smul]
  right_inv' p hp := by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe x =>
      have h : 0 < 1 + ‖x‖ := by positivity
      have hx : ‖(1 + ‖x‖)⁻¹ • x‖ = ‖x‖ / (1 + ‖x‖) := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, div_eq_inv_mul]
      have hlt : ‖(1 + ‖x‖)⁻¹ • x‖ < 1 := by
        rw [hx, div_lt_one h]
        linarith
      change (if ‖(1 + ‖x‖)⁻¹ • x‖ < 1 then
        (((1 - ‖(1 + ‖x‖)⁻¹ • x‖)⁻¹ • (1 + ‖x‖)⁻¹ • x : Fin n → ℝ) : OnePoint (Fin n → ℝ))
          else ∞) = x
      rw [if_pos hlt, hx, smul_smul]
      have e : (1 - ‖x‖ / (1 + ‖x‖))⁻¹ * (1 + ‖x‖)⁻¹ = 1 := by
        field_simp
        ring
      rw [e, one_smul]

/-- The radial cell sends the points of norm at least one to the point at infinity. -/
theorem radialCell_apply_of_le {n : ℕ} {y : Fin n → ℝ} (hy : 1 ≤ ‖y‖) : radialCell n y = ∞ :=
  if_neg (not_lt.2 hy)

/-- The radial cell is continuous on the closed unit ball: the stretched points leave every
compact set as the bounding sphere is approached. -/
theorem continuousOn_radialCell (n : ℕ) : ContinuousOn (radialCell n) (closedBall 0 1) := by
  intro y hy
  rcases lt_or_ge ‖y‖ 1 with h | h
  · have hc : ContinuousAt (fun z : Fin n → ℝ =>
        (((1 - ‖z‖)⁻¹ • z : Fin n → ℝ) : OnePoint (Fin n → ℝ))) y :=
      continuous_coe.continuousAt.comp
        (((continuousAt_const.sub continuous_norm.continuousAt).inv₀ (sub_pos.2 h).ne').smul
          continuousAt_id)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with z hz
    exact (if_pos (mem_ball_zero_iff.1 hz)).symm
  · rw [ContinuousWithinAt, radialCell_apply_of_le h]
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun K hK => ?_
    obtain ⟨r, hr⟩ := hK.2.isBounded.subset_closedBall (0 : Fin n → ℝ)
    have hr' : (0 : ℝ) < 1 + max r 0 := by positivity
    have hopen : IsOpen {z : Fin n → ℝ | max r 0 / (1 + max r 0) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hmem : y ∈ {z : Fin n → ℝ | max r 0 / (1 + max r 0) < ‖z‖} := by
      change max r 0 / (1 + max r 0) < ‖y‖
      refine lt_of_lt_of_le ?_ h
      rw [div_lt_one hr']
      linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem)] with z hz
    rcases lt_or_ge ‖z‖ 1 with h1 | h1
    · refine Or.inl ⟨(1 - ‖z‖)⁻¹ • z, fun hzK => ?_, (if_pos h1).symm⟩
      have h2 := mem_closedBall_zero_iff.1 (hr hzK)
      rw [norm_stretch h1, div_le_iff₀ (by linarith)] at h2
      have h3 : max r 0 / (1 + max r 0) < ‖z‖ := hz
      rw [div_lt_iff₀ hr'] at h3
      nlinarith [le_max_left r 0, le_max_right r 0, norm_nonneg z]
    · exact Or.inr (radialCell_apply_of_le h1)

/-- The inverse of the radial cell is continuous on `ℝⁿ`. -/
theorem continuousOn_radialCell_symm (n : ℕ) :
    ContinuousOn (radialCell n).symm (radialCell n).target := by
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe x =>
    refine ContinuousAt.continuousWithinAt ?_
    rw [← Function.comp_id (radialCell n).symm, ← isOpenEmbedding_coe.continuousAt_iff]
    exact (((continuous_const.add continuous_norm).inv₀ fun z =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne').smul continuous_id).continuousAt

/-- The characteristic map of the cell of dimension zero: the point at infinity. -/
noncomputable def inftyCell (n : ℕ) : PartialEquiv (Fin 0 → ℝ) (OnePoint (Fin n → ℝ)) where
  toFun _ := ∞
  invFun _ := 0
  source := ball 0 1
  target := {∞}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hp := hp.symm

/-- The cells of the one-point compactification of `ℝⁿ`: the point at infinity, of dimension
zero, and one cell of dimension `n`. -/
def Cell (n m : ℕ) : Type := PLift (m = 0) ⊕ PLift (m = n)

/-- The characteristic maps of the cells of the one-point compactification of `ℝⁿ`. -/
noncomputable def cellMap (n : ℕ) :
    ∀ m, Cell n m → PartialEquiv (Fin m → ℝ) (OnePoint (Fin n → ℝ))
  | _, .inl ⟨rfl⟩ => inftyCell n
  | _, .inr ⟨rfl⟩ => radialCell n

/-- The CW structure on the one-point compactification of `ℝⁿ` with two cells: the point at
infinity and the cell `OnePoint.radialCell` of dimension `n`. -/
@[instance_reducible]
noncomputable def cwComplex (n : ℕ) : CWComplex (univ : Set (OnePoint (Fin n → ℝ))) :=
  CWComplex.mkFinite _ (Cell n) (cellMap n)
    (Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ⟨by rintro (⟨⟨h⟩⟩ | ⟨⟨h⟩⟩) <;> omega⟩⟩)
    (fun m => by unfold Cell; infer_instance)
    (by rintro m (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩) <;> rfl)
    (by
      rintro m (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩)
      · exact continuousOn_const
      · exact continuousOn_radialCell _)
    (by
      rintro m (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩)
      · exact continuousOn_const
      · exact continuousOn_radialCell_symm _)
    (by
      have hr : ∀ k, radialCell k '' ball 0 1 ⊆ {∞}ᶜ := fun k _ ⟨_, hy, e⟩ =>
        e ▸ (radialCell k).map_source hy
      rintro ⟨m, ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩⟩ - ⟨m', ⟨⟨h'⟩⟩ | ⟨⟨h'⟩⟩⟩ - hne <;> subst h <;> subst h'
      · exact absurd rfl hne
      · exact disjoint_left.2 fun p ⟨y, _, e⟩ hq => hr _ hq e.symm
      · exact disjoint_left.2 fun p hp ⟨y, _, e⟩ => hr _ hp e.symm
      · exact absurd rfl hne)
    (by
      have h0 : ∀ y : Fin 0 → ℝ, ‖y‖ = 0 := fun y => by rw [Subsingleton.elim y 0, norm_zero]
      rintro m (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩) y hy
      · rw [mem_sphere_zero_iff_norm, h0] at hy
        exact absurd hy zero_ne_one
      · rw [mem_sphere_zero_iff_norm] at hy
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [h0] at hy
          exact absurd hy zero_ne_one
        · exact mem_iUnion₂.2 ⟨0, hm, mem_iUnion.2 ⟨.inl ⟨rfl⟩, 0,
            mem_closedBall_self zero_le_one, (radialCell_apply_of_le hy.ge).symm⟩⟩)
    (by
      refine eq_univ_of_forall fun p => ?_
      induction p using OnePoint.rec with
      | infty => exact mem_iUnion₂.2 ⟨0, .inl ⟨rfl⟩, 0, mem_closedBall_self zero_le_one, rfl⟩
      | coe x =>
        exact mem_iUnion₂.2 ⟨n, .inr ⟨rfl⟩, (radialCell n).symm x,
          ball_subset_closedBall ((radialCell n).map_target (coe_ne_infty x)),
          (radialCell n).right_inv (coe_ne_infty x)⟩)

end OnePoint

namespace EuclideanSpace

/-- The unit sphere of `ℝⁿ⁺¹` has a CW structure: that of the one-point compactification of
`ℝⁿ`, carried along the stereographic homeomorphism. -/
theorem nonempty_cwComplex_sphere (n : ℕ) :
    Nonempty (CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :=
  ⟨cwComplexOfHomeomorph (OnePoint.cwComplex n)
    (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := Fin n → ℝ) (by simp))⟩

end EuclideanSpace
