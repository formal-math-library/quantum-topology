import Canon.Lemmas.Manifold.LinearFamily
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Smooth paths of linear automorphisms

Two linear automorphisms of `ℝ^d` are the values at `0` and `1` of a smooth family over the line
exactly when their determinants have the same sign.

## Main results

* `CartesianSpace.exists_linearFamily_iff`: the criterion.
-/

open scoped Manifold ContDiff
open Set Matrix

noncomputable section

namespace CartesianSpace

variable {d : ℕ}

/-- The point of the line with a given coordinate. -/
def linePoint (t : ℝ) : (ExtendedSimplex.cartesianSpace 1).carrier :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => t, trivial⟩

/-- The point of the line depends continuously on its coordinate. -/
theorem continuous_linePoint : Continuous linePoint :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ => continuous_id)).subtype_mk _

/-- A smooth curve of linear automorphisms is a smooth family over the line. -/
def curveFamily (g : ℝ → LinearAut d) (hg : ContDiff ℝ ∞ fun t => (g t).val) :
    linearFamilies d (ExtendedSimplex.cartesianSpace 1) :=
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun l : (ExtendedSimplex.cartesianSpace 1).carrier => l.1 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff.comp
      ((EuclideanSpace.equiv (Fin 1) ℝ).contDiff.contMDiff.comp contMDiff_subtype_val)
  ⟨fun l => g (l.1 0), hg.contMDiff.comp hc, by
    have h : ContDiff ℝ ∞ fun t => (g t)⁻¹.val := by
      have h' : (fun t => (g t)⁻¹.val) = Ring.inverse ∘ fun t => (g t).val :=
        funext fun t => (Ring.inverse_unit (g t)).symm
      rw [h']
      exact contDiff_iff_contDiffAt.2 fun t =>
        (contDiffAt_ringInverse ℝ (g t)).comp t hg.contDiffAt
    exact h.contMDiff.comp hc⟩

/-- The automorphisms that a smooth family over the line joins to the identity. -/
def joinedToOne (d : ℕ) : Subgroup (LinearAut d) where
  carrier := {a | ∃ p : linearFamilies d (ExtendedSimplex.cartesianSpace 1),
    p.1 (linePoint 0) = 1 ∧ p.1 (linePoint 1) = a}
  one_mem' := ⟨1, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, (congrArg₂ (· * ·) hp hq).trans (mul_one 1), rfl⟩
  inv_mem' := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p⁻¹, (congrArg (·⁻¹) hp).trans inv_one, rfl⟩

/-- Automorphisms near the identity are joined to it by a smooth family. -/
theorem mem_joinedToOne_of_norm_lt {a : LinearAut d} (ha : ‖a.val - 1‖ < 1) :
    a ∈ joinedToOne d := by
  have hn : ∀ t : ℝ, ‖-(Real.smoothTransition t • (a.val - 1))‖ < 1 := fun t => by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)) ha
  have hv : ∀ t : ℝ, (Units.oneSub _ (hn t)).val = 1 + Real.smoothTransition t • (a.val - 1) :=
    fun t => by rw [Units.val_oneSub, sub_neg_eq_add]
  refine ⟨curveFamily (fun t => Units.oneSub _ (hn t)) ?_, Units.ext ((hv 0).trans ?_),
    Units.ext ((hv 1).trans ?_)⟩
  · rw [funext hv]
    exact contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  · rw [Real.smoothTransition.zero, zero_smul ℝ (a.val - 1), add_zero]
    rfl
  · rw [Real.smoothTransition.one, one_smul, add_sub_cancel]

/-- The automorphisms joined to the identity form an open subgroup. -/
theorem isOpen_joinedToOne : IsOpen (joinedToOne d : Set (LinearAut d)) := by
  have h : {a : LinearAut d | ‖a.val - 1‖ < 1} ∈ nhds (1 : LinearAut d) :=
    (isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const).mem_nhds (by simp)
  exact Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset h fun a ha => mem_joinedToOne_of_norm_lt ha)

/-- An automorphism of positive determinant is joined to the identity by a smooth family. -/
theorem mem_joinedToOne_of_det_pos {a : LinearAut d} (ha : 0 < a.val.det) :
    a ∈ joinedToOne d := by
  let e := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hdet : ∀ A, (e A).det = A.det := fun A => LinearMap.det_toLin _ A
  have hA : e.symm a.val ∈ DetPos (Fin d) := by
    change 0 < (e.symm a.val).det
    rwa [← hdet, StarAlgEquiv.apply_symm_apply]
  obtain ⟨γ, hγ⟩ := joinedIn_detPos_one hA
  have hu : ∀ t, IsUnit (e (γ t)) := fun t =>
    ((Matrix.isUnit_iff_isUnit_det _).2 (hγ t).ne'.isUnit).map e
  have hc : Continuous fun t => (hu t).unit := by
    refine Units.isOpenEmbedding_val.isInducing.continuous_iff.2 ?_
    have he : Continuous e := LinearMap.continuous_of_finiteDimensional
      { toFun := e, map_add' := map_add e, map_smul' := map_smul e }
    exact he.comp γ.continuous
  have hH : IsClopen ((fun t => (hu t).unit) ⁻¹' (joinedToOne d : Set (LinearAut d))) :=
    ⟨((joinedToOne d).isClosed_of_isOpen isOpen_joinedToOne).preimage hc,
      isOpen_joinedToOne.preimage hc⟩
  have h₁ : (hu 1).unit ∈ joinedToOne d := by
    rw [show (hu 1).unit = 1 from Units.ext (by simp)]
    exact one_mem _
  have h₀ : (hu 0).unit ∈ joinedToOne d :=
    (hH.eq_univ ⟨1, h₁⟩).symm.subset (Set.mem_univ (0 : unitInterval))
  rwa [show (hu 0).unit = a from Units.ext (by simp)] at h₀

/-- The determinant is multiplicative on linear automorphisms. -/
theorem det_val_mul (a b : LinearAut d) : (a * b).val.det = a.val.det * b.val.det :=
  map_mul LinearMap.det a.val.toLinearMap b.val.toLinearMap

/-- The determinant of the inverse of a linear automorphism. -/
theorem det_val_mul_inv (a : LinearAut d) : a.val.det * (a⁻¹).val.det = 1 := by
  rw [← det_val_mul, mul_inv_cancel]
  exact map_one LinearMap.det

/-- `GL(d)` has an element of negative determinant when `d` is positive. -/
theorem exists_det_neg {d : ℕ} (hd : 0 < d) : ∃ a : LinearAut d, a.val.det < 0 := by
  let e := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update 1 ⟨0, hd⟩ (-1))
  have hD : D.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  have hu : IsUnit (e D) :=
    ((Matrix.isUnit_iff_isUnit_det _).2 (hD ▸ isUnit_one.neg)).map e
  refine ⟨hu.unit, ?_⟩
  have h : (e D).det = D.det := LinearMap.det_toLin _ D
  rw [IsUnit.unit_spec, h, hD]
  exact neg_one_lt_zero

/-- The determinants of the automorphisms of a smooth family over the line have one sign. -/
theorem det_mul_det_pos (p : linearFamilies d (ExtendedSimplex.cartesianSpace 1)) (s t : ℝ) :
    0 < (p.1 (linePoint s)).val.det * (p.1 (linePoint t)).val.det := by
  have hc : Continuous fun t => (p.1 (linePoint t)).val.det :=
    ContinuousLinearMap.continuous_det.comp (p.2.1.continuous.comp continuous_linePoint)
  have h0 : ∀ t, (p.1 (linePoint t)).val.det ≠ 0 := fun t =>
    left_ne_zero_of_mul_eq_one (det_val_mul_inv _)
  have hr : ¬ ((∃ a, (p.1 (linePoint a)).val.det ≤ 0) ∧ ∃ b, 0 ≤ (p.1 (linePoint b)).val.det) :=
    fun ⟨ha, hb⟩ => (mem_range_of_exists_le_of_exists_ge hc ha hb).elim fun t ht => h0 t ht
  rcases (h0 s).lt_or_gt with hs | hs <;> rcases (h0 t).lt_or_gt with ht | ht
  · exact mul_pos_of_neg_of_neg hs ht
  · exact absurd ⟨⟨s, hs.le⟩, t, ht.le⟩ hr
  · exact absurd ⟨⟨t, ht.le⟩, s, hs.le⟩ hr
  · exact mul_pos hs ht

/-- Two linear automorphisms are the values at `0` and `1` of a smooth family over the line exactly
when their determinants have the same sign. -/
theorem exists_linearFamily_iff (a b : LinearAut d) :
    (∃ p : linearFamilies d (ExtendedSimplex.cartesianSpace 1),
      p.1 (linePoint 0) = a ∧ p.1 (linePoint 1) = b) ↔ 0 < a.val.det * b.val.det := by
  refine ⟨fun ⟨p, ha, hb⟩ => ha ▸ hb ▸ det_mul_det_pos p 0 1, fun h => ?_⟩
  have hd : 0 < (a⁻¹ * b).val.det := by
    rw [det_val_mul]
    have h' := mul_pos h (mul_self_pos.2 (right_ne_zero_of_mul_eq_one (det_val_mul_inv a)))
    rwa [show a.val.det * b.val.det * ((a⁻¹).val.det * (a⁻¹).val.det) =
      a.val.det * (a⁻¹).val.det * ((a⁻¹).val.det * b.val.det) by ring, det_val_mul_inv,
      one_mul] at h'
  obtain ⟨p, h₀, h₁⟩ := mem_joinedToOne_of_det_pos hd
  let c : linearFamilies d (ExtendedSimplex.cartesianSpace 1) :=
    ⟨fun _ => a, contMDiff_const, contMDiff_const⟩
  exact ⟨c * p, (congrArg (a * ·) h₀).trans (mul_one a),
    (congrArg (a * ·) h₁).trans (mul_inv_cancel_left a b)⟩

end CartesianSpace
