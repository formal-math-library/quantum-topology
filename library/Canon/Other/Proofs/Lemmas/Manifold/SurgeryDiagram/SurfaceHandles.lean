import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CapSphere
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Circles
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandledSphere

/-!
# The surface of surgery as a sphere with handles

The surface of surgery on a closed braid is a sphere with a handle at each letter, so it is
connected and its rims are a maximal cut system. The rims bound discs where the function is not
negative.

## Main definitions

* `Canon.SurgeryDiagram.handledSphere`: the surface as a sphere with handles.

## Main results

* `Canon.SurgeryDiagram.connectedSpace_surface`;
* `Canon.SurgeryDiagram.exists_disc_rim`: the discs of the rims on the other side.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

variable {n : ℕ} (w : BraidWord (n + 1))

theorem contDiff_handlePoint (k : Fin (codeWord w).length) : ContDiff ℝ ∞ (handlePoint w k) := by
  unfold handlePoint
  exact StrandSystem.contDiff_sweep (by fun_prop) (by fun_prop)

theorem abs_le_of_mem_handleBox {q : ℝ × ℝ × ℝ} (h : q ∈ handleBox) :
    |q.1| + |q.2.1| < 4 ∧ |q.2.2| < 5 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := abs_le.2 h1
  have := abs_le.2 h2
  have := abs_le.2 h3
  constructor <;> linarith

theorem handleCoords_handlePoint_of_mem (k : Fin (codeWord w).length) {q : ℝ × ℝ × ℝ}
    (h : q ∈ handleBox) :
    0 < alongRay w k (handlePoint w k q) ∧ handleCoords w k (handlePoint w k q) = q := by
  have h' := (abs_le_of_mem_handleBox h).1
  exact handleCoords_handlePoint w k
    ⟨by linarith [abs_nonneg q.2.1], by linarith [abs_nonneg q.1]⟩

theorem injective_fderiv_handlePoint_of_mem (k : Fin (codeWord w).length) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ handleBox) : Injective (fderiv ℝ (handlePoint w k) q) := by
  have hG := ((contDiffAt_handleCoords w k (handleCoords_handlePoint_of_mem w k hq).1).differentiableAt
    (by simp)).hasFDerivAt
  have hF := ((contDiff_handlePoint w k).differentiable (by simp) q).hasFDerivAt
  have hev : (handleCoords w k ∘ handlePoint w k) =ᶠ[nhds q] id := by
    have h := abs_le_of_mem_handleBox hq
    filter_upwards [(isOpen_lt (show Continuous fun p : ℝ × ℝ × ℝ => |p.1| + |p.2.1| by fun_prop)
      continuous_const).mem_nhds h.1] with p hp
    exact (handleCoords_handlePoint w k
      ⟨by linarith [abs_nonneg p.2.1, show |p.1| + |p.2.1| < 4 from hp],
        by linarith [abs_nonneg p.1, show |p.1| + |p.2.1| < 4 from hp]⟩).2
  have he := ((hG.comp q hF).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id q)
  exact fun a b hab => by
    have := congrArg (fderiv ℝ (handleCoords w k) (handlePoint w k q)) hab
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, he] at this

theorem apply_two_handlePoint (k : Fin (codeWord w).length) (q : ℝ × ℝ × ℝ) :
    handlePoint w k q 2 = handleScale * q.2.2 := by
  simp [handlePoint, StrandSystem.sweep]

/-- The surface as a sphere with handles. -/
def handledSphere : HandledSphere (surfaceFunction w) (codeWord w).length where
  base := capSphere
  baseHomeomorph := capSphereHomeomorph
  handle := handlePoint w
  contDiff_handle := contDiff_handlePoint w
  injective_fderiv k _ hq := injective_fderiv_handlePoint_of_mem w k hq
  injOn_handle k a ha b hb e := by
    rw [← (handleCoords_handlePoint_of_mem w k ha).2, e, (handleCoords_handlePoint_of_mem w k hb).2]
  disjoint k k' h := disjoint_left.2 fun p ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
    disjoint_left.1 (disjoint_handleWindow w k h)
      (handlePoint_mem_handleWindow w k (abs_le_of_mem_handleBox ha))
      (e.trans e'.symm ▸ handlePoint_mem_handleWindow w k' (abs_le_of_mem_handleBox hb))
  zero_iff_bump k q hq := by
    show surfaceFun w _ = 0 ↔ _
    rw [surfaceFun_handlePoint w k (abs_le_of_mem_handleBox hq), mul_eq_zero,
      or_iff_right handleScale_pos.ne', sub_eq_zero]
  mem_base_iff k q hq := by
    have h := norm_sq_lt_of_mem_handleWindow w
      (handlePoint_mem_handleWindow w k (abs_le_of_mem_handleBox hq))
    rw [capSphere, mem_ofPred_eq, capHeight_eq_zero h.le, apply_two_handlePoint, eq_comm,
      mul_eq_zero, or_iff_right handleScale_pos.ne']
  zero_iff_base p hp := by
    have h0 : ∀ k, handleBump w k p = 0 := fun k => by
      by_contra hne
      obtain ⟨hpos, -⟩ := bounds_of_handleBump_ne_zero w k hne
      rw [handleBump, if_pos hpos] at hne
      have hX := not_le.1 fun h' => hne (bump_eq_zero_of_large (.inl h'))
      have hW := abs_lt.1 (not_le.1 fun h' => hne (bump_eq_zero_of_large (.inr (.inl h'))))
      have hH := abs_lt.1 (not_le.1 fun h' => hne (bump_eq_zero_of_large (.inr (.inr h'))))
      have hX' := abs_lt.1 (hX.trans (by norm_num : (5 / 8 : ℝ) < 1))
      exact hp k ⟨handleCoords w k p, ⟨hX', hW, hH⟩, handlePoint_handleCoords w k hpos⟩
    show surfaceFun w p = 0 ↔ _
    simp [surfaceFun, h0, capSphere, sub_eq_zero]

/-- The bounded surface is compact. -/
instance compactSpace_surface : CompactSpace (surfaceFunction w).ZeroSet :=
  RegularFunction.compactSpace_zeroSet (isBounded_surfaceFun_zeroSet w)

/-- The surface is connected. -/
instance connectedSpace_surface : ConnectedSpace (surfaceFunction w).ZeroSet :=
  (handledSphere w).connectedSpace

theorem unitLoop_eq_exp (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * t) = RegularFunction.unitLoop t := by
  rw [RegularFunction.unitLoop]
  push_cast
  ring_nf

/-- The nearest point of the closed disc. -/
def toClosedDisc (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

theorem norm_toClosedDisc_le (z : ℂ) : ‖toClosedDisc z‖ ≤ 1 := by
  rw [toClosedDisc, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_one₀ (by positivity)]
  exact le_max_right _ _

theorem continuous_toClosedDisc : Continuous toClosedDisc :=
  ((continuous_const.max continuous_norm).inv₀ fun _ => by positivity).smul continuous_id

/-- The disc in the hole, where the function is not negative. -/
theorem exists_disc_rim (i : Fin (codeWord w).length) :
    ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), Continuous D ∧
      (∀ z, 0 ≤ (surfaceFunction w).toFun (D z)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        RegularFunction.incl ((handledSphere w).rim i t) := by
  refine ⟨fun z => handlePoint w i (rimDisc (toClosedDisc z)),
    (contDiff_handlePoint w i).continuous.comp
      (contDiff_rimDisc.continuous.comp continuous_toClosedDisc),
    fun z => ?_, fun t => ?_⟩
  · show 0 ≤ surfaceFun w _
    rw [surfaceFun_handlePoint w i (abs_le_of_mem_handleBox
      (handleCore_subset (rimDisc_mem_core (norm_toClosedDisc_le z))))]
    exact mul_nonneg handleScale_pos.le (rimDisc_side (norm_toClosedDisc_le z))
  · rw [unitLoop_eq_exp]
    simp only [toClosedDisc, norm_unitLoop, max_self, inv_one, one_smul]
    rfl

end Canon.SurgeryDiagram
