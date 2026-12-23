/-
The charts of a projective bundle of a frame.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Frame
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The charts of a projective bundle

For a frame of rank `r + 1` over a chart atlas the chart `(σ, j)` of the projective bundle has the
coordinates of the chart `σ` and `r` fibre coordinates: the line is spanned by the vector whose
coefficients in the frame of `σ` are `1` at the pivot `j` and the fibre coordinates elsewhere.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame.line`: the spanning vector of the line of a point.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.stepDom`, `stepTrans`: overlaps and transitions.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.stepTrans_eq`: a point is given by its base point
  and its line.
-/

open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas.ProjectiveFrame

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}
  (F : ProjectiveFrame X m r)

/-- The base coordinates. -/
def baseProj (d r : ℕ) : (Fin (d + r) → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd r i)

/-- The fibre coordinates. -/
def fibreProj (d r : ℕ) : (Fin (d + r) → ℂ) →L[ℂ] (Fin r → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd d i)

@[simp]
theorem baseProj_append (z : Fin d → ℂ) (t : Fin r → ℂ) : baseProj d r (Fin.append z t) = z :=
  funext fun i => Fin.append_left z t i

@[simp]
theorem fibreProj_append (z : Fin d → ℂ) (t : Fin r → ℂ) : fibreProj d r (Fin.append z t) = t :=
  funext fun i => Fin.append_right z t i

theorem append_baseProj_fibreProj (w : Fin (d + r) → ℂ) :
    Fin.append (baseProj d r w) (fibreProj d r w) = w := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

/-- The coefficients of the line of a point of the chart with pivot `j`. -/
def pivotCoeff (j : Fin (r + 1)) (w : Fin (d + r) → ℂ) : Fin (r + 1) → ℂ :=
  j.insertNth 1 (fibreProj d r w)

theorem pivotCoeff_pivot (j : Fin (r + 1)) (w : Fin (d + r) → ℂ) : pivotCoeff j w j = 1 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) j 1 (fibreProj d r w)

theorem contDiff_pivotCoeff (j : Fin (r + 1)) :
    ContDiff ℂ ∞ fun w : Fin (d + r) → ℂ => pivotCoeff j w := by
  refine contDiff_pi.2 fun k => ?_
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · simp only [pivotCoeff, Fin.insertNth_apply_same]
    exact contDiff_const
  · simp only [pivotCoeff, Fin.insertNth_apply_succAbove]
    exact (contDiff_pi.1 (fibreProj d r).contDiff) i

/-- The spanning vector of the line of a point. -/
def line (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : m → ℂ :=
  F.combine p.1 (baseProj d r w) (pivotCoeff p.2 w)

theorem contDiff_line (p : ι × Fin (r + 1)) : ContDiff ℂ ∞ (F.line p) :=
  contDiff_iff_contDiffAt.2 fun _ =>
    F.contDiffAt_combine (baseProj d r).contDiff.contDiffAt (contDiff_pivotCoeff p.2).contDiffAt

theorem line_ne_zero (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : F.line p w ≠ 0 := fun h => by
  have h' := congrFun (F.injective_combine p.1 _ (h.trans (map_zero _).symm)) p.2
  rw [pivotCoeff_pivot] at h'
  exact one_ne_zero h'

/-- The coefficients of the line of a point in the frame of another chart. -/
def lineCoeff (p : ι × Fin (r + 1)) (τ : ι) (w : Fin (d + r) → ℂ) : Fin (r + 1) → ℂ :=
  F.coeff τ (X.trans p.1 τ (baseProj d r w)) (F.line p w)

theorem combine_lineCoeff {p : ι × Fin (r + 1)} {τ : ι} {w : Fin (d + r) → ℂ}
    (hw : baseProj d r w ∈ X.dom p.1 τ) :
    F.combine τ (X.trans p.1 τ (baseProj d r w)) (F.lineCoeff p τ w) = F.line p w :=
  F.combine_coeff (F.range_combine_le hw ⟨_, rfl⟩)

theorem lineCoeff_self (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    F.lineCoeff p p.1 w = pivotCoeff p.2 w := by
  rw [lineCoeff, X.trans_self, line, coeff_combine]

theorem lineCoeff_ne_zero {p : ι × Fin (r + 1)} {τ : ι} {w : Fin (d + r) → ℂ}
    (hw : baseProj d r w ∈ X.dom p.1 τ) : F.lineCoeff p τ w ≠ 0 := fun h =>
  F.line_ne_zero p w (by rw [← F.combine_lineCoeff hw, h, map_zero])

/-- The coefficients are holomorphic on the overlap of the base charts. -/
theorem contDiffAt_lineCoeff {p : ι × Fin (r + 1)} {τ : ι} {w : Fin (d + r) → ℂ}
    (hw : baseProj d r w ∈ X.dom p.1 τ) : ContDiffAt ℂ ∞ (F.lineCoeff p τ) w := by
  refine F.contDiffAt_coeff (((X.holomorphic p.1 τ).contDiffAt
    ((X.isOpen_dom p.1 τ).mem_nhds hw)).comp w (baseProj d r).contDiff.contDiffAt)
    (F.contDiff_line p).contDiffAt ?_
  filter_upwards [((X.isOpen_dom p.1 τ).preimage (baseProj d r).continuous).mem_nhds hw] with y hy
  exact F.range_combine_le hy ⟨_, rfl⟩

/-- The part of a chart of the bundle that lies in another one. -/
def stepDom (p q : ι × Fin (r + 1)) : Set (Fin (d + r) → ℂ) :=
  {w | baseProj d r w ∈ X.dom p.1 q.1 ∧ F.lineCoeff p q.1 w q.2 ≠ 0}

/-- The transition between two charts of the bundle. -/
def stepTrans (p q : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : Fin (d + r) → ℂ :=
  Fin.append (X.trans p.1 q.1 (baseProj d r w))
    (q.2.removeNth ((F.lineCoeff p q.1 w q.2)⁻¹ • F.lineCoeff p q.1 w))

theorem isOpen_stepDom (p q : ι × Fin (r + 1)) : IsOpen (F.stepDom p q) := by
  have hO := (X.isOpen_dom p.1 q.1).preimage (baseProj d r).continuous
  refine ContinuousOn.isOpen_inter_preimage
    (fun w hw =>
      ((contDiffAt_pi.1 (F.contDiffAt_lineCoeff hw)) q.2).continuousAt.continuousWithinAt)
    hO isOpen_compl_singleton

theorem baseProj_stepTrans (p q : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    baseProj d r (F.stepTrans p q w) = X.trans p.1 q.1 (baseProj d r w) :=
  baseProj_append _ _

theorem pivotCoeff_stepTrans {p q : ι × Fin (r + 1)} {w : Fin (d + r) → ℂ}
    (hw : w ∈ F.stepDom p q) : pivotCoeff q.2 (F.stepTrans p q w) =
      (F.lineCoeff p q.1 w q.2)⁻¹ • F.lineCoeff p q.1 w := by
  rw [pivotCoeff, stepTrans, fibreProj_append]
  refine Fin.insertNth_eq_iff.2 ⟨?_, rfl⟩
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw.2]

/-- The line is the same in both charts. -/
theorem line_stepTrans {p q : ι × Fin (r + 1)} {w : Fin (d + r) → ℂ} (hw : w ∈ F.stepDom p q) :
    F.line q (F.stepTrans p q w) = (F.lineCoeff p q.1 w q.2)⁻¹ • F.line p w := by
  rw [line, F.pivotCoeff_stepTrans hw, baseProj_stepTrans, map_smul, F.combine_lineCoeff hw.1]

/-- A point is given by its base point and its line. -/
theorem stepTrans_eq {p q : ι × Fin (r + 1)} {w w' : Fin (d + r) → ℂ}
    (hb : baseProj d r w ∈ X.dom p.1 q.1)
    (hb' : baseProj d r w' = X.trans p.1 q.1 (baseProj d r w)) {a : ℂ}
    (hl : F.line q w' = a • F.line p w) : w ∈ F.stepDom p q ∧ F.stepTrans p q w = w' := by
  have h : a • F.lineCoeff p q.1 w = pivotCoeff q.2 w' := by
    rw [← F.coeff_combine q.1 (X.trans p.1 q.1 (baseProj d r w)) (a • F.lineCoeff p q.1 w),
      map_smul, F.combine_lineCoeff hb, ← hl, line, hb', coeff_combine]
  have h1 := congrFun h q.2
  rw [pivotCoeff_pivot, Pi.smul_apply, smul_eq_mul] at h1
  refine ⟨⟨hb, fun h0 => one_ne_zero (by rw [← h1, h0, mul_zero])⟩, ?_⟩
  rw [stepTrans, inv_eq_of_mul_eq_one_left h1, h, pivotCoeff, Fin.removeNth_insertNth, ← hb',
    append_baseProj_fibreProj]

theorem contDiffOn_stepTrans (p q : ι × Fin (r + 1)) :
    ContDiffOn ℂ ∞ (F.stepTrans p q) (F.stepDom p q) := by
  refine fun w hw => (contDiffAt_pi.2 fun i => ?_).contDiffWithinAt
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [stepTrans, Fin.append_left]
    exact (contDiffAt_pi.1 (((X.holomorphic p.1 q.1).contDiffAt
      ((X.isOpen_dom p.1 q.1).mem_nhds hw.1)).comp w (baseProj d r).contDiff.contDiffAt)) i
  · simp only [stepTrans, Fin.append_right, Fin.removeNth, Pi.smul_apply, smul_eq_mul]
    have h := contDiffAt_pi.1 (F.contDiffAt_lineCoeff hw.1)
    exact ((h q.2).inv hw.2).mul (h _)

end HodgeRiemann.ChartAtlas.ProjectiveFrame
