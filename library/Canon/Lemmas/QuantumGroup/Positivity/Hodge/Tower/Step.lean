/-
The chart atlas of a projective bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Bump

/-!
# One step of a tower of projective bundles

A frame of rank `r + 1` over a chart atlas of dimension `d` gives a chart atlas of dimension
`d + r`: the lines in the span of the frame.  Its charts are the pairs of a chart and a pivot.
Repeated, this constructs towers of projective bundles of sub bundles of trivial bundles, with
the holomorphic vector that spans the new line at every step.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame.step`: the atlas of the projective bundle.
-/

open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas

namespace ProjectiveFrame

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}
  (F : ProjectiveFrame X m r)

theorem stepTrans_self (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    w ∈ F.stepDom p p ∧ F.stepTrans p p w = w :=
  F.stepTrans_eq (by rw [X.dom_self]; trivial) (X.trans_self _ _).symm (one_smul ℂ _).symm

theorem stepTrans_inverse {p q : ι × Fin (r + 1)} {w : Fin (d + r) → ℂ}
    (hw : w ∈ F.stepDom p q) :
    F.stepTrans p q w ∈ F.stepDom q p ∧ F.stepTrans q p (F.stepTrans p q w) = w := by
  have hb := F.baseProj_stepTrans p q w
  refine F.stepTrans_eq (a := F.lineCoeff p q.1 w q.2) ?_ ?_ ?_
  · rw [hb]
    exact X.mapsTo _ _ hw.1
  · rw [hb, X.inverse _ _ _ hw.1]
  · rw [F.line_stepTrans hw, smul_smul, mul_inv_cancel₀ hw.2, one_smul]

theorem stepTrans_cocycle {p q u : ι × Fin (r + 1)} {w : Fin (d + r) → ℂ}
    (hw : w ∈ F.stepDom p q) (hw' : w ∈ F.stepDom p u) :
    F.stepTrans p q w ∈ F.stepDom q u ∧
      F.stepTrans q u (F.stepTrans p q w) = F.stepTrans p u w := by
  have hc := X.cocycle _ _ u.1 _ hw.1 hw'.1
  refine F.stepTrans_eq (a := (F.lineCoeff p u.1 w u.2)⁻¹ * F.lineCoeff p q.1 w q.2) ?_ ?_ ?_
  · rw [F.baseProj_stepTrans]
    exact hc.1
  · rw [F.baseProj_stepTrans, F.baseProj_stepTrans, hc.2]
  · rw [F.line_stepTrans hw, F.line_stepTrans hw', smul_smul, mul_assoc,
      mul_inv_cancel₀ hw.2, mul_one]

theorem stepBump_trans (p q u : ι × Fin (r + 1)) {w : Fin (d + r) → ℂ}
    (hw : w ∈ F.stepDom q u) : F.stepBump p u (F.stepTrans q u w) = F.stepBump p q w := by
  rw [stepBump, stepBump, F.baseProj_stepTrans, X.bump_trans _ _ _ _ hw.1]
  by_cases hb : baseProj d r w ∈ tsupport (X.bump p.1 q.1)
  · have hd := X.tsupport_bump p.1 q.1 hb
    congr 1
    have hc := X.cocycle _ _ p.1 _ hw.1 hd
    rw [show F.lineCoeff u p.1 (F.stepTrans q u w) =
      (F.lineCoeff q u.1 w u.2)⁻¹ • F.lineCoeff q p.1 w from ?_,
      pivotWeight_smul (inv_ne_zero hw.2)]
    rw [lineCoeff, F.baseProj_stepTrans, hc.2, F.line_stepTrans hw, ← F.combine_lineCoeff hd,
      ← map_smul, coeff_combine]
  · rw [image_eq_zero_of_notMem_tsupport hb, zero_mul, zero_mul]

/-- The atlas of the lines in the span of a frame. -/
def step : ChartAtlas (ι × Fin (r + 1)) (d + r) where
  dom := F.stepDom
  trans := F.stepTrans
  bump := F.stepBump
  isOpen_dom := F.isOpen_stepDom
  dom_self p := Set.eq_univ_of_forall fun w => (F.stepTrans_self p w).1
  trans_self p w := (F.stepTrans_self p w).2
  mapsTo _ _ _ hw := (F.stepTrans_inverse hw).1
  inverse _ _ _ hw := (F.stepTrans_inverse hw).2
  cocycle _ _ _ _ hw hw' := F.stepTrans_cocycle hw hw'
  holomorphic := F.contDiffOn_stepTrans
  bump_smooth := F.contDiff_stepBump
  bump_nonneg := F.stepBump_nonneg
  bump_trans p q u _ hw := F.stepBump_trans p q u hw
  sum_bump := F.sum_stepBump
  bump_compact := F.hasCompactSupport_stepBump
  tsupport_bump := F.tsupport_stepBump_subset

/-- A vector along which neither the base point nor the line moves is zero. -/
theorem eq_zero_of_fderiv_line (p : ι × Fin (r + 1)) (w v : Fin (d + r) → ℂ)
    (hb : baseProj d r v = 0) {a : ℂ}
    (hl : fderiv ℂ (F.line p) w v = a • F.line p w) : v = 0 := by
  set f : ℂ → m → ℂ := fun t => F.line p (w + t • v) with hf
  have h1 : HasDerivAt f (fderiv ℂ (F.line p) w v) 0 := by
    have h := ((F.contDiff_line p).differentiable (by simp) w).hasFDerivAt
    have hg : HasDerivAt (fun t : ℂ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
    exact h.comp_hasDerivAt_of_eq 0 hg (by simp)
  set e : Fin (r + 1) → ℂ := p.2.insertNth 0 (fibreProj d r v) with he
  have hfe : f = fun t => F.line p w + t • F.combine p.1 (baseProj d r w) e := by
    funext t
    simp only [hf, line, map_add, map_smul, hb, smul_zero, add_zero]
    rw [← map_smul, ← map_add]
    congr 1
    funext k
    rcases Fin.eq_self_or_eq_succAbove p.2 k with rfl | ⟨i, rfl⟩ <;> simp [pivotCoeff, he]
  have h2 : HasDerivAt f (F.combine p.1 (baseProj d r w) e) 0 := by
    rw [hfe]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (F.combine p.1 (baseProj d r w) e)).const_add (F.line p w)
  have h3 : e = a • pivotCoeff p.2 w := F.injective_combine p.1 (baseProj d r w) <| by
    rw [map_smul, ← line, ← hl]
    exact h2.unique h1
  have ha : a = 0 := by
    have h4 := congrFun h3 p.2
    simp [he, pivotCoeff] at h4
    exact h4.symm
  rw [← append_baseProj_fibreProj v, hb]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    rfl
  · have h5 := congrFun h3 (p.2.succAbove i)
    simp [he, ha] at h5
    rw [Fin.append_right, h5]
    rfl

end ProjectiveFrame

end HodgeRiemann.ChartAtlas
