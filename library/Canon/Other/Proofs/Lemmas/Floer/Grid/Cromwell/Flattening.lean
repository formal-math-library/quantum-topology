import Canon.Other.Proofs.Floer.Grid.Link
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.RadialSweep
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Turning

/-!
# The annular form of a grid link

Bent round the cylinder, every leftward horizontal segment lies below the vertical ones, alone in
the plane of its row, so it may be swept across the axis and then runs to the right. Turning the
cylinder into the annulus gives the annular curves, which thus form a link isotopic to the grid
link.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n) {κ : ℝ}

/-- The direction of a column. -/
def columnDirection (i : Fin n) : ℂ :=
  Complex.exp (((2 * π * ((i : ℝ) + 1 / 2) / n : ℝ) : ℂ) * Complex.I)

/-- Half the angle from a column to the next one along the component, turning to the right. -/
def halfStep (i : Fin n) : ℝ := π * ((G.componentPerm i - i : Fin n) : ℕ) / n

/-- The stage of the sweep in a column: only leftward segments move. -/
def sweepStage (i : Fin n) (u : ℝ) : ℝ := if G.componentPerm i < i then 1 - u else 0

/-- The point in the plane at the distance `b` along the axis. -/
def axisPoint (w : ℂ) (b : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[w.re, w.im, b]

/-- The piece of a column at the stage `p.1` of the sweep. -/
def sweptPiece (i : Fin n) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (columnDirection i * sweepRadial (G.halfStep i) (G.sweepStage i p.1) p.2)
    (G.annularY i p.2)

theorem halfStep_mem (i : Fin n) : G.halfStep i ∈ Ioo 0 π := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 G.pos
  have h₀ : (0 : ℝ) < ((G.componentPerm i - i : Fin n) : ℕ) := Nat.cast_pos.2 (G.step_pos i)
  have h₁ : (((G.componentPerm i - i : Fin n) : ℕ) : ℝ) < n := by
    exact_mod_cast (G.componentPerm i - i).isLt
  refine ⟨div_pos (mul_pos pi_pos h₀) hn, ?_⟩
  rw [halfStep, div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left h₁ pi_pos

theorem sweepStage_mem (i : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    G.sweepStage i u ∈ Icc (0 : ℝ) 1 := by
  unfold sweepStage
  split
  · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem axisPoint_inj {w w' : ℂ} {b b' : ℝ} (h : axisPoint w b = axisPoint w' b') :
    w = w' ∧ b = b' := by
  have hc (k : Fin 3) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) h
  exact ⟨Complex.ext (by simpa [axisPoint] using hc 0) (by simpa [axisPoint] using hc 1),
    by simpa [axisPoint] using hc 2⟩

theorem contDiffAt_axisPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℂ} {b : E → ℝ} {p : E} (hw : ContDiffAt ℝ ∞ w p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun q => axisPoint (w q) (b q)) p := by
  refine contDiffAt_euclidean.2 fun k => ?_
  fin_cases k
  · simpa [axisPoint, Function.comp_def] using Complex.reCLM.contDiff.contDiffAt.comp p hw
  · simpa [axisPoint, Function.comp_def] using Complex.imCLM.contDiff.contDiffAt.comp p hw
  · simpa [axisPoint] using hb

theorem columnDirection_ne_zero (i : Fin n) : columnDirection i ≠ 0 := Complex.exp_ne_zero _

theorem normSq_columnDirection (i : Fin n) : Complex.normSq (columnDirection i) = 1 := by
  rw [Complex.normSq_eq_norm_sq, columnDirection, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem columnDirection_injective : Function.Injective (columnDirection (n := n)) := by
  intro i j h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hk' : 2 * π * ((i : ℝ) + 1 / 2) / n = 2 * π * ((j : ℝ) + 1 / 2) / n + k * (2 * π) := by
    simpa using congrArg Complex.im hk
  refine (column_eq_of_congr (x := 0) (y := 0) (k := k) (by norm_num) ?_).1
  field_simp at hk'
  linarith

theorem columnDirection_mul_exp (i : Fin n) (a : ℝ) :
    columnDirection i * Complex.exp ((a : ℂ) * Complex.I) =
      Complex.exp (((2 * π * ((i : ℝ) + 1 / 2) / n + a : ℝ) : ℂ) * Complex.I) := by
  rw [columnDirection, ← Complex.exp_add]
  push_cast
  ring_nf

theorem columnDirection_next (i : Fin n) :
    columnDirection i * Complex.exp (((2 * G.halfStep i : ℝ) : ℂ) * Complex.I) =
      columnDirection (G.componentPerm i) := by
  obtain ⟨-, k, hk⟩ := (sub_val_eq_iff i (G.componentPerm i)).1 rfl
  have hk' : (i : ℝ) + ((G.componentPerm i - i : Fin n) : ℕ) =
      G.componentPerm i + k * n := by exact_mod_cast hk
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 G.pos.ne'
  have e : 2 * π * ((i : ℝ) + 1 / 2) / n + 2 * G.halfStep i =
      2 * π * ((G.componentPerm i : ℝ) + 1 / 2) / n + k * (2 * π) := by
    rw [halfStep]
    field_simp
    linear_combination 2 * hk'
  rw [columnDirection_mul_exp, e, columnDirection, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

theorem sweptPiece_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i j : Fin n} {f g : ℝ}
    (hf : f ∈ Ico (0 : ℝ) 1) (hg : g ∈ Ico (0 : ℝ) 1)
    (h : G.sweptPiece i (u, f) = G.sweptPiece j (u, g)) : i = j ∧ f = g := by
  obtain ⟨hW, hY⟩ := axisPoint_inj h
  simp only at hW hY
  have hN := congrArg Complex.normSq hW
  simp only [map_mul, normSq_columnDirection, one_mul] at hN
  have iff_f := le_normSq_sweepRadial_iff (G.halfStep_mem i) (G.sweepStage_mem i hu) hf
  have iff_g := le_normSq_sweepRadial_iff (G.halfStep_mem j) (G.sweepStage_mem j hu) hg
  rcases le_or_gt f (1 / 2) with hf' | hf'
  · have hg' : g ≤ 1 / 2 := iff_g.1 (hN ▸ iff_f.2 hf')
    rw [sweepRadial_of_le_half (G.halfStep_mem i) _ hf', Complex.normSq_ofReal,
      sweepRadial_of_le_half (G.halfStep_mem j) _ hg', Complex.normSq_ofReal] at hN
    rw [sweepRadial_of_le_half (G.halfStep_mem i) _ hf',
      sweepRadial_of_le_half (G.halfStep_mem j) _ hg'] at hW
    have hr : 2 + sin (2 * π * f) = 2 + sin (2 * π * g) := by
      nlinarith [sweepRadius_pos f, sweepRadius_pos g]
    rw [hr] at hW
    obtain rfl : i = j := columnDirection_injective
      (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (sweepRadius_pos g).ne') hW)
    exact ⟨rfl, G.annularY_injOn i ⟨hf.1, hf'⟩ ⟨hg.1, hg'⟩ hY⟩
  · have hg' : 1 / 2 < g := by
      by_contra hc
      exact absurd (iff_f.1 (hN.symm ▸ iff_g.2 (not_lt.1 hc))) hf'.not_ge
    rw [G.annularY_of_half_le i hf'.le, G.annularY_of_half_le j hg'.le, natCast_fin_inj,
      G.O.injective.eq_iff] at hY
    subst hY
    exact ⟨rfl, sweepRadial_injOn (G.halfStep_mem i) (G.sweepStage_mem i hu) ⟨hf', hf.2⟩
      ⟨hg', hg.2⟩ (mul_left_cancel₀ (columnDirection_ne_zero i) hW)⟩

theorem sweptPiece_smooth (i : Fin n) {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (G.sweptPiece i) p := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G.sweepStage i p.1 := by
    unfold sweepStage
    split <;> fun_prop
  exact contDiffAt_axisPoint (contDiffAt_const.mul (sweepRadial_contDiffAt (G.halfStep_mem i)
    hs.contDiffAt (G.sweepStage_mem i hp)))
    ((G.annularY_contDiff i).comp contDiff_snd).contDiffAt

theorem sweptPiece_regular {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n) {f : ℝ}
    (hf : f ∈ Ico (0 : ℝ) 1) : deriv (fun t => G.sweptPiece i (u, t)) f ≠ 0 := by
  intro h
  have hd : DifferentiableAt ℝ (fun t => G.sweptPiece i (u, t)) f :=
    ((G.sweptPiece_smooth i (p := (u, f)) hu).differentiableAt (by simp)).comp f
      ((differentiableAt_const u).prodMk differentiableAt_id)
  have h' := hd.hasDerivAt
  rw [h] at h'
  obtain ⟨D, hw⟩ : ∃ D, HasDerivAt (sweepRadial (G.halfStep i) (G.sweepStage i u)) D f :=
    ⟨_, (exists_hasDerivAt_sweepRadial (G.halfStep_mem i)
      (G.sweepStage_mem i hu) f).choose_spec.2⟩
  have h₀ := hasDerivAt_coord h' 0
  have h₁ := hasDerivAt_coord h' 1
  have h₂ := hasDerivAt_coord h' 2
  simp only [sweptPiece, axisPoint, Matrix.cons_val] at h₀ h₁ h₂
  have hW := hw.const_mul (columnDirection i)
  have hre : HasDerivAt
      (fun t => (columnDirection i * sweepRadial (G.halfStep i) (G.sweepStage i u) t).re)
      (columnDirection i * D).re f := Complex.reCLM.hasFDerivAt.comp_hasDerivAt f hW
  have him : HasDerivAt
      (fun t => (columnDirection i * sweepRadial (G.halfStep i) (G.sweepStage i u) t).im)
      (columnDirection i * D).im f := Complex.imCLM.hasFDerivAt.comp_hasDerivAt f hW
  have hzero : D = 0 := (mul_eq_zero.1 (Complex.ext (h₀.unique hre).symm (h₁.unique him).symm :
    columnDirection i * D = 0)).resolve_left (columnDirection_ne_zero i)
  obtain ⟨hle, hcos⟩ := sweepRadial_velocity (G.halfStep_mem i) (G.sweepStage_mem i hu) hf
    (hw.congr_deriv hzero)
  rcases eq_or_eq_of_cos_two_pi_mul_eq_zero hf hcos with rfl | rfl
  · exact G.deriv_annularY_quarter i ((G.hasDerivAt_annularY i _).unique h₂)
  · norm_num at hle

theorem isUnitFamily_sweptPiece : G.IsUnitFamily G.sweptPiece fun i p =>
    axisPoint (columnDirection (G.componentPerm i) * ((2 + sin (2 * π * p.2) : ℝ) : ℂ))
      (G.O i : ℝ) where
  smooth i _ hp := G.sweptPiece_smooth i hp
  smooth_joint i p _ := by
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 + sin (2 * π * p.2) := by fun_prop
    exact contDiffAt_axisPoint
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp hr).contDiffAt) contDiffAt_const
  after i u _ ε hε := by
    have hs : sin (2 * π * (1 + ε)) = sin (2 * π * ε) := by
      rw [show 2 * π * (1 + ε) = 2 * π * ε + 2 * π by ring, sin_add_two_pi]
    have h1 : sweepRadial (G.halfStep i) (G.sweepStage i u) (1 + ε) =
        ((2 + sin (2 * π * ε) : ℝ) : ℂ) *
          Complex.exp (((2 * G.halfStep i : ℝ) : ℂ) * Complex.I) := by
      rw [sweepRadial, hs, horizontalTime_of_one_le (by linarith [hε.1]),
        sweepArc_one (G.halfStep_mem i)]
    simp only [sweptPiece, h1, ← G.columnDirection_next i,
      G.annularY_of_half_le i (by linarith [hε.1] : (1 / 2 : ℝ) ≤ 1 + ε)]
    ring_nf
  before i u _ ε hε := by
    simp only [sweptPiece, sweepRadial_of_le_half (G.halfStep_mem _) _
      (by linarith [hε.2] : ε ≤ 1 / 2), G.annularY_of_nonpos _ hε.2, X_componentPerm]
  injective u hu i j f hf g hg h := G.sweptPiece_injective hu hf hg h
  regular u hu i f hf := G.sweptPiece_regular hu i hf

/-- The sweep starts at the bent grid. -/
theorem sweptPiece_zero (i : Fin n) (f : ℝ) :
    G.sweptPiece i (0, f) = G.bentPiece (roundBend n) i (1, f) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 G.pos.ne'
  obtain ⟨-, k, hk⟩ := (sub_val_eq_iff i (G.componentPerm i)).1 rfl
  have hlt := (G.componentPerm i - i).isLt
  have h₁ := (G.componentPerm i).isLt
  have h₂ := i.isLt
  have hangle : sweepArc (G.halfStep i) (G.sweepStage i 0) (horizontalTime f) = Complex.exp
      (((2 * π * ((G.componentPerm i : ℝ) - i) * horizontalTime f / n : ℝ) : ℂ) * Complex.I) := by
    unfold sweepStage
    split
    next hlt' =>
      have hd : (((G.componentPerm i - i : Fin n) : ℕ) : ℝ) = G.componentPerm i - i + n := by
        have := (sub_val_eq_iff i (G.componentPerm i) (m := (G.componentPerm i : ℤ) - i + n)).2
          ⟨⟨by omega, by have := Fin.lt_def.1 hlt'; omega⟩, 1, by ring⟩
        exact_mod_cast this.symm
      rw [sub_zero, sweepArc_finish (G.halfStep_mem i) (horizontalTime_mem f), halfStep, hd]
      congr 3
      field_simp
      ring
    next hlt' =>
      have hd : (((G.componentPerm i - i : Fin n) : ℕ) : ℝ) = G.componentPerm i - i := by
        have := (sub_val_eq_iff i (G.componentPerm i) (m := (G.componentPerm i : ℤ) - i)).2
          ⟨⟨by have := Fin.le_def.1 (not_lt.1 hlt'); omega, by omega⟩, 0, by ring⟩
        exact_mod_cast this.symm
      rw [sweepArc_start (G.halfStep_mem i) (horizontalTime_mem f), halfStep, hd]
      congr 3
      field_simp
  have e : bendAngle n 1 (G.planarX i f) = 2 * π * ((i : ℝ) + 1 / 2) / n +
      2 * π * ((G.componentPerm i : ℝ) - i) * horizontalTime f / n := by
    rw [bendAngle, planarX]
    field_simp
    ring
  simp only [sweptPiece, sweepRadial, hangle, ← mul_assoc,
    mul_comm (columnDirection i) ((2 + sin (2 * π * f) : ℝ) : ℂ)]
  rw [mul_assoc, columnDirection_mul_exp, ← e, bentPiece, roundBend, axisPoint]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The sweep ends where the turn starts. -/
theorem sweptPiece_one (κ : ℝ) (i : Fin n) (f : ℝ) :
    G.sweptPiece i (1, f) = G.turnedPiece κ i (0, f) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 G.pos.ne'
  have hv : G.sweepStage i 1 = 0 := by simp [sweepStage]
  have e : 2 * π * ((i : ℝ) + 1 / 2) / n + 2 * horizontalTime f * G.halfStep i =
      2 * π * (G.annularX (0 * κ) i f + 1 / 2) / n := by
    simp only [annularX, halfStep]
    field_simp
    ring
  simp only [sweptPiece, sweepRadial, hv,
    sweepArc_start (G.halfStep_mem i) (horizontalTime_mem f), ← mul_assoc,
    mul_comm (columnDirection i) ((2 + sin (2 * π * f) : ℝ) : ℂ)]
  rw [mul_assoc, columnDirection_mul_exp, e, turnedPiece, annularPoint, axisPoint]
  have hr : (n : ℝ) + 1 - turnRow n 0 (G.annularY i f) (sin (2 * π * f)) =
      2 + sin (2 * π * f) := by
    simp only [turnRow]; ring
  have hh : turnHeight 0 (G.annularY i f) (sin (2 * π * f)) = G.annularY i f := by
    simp [turnHeight]
  simp only [hr, hh, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The annular curves of a diagram which presents `L` form a link isotopic to `L`. -/
theorem exists_link_annularCurve {L : Link} {e : G.Component ≃ Fin L.numComponents}
    (hG : G.PresentsVia L e) (hk : IsSmallTilt κ) :
    ∃ (B : Link) (e' : G.Component ≃ Fin B.numComponents),
      (∀ c t, B.curve (e' c) t = G.annularCurve κ c t) ∧ L.IsIsotopic B := by
  obtain ⟨L₁, e₁, hL₁, hiso⟩ := G.exists_link_bent
  have h₂ := G.isUnitFamily_sweptPiece
  have h₃ := G.isUnitFamily_turnedPiece hk
  obtain ⟨L₂, e₂, hL₂⟩ := h₂.exists_link 1
  obtain ⟨B, e', hB⟩ := h₃.exists_link 1
  simp only [smoothTransition.one] at hL₂ hB
  refine ⟨B, e', fun c t => (hB c t).trans (G.unitCurve_turnedPiece c t), ?_⟩
  obtain ⟨ψ, h, hψ⟩ := hG
  have hlink : G.link.IsIsotopic L :=
    ⟨(Fintype.equivFin G.Component).symm.trans e, ψ,
      fun k => h ((Fintype.equivFin G.Component).symm k),
      fun k t => hψ ((Fintype.equivFin G.Component).symm k) t⟩
  refine hlink.symm.trans (hiso.trans
    ((h₂.isIsotopic e₁ e₂ (fun c t => ?_) hL₂).trans
      (h₃.isIsotopic e₂ e' (fun c t => ?_) hB)))
  · rw [hL₁]
    simp only [unitCurve, sweptPiece_zero]
  · rw [hL₂]
    simp only [unitCurve, G.sweptPiece_one κ]

end Canon.GridDiagram
