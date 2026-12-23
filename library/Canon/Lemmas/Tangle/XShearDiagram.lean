/-
The diagram of a horizontally sheared tangle is equivalent to the diagram of the tangle, and an
explicit shear that bends the vertical lines.
-/
import Canon.Lemmas.Tangle.XShear
import Canon.Lemmas.Tangle.DiagramEquivalence
import Canon.Lemmas.Tangle.PlaneMove
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Horizontal shears and tangle diagrams

## Main results

* `TangleB.diagramEquivalent_xShear`: shearing a tangle horizontally gives an equivalent diagram.
* `TangleB.isXShear_waveShear`: a sinusoidal shear of every box of width at least `2`.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {χ : ℝ × ℝ → ℝ}

/-- A horizontal shear moves a tangle by a map of the plane with positive Jacobian determinant. -/
theorem isPlaneMove_xShear (T : TangleB a c) (h : IsXShear χ T.width) :
    T.IsPlaneMove (T.xShear χ h) fun p => (χ p, p.2) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, ?_, fun p _ => ?_⟩
  · intro p _ q _ e
    replace e : (χ p, p.2) = (χ q, q.2) := e
    have e2 : p.2 = q.2 := (Prod.ext_iff.1 e).2
    have e1 : χ (p.1, p.2) = χ (q.1, p.2) :=
      (Prod.ext_iff.1 e).1.trans (congrArg χ (Prod.ext rfl e2.symm))
    exact Prod.ext ((h.isIncrDiffeo p.2).strictMono.injective e1) e2
  · refine ⟨(fderiv ℝ χ p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ),
      ((h.contDiff.differentiable (by simp) p).hasFDerivAt).prodMk hasFDerivAt_snd, ?_⟩
    have hd : fderiv ℝ χ p (1, 0) = deriv (fun x => χ (x, p.2)) p.1 :=
      (fderiv_apply_fst_zero h.contDiff p.1 p.2 1).trans (one_mul _)
    show 0 < fderiv ℝ χ p (1, 0) * 1 - 0 * fderiv ℝ χ p (0, 1)
    rw [hd, mul_one, zero_mul, sub_zero]
    exact (h.isIncrDiffeo p.2).deriv_pos p.1

/-- A horizontal shear keeps a tangle in generic position. -/
theorem hasGenericProjection_xShear (hT : T.HasGenericProjection) (h : IsXShear χ T.width) :
    (T.xShear χ h).HasGenericProjection :=
  (isPlaneMove_xShear T h).hasGenericProjection hT

/-- The sheared tangle covers the tangle along the shear of the plane. -/
theorem covers_xShear (T : TangleB a c) (h : IsXShear χ T.width) :
    Covers (fun p => (χ p, p.2)) T (T.xShear χ h) := by
  have key : ∀ m ∈ T.matchedPoints (T.xShear χ h), m.2 = xShearMap χ m.1 := by
    rintro m (⟨i, t, -, rfl⟩ | ⟨j, t, rfl⟩) <;> rfl
  intro m hm m' hm'
  rw [key m hm, key m' hm']
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨hp, hy⟩
    refine ⟨?_, hy⟩
    show (χ (proj m.1), (proj m.1).2) = (χ (proj m'.1), (proj m'.1).2)
    rw [hp]
  · rintro ⟨hp, hy⟩
    replace hp : (χ (m.1.1, m.1.2.2), m.1.2.2) = (χ (m'.1.1, m'.1.2.2), m'.1.2.2) := hp
    have e1 : χ (m.1.1, m.1.2.2) = χ (m'.1.1, m'.1.2.2) := (Prod.ext_iff.1 hp).1
    have e2 : m.1.2.2 = m'.1.2.2 := (Prod.ext_iff.1 hp).2
    rw [e2] at e1
    exact ⟨Prod.ext ((h.isIncrDiffeo _).strictMono.injective e1) e2, hy⟩

/-- A horizontal shear is a move (a): the straight path from the identity to the shear is an
isotopy of the plane that keeps every horizontal line. -/
theorem diagramEquivalent_xShear (hT : T.HasGenericProjection) (h : IsXShear χ T.width) :
    T.DiagramEquivalent (T.xShear χ h) := by
  refine DiagramEquivalent.of_move (Or.inl ⟨rfl, fun s p => p.1 + s * (χ p - p.1),
    ⟨?_, fun p => by simp, fun s hs t => (h.lerp_id hs.1 hs.2).isIncrDiffeo t⟩,
    hT, hasGenericProjection_xShear hT h, T.xShear χ h, IsReparam.refl _, ?_⟩)
  · exact contDiff_snd.fst.add (contDiff_fst.mul
      ((h.contDiff.comp contDiff_snd).sub contDiff_snd.fst))
  · have e : (fun p : ℝ × ℝ => (p.1 + 1 * (χ p - p.1), p.2)) = fun p => (χ p, p.2) :=
      funext fun p => Prod.ext (by show p.1 + 1 * (χ p - p.1) = χ p; ring) rfl
    show Covers (fun p : ℝ × ℝ => (p.1 + 1 * (χ p - p.1), p.2)) T _
    rw [e]
    exact covers_xShear T h

/-- The shear `(x, z) ↦ x + sin z sin (π x / w) / 2`, which fixes the points `0` and `w` of every
level and bends the vertical lines between them. -/
noncomputable def waveShear (w : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + 1 / 2 * Real.sin p.2 * Real.sin (Real.pi * p.1 / w)

/-- The wave is a horizontal shear of every box of width at least `2`. -/
theorem isXShear_waveShear {w : ℝ} (hw : 2 ≤ w) : IsXShear (waveShear w) w where
  contDiff := by unfold waveShear; fun_prop
  apply_zero z := by simp [waveShear]
  apply_width z := by
    have e : Real.pi * w / w = Real.pi := by field_simp
    simp [waveShear, e]
  isIncrDiffeo z := by
    refine ⟨by unfold waveShear; fun_prop, fun x => ?_, ?_⟩
    · have hd : HasDerivAt (fun x => waveShear w (x, z))
          (1 + 1 / 2 * Real.sin z * (Real.cos (Real.pi * x / w) * (Real.pi * 1 / w))) x :=
        (hasDerivAt_id x).add
          ((((hasDerivAt_id x).const_mul Real.pi).div_const w).sin.const_mul (1 / 2 * Real.sin z))
      rw [hd.deriv]
      have hc : |Real.sin z * Real.cos (Real.pi * x / w)| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_sin_le_one z) (abs_nonneg _) (Real.abs_cos_le_one _)
      have hq : 0 ≤ Real.pi / w ∧ Real.pi / w < 2 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_iff₀ (by linarith)]
        linarith [Real.pi_lt_d2]
      have hp : |Real.sin z * Real.cos (Real.pi * x / w)| * (Real.pi / w) ≤ Real.pi / w :=
        mul_le_of_le_one_left hq.1 hc
      have hb := neg_abs_le (Real.sin z * Real.cos (Real.pi * x / w))
      have hb' := mul_le_mul_of_nonneg_right hb hq.1
      rw [mul_one]
      nlinarith
    · intro y
      have hcont : Continuous fun x => waveShear w (x, z) := by unfold waveShear; fun_prop
      have hbound : ∀ x, |waveShear w (x, z) - x| ≤ 1 / 2 := fun x => by
        have h1 : |Real.sin z * Real.sin (Real.pi * x / w)| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (Real.abs_sin_le_one z) (abs_nonneg _) (Real.abs_sin_le_one _)
        rw [abs_le] at h1 ⊢
        unfold waveShear
        constructor <;> linarith
      have h0 := abs_le.1 (hbound (y - 1))
      have h1 := abs_le.1 (hbound (y + 1))
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1)
        hcont.continuousOn (show y ∈ Icc (waveShear w (y - 1, z)) (waveShear w (y + 1, z)) from
          ⟨by linarith [h0.2], by linarith [h1.1]⟩)
      exact ⟨x, hx⟩

end TangleB
