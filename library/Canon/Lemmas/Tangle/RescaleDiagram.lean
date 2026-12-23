/-
The plane diagram of a rescaled tangle: rescaling a box moves the diagram by a map of the plane, so
generic position is kept and the crossings follow the map.
-/
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.Rescale

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {f g : ℝ → ℝ}

/-- A rescaled tangle is the tangle moved by the map `(x, z) ↦ (f x, g z)` of the plane. -/
theorem isPlaneMove_rescale (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    T.IsPlaneMove (T.rescale f g hf hg hf0 hg0) (fun p => (f p.1, g p.2)) := by
  refine ⟨fun i t _ => rfl, fun j t => rfl, ?_, ?_⟩
  · intro p _ q _ e
    have e1 : f p.1 = f q.1 := congrArg Prod.fst e
    have e2 : g p.2 = g q.2 := congrArg Prod.snd e
    exact Prod.ext (hf.strictMono.injective e1) (hg.strictMono.injective e2)
  · intro p _
    have h1 : HasFDerivAt (f ∘ Prod.fst) (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hf.hasDerivAt p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (g ∘ Prod.snd) (deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hg.hasDerivAt p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine ⟨_, h1.prodMk h2, ?_⟩
    simp only [det2, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one, mul_zero, sub_zero]
    exact mul_pos (hf.deriv_pos _) (hg.deriv_pos _)

/-- A rescaling of a tangle in generic position is in generic position. -/
theorem hasGenericProjection_rescale {T : TangleB a c} (hT : T.HasGenericProjection)
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).HasGenericProjection :=
  (T.isPlaneMove_rescale hf hg hf0 hg0).hasGenericProjection hT

/-- The crossings of a rescaled tangle are the images of the crossings under
`(x, z) ↦ (f x, g z)`. -/
theorem crossings_rescale (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).crossings = (fun p : ℝ × ℝ => (f p.1, g p.2)) '' T.crossings :=
  (T.isPlaneMove_rescale hf hg hf0 hg0).crossings_eq

/-! ### A rescaling of the height that is not linear -/

/-- The map `z ↦ (z + z³) / 2` is an increasing diffeomorphism of the line.  It fixes `0` and `1`
and is not linear: it sends `1/2` to `5/16`. -/
theorem isIncrDiffeo_cubic : IsIncrDiffeo fun z : ℝ => (z + z ^ 3) / 2 := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => (z + z ^ 3) / 2) ((1 + 3 * z ^ 2) / 2) z := by
    intro z
    have h := ((hasDerivAt_id z).add (hasDerivAt_pow 3 z)).div_const 2
    simpa using h
  have hc : Continuous fun z : ℝ => (z + z ^ 3) / 2 := by fun_prop
  refine ⟨(contDiff_id.add (contDiff_id.pow 3)).div_const 2, fun z => ?_, fun y => ?_⟩
  · rw [(hd z).deriv]
    positivity
  · have hb : (0 : ℝ) ≤ 2 * |y| + 1 := by positivity
    have h1 : y ≤ ((2 * |y| + 1) + (2 * |y| + 1) ^ 3) / 2 := by
      have h3 : (0 : ℝ) ≤ (2 * |y| + 1) ^ 3 := by positivity
      have := le_abs_self y
      linarith
    have h2 : (-(2 * |y| + 1) + (-(2 * |y| + 1)) ^ 3) / 2 ≤ y := by
      have h3 : (0 : ℝ) ≤ (2 * |y| + 1) ^ 3 := by positivity
      have h4 : (-(2 * |y| + 1)) ^ 3 = -(2 * |y| + 1) ^ 3 := by ring
      have := neg_abs_le y
      rw [h4]
      linarith
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (f := fun z : ℝ => (z + z ^ 3) / 2)
      (show -(2 * |y| + 1) ≤ 2 * |y| + 1 by linarith) hc.continuousOn ⟨h2, h1⟩
    exact ⟨z, hz⟩

/-! ### A higher box around closed curves -/

/-- A tangle without arcs in a higher box: the same closed curves, in the box of the same width
and of the height `h`, which is at least the height of the tangle. -/
noncomputable def heighten (T : TangleB 0 c) (h : ℝ) (hh : T.height ≤ h) : TangleB 0 c where
  width := T.width
  height := h
  width_pos := T.width_pos
  height_pos := T.height_pos.trans_le hh
  arc := T.arc
  circle := T.circle
  arc_contDiff := T.arc_contDiff
  circle_contDiff := T.circle_contDiff
  circle_periodic := T.circle_periodic
  arc_deriv_ne_zero := T.arc_deriv_ne_zero
  circle_deriv_ne_zero := T.circle_deriv_ne_zero
  arc_injective := T.arc_injective
  circle_injective := T.circle_injective
  arc_ne_circle := T.arc_ne_circle
  arc_mem_openBox := fun i => i.elim0
  circle_mem_openBox := fun j t => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.circle_mem_openBox j t
    exact ⟨h1, h2, h3, h4, h5, h6.trans_le hh⟩
  arc_zero_mem := fun i => i.elim0
  arc_one_mem := fun i => i.elim0

/-- A tangle without arcs is in generic position in a higher box exactly when it is in its own
box. -/
theorem hasGenericProjection_heighten (T : TangleB 0 c) (h : ℝ) (hh : T.height ≤ h) :
    (T.heighten h hh).HasGenericProjection ↔ T.HasGenericProjection :=
  Iff.rfl

/-- The crossings of a tangle without arcs do not depend on the height of its box. -/
theorem crossings_heighten (T : TangleB 0 c) (h : ℝ) (hh : T.height ≤ h) :
    (T.heighten h hh).crossings = T.crossings :=
  rfl

end TangleB
