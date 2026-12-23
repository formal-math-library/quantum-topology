import Canon.Models.MirrorObstruction

noncomputable section

namespace KauffmanBracketSanity

open Set Function unitInterval
open scoped ContDiff

namespace Degree3

open Matrix

variable {W : (Fin 4 → ℝ) → Fin 3 → ℝ}

/-- If a differentiable map `F` of `ℝ³` describes `W` on the slice at height `t`, then the three
spatial columns of the Jacobian of `W` there are the columns of the Jacobian of `F`. -/
lemma jac_succ_of_slice_map (diffW : Differentiable ℝ W) (t : ℝ)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} : Differentiable ℝ F →
    (∀ q, W (Fin.insertNth (α := fun _ => ℝ) 0 t q) = F q) →
    ∀ (y : Fin 3 → ℝ) (i j : Fin 3),
      jac W (Fin.insertNth (α := fun _ => ℝ) 0 t y) i j.succ
        = fderiv ℝ F y (Pi.single j 1) i := by
  intro diffF slice y i j
  -- differentiating along a ray evaluates the full derivative at its direction
  have ray : ∀ {m : ℕ} {H : (Fin m → ℝ) → Fin 3 → ℝ}, Differentiable ℝ H →
      ∀ a u : Fin m → ℝ,
        HasDerivAt (fun s : ℝ => H (a + s • u)) (fderiv ℝ H a u) 0 := by
    intro m H diffH a u
    have line : HasDerivAt (fun s : ℝ => a + s • u) u 0 := by
      have scaled := (hasDerivAt_id (0 : ℝ)).smul_const u
      simpa using scaled.const_add a
    have chain :=
      (diffH a).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) line (by simp)
    exact chain
  have inner := ray diffF y (Pi.single j 1 : Fin 3 → ℝ)
  have outer := ray diffW (Fin.insertNth (α := fun _ => ℝ) 0 t y)
    (Pi.single j.succ 1 : Fin 4 → ℝ)
  -- the ray upstairs never leaves the slice, so both derivatives are of one function
  simp only [insertNth_add_single, slice] at outer
  unfold jac
  exact congrFun (outer.unique inner) i

/-- On a slice where `W` is described by a differentiable map `F`, the zeroth component of the
field is the weight at `F y` times the Jacobian determinant of `F` at `y`. -/
lemma field_zero_of_slice_map
    {w : (Fin 3 → ℝ) → ℝ} (diffW : Differentiable ℝ W) (t : ℝ)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (diffF : Differentiable ℝ F)
    (slice : ∀ q, W (Fin.insertNth (α := fun _ => ℝ) 0 t q) = F q) (y : Fin 3 → ℝ) :
    field W w 0 (Fin.insertNth (α := fun _ => ℝ) 0 t y)
      = w (F y) *
        Matrix.det (Matrix.of fun i j : Fin 3 => fderiv ℝ F y (Pi.single j 1) i) := by
  have entries := jac_succ_of_slice_map diffW t diffF slice y
  simp only [field, minor, Fin.succAbove_zero, entries, slice]; simp

/-- Take `F` continuous, fixing the origin and injective on the cube, and a continuous `g` which is
positive at the origin. For small radii `s` the function `bump s (F y) * g y` integrates to a
positive number over the cube. The reason: outside a ball on which `g > 0`, the norm of `F` is
bounded below, so a narrow bump sees nothing there. -/
lemma exists_integral_bump_mul_pos
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (contF : Continuous F)
    (injF : Set.InjOn F (Set.Icc (-1) 1)) (F0 : F 0 = 0)
    {g : (Fin 3 → ℝ) → ℝ} (contg : Continuous g) (g0 : 0 < g 0) :
    ∃ ε > 0, ∀ s, 0 < s → s ≤ ε → 0 <
      ∫ y in Set.Icc (-1 : Fin 3 → ℝ) 1,
        bump s (F y) * g y := by
  have centre : (0 : Fin 3 → ℝ) ∈ Icc (-1 : Fin 3 → ℝ) 1 :=
    mem_cube_of_norm_lt (by simp)
  -- a continuous nonnegative function which is nonzero at the origin has positive integral
  have criterion : ∀ h : (Fin 3 → ℝ) → ℝ, Continuous h →
      (∀ y ∈ Icc (-1 : Fin 3 → ℝ) 1, 0 ≤ h y) → h 0 ≠ 0 →
      0 < ∫ y in Icc (-1 : Fin 3 → ℝ) 1, h y := by
    intro h conth nonneg h0
    have patch : IsOpen (support h ∩ Metric.ball (0 : Fin 3 → ℝ) 1) :=
      conth.isOpen_support.inter Metric.isOpen_ball
    have thick := patch.measure_pos MeasureTheory.volume
      ⟨0, Function.mem_support.2 h0, Metric.mem_ball_self one_pos⟩
    have aeNonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Icc (-1 : Fin 3 → ℝ) 1)] h :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall nonneg)
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae aeNonneg
      (conth.continuousOn.integrableOn_compact isCompact_Icc)).mpr
        (thick.trans_le (MeasureTheory.measure_mono ?_))
    rintro y ⟨alive, close⟩
    exact ⟨alive, mem_cube_of_norm_lt (mem_ball_zero_iff.1 close)⟩
  have openPos : IsOpen {y | 0 < g y} := isOpen_lt continuous_const contg
  obtain ⟨ρ, ρpos, inside⟩ := Metric.isOpen_iff.1 openPos 0 g0
  have near : ∀ y ∈ Metric.ball (0 : Fin 3 → ℝ) ρ, 0 < g y := fun y hy => inside hy
  -- away from that ball, `‖F‖` has a positive minimum
  obtain ⟨ε, εpos, gap⟩ : ∃ ε : ℝ, ε > 0 ∧
      ∀ y ∈ Icc (-1 : Fin 3 → ℝ) 1 \ Metric.ball (0 : Fin 3 → ℝ) ρ, ε ≤ ‖F y‖ := by
    by_cases inhabited :
        (Icc (-1 : Fin 3 → ℝ) 1 \ Metric.ball (0 : Fin 3 → ℝ) ρ).Nonempty
    · obtain ⟨z, ⟨zcube, zfar⟩, zmin⟩ :=
        (isCompact_Icc.diff Metric.isOpen_ball).exists_isMinOn inhabited
          contF.norm.continuousOn
      refine ⟨‖F z‖, norm_pos_iff.2 fun Fz => zfar ?_, isMinOn_iff.1 zmin⟩
      rw [injF zcube centre (Fz.trans F0.symm)]
      exact Metric.mem_ball_self ρpos
    · exact ⟨1, one_pos, fun y hy => (inhabited ⟨y, hy⟩).elim⟩
  refine ⟨ε, εpos, fun s spos small => ?_⟩
  have contProd : Continuous fun y => bump s (F y) * g y :=
    Continuous.mul ((contDiff_bump s).continuous.comp contF) contg
  have prodNonneg : ∀ y ∈ Icc (-1 : Fin 3 → ℝ) 1, 0 ≤ bump s (F y) * g y := by
    intro y hy
    by_cases close : y ∈ Metric.ball (0 : Fin 3 → ℝ) ρ
    · apply mul_nonneg (bump_nonneg _ _)
      exact le_of_lt (near y close)
    · have gone : bump s (F y) = 0 :=
        bump_eq_zero spos (small.trans (gap y ⟨hy, close⟩))
      simp [gone]
  have bumpNe : bump s (F 0) ≠ 0 := by
    rw [F0]
    exact ne_of_gt (bump_zero_pos spos)
  exact criterion (fun y => bump s (F y) * g y) contProd prodNonneg
    (mul_ne_zero bumpNe g0.ne')

/-- The Jacobian determinant of a `C²` map of `ℝ³` is a continuous function. -/
lemma continuous_det_fderiv
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} : ContDiff ℝ 2 F →
    Continuous fun y =>
      Matrix.det (Matrix.of fun i j : Fin 3 => fderiv ℝ F y (Pi.single j 1) i) := by
  intro smoothF
  have contD : Continuous (fderiv ℝ F) := smoothF.continuous_fderiv (by norm_num)
  have entry (i j : Fin 3) : Continuous fun y => fderiv ℝ F y (Pi.single j 1) i :=
    (continuous_apply i).comp (contD.clm_apply continuous_const)
  have whole : Continuous fun y =>
      Matrix.of fun i j : Fin 3 => fderiv ℝ F y (Pi.single j 1) i :=
    continuous_matrix fun i j => by simpa only [Matrix.of_apply] using entry i j
  exact whole.matrix_det

variable (diffW : Differentiable ℝ W) (t : ℝ)
  {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (smoothF : ContDiff ℝ 2 F)
  (slice : ∀ q, W (Fin.insertNth (α := fun _ => ℝ) 0 t q) = F q)
  (injF : Set.InjOn F (Set.Icc (-1) 1)) (F0 : F 0 = 0)

include diffW smoothF slice injF F0

/-- End lemma for a positive determinant. Suppose that on the slice at height `t` the map `W` is a
`C²` map `F` of `ℝ³`, injective on the cube and fixing the origin, where its Jacobian determinant
is positive. Then for every small enough radius the zeroth field component built from the bump
integrates to a positive number over the cube in this slice. -/
theorem exists_integral_field_pos :
    0 < Matrix.det (Matrix.of fun i j : Fin 3 => fderiv ℝ F 0 (Pi.single j 1) i) →
    ∃ ε > 0, ∀ s, 0 < s → s ≤ ε → 0 <
      ∫ y in Set.Icc (-1 : Fin 3 → ℝ) 1,
        field W (bump s) 0 (Fin.insertNth 0 t y) := by
  intro detPos
  have diffF := smoothF.differentiable (by norm_num)
  have contDet := continuous_det_fderiv smoothF
  obtain ⟨ε, εpos, bound⟩ :=
    exists_integral_bump_mul_pos smoothF.continuous injF F0 contDet detPos
  refine ⟨ε, εpos, fun s spos small => ?_⟩
  simp only [field_zero_of_slice_map diffW t diffF slice]
  exact bound s spos small

/-- End lemma for a negative determinant: in the situation of `exists_integral_field_pos`, but with
the opposite sign of the Jacobian determinant at the origin, the integral is negative. -/
theorem exists_integral_field_neg :
    Matrix.det (Matrix.of fun i j : Fin 3 => fderiv ℝ F 0 (Pi.single j 1) i) < 0 →
    ∃ ε > 0, ∀ s, 0 < s → s ≤ ε →
      (∫ y in Set.Icc (-1 : Fin 3 → ℝ) 1,
        field W (bump s) 0 (Fin.insertNth 0 t y)) < 0 := by
  intro detNeg
  have diffF := smoothF.differentiable (by norm_num)
  -- the determinant with its sign reversed is positive at the origin
  have turned : Continuous fun y =>
      -Matrix.det (Matrix.of fun i j : Fin 3 => fderiv ℝ F y (Pi.single j 1) i) :=
    (continuous_det_fderiv smoothF).neg
  obtain ⟨ε, εpos, bound⟩ :=
    exists_integral_bump_mul_pos smoothF.continuous injF F0 turned (neg_pos.2 detNeg)
  refine ⟨ε, εpos, fun s spos small => ?_⟩
  have flipped := bound s spos small
  simp only [mul_neg, MeasureTheory.integral_neg, neg_pos] at flipped
  simp only [field_zero_of_slice_map diffW t diffF slice]
  exact flipped

end Degree3

end KauffmanBracketSanity

end
