/-
A round circle turned about a vertical axis, as a family of closed tangles.
-/
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.Isotopy
import Canon.Tangle.Diagram

/-!
# A turned circle

`TangleB.turnedCircle θ` is the round circle of radius `1 / 2` about the point `(1, 0, 1)` in the
plane that contains the vertical axis through this point and makes the angle `θ` with the plane
`y = 0` of the diagram.  For `θ = 0` it is seen as a round circle, and for `θ = π / 2` it is seen
edge-on.

`TangleB.PD.Example.circlesOrient n` directs the code of `n` disjoint circles.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The parametrisation of the turned circle. -/
noncomputable def turnedCurve (θ t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + Real.cos θ * (1 / 2 * Real.cos (2 * Real.pi * t)),
    Real.sin θ * (1 / 2 * Real.cos (2 * Real.pi * t)),
    1 + 1 / 2 * Real.sin (2 * Real.pi * t))

/-- The velocity of the turned circle. -/
theorem turnedCurve_hasDerivAt (θ t : ℝ) :
    HasDerivAt (turnedCurve θ)
      (-(Real.cos θ * (Real.pi * Real.sin (2 * Real.pi * t))),
        -(Real.sin θ * (Real.pi * Real.sin (2 * Real.pi * t))),
        Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hc := h0.cos
  have hs := h0.sin
  have h1 := ((hc.const_mul (1 / 2)).const_mul (Real.cos θ)).const_add 1
  have h2 := (hc.const_mul (1 / 2)).const_mul (Real.sin θ)
  have h3 := (hs.const_mul (1 / 2)).const_add 1
  have h4 : HasDerivAt (turnedCurve θ) _ t := h1.prodMk (h2.prodMk h3)
  convert h4 using 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The turned circle, as a tangle without arcs in the box of width `2` and height `2`. -/
noncomputable def turnedCircle (θ : ℝ) : TangleB 0 1 where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  arc := fun i => i.elim0
  circle := fun _ => turnedCurve θ
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun _ => by
    unfold turnedCurve
    fun_prop
  circle_periodic := fun _ t => by
    have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    simp only [turnedCurve, h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun _ t => by
    rw [(turnedCurve_hasDerivAt θ t).deriv]
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
    have hπ := Real.pi_pos
    have hc : Real.cos (2 * Real.pi * t) = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hπ.ne'
      · exact h
    have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hθ := Real.sin_sq_add_cos_sq θ
    rw [hc] at hs
    have e1 : Real.cos θ * Real.sin (2 * Real.pi * t) = 0 := by
      have : Real.pi * (Real.cos θ * Real.sin (2 * Real.pi * t)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hπ.ne'
    have e2 : Real.sin θ * Real.sin (2 * Real.pi * t) = 0 := by
      have : Real.pi * (Real.sin θ * Real.sin (2 * Real.pi * t)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hπ.ne'
    nlinarith
  arc_injective := fun i => i.elim0
  circle_injective := fun j j' t ht t' ht' e => by
    refine ⟨Subsingleton.elim j j', ?_⟩
    have h1 := congrArg Prod.fst e
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [turnedCurve] at h1 h2 h3
    have hθ := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') := by
      have e1 : Real.cos θ * (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * t')) = 0 := by
        linarith
      have e2 : Real.sin θ * (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * t')) = 0 := by
        linarith
      rcases mul_eq_zero.1 e1 with h | h
      · rcases mul_eq_zero.1 e2 with h' | h'
        · rw [h, h'] at hθ
          norm_num at hθ
        · linarith
      · linarith
    refine Curve.circle_injOn 1 1 (one_half_pos.ne' : (1 / 2 : ℝ) ≠ 0) ht ht' ?_
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show 1 + 1 / 2 * Real.cos (2 * Real.pi * t) = 1 + 1 / 2 * Real.cos (2 * Real.pi * t')
      rw [hcos]
    · exact h3
  arc_ne_circle := fun i => i.elim0
  arc_mem_openBox := fun i => i.elim0
  circle_mem_openBox := fun _ t => by
    have a1 := Real.abs_cos_le_one θ
    have a2 := Real.abs_sin_le_one θ
    have a3 := Real.abs_cos_le_one (2 * Real.pi * t)
    have a4 := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
    have b1 : |Real.cos θ * Real.cos (2 * Real.pi * t)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ a1 (abs_nonneg _) a3
    have b2 : |Real.sin θ * Real.cos (2 * Real.pi * t)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ a2 (abs_nonneg _) a3
    have b1' := abs_le.1 b1
    have b2' := abs_le.1 b2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [turnedCurve] <;> linarith [b1'.1, b1'.2, b2'.1, b2'.2, a4.1, a4.2]
  arc_zero_mem := fun i => i.elim0
  arc_one_mem := fun i => i.elim0

/-- The circle that is turned by the angle `0` is the round circle in the plane `y = 0`. -/
theorem turnedCircle_zero :
    turnedCircle 0 = roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) := by
  refine ext_of rfl rfl (fun i => i.elim0) fun _ t => ?_
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show 1 + Real.cos 0 * (1 / 2 * Real.cos (2 * Real.pi * t)) =
      1 + 1 / 2 * Real.cos (2 * Real.pi * t)
    rw [Real.cos_zero, one_mul]
  · show Real.sin 0 * (1 / 2 * Real.cos (2 * Real.pi * t)) = 0
    rw [Real.sin_zero, zero_mul]

/-- Any two positions of the turned circle are isotopic. -/
theorem isotopicB_turnedCircle (θ θ' : ℝ) : (turnedCircle θ).IsotopicB (turnedCircle θ') := by
  have h : (turnedCircle θ).FixedEndIsotopic (turnedCircle θ') := by
    refine ⟨fun u => turnedCircle (θ + u * (θ' - θ)), ⟨fun _ => rfl, fun _ => rfl,
      fun i => i.elim0, fun _ => ?_⟩, fun _ i => i.elim0, ?_, ?_⟩
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ => turnedCurve (θ + p.1 * (θ' - θ)) p.2
      unfold turnedCurve
      fun_prop
    · show (turnedCircle θ).IsReparam (turnedCircle (θ + 0 * (θ' - θ)))
      rw [zero_mul, add_zero]
      exact IsReparam.refl _
    · show (turnedCircle (θ + 1 * (θ' - θ))).IsReparam (turnedCircle θ')
      rw [one_mul, add_sub_cancel]
      exact IsReparam.refl _
  exact h.isotopic

/-- The circle that is seen edge-on has no plane diagram: its projection stops at the top. -/
theorem not_hasGenericProjection_turnedCircle :
    ¬ (turnedCircle (Real.pi / 2)).HasGenericProjection := by
  rintro ⟨h, -⟩
  refine h (_, _) (Or.inr ⟨0, 1 / 4, rfl⟩) ?_
  show proj (deriv (turnedCurve (Real.pi / 2)) (1 / 4)) = 0
  rw [(turnedCurve_hasDerivAt _ _).deriv]
  have h4 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  simp only [proj, h4, Real.cos_pi_div_two, zero_mul, neg_zero, mul_zero]
  rfl

/-- The code of `n` disjoint circles with all circles directed alike. -/
def PD.Example.circlesOrient (n : ℕ) : (PD.Example.circles n).Orientation where
  out := fun d => d.elim (fun x => x.1.elim0) fun p => p.elim (fun i => i.elim0) fun i => i.elim0
  out_edge := by rintro (x | i | i); exacts [x.1.elim0, i.elim0, i.elim0]
  out_opp := fun x => x.1.elim0
  loopDir := fun _ => true

end TangleB
