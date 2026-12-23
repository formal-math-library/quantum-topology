/-
Framing vectors of a curve parallel to the plane of the diagram: the blackboard vector `(0, -1, 0)`
can be turned about the curve into this plane, and an arc with both end points on one face has no
framing in this plane with the same vector at both end points.
-/
import Canon.Lemmas.Tangle.BlackboardFrame

open Set
open scoped ContDiff

namespace TangleB.Curve

/-- The vertical velocity of a sideways strand is `1` or `-1`, according to its direction. -/
theorem deriv_directed_crossArc_snd_snd (fwd : Bool) (a d e t : ℝ) :
    (deriv (directed fwd (crossArc a d e)) t).2.2 = if fwd then 1 else -1 := by
  rw [deriv_snd_snd (((directed_contDiff fwd (crossArc_contDiff a d e)).differentiable
    (by simp)) t)]
  cases fwd
  · have : (fun s => (directed false (crossArc a d e) s).2.2) = fun s : ℝ => 1 - s := rfl
    rw [this, deriv_const_sub, deriv_id'']
    rfl
  · have : (fun s => (directed true (crossArc a d e) s).2.2) = fun s : ℝ => s := rfl
    rw [this, deriv_id'']
    rfl

/-- The vertical velocities of an arch at its feet: it leaves one face and comes back to it. -/
theorem deriv_directed_bendArc_ends (fwd : Bool) (a d : ℝ) (top : Bool) :
    (deriv (directed fwd (bendArc a d top)) 0).2.2 = (if top then -1 else 1) ∧
      (deriv (directed fwd (bendArc a d top)) 1).2.2 = if top then 1 else -1 := by
  have hd : Differentiable ℝ (directed fwd (bendArc a d top)) :=
    (directed_contDiff fwd (bendArc_contDiff a d top)).differentiable (by simp)
  have h0 : (fun s => (directed fwd (bendArc a d top) s).2.2) =ᶠ[nhds 0]
      fun s => if top then 1 - s else s := by
    have hev : ∀ᶠ s in nhds (0 : ℝ), s < 1 / 3 := Iio_mem_nhds (by norm_num)
    refine hev.mono fun s hs => ?_
    cases fwd
    · show (bendArc a d top (1 - s)).2.2 = _
      rw [bendArc_of_ge a d top (by linarith)]
      cases top <;> simp
    · show (bendArc a d top s).2.2 = _
      rw [bendArc_of_le a d top hs.le]
  have h1 : (fun s => (directed fwd (bendArc a d top) s).2.2) =ᶠ[nhds 1]
      fun s => if top then s else 1 - s := by
    have hev : ∀ᶠ s in nhds (1 : ℝ), 2 / 3 < s := Ioi_mem_nhds (by norm_num)
    refine hev.mono fun s hs => ?_
    cases fwd
    · show (bendArc a d top (1 - s)).2.2 = _
      rw [bendArc_of_le a d top (by linarith)]
      cases top <;> simp
    · show (bendArc a d top s).2.2 = _
      rw [bendArc_of_ge a d top hs.le]
  rw [deriv_snd_snd (hd 0), deriv_snd_snd (hd 1), h0.deriv_eq, h1.deriv_eq]
  cases top <;> simp

/-- A regular curve in the plane `y = 0` that leaves a face and comes back to it has no framing in
this plane whose vectors at both ends are positive multiples of `(1, 0, 0)`: the framing stays on
one side of the curve, which is on the right at one end and on the left at the other. -/
theorem not_exists_planar_frame {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hy : ∀ t, (γ t).2.1 = 0) (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hz : (deriv γ 0).2.2 * (deriv γ 1).2.2 < 0) :
    ¬ ∃ ν : ℝ → ℝ × ℝ × ℝ, ContinuousOn ν (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (ν t).2.1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν t ≠ r • deriv γ t) ∧
      ∃ ε ε' : ℝ, 0 < ε ∧ 0 < ε' ∧ ν 0 = (ε, 0, 0) ∧ ν 1 = (ε', 0, 0) := by
  rintro ⟨ν, hν, hνy, hνt, ε, ε', hε, hε', h0, h1⟩
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hD : ContinuousOn (fun t => (ν t).1 * (deriv γ t).2.2 - (ν t).2.2 * (deriv γ t).1)
      (Icc 0 1) :=
    (hν.fst.mul hγ'.snd.snd.continuousOn).sub (hν.snd.snd.mul hγ'.fst.continuousOn)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1,
      (ν t).1 * (deriv γ t).2.2 - (ν t).2.2 * (deriv γ t).1 ≠ 0 := by
    intro t ht h
    have hy' : (deriv γ t).2.1 = 0 := deriv_snd_fst_eq_zero (hγ.differentiable (by simp) t) hy
    have hq : (deriv γ t).1 ^ 2 + (deriv γ t).2.2 ^ 2 ≠ 0 := by
      intro hq
      have h2 : (deriv γ t).1 = 0 := by
        nlinarith [sq_nonneg (deriv γ t).1, sq_nonneg (deriv γ t).2.2]
      have h3 : (deriv γ t).2.2 = 0 := by
        nlinarith [sq_nonneg (deriv γ t).1, sq_nonneg (deriv γ t).2.2]
      exact hreg t ht (Prod.ext h2 (Prod.ext hy' h3))
    refine hνt t ht (((ν t).1 * (deriv γ t).1 + (ν t).2.2 * (deriv γ t).2.2) /
      ((deriv γ t).1 ^ 2 + (deriv γ t).2.2 ^ 2)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hq]
      linear_combination (deriv γ t).2.2 * h
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hy', mul_zero]
      exact hνy t ht
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hq]
      linear_combination -(deriv γ t).1 * h
  have e0 : (ν 0).1 * (deriv γ 0).2.2 - (ν 0).2.2 * (deriv γ 0).1 = ε * (deriv γ 0).2.2 := by
    rw [h0]
    ring
  have e1 : (ν 1).1 * (deriv γ 1).2.2 - (ν 1).2.2 * (deriv γ 1).1 = ε' * (deriv γ 1).2.2 := by
    rw [h1]
    ring
  have hsub := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
    (f := fun t => (ν t).1 * (deriv γ t).2.2 - (ν t).2.2 * (deriv γ t).1)
    (by rwa [uIcc_of_le zero_le_one])
  have hmem : (0 : ℝ) ∈ uIcc ((ν 0).1 * (deriv γ 0).2.2 - (ν 0).2.2 * (deriv γ 0).1)
      ((ν 1).1 * (deriv γ 1).2.2 - (ν 1).2.2 * (deriv γ 1).1) := by
    rw [e0, e1, mem_uIcc]
    rcases mul_neg_iff.1 hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr ⟨(mul_neg_of_pos_of_neg hε' h3).le, (mul_pos hε h2).le⟩
    · exact Or.inl ⟨(mul_neg_of_pos_of_neg hε h2).le, (mul_pos hε' h3).le⟩
  obtain ⟨t, ht, h⟩ := hsub hmem
  rw [uIcc_of_le zero_le_one] at ht
  exact hne t ht h

/-- The blackboard vector `(0, -1, 0)`, where it is not tangent to a curve with the velocity `v`,
can be turned about the curve into the normal `(v_z, 0, -v_x)` of its projection to the plane of
the diagram: no vector on the way is tangent. -/
theorem blackboard_turned_ne_smul {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (hb : ∀ r : ℝ, ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ r • v) (φ r : ℝ) :
    Real.cos φ • ((0, -1, 0) : ℝ × ℝ × ℝ) + Real.sin φ • (v.2.2, 0, -v.1) ≠ r • v := by
  intro h
  have h1 : Real.sin φ * v.2.2 = r * v.1 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have h2 : -Real.cos φ = r * v.2.1 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : -(Real.sin φ * v.1) = r * v.2.2 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hq : v.1 ^ 2 + v.2.2 ^ 2 ≠ 0 := by
    intro hq
    have hx : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]
    have hz : v.2.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]
    have hy : v.2.1 ≠ 0 := fun hy => hv (Prod.ext hx (Prod.ext hy hz))
    exact hb (-(v.2.1)⁻¹) (Prod.ext (by simp [hx]) (Prod.ext (by simp [hy]) (by simp [hz])))
  have hr : r = 0 := by
    have h4 : r * (v.1 ^ 2 + v.2.2 ^ 2) = 0 := by linear_combination -v.1 * h1 - v.2.2 * h3
    exact (mul_eq_zero.1 h4).resolve_right hq
  have hs : Real.sin φ = 0 := by
    have h5 : Real.sin φ * (v.1 ^ 2 + v.2.2 ^ 2) = 0 := by
      rw [hr] at h1 h3
      linear_combination v.2.2 * h1 - v.1 * h3
    exact (mul_eq_zero.1 h5).resolve_right hq
  have h6 := Real.sin_sq_add_cos_sq φ
  rw [hs, neg_eq_iff_eq_neg.1 h2, hr] at h6
  norm_num at h6

end TangleB.Curve
