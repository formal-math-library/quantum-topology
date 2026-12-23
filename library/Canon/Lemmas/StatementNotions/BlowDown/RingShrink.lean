/-
The ring member is isotopic to vertical strands with a small horizontal circle round them.
-/
import Canon.Lemmas.StatementNotions.BlowDown.RingMember
import Canon.Lemmas.StatementNotions.BlowDown.TwistedTangle

/-!
# Shrinking the ring with two legs

First the angle of the ring is deformed to the uniform one, the cable untwisting, while the
framing moves from against the angle to the normal of the profile.  Then the profile shrinks to a
point, which makes the ring a horizontal circle, while the framing moves to the field with `ε`
turns.

## Main results

* `StatementNotions.BlowDown.IsRingRoom.isClassOf_ring`
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.BlowDown

variable {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ}

/-- Equal data give the same framed tangle. -/
theorem IsCableRing.isClassOf_congr {v w : List Bool} {f : TangleB.FramedHom v w}
    {ψ ψ' : ℝ → ℝ} {γ γ' F F' : ℝ → ℝ × ℝ × ℝ} {h : IsCableRing cable x₀ r ρ H ψ γ F}
    (h' : IsCableRing cable x₀ r ρ H ψ' γ' F') (hψ : ψ = ψ') (hγ : γ = γ') (hF : F = F')
    (hf : f.IsClassOf h.tangle) : f.IsClassOf h'.tangle := by
  subst hψ hγ hF
  exact hf

/-- Points in cylindrical coordinates that depend smoothly on parameters. -/
theorem contDiff_cylPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {R Θ Z : X → ℝ}
    (hR : ContDiff ℝ ∞ R) (hΘ : ContDiff ℝ ∞ Θ) (hZ : ContDiff ℝ ∞ Z) (x₀ : ℝ) :
    ContDiff ℝ ∞ fun q => cylPoint x₀ (R q) (Θ q) (Z q) :=
  (contDiff_const.add (hR.mul (contDiff_cos.comp hΘ))).prodMk
    ((hR.mul (contDiff_sin.comp hΘ)).prodMk hZ)

/-- Vectors in the moving frame that depend smoothly on parameters. -/
theorem contDiff_cylVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Θ a A b : X → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun q => cylVec (Θ q) (a q) (A q) (b q) :=
  ((ha.mul (contDiff_cos.comp hΘ)).sub (hA.mul (contDiff_sin.comp hΘ))).prodMk
    (((ha.mul (contDiff_sin.comp hΘ)).add (hA.mul (contDiff_cos.comp hΘ))).prodMk hb)

/-- The derivative of the radial offset is smooth. -/
theorem contDiff_deriv_ringRadial : ContDiff ℝ ∞ (deriv ringRadial) :=
  (contDiff_infty_iff_deriv.1 contDiff_ringRadial).2

theorem deriv_ringRadial_periodic (s : ℝ) : deriv ringRadial (s + 1) = deriv ringRadial s := by
  rw [← deriv_comp_add_const, show (fun x => ringRadial (x + 1)) = ringRadial from
    funext ringRadial_periodic]

/-- The velocity of the radius of the ring whose profile is scaled by `l`. -/
theorem deriv_scaledRadius (r ρ l s : ℝ) :
    deriv (fun s => r + l * (ρ * ringRadial s)) s = l * (ρ * deriv ringRadial s) :=
  (((((contDiff_ringRadial.differentiable (by simp)) s).hasDerivAt.const_mul ρ).const_mul
    l).const_add r).deriv

/-- The velocity of the height of the ring whose profile is scaled by `l`. -/
theorem deriv_scaledHeight (H l s : ℝ) :
    deriv (fun s => H / 2 + l * (H * (ringLevel s - 1 / 2))) s =
      l * (H * (π / 2 * sin (2 * π * s))) :=
  (((((hasDerivAt_ringLevel s).sub_const _).const_mul H).const_mul l).const_add _).deriv

/-- The bounds of the scaled profile. -/
theorem IsRingRoom.scaled_mem (hr : IsRingRoom cable x₀ r ρ H) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (s : ℝ) : r - 2 * ρ < r + l * (ρ * ringRadial s) ∧ r + l * (ρ * ringRadial s) < r + 2 * ρ ∧
      0 < H / 2 + l * (H * (ringLevel s - 1 / 2)) ∧
      H / 2 + l * (H * (ringLevel s - 1 / 2)) < H := by
  have hρ := hr.pos.1
  have hH := hr.height_pos
  have hX := abs_le.1 (abs_saturation_le (-sin (2 * π * s)))
  have hL := ringLevel_mem s
  have h1 : |l * (ρ * ringRadial s)| ≤ ρ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl.1, abs_of_pos hρ]
    have := abs_saturation_le (-sin (2 * π * s))
    calc l * (ρ * |ringRadial s|) ≤ 1 * (ρ * 1) := by
          refine mul_le_mul hl.2 (mul_le_mul_of_nonneg_left this hρ.le) (by positivity) zero_le_one
      _ = ρ := by ring
  have h2 : |l * (H * (ringLevel s - 1 / 2))| ≤ H / 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl.1, abs_of_pos hH]
    have : |ringLevel s - 1 / 2| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [hL.1, hL.2]
    calc l * (H * |ringLevel s - 1 / 2|) ≤ 1 * (H * (1 / 4)) := by
          refine mul_le_mul hl.2 (mul_le_mul_of_nonneg_left this hH.le) (by positivity) zero_le_one
      _ = H / 4 := by ring
  rw [abs_le] at h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The deformation of the angle of the member to the uniform one, at the time `u`. -/
theorem IsRingRoom.isCableRing_untwisting (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ) (u : ℝ) :
    IsCableRing cable x₀ r ρ H
      (fun z => (1 - u) * memberPhase H ε z)
      (fun s => cylPoint x₀ (r + 1 * (ρ * ringRadial s))
        (2 * π * ε * ((1 - u) * ringSweep s + u * s)) (H / 2 + 1 * (H * (ringLevel s - 1 / 2))))
      (fun s => cylVec (2 * π * ε * ((1 - u) * ringSweep s + u * s))
        (u * (H * (π / 2 * sin (2 * π * s)))) (-(1 - u)) (-(u * (ρ * deriv ringRadial s)))) := by
  have hρ := hr.pos
  have hH := hr.height_pos
  have hm := hr.isCableRing_member ε
  refine isCableRing_cylindrical hr (contDiff_const.mul hm.phase_contDiff)
    (by simp [hm.phase_bot]) (by simp [hm.phase_top])
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_ringRadial)))
    (contDiff_const.mul ((contDiff_const.mul contDiff_ringSweep).add
      (contDiff_const.mul contDiff_id)))
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
      (contDiff_ringLevel.sub contDiff_const))))
    (by fun_prop) contDiff_const
    (contDiff_const.mul (contDiff_const.mul contDiff_deriv_ringRadial)).neg ε
    (fun s => ?_) (hr.scaled_mem ⟨zero_le_one, le_rfl⟩)
    (fun s hs s' hs' eR eZ _ _ => ?_) (fun s => ?_) fun s c e1 e2 e3 => ?_
  · refine ⟨by rw [ringRadial_periodic], ?_, by rw [ringLevel_periodic], ?_, rfl,
      by rw [deriv_ringRadial_periodic]⟩
    · rw [ringSweep_add_one]
      ring
    · simp [mul_add, sin_add_two_pi]
  · exact eq_of_ringRadial_eq hs hs' (mul_left_cancel₀ hρ.1.ne' (by linarith))
      (mul_left_cancel₀ hH.ne' (by linarith))
  · rw [deriv_scaledRadius, deriv_scaledHeight]
    by_cases h : sin (2 * π * s) = 0
    · refine Or.inl ?_
      have hc : cos (2 * π * s) ≠ 0 := fun hc => by
        have := sin_sq_add_cos_sq (2 * π * s)
        rw [h, hc] at this
        norm_num at this
      simp [deriv_ringRadial_of_sin_eq_zero h, hρ.1.ne', hc, pi_ne_zero]
    · exact Or.inr (Or.inr (by simp [hH.ne', h, pi_ne_zero]))
  · rw [deriv_scaledRadius] at e1
    rw [deriv_scaledHeight] at e3
    set A := H * (π / 2 * sin (2 * π * s)) with hA
    set B := ρ * deriv ringRadial s with hB
    have hpos : 0 < A ^ 2 + B ^ 2 := by
      rcases eq_or_ne (sin (2 * π * s)) 0 with h | h
      · have hc : cos (2 * π * s) ≠ 0 := fun hc => by
          have := sin_sq_add_cos_sq (2 * π * s)
          rw [h, hc] at this
          norm_num at this
        have : B ≠ 0 := by simp [hB, deriv_ringRadial_of_sin_eq_zero h, hρ.1.ne', hc, pi_ne_zero]
        positivity
      · have : A ≠ 0 := by simp [hA, hH.ne', h, pi_ne_zero]
        positivity
    have hu0 : u = 0 := by
      have : u * (A ^ 2 + B ^ 2) = 0 := by linear_combination A * e1 - B * e3
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
    have hc : c = 0 := by
      have : c * (A ^ 2 + B ^ 2) = 0 := by
        rw [hu0] at e1 e3
        linear_combination -B * e1 - A * e3
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
    rw [hu0, hc] at e2
    norm_num at e2

/-- The deformation of the profile to a point, at the time `u`. -/
theorem IsRingRoom.isCableRing_shrinking (hr : IsRingRoom cable x₀ r ρ H) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {d : ℝ} (hd : 0 < d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsCableRing cable x₀ r ρ H (fun _ => 0)
      (fun s => cylPoint x₀ (r + (1 - u) * (ρ * ringRadial s)) (2 * π * ε * s)
        (H / 2 + (1 - u) * (H * (ringLevel s - 1 / 2))))
      (fun s => cylVec (2 * π * ε * s)
        ((1 - u) * (H * (π / 2 * sin (2 * π * s))) + u * -(r * cos (2 * π * s))) 0
        ((1 - u) * -(ρ * deriv ringRadial s) + u * (d * sin (2 * π * s)))) := by
  have hρ := hr.pos
  have hH := hr.height_pos
  have hr0 : 0 < r := by linarith
  have hεne : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hl : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine isCableRing_cylindrical hr contDiff_const rfl rfl
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_ringRadial)))
    (contDiff_const.mul contDiff_id)
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
      (contDiff_ringLevel.sub contDiff_const))))
    (by fun_prop) contDiff_const
    ((contDiff_const.mul (contDiff_const.mul contDiff_deriv_ringRadial).neg).add (by fun_prop))
    ε (fun s => ?_) (hr.scaled_mem hl)
    (fun s hs s' hs' _ _ ec en => ?_) (fun s => Or.inr (Or.inl ?_)) fun s c e1 e2 e3 => ?_
  · refine ⟨by rw [ringRadial_periodic], by ring, by rw [ringLevel_periodic], ?_, rfl, ?_⟩
    · simp [mul_add, sin_add_two_pi, cos_add_two_pi]
    · simp [mul_add, sin_add_two_pi, deriv_ringRadial_periodic]
  · refine eq_of_cos_sin_eq hs hs' ?_ ?_
    · rcases hε with rfl | rfl <;> simpa using ec
    · rcases hε with rfl | rfl <;> simpa using en
  · rw [((hasDerivAt_id' s).const_mul (2 * π * (ε : ℝ))).deriv]
    simp [hεne, pi_ne_zero]
  · have hR := (hr.scaled_mem hl s).1
    have hc : c = 0 := by
      rw [((hasDerivAt_id' s).const_mul (2 * π * (ε : ℝ))).deriv] at e2
      have : r + (1 - u) * (ρ * ringRadial s) ≠ 0 := by linarith
      simpa [hεne, pi_ne_zero, this] using e2.symm
    rw [hc, zero_mul] at e1 e3
    -- the two frames are nowhere opposite: their cross product is positive
    set S := sin (2 * π * s) with hS
    set C := cos (2 * π * s) with hC
    set B := ρ * deriv ringRadial s with hB
    have hBC : B * C ≤ 0 := by
      rw [hB, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos hρ.1.le (deriv_ringRadial_mul_cos_nonpos s)
    have hcross : 0 < H * (π / 2) * d * S ^ 2 + r * -(B * C) := by
      rcases eq_or_ne S 0 with h | h
      · have e : B * C = -(ρ * (8 * π * C ^ 2)) := by
          rw [hB, deriv_ringRadial_of_sin_eq_zero h]
          ring
        have hC2 : C ^ 2 = 1 := by
          have := sin_sq_add_cos_sq (2 * π * s)
          rw [← hS, ← hC, h] at this
          linarith
        rw [h, e, hC2]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
          neg_neg, mul_one]
        exact mul_pos hr0 (mul_pos hρ.1 (by positivity))
      · nlinarith [mul_nonneg hr0.le (neg_nonneg.2 hBC), show 0 < H * (π / 2) * d * S ^ 2 by
          positivity]
    have hu0 : u * (H * (π / 2) * d * S ^ 2 + r * -(B * C)) = 0 := by
      linear_combination B * e1 + H * (π / 2 * S) * e3
    have hu1 : (1 - u) * (H * (π / 2) * d * S ^ 2 + r * -(B * C)) = 0 := by
      linear_combination d * S * e1 + r * C * e3
    rcases mul_eq_zero.1 hu0 with h | h
    · rcases mul_eq_zero.1 hu1 with h' | h' <;> linarith
    · linarith

/-- A class of the member is a class of the untwisted ring, the first member of the shrinking. -/
theorem IsRingRoom.isClassOf_untwisted (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ)
    {v w : List Bool} {f : TangleB.FramedHom v w}
    (hf : f.IsClassOf (hr.isCableRing_member ε).tangle) :
    f.IsClassOf (hr.isCableRing_untwisting ε 1).tangle := by
  have h : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u _ => hr.isCableRing_untwisting ε u
  have hψ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * memberPhase H ε q.2 :=
    (contDiff_const.sub contDiff_fst).mul
      ((hr.isCableRing_member ε).phase_contDiff.comp contDiff_snd)
  have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      2 * π * (ε : ℝ) * ((1 - q.1) * ringSweep q.2 + q.1 * q.2) :=
    contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul
      (contDiff_ringSweep.comp contDiff_snd)).add (contDiff_fst.mul contDiff_snd))
  have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => r + 1 * (ρ * ringRadial q.2) :=
    contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul (contDiff_ringRadial.comp contDiff_snd)))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H / 2 + 1 * (H * (ringLevel q.2 - 1 / 2)) :=
    contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul ((contDiff_ringLevel.comp contDiff_snd).sub contDiff_const)))
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => -(q.1 * (ρ * deriv ringRadial q.2)) :=
    (contDiff_fst.mul (contDiff_const.mul (contDiff_deriv_ringRadial.comp contDiff_snd))).neg
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * (H * (π / 2 * sin (2 * π * q.2))) := by fun_prop
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => -(1 - q.1) := by fun_prop
  exact (IsCableRing.isClassOf_congr (h 0 (left_mem_Icc.2 zero_le_one))
    (by funext z; simp) (by funext s; simp [memberCircle]; ring_nf)
    (by funext s; simp [memberFrame]) hf).of_freeEndIsotopic
      (IsCableRing.freeEndIsotopic (ψ := fun u z => (1 - u) * memberPhase H ε z)
        (γ := fun u s => cylPoint x₀ (r + 1 * (ρ * ringRadial s))
          (2 * π * ε * ((1 - u) * ringSweep s + u * s)) (H / 2 + 1 * (H * (ringLevel s - 1 / 2))))
        (F := fun u s => cylVec (2 * π * ε * ((1 - u) * ringSweep s + u * s))
          (u * (H * (π / 2 * sin (2 * π * s)))) (-(1 - u)) (-(u * (ρ * deriv ringRadial s))))
        hψ (contDiff_cylPoint hR hΘ hZ x₀) (contDiff_cylVec hΘ ha hA hb) h)

/-- **Shrinking.** A class of the member is a class of the vertical cable with the small
horizontal circle of `ε` turns round it. -/
theorem IsRingRoom.isClassOf_ring (hr : IsRingRoom cable x₀ r ρ H) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {d : ℝ} (hd : 0 < d) {v w : List Bool} {f : TangleB.FramedHom v w}
    (hf : f.IsClassOf (hr.isCableRing_member ε).tangle) :
    ∃ h : IsCableRing cable x₀ r ρ H (fun _ => 0) (fun s => ringPoint x₀ r (H / 2) (ε * s))
      (fun s => ringField r d ε (ε * s)), f.IsClassOf h.tangle := by
  have h : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u hu => hr.isCableRing_shrinking hε hd hu
  have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * (ε : ℝ) * q.2 :=
    contDiff_const.mul contDiff_snd
  have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => r + (1 - q.1) * (ρ * ringRadial q.2) :=
    contDiff_const.add ((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.mul (contDiff_ringRadial.comp contDiff_snd)))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H / 2 + (1 - q.1) * (H * (ringLevel q.2 - 1 / 2)) :=
    contDiff_const.add ((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.mul ((contDiff_ringLevel.comp contDiff_snd).sub contDiff_const)))
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - q.1) * -(ρ * deriv ringRadial q.2) + q.1 * (d * sin (2 * π * q.2)) :=
    ((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.mul (contDiff_deriv_ringRadial.comp contDiff_snd)).neg).add (by fun_prop)
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - q.1) * (H * (π / 2 * sin (2 * π * q.2))) + q.1 * -(r * cos (2 * π * q.2)) := by fun_prop
  have hs := (IsCableRing.isClassOf_congr (h 0 (left_mem_Icc.2 zero_le_one))
    (by funext z; simp) (by funext s; simp) (by funext s; simp)
    (hr.isClassOf_untwisted ε hf)).of_freeEndIsotopic
      (IsCableRing.freeEndIsotopic (ψ := fun _ _ => 0)
        (γ := fun u s => cylPoint x₀ (r + (1 - u) * (ρ * ringRadial s)) (2 * π * ε * s)
          (H / 2 + (1 - u) * (H * (ringLevel s - 1 / 2))))
        (F := fun u s => cylVec (2 * π * ε * s)
          ((1 - u) * (H * (π / 2 * sin (2 * π * s))) + u * -(r * cos (2 * π * s))) 0
          ((1 - u) * -(ρ * deriv ringRadial s) + u * (d * sin (2 * π * s))))
        contDiff_const (contDiff_cylPoint hR hΘ hZ x₀)
        (contDiff_cylVec hΘ ha contDiff_const hb) h)
  have hεr : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have e1 : (fun s => cylPoint x₀ (r + (1 - 1) * (ρ * ringRadial s)) (2 * π * ε * s)
      (H / 2 + (1 - 1) * (H * (ringLevel s - 1 / 2)))) =
      fun s => ringPoint x₀ r (H / 2) (ε * s) := by
    funext s
    simp [cylPoint, ringPoint, mul_assoc]
  have e2 : (fun s => cylVec (2 * π * ε * s)
      ((1 - 1) * (H * (π / 2 * sin (2 * π * s))) + 1 * -(r * cos (2 * π * s))) 0
      ((1 - 1) * -(ρ * deriv ringRadial s) + 1 * (d * sin (2 * π * s)))) =
      fun s => ringField r d ε (ε * s) := by
    funext s
    have e : (ε : ℝ) * (2 * π * (ε * s)) = 2 * π * s := by linear_combination 2 * π * s * hεr
    simp only [cylVec, ringField]
    rw [e]
    simp [mul_assoc]
  exact ⟨e1 ▸ e2 ▸ h 1 (right_mem_Icc.2 zero_le_one),
    IsCableRing.isClassOf_congr _ rfl e1 e2 hs⟩

end StatementNotions.BlowDown

end
