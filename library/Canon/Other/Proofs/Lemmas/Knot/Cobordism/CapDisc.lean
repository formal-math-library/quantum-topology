import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Examples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# The cap as a disc

The cap projects homeomorphically onto the closed unit disc of the plane. Turned about a
horizontal line by an angle that depends on time, it becomes a cobordism with the same ends whose
projection to the plane and time is no longer injective.
-/

noncomputable section

open Set
open scoped ContDiff
open Canon.Link (unlink)

namespace Canon.LinkCobordism

/-- The empty link covers nothing. -/
theorem image_unlink_zero : (unlink 0).image = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx =>
    (mem_iUnion.1 hx).elim fun i _ => Fin.elim0 (show Fin 0 from i)

/-- The cap stays within the unit distance of the axis. -/
theorem cap_radiusSq_le {q : SpaceTime} (hq : q ∈ cap.carrier) :
    q.1 0 ^ 2 + q.1 1 ^ 2 ≤ 1 := by
  obtain ⟨-, ht, he⟩ : q.1 2 = 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 0 ^ 2 + q.1 1 ^ 2 = 2 * q.2 - 1 :=
    hq
  linarith [ht.2]

/-- The cap is a closed disc. -/
def capDisc : cap.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun q := ⟨!₂[q.1.1 0, q.1.1 1], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa [Fin.sum_univ_two] using cap_radiusSq_le q.2⟩
  invFun v := ⟨(!₂[v.1 0, v.1 1, 0], (v.1 0 ^ 2 + v.1 1 ^ 2 + 1) / 2), by
    have hv := v.2
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one] at hv
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hv
    exact ⟨by simp, ⟨by positivity, by linarith⟩, by simp [Revolution.capRadiusSq]; ring⟩⟩
  left_inv q := by
    obtain ⟨hz, -, he⟩ : q.1.1 2 = 0 ∧ q.1.2 ∈ Icc (0 : ℝ) 1 ∧
        q.1.1 0 ^ 2 + q.1.1 1 ^ 2 = 2 * q.1.2 - 1 := q.2
    refine Subtype.ext (Prod.ext (PiLp.ext fun j => ?_) ?_)
    · fin_cases j <;> simp [hz]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  right_inv v := Subtype.ext (PiLp.ext fun j => by fin_cases j <;> simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The angle of the tilt: none at the ends, a right angle at time `3/4`. -/
def tiltAngle (t : ℝ) : ℝ := 8 * Real.pi / 3 * (t * (1 - t))

/-- Space-time with each slice turned about the first axis by the tilt of its time. -/
def tilt : SpaceTime ≃ SpaceTime where
  toFun q := (!₂[q.1 0, Real.cos (tiltAngle q.2) * q.1 1 - Real.sin (tiltAngle q.2) * q.1 2,
    Real.sin (tiltAngle q.2) * q.1 1 + Real.cos (tiltAngle q.2) * q.1 2], q.2)
  invFun q := (!₂[q.1 0, Real.cos (tiltAngle q.2) * q.1 1 + Real.sin (tiltAngle q.2) * q.1 2,
    -(Real.sin (tiltAngle q.2) * q.1 1) + Real.cos (tiltAngle q.2) * q.1 2], q.2)
  left_inv q := by
    refine Prod.ext (PiLp.ext fun j => ?_) rfl
    have h := Real.cos_sq_add_sin_sq (tiltAngle q.2)
    fin_cases j <;> simp
    · linear_combination q.1 1 * h
    · linear_combination q.1 2 * h
  right_inv q := by
    refine Prod.ext (PiLp.ext fun j => ?_) rfl
    have h := Real.cos_sq_add_sin_sq (tiltAngle q.2)
    fin_cases j <;> simp
    · linear_combination q.1 1 * h
    · linear_combination q.1 2 * h

theorem contDiff_tilt : ContDiff ℝ ∞ tilt :=
  ContDiff.prodMk (contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [tiltAngle] <;> fun_prop) contDiff_snd

theorem contDiff_tilt_symm : ContDiff ℝ ∞ tilt.symm :=
  ContDiff.prodMk (contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [tiltAngle] <;> fun_prop) contDiff_snd

/-- The cap turned by the tilt. -/
def tiltedCap : LinkCobordism (unlink 0) (unlink 1) :=
  cap.map tilt contDiff_tilt contDiff_tilt_symm
    (fun x => ⟨Prod.ext (PiLp.ext fun j => by fin_cases j <;> simp [tilt, tiltAngle]) rfl,
      Prod.ext (PiLp.ext fun j => by fin_cases j <;> simp [tilt, tiltAngle]) rfl⟩)
    fun _ => Iff.rfl

/-- The tilted cap is a closed disc too. -/
def tiltedCapDisc :
    tiltedCap.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  let e : SpaceTime ≃ₜ SpaceTime :=
    ⟨tilt, contDiff_tilt.continuous, contDiff_tilt_symm.continuous⟩
  (e.image cap.carrier).symm.trans capDisc

/-- The tilted cap stays within the unit distance of the axis. -/
theorem tiltedCap_radiusSq_le {q : SpaceTime} (hq : q ∈ tiltedCap.carrier) :
    q.1 0 ^ 2 + q.1 1 ^ 2 ≤ 1 := by
  obtain ⟨p, hp, rfl⟩ := hq
  have h := cap_radiusSq_le hp
  have hz : p.1 2 = 0 := hp.1
  simp [tilt, hz]
  nlinarith [Real.cos_sq_le_one (tiltAngle p.2), sq_nonneg (p.1 1)]

/-- Two points of the tilted cap lie over one point of the plane at the same time. -/
theorem tiltedCap_not_injective :
    ∃ q ∈ tiltedCap.carrier, ∃ q' ∈ tiltedCap.carrier, q ≠ q' ∧
      q.1 0 = q'.1 0 ∧ q.1 1 = q'.1 1 ∧ q.2 = q'.2 := by
  have hr : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hm : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ((!₂[0, ε * Real.sqrt (1 / 2), 0], 3 / 4) : SpaceTime) ∈ cap.carrier := fun ε hε => by
    refine ⟨by simp, by norm_num, ?_⟩
    rcases hε with rfl | rfl <;> simp [Revolution.capRadiusSq] <;> norm_num
  have ha : tiltAngle (3 / 4) = Real.pi / 2 := by simp [tiltAngle]; ring
  refine ⟨_, ⟨_, hm 1 (Or.inl rfl), rfl⟩, _, ⟨_, hm (-1) (Or.inr rfl), rfl⟩, ?_⟩
  refine ⟨fun e => ?_, ?_⟩
  · have h := congrArg (fun q : SpaceTime => q.1 1) (tilt.injective e)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, neg_mul] at h
    linarith [Real.sqrt_pos.2 (one_half_pos (α := ℝ))]
  · simp [tilt, ha]

end Canon.LinkCobordism
