/-
The value of an isotopy invariant on a singular curve in split position: a double point whose two
lobes lie on the two sides of a plane.
-/
import Canon.Lemmas.Vassiliev.BlowDown
import Canon.Lemmas.Vassiliev.SingularValue
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.Analysis.PlaneRotation

/-!
# Singular curves in split position

A singular curve is in split position at its `j₀`-th double point if it crosses the plane through
this double point orthogonal to some direction `e` only at the double point, in the direction of
`e` on one branch and against it on the other: the two lobes into which the double point cuts
the curve lie on the two sides of the plane.  The main result,
`Vassiliev.singVal_eq_zero_of_split`, says that every isotopy invariant vanishes on such a curve.

After a rotation and a translation the plane is the plane of height `0` and the double point is
the origin.  The curve `κ` is then the blow-down with parameter `0` of its blow-up
`(κ₀ / κ₂, κ₁ / κ₂, κ₂)`, which is a singular curve with the other double points.  A positive
unfolding of the blow-up that does not change the sign of the height is blown down to a positive
unfolding of `κ`, and the alternating sum over the corners of a blown-down family vanishes
(`Vassiliev.cornerSum_blowDownFamily`).

## Main definitions and results

* `Vassiliev.blowUp κ`: the blow-up of a curve.
* `Vassiliev.isSingCurve_blowUp`: the blow-up of a singular curve in normalized split position
  is a singular curve with one double point less.
* `Vassiliev.heightPush`: a push-off at the double points that keeps the sign of the height.
* `Vassiliev.singVal_eq_zero_of_height`: the normalized form of the main result.
* `Vassiliev.singVal_isometry_add`: rotations and translations do not change the value of an
  isotopy invariant on a singular curve.
* `Vassiliev.singVal_eq_zero_of_split`: isotopy invariants vanish on singular curves in split
  position.
-/

open scoped ContDiff

namespace Vassiliev

/-- The blow-up of a curve `κ` in `ℝ³`: the curve `(κ₀ / κ₂, κ₁ / κ₂, κ₂)`, continued by the
quotients of the derivatives at the parameters where the height `κ₂` vanishes.  The blow-down
with parameter `0` carries it back to `κ` when `κ` meets the plane of height `0` only at the
origin. -/
noncomputable def blowUp (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[SmoothDivision.quotient (fun s => κ s 0) (fun s => κ s 2) t,
    SmoothDivision.quotient (fun s => κ s 1) (fun s => κ s 2) t, κ t 2]

/-- The blow-up has the same height as the curve. -/
theorem blowUp_apply_two (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : blowUp κ t 2 = κ t 2 := rfl

/-- The blow-down with parameter `0` of the blow-up of a curve that meets the plane of height
`0` only at the origin is the curve. -/
theorem blowDown_blowUp {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : ∀ t, κ t 2 = 0 → κ t = 0)
    (t : ℝ) : blowDown 0 (blowUp κ t) = κ t := by
  have h0 : ∀ s, (fun s => κ s 2) s = 0 → (fun s => κ s 0) s = 0 := fun s hs => by
    simp only [h s hs, PiLp.zero_apply]
  have h1 : ∀ s, (fun s => κ s 2) s = 0 → (fun s => κ s 1) s = 0 := fun s hs => by
    simp only [h s hs, PiLp.zero_apply]
  apply ext_three
  · rw [blowDown_apply_zero, zero_mul, sub_zero]
    exact SmoothDivision.mul_quotient h0 t
  · rw [blowDown_apply_one, zero_mul, add_zero]
    exact SmoothDivision.mul_quotient h1 t
  · rfl

/-- The blow-up at a parameter of nonzero height. -/
theorem blowUp_of_ne {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : κ t 2 ≠ 0) :
    blowUp κ t = !₂[κ t 0 / κ t 2, κ t 1 / κ t 2, κ t 2] := by
  unfold blowUp
  rw [SmoothDivision.quotient_of_ne (f := fun s => κ s 0) (g := fun s => κ s 2) h,
    SmoothDivision.quotient_of_ne (f := fun s => κ s 1) (g := fun s => κ s 2) h]

/-- The blow-up at a parameter of height `0`. -/
theorem blowUp_of_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hκ : DifferentiableAt ℝ κ t)
    (h : κ t 2 = 0) :
    blowUp κ t = !₂[deriv κ t 0 / deriv κ t 2, deriv κ t 1 / deriv κ t 2, 0] := by
  unfold blowUp
  rw [SmoothDivision.quotient_of_eq (f := fun s => κ s 0) (g := fun s => κ s 2) h,
    SmoothDivision.quotient_of_eq (f := fun s => κ s 1) (g := fun s => κ s 2) h,
    deriv_euclidean_apply hκ 0, deriv_euclidean_apply hκ 1, deriv_euclidean_apply hκ 2, h]

/-- The blow-up of a closed curve is a closed curve. -/
theorem blowUp_periodic {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ t, κ (t + 2 * Real.pi) = κ t) (t : ℝ) :
    blowUp κ (t + 2 * Real.pi) = blowUp κ t := by
  have hd : ∀ i : Fin 3, deriv (fun s => κ s i) (t + 2 * Real.pi) = deriv (fun s => κ s i) t :=
    fun i => (samePt_add_two_pi t).deriv_eq fun s => by simp only [hper]
  unfold blowUp SmoothDivision.quotient
  simp only [hd, hper]

/-- The blow-up of a smooth curve that meets the plane of height `0` only at the origin, and
transversally, is smooth. -/
theorem contDiff_blowUp {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ)
    (h : ∀ t, κ t 2 = 0 → κ t = 0 ∧ deriv κ t 2 ≠ 0) : ContDiff ℝ ∞ (blowUp κ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun s => κ s i := fun i => contDiff_euclidean.1 hκ i
  have hq : ∀ i : Fin 3, ∀ s, (fun s => κ s 2) s = 0 →
      (fun s => κ s i) s = 0 ∧ deriv (fun s => κ s 2) s ≠ 0 := fun i s hs => by
    refine ⟨by simp only [(h s hs).1, PiLp.zero_apply], ?_⟩
    rw [← deriv_euclidean_apply (hκ.differentiable (by simp) s) 2]
    exact (h s hs).2
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact SmoothDivision.contDiff_quotient (hc 0) (hc 2) (hq 0)
  · exact SmoothDivision.contDiff_quotient (hc 1) (hc 2) (hq 1)
  · exact hc 2

/-- The velocity of a curve that meets the plane of height `0` only at the origin, in terms of
its blow-up. -/
theorem deriv_eq_blowDownDeriv_blowUp {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, κ t 2 = 0 → κ t = 0) {t : ℝ} (hL : DifferentiableAt ℝ (blowUp κ) t) :
    deriv κ t = blowDownDeriv 0 (blowUp κ t) (deriv (blowUp κ) t) := by
  have h1 := hasDerivAt_blowDown_comp 0 hL.hasDerivAt
  have h2 : (fun s => blowDown 0 (blowUp κ s)) = κ := funext (blowDown_blowUp h)
  rw [h2] at h1
  exact h1.deriv

/-- The blow-up of a singular curve whose `j₀`-th double point is the origin, and which crosses
the plane of height `0` only there, upwards on one branch and downwards on the other, is a
singular curve with the other double points: the two branches through the origin are blown up
to different points. -/
theorem isSingCurve_blowUp {m : ℕ} {j₀ : Fin (m + 1)} {a b : Fin (m + 1) → ℝ}
    (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : IsSingCurve κ a b)
    (h0 : κ (a j₀) = 0) (hz : ∀ t, κ t 2 = 0 ↔ SamePt t (a j₀) ∨ SamePt t (b j₀))
    (hd : deriv κ (a j₀) 2 * deriv κ (b j₀) 2 < 0) :
    IsSingCurve (blowUp κ) (j₀.removeNth a) (j₀.removeNth b) := by
  have hper := hκ.periodic
  have hb0 : κ (b j₀) = 0 := (hκ.apply_eq j₀).symm.trans h0
  have hda : deriv κ (a j₀) 2 ≠ 0 := (mul_ne_zero_iff.1 hd.ne).1
  have hdb : deriv κ (b j₀) 2 ≠ 0 := (mul_ne_zero_iff.1 hd.ne).2
  have hzero : ∀ t, κ t 2 = 0 → κ t = 0 := fun t ht => by
    rcases (hz t).1 ht with h | h
    · rw [h.apply_eq hper, h0]
    · rw [h.apply_eq hper, hb0]
  have hdz : ∀ t, κ t 2 = 0 → deriv κ t 2 ≠ 0 := fun t ht => by
    rcases (hz t).1 ht with h | h
    · rw [h.deriv_eq hper]
      exact hda
    · rw [h.deriv_eq hper]
      exact hdb
  have hdiff : ∀ t, DifferentiableAt ℝ κ t := fun t => hκ.1.differentiable (by simp) t
  have hsm : ContDiff ℝ ∞ (blowUp κ) := contDiff_blowUp hκ.1 fun t ht => ⟨hzero t ht, hdz t ht⟩
  have hLper := blowUp_periodic hper
  have hLdiff : ∀ t, DifferentiableAt ℝ (blowUp κ) t := fun t => hsm.differentiable (by simp) t
  have hne : blowUp κ (a j₀) ≠ blowUp κ (b j₀) := by
    intro heq
    rw [blowUp_of_eq (hdiff _) ((hz _).2 (Or.inl (SamePt.refl _))),
      blowUp_of_eq (hdiff _) ((hz _).2 (Or.inr (SamePt.refl _)))] at heq
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    rw [div_eq_div_iff hda hdb] at e0 e1
    have h3 := (LinearIndependent.pair_iff.1 (hκ.2.2.2 j₀)) (deriv κ (b j₀) 2)
      (-deriv κ (a j₀) 2) (by
        apply ext_three
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          linarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          linarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          ring)
    exact hdb h3.1
  have hane : ∀ l, κ (a (j₀.succAbove l)) 2 ≠ 0 := fun l h => by
    rcases (hz _).1 h with h | h
    · exact Fin.succAbove_ne j₀ l (hab.1 _ _ h)
    · exact hab.2.2 _ _ h
  have hchord : ∀ l, blowUp κ (a (j₀.succAbove l)) = blowUp κ (b (j₀.succAbove l)) := fun l => by
    have hbne : κ (b (j₀.succAbove l)) 2 ≠ 0 := by
      rw [← hκ.apply_eq]
      exact hane l
    rw [blowUp_of_ne (hane l), blowUp_of_ne hbne, hκ.apply_eq]
  refine ⟨hsm, fun t h => hκ.2.1 t ?_, fun s t => ⟨fun hst => ?_, ?_⟩, fun l => ?_⟩
  · rw [deriv_eq_blowDownDeriv_blowUp hzero (hLdiff t), h, blowDownDeriv_zero_right]
  · have h1 := congrArg (blowDown 0) hst
    rw [blowDown_blowUp hzero, blowDown_blowUp hzero] at h1
    rcases (hκ.2.2.1 s t).1 h1 with h | ⟨j, h⟩
    · exact Or.inl h
    · rcases Fin.eq_self_or_eq_succAbove j₀ j with hj | ⟨l, hj⟩
      · rw [hj] at h
        exfalso
        rcases h with h | h
        · rw [h.1.apply_eq hLper, h.2.apply_eq hLper] at hst
          exact hne hst
        · rw [h.1.apply_eq hLper, h.2.apply_eq hLper] at hst
          exact hne hst.symm
      · rw [hj] at h
        exact Or.inr ⟨l, h⟩
  · rintro (h | ⟨l, h | h⟩)
    · exact h.apply_eq hLper
    · rw [h.1.apply_eq hLper, h.2.apply_eq hLper]
      exact hchord l
    · rw [h.1.apply_eq hLper, h.2.apply_eq hLper]
      exact (hchord l).symm
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    refine LinearIndependent.pair_iff.1 (hκ.2.2.2 (j₀.succAbove l)) s t ?_
    rw [deriv_eq_blowDownDeriv_blowUp hzero (hLdiff _),
      deriv_eq_blowDownDeriv_blowUp hzero (hLdiff (b (j₀.succAbove l))), ← hchord l,
      ← blowDownDeriv_smul_add_smul]
    have hst' : s • deriv (blowUp κ) (a (j₀.succAbove l)) +
        t • deriv (blowUp κ) (b (j₀.succAbove l)) = 0 := hst
    rw [hst', blowDownDeriv_zero_right]

/-- The push-off of the curve `L` at its double points that keeps the sign of the height:
horizontally the point of parameter `t` is moved by the sum of `u l * β l t` times the horizontal
part of the cross product of the two velocities at the `l`-th double point, and its height is
multiplied by the exponential of the sum of `u l * β l t` times the height of that cross product
divided by the height of the double point. -/
noncomputable def heightPush {m : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin m → ℝ)
    (β : Fin m → ℝ → ℝ) (u : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[L t 0 + ∑ l, u l * β l t * cross (deriv L (a l)) (deriv L (b l)) 0,
    L t 1 + ∑ l, u l * β l t * cross (deriv L (a l)) (deriv L (b l)) 1,
    L t 2 * Real.exp (∑ l, u l * β l t * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2))]

/-- The height-preserving push-off is jointly smooth. -/
theorem contDiff_heightPush {m : ℕ} {L : ℝ → EuclideanSpace ℝ (Fin 3)} (hL : ContDiff ℝ ∞ L)
    (a b : Fin m → ℝ) {β : Fin m → ℝ → ℝ} (hβ : ∀ l, ContDiff ℝ ∞ (β l)) :
    ContDiff ℝ ∞ fun p : (Fin m → ℝ) × ℝ => heightPush L a b β p.1 p.2 := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : (Fin m → ℝ) × ℝ => L p.2 i := fun i =>
    (contDiff_euclidean.1 hL i).comp contDiff_snd
  have hs : ∀ c : Fin m → ℝ, ContDiff ℝ ∞ fun p : (Fin m → ℝ) × ℝ =>
      ∑ l, p.1 l * β l p.2 * c l := fun c =>
    ContDiff.sum fun l _ => (((contDiff_apply ℝ ℝ l).comp contDiff_fst).mul
      ((hβ l).comp contDiff_snd)).mul contDiff_const
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc 0).add (hs fun l => cross (deriv L (a l)) (deriv L (b l)) 0)
  · exact (hc 1).add (hs fun l => cross (deriv L (a l)) (deriv L (b l)) 1)
  · exact (hc 2).mul (Real.contDiff_exp.comp
      (hs fun l => cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2))

/-- The height-preserving push-off of a closed curve consists of closed curves. -/
theorem heightPush_periodic {m : ℕ} {L : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ t, L (t + 2 * Real.pi) = L t) (a b : Fin m → ℝ) {β : Fin m → ℝ → ℝ}
    (hβ : ∀ l t, β l (t + 2 * Real.pi) = β l t) (u : Fin m → ℝ) (t : ℝ) :
    heightPush L a b β u (t + 2 * Real.pi) = heightPush L a b β u t := by
  unfold heightPush
  simp only [hper, hβ]

/-- The height-preserving push-off at `u = 0` is the given curve. -/
theorem heightPush_zero {m : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin m → ℝ)
    (β : Fin m → ℝ → ℝ) : heightPush L a b β 0 = L := by
  funext t
  apply ext_three <;> simp [heightPush]

/-- The height of the height-preserving push-off is the height of the curve times a positive
factor. -/
theorem heightPush_apply_two {m : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin m → ℝ)
    (β : Fin m → ℝ → ℝ) (u : Fin m → ℝ) (t : ℝ) :
    heightPush L a b β u t 2 = L t 2 *
      Real.exp (∑ l, u l * β l t * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2)) :=
  rfl

/-- The height-preserving push-off at the first parameter of the `l`-th double point. -/
theorem heightPush_apply_left {m : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin m → ℝ)
    {β : Fin m → ℝ → ℝ} (h1 : ∀ l, β l (a l) = 1) (h0 : ∀ j l, l ≠ j → β j (a l) = 0)
    (u : Fin m → ℝ) (l : Fin m) :
    heightPush L a b β u (a l) =
      !₂[L (a l) 0 + u l * cross (deriv L (a l)) (deriv L (b l)) 0,
        L (a l) 1 + u l * cross (deriv L (a l)) (deriv L (b l)) 1,
        L (a l) 2 * Real.exp (u l * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2))] := by
  have hs : ∀ c : Fin m → ℝ, ∑ j, u j * β j (a l) * c j = u l * c l := fun c => by
    rw [Finset.sum_eq_single l]
    · rw [h1, mul_one]
    · intro j _ hj
      rw [h0 j l (Ne.symm hj), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  unfold heightPush
  rw [hs fun j => cross (deriv L (a j)) (deriv L (b j)) 0,
    hs fun j => cross (deriv L (a j)) (deriv L (b j)) 1,
    hs fun j => cross (deriv L (a j)) (deriv L (b j)) 2 / L (a j) 2]

/-- The height-preserving push-off does not move the points where all the bump functions
vanish. -/
theorem heightPush_apply_of_eq_zero {m : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin m → ℝ)
    {β : Fin m → ℝ → ℝ} (u : Fin m → ℝ) {t : ℝ} (h : ∀ l, β l t = 0) :
    heightPush L a b β u t = L t := by
  apply ext_three <;> simp [heightPush, h]

/-- The separation velocities of the height-preserving push-off at `u = 0` are the cross products
of the velocities of the two branches. -/
theorem sepVel_heightPush {m : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin m → ℝ)
    {β : Fin m → ℝ → ℝ} (h1 : ∀ l, β l (a l) = 1) (h0 : ∀ j l, l ≠ j → β j (a l) = 0)
    (hb : ∀ j l, β j (b l) = 0) {l : Fin m} (hne : L (a l) 2 ≠ 0) :
    sepVel (heightPush L a b β) a b 0 l = cross (deriv L (a l)) (deriv L (b l)) := by
  unfold sepVel
  have e1 : (fun s : ℝ => heightPush L a b β (Function.update 0 l s) (a l)) = fun s =>
      !₂[L (a l) 0 + s * cross (deriv L (a l)) (deriv L (b l)) 0,
        L (a l) 1 + s * cross (deriv L (a l)) (deriv L (b l)) 1,
        L (a l) 2 * Real.exp (s * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2))] := by
    funext s
    rw [heightPush_apply_left L a b h1 h0, Function.update_self]
  have e2 : (fun s : ℝ => heightPush L a b β (Function.update 0 l s) (b l)) =
      fun _ => L (b l) := by
    funext s
    exact heightPush_apply_of_eq_zero L a b _ fun j => hb j l
  have d1 : HasDerivAt (fun s : ℝ =>
      (!₂[L (a l) 0 + s * cross (deriv L (a l)) (deriv L (b l)) 0,
        L (a l) 1 + s * cross (deriv L (a l)) (deriv L (b l)) 1,
        L (a l) 2 * Real.exp (s * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2))] :
        EuclideanSpace ℝ (Fin 3)))
      (cross (deriv L (a l)) (deriv L (b l))) 0 := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · show HasDerivAt (fun s : ℝ => L (a l) 0 + s * cross (deriv L (a l)) (deriv L (b l)) 0)
        (cross (deriv L (a l)) (deriv L (b l)) 0) 0
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const
        (cross (deriv L (a l)) (deriv L (b l)) 0)).const_add (L (a l) 0)
      simp only [id, one_mul] at h
      exact h
    · show HasDerivAt (fun s : ℝ => L (a l) 1 + s * cross (deriv L (a l)) (deriv L (b l)) 1)
        (cross (deriv L (a l)) (deriv L (b l)) 1) 0
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const
        (cross (deriv L (a l)) (deriv L (b l)) 1)).const_add (L (a l) 1)
      simp only [id, one_mul] at h
      exact h
    · show HasDerivAt (fun s : ℝ => L (a l) 2 *
          Real.exp (s * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2)))
        (cross (deriv L (a l)) (deriv L (b l)) 2) 0
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const
        (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2)).exp).const_mul (L (a l) 2)
      simp only [id, one_mul, zero_mul, Real.exp_zero] at h
      rw [mul_div_cancel₀ _ hne] at h
      exact h
  rw [e1, e2, d1.deriv, deriv_const, sub_zero]

/-- The derivative of the height of the height-preserving push-off at a parameter where the
height of the curve vanishes. -/
theorem deriv_heightPush_two {m : ℕ} {L : ℝ → EuclideanSpace ℝ (Fin 3)} (hL : ContDiff ℝ ∞ L)
    (a b : Fin m → ℝ) {β : Fin m → ℝ → ℝ} (hβ : ∀ l, ContDiff ℝ ∞ (β l)) (u : Fin m → ℝ) {t : ℝ}
    (h : L t 2 = 0) :
    deriv (fun s => heightPush L a b β u s 2) t = deriv L t 2 *
      Real.exp (∑ l, u l * β l t * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2)) := by
  have hLd : DifferentiableAt ℝ L t := hL.differentiable (by simp) t
  have h2 : HasDerivAt (fun s => L s 2) (deriv L t 2) t := by
    rw [deriv_euclidean_apply hLd 2]
    exact ((contDiff_euclidean.1 hL 2).differentiable (by simp) t).hasDerivAt
  have hE : ContDiff ℝ ∞ fun s : ℝ => Real.exp
      (∑ l, u l * β l s * (cross (deriv L (a l)) (deriv L (b l)) 2 / L (a l) 2)) :=
    Real.contDiff_exp.comp (ContDiff.sum fun l _ =>
      (contDiff_const.mul (hβ l)).mul contDiff_const)
  have h3 := h2.mul (hE.differentiable (by simp) t).hasDerivAt
  rw [h, zero_mul, add_zero] at h3
  exact h3.deriv

/-- A singular curve whose double points have nonzero height has a positive unfolding by a
height-preserving push-off. -/
theorem exists_isPosUnfOn_heightPush {m : ℕ} {a b : Fin m → ℝ} (hab : IsChordParams a b)
    {L : ℝ → EuclideanSpace ℝ (Fin 3)} (hL : IsSingCurve L a b) (hne : ∀ l, L (a l) 2 ≠ 0) :
    ∃ β : Fin m → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (β l)) ∧
      ∃ δ > 0, IsPosUnfOn δ (heightPush L a b β) a b := by
  obtain ⟨β, hβ, hβper, hβ1, hβ0, hβb⟩ := hab.exists_bumps
  refine ⟨β, hβ, ?_⟩
  have hsm := contDiff_heightPush hL.1 a b hβ
  obtain ⟨δ, hδ, H⟩ := exists_isPosUnfOn_of_isCompact (P := ℝ) (T := {0}) isCompact_singleton
    (X := fun _ => heightPush L a b β) (a := a) (b := b) (hsm.comp contDiff_snd)
    (fun _ => heightPush_periodic hL.periodic a b hβper)
    (fun _ _ => by rw [heightPush_zero]; exact hL) one_pos
    (fun _ _ u _ l hl => by
      rw [heightPush_apply_left L a b hβ1 hβ0, heightPush_apply_of_eq_zero L a b u
        (fun j => hβb j l), hl, ← hL.apply_eq l]
      apply ext_three <;> simp)
    (fun _ _ l => by
      rw [heightPush_zero, sepVel_heightPush L a b hβ1 hβ0 hβb (hne l)]
      exact tripleProduct_cross_pos (hL.2.2.2 l))
  exact ⟨δ, hδ, H 0 rfl⟩

/-- **Split position, normalized.**  Let the `j₀`-th double point of a singular curve be the
origin, and let the curve cross the plane of height `0` only there, upwards on one branch and
downwards on the other.  Then every isotopy invariant vanishes on it: the curve is the blow-down
of an unfolding of its blow-up, and the two resolutions of the double point at the origin differ
by a twist. -/
theorem singVal_eq_zero_of_height {A : Type*} [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) {m : ℕ}
    {a b : Fin (m + 1) → ℝ} (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hκ : IsSingCurve κ a b) (j₀ : Fin (m + 1)) (h0 : κ (a j₀) = 0)
    (hz : ∀ t, κ t 2 = 0 ↔ SamePt t (a j₀) ∨ SamePt t (b j₀))
    (hd : deriv κ (a j₀) 2 * deriv κ (b j₀) 2 < 0) : singVal w κ a b = 0 := by
  have hL := isSingCurve_blowUp hab hκ h0 hz hd
  have hper := hκ.periodic
  have hb0 : κ (b j₀) = 0 := (hκ.apply_eq j₀).symm.trans h0
  have hzero : ∀ t, κ t 2 = 0 → κ t = 0 := fun t ht => by
    rcases (hz t).1 ht with h | h
    · rw [h.apply_eq hper, h0]
    · rw [h.apply_eq hper, hb0]
  have hab' : IsChordParams (j₀.removeNth a) (j₀.removeNth b) :=
    ⟨fun l l' h => Fin.succAbove_right_injective (hab.1 _ _ h),
      fun l l' h => Fin.succAbove_right_injective (hab.2.1 _ _ h), fun l l' => hab.2.2 _ _⟩
  have hne : ∀ l, blowUp κ (j₀.removeNth a l) 2 ≠ 0 := fun l h => by
    rcases (hz _).1 h with h | h
    · exact Fin.succAbove_ne j₀ l (hab.1 _ _ h)
    · exact hab.2.2 _ _ h
  obtain ⟨β, hβ, δ, hδ, hY⟩ := exists_isPosUnfOn_heightPush hab' hL hne
  have hza : blowUp κ (a j₀) 2 = 0 := (hz _).2 (Or.inl (SamePt.refl _))
  have hzb : blowUp κ (b j₀) 2 = 0 := (hz _).2 (Or.inr (SamePt.refl _))
  have hLdiff : ∀ t, DifferentiableAt ℝ (blowUp κ) t := fun t => hL.1.differentiable (by simp) t
  have hd2 : ∀ t, deriv (blowUp κ) t 2 = deriv κ t 2 := fun t => by
    rw [deriv_euclidean_apply (hLdiff t) 2,
      deriv_euclidean_apply (hκ.1.differentiable (by simp) t) 2]
    rfl
  have hX := isPosUnfOn_blowDownFamily hab hY
    (fun u _ t => by
      rw [heightPush_apply_two, mul_eq_zero, blowUp_apply_two, hz]
      simp [(Real.exp_pos _).ne'])
    (fun u _ => by
      rw [deriv_heightPush_two hL.1 _ _ hβ u hza, deriv_heightPush_two hL.1 _ _ hβ u hzb, hd2, hd2]
      have h1 := Real.exp_pos (∑ l, u l * β l (a j₀) * (cross (deriv (blowUp κ) (j₀.removeNth a l))
        (deriv (blowUp κ) (j₀.removeNth b l)) 2 / blowUp κ (j₀.removeNth a l) 2))
      have h2 := Real.exp_pos (∑ l, u l * β l (b j₀) * (cross (deriv (blowUp κ) (j₀.removeNth a l))
        (deriv (blowUp κ) (j₀.removeNth b l)) 2 / blowUp κ (j₀.removeNth a l) 2))
      have h3 := mul_pos (mul_pos h1 h2) (neg_pos.2 hd)
      nlinarith)
  have hX0 : blowDownFamily j₀ (heightPush (blowUp κ) (j₀.removeNth a) (j₀.removeNth b) β) 0 =
      κ := by
    funext t
    unfold blowDownFamily
    have hr : j₀.removeNth (0 : Fin (m + 1) → ℝ) = 0 := rfl
    rw [hr, heightPush_zero, Pi.zero_apply, blowDown_blowUp hzero]
  rw [← hX0, ← cornerSum_eq_singVal hw hX (half_pos hδ) (by linarith)]
  exact cornerSum_blowDownFamily hw hX (half_pos hδ) (by linarith)

/-- The velocity of the image of a curve under a linear isometry followed by a translation. -/
theorem hasDerivAt_isometry_add {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hκ : DifferentiableAt ℝ κ t)
    (F : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s => F (κ s) + c) (F (deriv κ t)) t :=
  ((F.toContinuousLinearEquiv.hasFDerivAt (x := κ t)).comp_hasDerivAt t hκ.hasDerivAt).add_const c

/-- The image of a singular curve under a linear isometry of `ℝ³` followed by a translation is a
singular curve with the same parameters of the double points. -/
theorem IsSingCurve.isometry_add {k : ℕ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) (F : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) : IsSingCurve (fun t => F (κ t) + c) a b := by
  have hdiff : ∀ t, DifferentiableAt ℝ κ t := fun t => hκ.1.differentiable (by simp) t
  have hderiv : ∀ t, deriv (fun s => F (κ s) + c) t = F (deriv κ t) := fun t =>
    (hasDerivAt_isometry_add (hdiff t) F c).deriv
  refine ⟨(F.toContinuousLinearEquiv.contDiff.comp hκ.1).add contDiff_const, fun t => ?_,
    fun s t => ?_, fun j => ?_⟩
  · rw [hderiv]
    exact fun h => hκ.2.1 t (F.map_eq_zero_iff.1 h)
  · rw [add_left_inj, F.injective.eq_iff]
    exact hκ.2.2.1 s t
  · rw [hderiv, hderiv, LinearIndependent.pair_iff]
    intro s t hst
    refine LinearIndependent.pair_iff.1 (hκ.2.2.2 j) s t (F.injective ?_)
    rw [map_add, map_smul, map_smul, hst, map_zero]

/-- The value of an isotopy invariant on a singular curve does not change when the curve is moved
by a linear isometry of `ℝ³` that is the end of a smooth path of linear isometries starting at
the identity, followed by a translation. -/
theorem singVal_isometry_add {A : Type*} [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {k : ℕ} {a b : Fin k → ℝ} (hab : IsChordParams a b)
    {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : IsSingCurve κ a b)
    {R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    (hR : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => R q.1 q.2)
    (c : EuclideanSpace ℝ (Fin 3)) :
    singVal w (fun t => R 1 (κ t) + c) a b = singVal w κ a b := by
  have h := singVal_eq_of_path hw hab (Γ := fun τ t => R τ (κ t) + τ • c)
    ((hR.comp (contDiff_fst.prodMk (hκ.1.comp contDiff_snd))).add
      (contDiff_fst.smul contDiff_const))
    (fun τ t => by simp only [hκ.periodic]) zero_le_one
    fun τ _ => hκ.isometry_add (R τ) (τ • c)
  simpa [hR0] using h.symm

/-- For every unit vector `e` of `ℝ³` there is a smooth path of linear isometries, starting at
the identity, whose end carries the height in the direction `e` to the third coordinate or to
its opposite. -/
theorem exists_isometry_height {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    ∃ (R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (σ : ℝ),
      R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      (ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => R q.1 q.2) ∧ σ ^ 2 = 1 ∧
      ∀ x, R 1 x 2 = σ * inner ℝ x e := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = x 2 := fun x => by
    rw [EuclideanSpace.inner_single_right]
    simp
  by_cases hpN : e = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  · refine ⟨fun _ => LinearIsometryEquiv.refl ℝ _, -1, rfl, contDiff_snd, by norm_num, fun x => ?_⟩
    rw [hpN, inner_neg_right, hx]
    simp
  · obtain ⟨R, hR0, hR1, hR, -, -⟩ := InnerProductGeometry.exists_rotation_path
      (N := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (p := e) (by simp) he hpN
    refine ⟨R, 1, hR0, hR, by norm_num, fun x => ?_⟩
    rw [one_mul, ← hx, ← hR1, LinearIsometryEquiv.inner_map_map]

/-- **Split position.**  Let a singular curve cross the plane through its `j₀`-th double point
orthogonal to the unit vector `e` only at this double point, in the direction of `e` on the
first branch and against it on the second.  Then every isotopy invariant vanishes on it. -/
theorem singVal_eq_zero_of_split {k : ℕ} {A : Type*} [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ}
    (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : IsSingCurve κ a b)
    (j₀ : Fin k) {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (hz : ∀ t, inner ℝ (κ t - κ (a j₀)) e = 0 ↔ SamePt t (a j₀) ∨ SamePt t (b j₀))
    (hda : 0 < inner ℝ (deriv κ (a j₀)) e) (hdb : inner ℝ (deriv κ (b j₀)) e < 0) :
    singVal w κ a b = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := j₀.pos; omega⟩
  obtain ⟨R, σ, hR0, hR, hσ, hR1⟩ := exists_isometry_height he
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  rw [← singVal_isometry_add hw hab hκ hR0 hR (-R 1 (κ (a j₀)))]
  have hκ' := hκ.isometry_add (R 1) (-R 1 (κ (a j₀)))
  have hval : ∀ t, (R 1 (κ t) + -R 1 (κ (a j₀))) 2 = σ * inner ℝ (κ t - κ (a j₀)) e := fun t => by
    rw [← hR1, map_sub, sub_eq_add_neg]
  have hderiv : ∀ t, deriv (fun s => R 1 (κ s) + -R 1 (κ (a j₀))) t 2 =
      σ * inner ℝ (deriv κ t) e := fun t => by
    rw [(hasDerivAt_isometry_add (hκ.1.differentiable (by simp) t) (R 1) _).deriv, hR1]
  refine singVal_eq_zero_of_height hw hab hκ' j₀ (by simp) (fun t => ?_) ?_
  · rw [hval, mul_eq_zero, hz]
    simp [hσ0]
  · rw [hderiv, hderiv]
    have h1 := mul_pos hda (neg_pos.2 hdb)
    nlinarith

end Vassiliev
