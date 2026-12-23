/-
Changes of frame at a corner, with given values on the two edges.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.MonomialMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.EndMove

/-!
# The frame at a corner turned along its edges

Two paths of real maps are the edges of a change of frame at a corner, if their ends fit the angles.
Its sign does not change when the first coordinate is turned a whole number of times at both ends.

## Main definitions

* `RefinedNotions.SignedNaturality.IsCornerMove`: a change of frame at a corner with given edges.

## Main results

* `RefinedNotions.SignedNaturality.IsEndMove.sign_turn`: the sign of a turned change.
* `RefinedNotions.SignedNaturality.exists_isCornerMove`: existence.
-/

open Set HeegaardFloer SingularInstanton FarFloer.Signs FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {a b c c' φ φ' : Fin d → ℝ}
  {E L M S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {m q : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {R s : ℝ} {p : ℝ × ℝ}

/-- Diagonal potentials add. -/
theorem diagI_add_eq (a b : Fin d → ℝ) : diagI (a + b) = diagI a + diagI b := by
  ext v k
  simp [diagI, add_mul]

/-- Diagonal potentials commute with the rotations. -/
theorem diagI_mul_endRotation (a φ : Fin d → ℝ) (s : ℝ) :
    diagI a * TR.endRotation φ s = TR.endRotation φ s * diagI a := by
  ext v k
  simp [diagI]
  ring

/-- **Frames between rotations** solve the equation for the ends with the speeds added. -/
theorem derivWithin_rotations (φ φ' : Fin d → ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : DifferentiableWithinAt ℝ q (Icc 0 1) s)
    (h : derivWithin q (Icc 0 1) s + diagI a * q s = q s * diagI b) :
    derivWithin (fun s => TR.endRotation (-φ) s * (q s * TR.endRotation φ' s)) (Icc 0 1) s +
        diagI (a + φ) * (TR.endRotation (-φ) s * (q s * TR.endRotation φ' s)) =
      TR.endRotation (-φ) s * (q s * TR.endRotation φ' s) * diagI (b + φ') := by
  have hd : ∀ φ : Fin d → ℝ, DifferentiableWithinAt ℝ (TR.endRotation φ) (Icc 0 1) s := fun φ =>
    ((TR.contDiff_endRotation φ (n := 1)).differentiable (by simp) s).differentiableWithinAt
  have h0 : ∀ X, diagI (-φ) * X = -(diagI φ * X) := fun X => by
    ext v k
    simp [diagI]
  rw [derivWithin_fun_mul (hd _) (hq.fun_mul (hd _)), derivWithin_fun_mul hq (hd _),
    derivWithin_endRotation _ hs, derivWithin_endRotation _ hs, eq_sub_of_add_eq h,
    mul_assoc (diagI (-φ)), h0, diagI_add_eq, diagI_add_eq]
  have c1 : ∀ (e : Fin d → ℝ) X, diagI e * (TR.endRotation (-φ) s * X) =
      TR.endRotation (-φ) s * (diagI e * X) := fun e X => by
    rw [← mul_assoc, diagI_mul_endRotation, mul_assoc]
  simp only [mul_assoc, add_mul, sub_mul, mul_add, mul_sub, c1, diagI_mul_endRotation]
  abel

/-- **Changes are made one after the other.** -/
theorem gaugedPotential_mul (hp : p ∈ strip) (hM : ContDiffOn ℝ ∞ M strip)
    (hL : ContDiffOn ℝ ∞ L strip) (hMu : IsUnit (M p)) (hLu : IsUnit (L p))
    (hMc : Commute (M p) (Gauge.mulI d)) (hLc : Commute (L p) (Gauge.mulI d)) :
    gaugedPotential (fun q => M q * L q) S p = gaugedPotential L (gaugedPotential M S) p := by
  have hi : Ring.inverse (M p * L p) = Ring.inverse (L p) * Ring.inverse (M p) := by
    obtain ⟨m, hm⟩ := hMu
    obtain ⟨l, hl⟩ := hLu
    rw [← hm, ← hl, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      mul_inv_rev, Units.val_mul]
  rw [gaugedPotential_eq (hMu.mul hLu) (hMc.mul_left hLc), gaugedPotential_eq hLu hLc,
    gaugedPotential_eq hMu hMc, dbarField_mul hp hM hL hMc, hi, mul_assoc]
  congr 1
  rw [mul_add, mul_add, ← mul_assoc _ (M p), Ring.inverse_mul_cancel _ hMu, one_mul, mul_add,
    add_mul]
  simp only [mul_assoc]
  abel

/-- A whole turn of the first coordinate, as a change of frame. -/
theorem gaugedPotential_turn (hp : p ∈ strip) (k : ℤ) :
    gaugedPotential (fun q => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) S p =
      turnPotential k S p := by
  have hi := inverse_mul_turn (d := d) isUnit_one k p.1
  rw [one_mul, Ring.inverse_one, mul_one] at hi
  have h1 : TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 *
      TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 = 1 :=
    ContinuousLinearMap.ext fun v => turn_inv k p.1 v
  have h2 : fderivWithin ℝ (fun q : ℝ × ℝ => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) strip
      p (1, 0) = TR.endRotation (shiftEnd k 0) p.1 * diagI (shiftEnd k 0) :=
    (fderivWithin_turn k hp).1
  rw [gaugedPotential_eq (isUnit_endRotation _ _) (commute_endRotation _ _), dbarField, h2,
    (fderivWithin_turn k hp).2, mul_zero, add_zero, hi, mul_add, ← mul_assoc, h1, one_mul, add_comm]
  rfl

namespace IsEndMove

variable (hE : IsEndMove E m R c c')
include hE

/-- A change of the frame at a corner, turned. -/
theorem turn (k : ℤ) : IsEndMove
    (fun p => TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 *
      (E p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1))
    (fun s => TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s *
      (m s * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s)) R (shiftEnd k c) (shiftEnd k c') := by
  have hlim : ∀ (k : ℤ) (σ : ℤˣ), EndLimit
      (fun p => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1)
      (TR.endRotation (shiftEnd k (0 : Fin d → ℝ))) σ := fun k σ =>
    EndLimit.of_fst (TR.contDiff_endRotation _).contDiffOn σ
  have h1 : ∀ s, TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s *
      TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s = 1 := fun s =>
    ContinuousLinearMap.ext fun v => turn_inv k s v
  have hs : ∀ (k : ℤ), ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) strip := fun k =>
    ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  exact
    { contDiffOn := (hs _).mul (hE.contDiffOn.mul (hs _))
      isUnit := fun p hp =>
        (isUnit_endRotation _ _).mul ((hE.isUnit p hp).mul (isUnit_endRotation _ _))
      commute := fun p hp => (commute_endRotation _ _).mul_left
        ((hE.commute p hp).mul_left (commute_endRotation _ _))
      mem_realVectors := fun p hp he v hv => by
        simp only [mul_apply_eq_comp, endRotation_shiftEnd_edge _ he]
        exact hE.mem_realVectors p hp he v hv
      left := ((hlim _ _).mul (hE.left.mul (hlim _ _))).congr_limit fun s _ => by
        beta_reduce
        rw [one_mul, h1]
      right := (hlim _ _).mul (hE.right.mul (hlim _ _))
      isUnit_left := fun _ _ => isUnit_one
      isUnit_right := fun s hs =>
        (isUnit_endRotation _ _).mul ((hE.isUnit_right s hs).mul (isUnit_endRotation _ _))
      early := fun p hp h => by
        rw [hE.early p hp h, one_mul, h1]
      late := fun p hp h => by
        rw [hE.late p hp h]
      eq := fun s hs => by
        have h := derivWithin_rotations (shiftEnd k (0 : Fin d → ℝ)) (shiftEnd k 0) hs
          ((hE.right.contDiffOn_limit s hs).differentiableWithinAt (by simp)) (hE.eq s hs)
        have e : -shiftEnd k (0 : Fin d → ℝ) = shiftEnd (-k) 0 := by
          ext i
          simp only [shiftEnd, Pi.neg_apply]
          split <;> simp
        rwa [e, ← shiftEnd_eq_add, ← shiftEnd_eq_add] at h }

/-- The potential of the turned change is the turned one. -/
theorem gaugedPotential_turn (hp : p ∈ strip) (k : ℤ) :
    gaugedPotential (fun p => TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 *
        (E p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1)) (fun _ => diagI (shiftEnd k c)) p =
      turnPotential k (gaugedPotential E fun _ => diagI c) p := by
  have hs : ∀ (k : ℤ), ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) strip := fun k =>
    ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  have e : gaugedPotential (fun p => TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1)
      (fun _ => diagI (shiftEnd k c)) p = diagI c := by
    have h1 : TR.endRotation (shiftEnd (- -k) (0 : Fin d → ℝ)) p.1 *
        TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 = 1 :=
      ContinuousLinearMap.ext fun v => turn_inv (-k) p.1 v
    rw [SignedNaturality.gaugedPotential_turn hp]
    show TR.endRotation (shiftEnd (- -k) (0 : Fin d → ℝ)) p.1 * (diagI (shiftEnd k c) *
      TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1) + diagI (shiftEnd (-k) 0) = diagI c
    rw [diagI_mul_endRotation, ← mul_assoc, h1, one_mul, ← diagI_add_eq, shiftEnd_add_turn,
      neg_add_cancel, shiftEnd_zero]
  rw [gaugedPotential_mul hp (hs _) (hE.contDiffOn.mul (hs _)) (isUnit_endRotation _ _)
    ((hE.isUnit p hp).mul (isUnit_endRotation _ _)) (commute_endRotation _ _)
    ((hE.commute p hp).mul_left (commute_endRotation _ _)),
    ← SignedNaturality.gaugedPotential_turn hp,
    ← gaugedPotential_mul hp hE.contDiffOn (hs _) (hE.isUnit p hp) (isUnit_endRotation _ _)
      (hE.commute p hp) (commute_endRotation _ _), gaugedPotential, e, gaugedPotential]

/-- **The sign of a change at a corner** is the sign of the turned change. -/
theorem sign_turn {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hs : IsSignSystem s)
    (hc : IsGeneric c) (hc' : IsGeneric c') (hR : 0 ≤ R) (k : ℤ) :
    s (shiftEnd k c) (shiftEnd k c') (gaugedPotential (fun p =>
        TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 *
          (E p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1)) fun _ => diagI (shiftEnd k c))
        (noBorder d) = s c c' (gaugedPotential E fun _ => diagI c) (noBorder d) := by
  obtain ⟨P, hP, -, hPE⟩ := hE.exists_static hR
  obtain ⟨P', hP', -, hPE'⟩ := (hE.turn k).exists_static hR
  have hk := hc.shiftEnd k
  have hk' := hc'.shiftEnd k
  have hn := hE.isModelFraming hc hPE
  have h1 := hs.turn c c' hc hc' P (noBorder d) k hP hn
  rw [eq_noBorder (b := (noBorder d).transport _ _) rfl rfl] at h1
  have h2 := hs.isModelSign _ _ hk hk'
  have hn' := (hE.turn k).isModelFraming hk hPE'
  have h3 := h2.congr hk hk' hP' (S' := turnPotential k P) (fun p hp => by
    rw [← hPE' hp, hE.gaugedPotential_turn hp, turnPotential, turnPotential, hPE hp]) hn'
  rw [(hs.isModelSign c c' hc hc').congr hc hc' hP hPE hn, ← h1, h2.congr hk hk' hP' hPE' hn', h3]

end IsEndMove

/-- A change of frame at a corner from the angles `φ` to the angles `φ'`, which follows the paths
`q` and `q'` along the edges `s = 1` and `s = 0`. -/
structure IsCornerMove (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ) (j : ℤ)
    (φ φ' : Fin d → ℝ) (q q' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  nonneg : 0 ≤ R
  isEndMove : IsEndMove E
    (fun s => TR.endRotation (-φ) s * (q' 1 * TR.endRotation (shiftEnd j φ') s)) R φ (shiftEnd j φ')
  edges : ∀ t, E (1, t) = q (Real.smoothTransition t) ∧ E (0, t) = q' (Real.smoothTransition t)

/-- **Changes at a corner with given edges.**  Two paths of real maps that start at one are the
edges of a change of frame at a corner, if their ends fit the angles. -/
theorem exists_isCornerMove {qα qγ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hα : ContDiff ℝ ∞ qα)
    (hγ : ContDiff ℝ ∞ qγ) (hα' : ∀ t, IsRealMap (qα t)) (hγ' : ∀ t, IsRealMap (qγ t))
    (hα0 : qα 0 = 1) (hγ0 : qγ 0 = 1)
    (hrot : TR.endRotation φ 1 * qα 1 = qγ 1 * TR.endRotation φ' 1) :
    ∃ E R j, IsCornerMove E R j φ φ' qα qγ := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.2 :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  have hθ0 : ∀ t ≤ -(1 : ℝ), Real.smoothTransition t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ1 : ∀ t, 1 ≤ t → Real.smoothTransition t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ht
  have hinv : ∀ s, TR.endRotation (-φ) s * TR.endRotation φ s = 1 := fun s => by
    rw [← endRotation_add, neg_add_cancel]
    ext
    simp
  have hstat : ∀ {q : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      EndLimit (fun p => q (Real.smoothTransition p.2)) (fun _ => q 0) (-1) ∧
        EndLimit (fun p => q (Real.smoothTransition p.2)) (fun _ => q 1) 1 := fun {q} =>
    ⟨(EndLimit.const (q 0) (-1)).congr (T₀ := 1) fun p _ h => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
      rw [hθ0 p.2 (by linarith)], (EndLimit.const (q 1) 1).congr (T₀ := 1) fun p _ h => by
      simp only [Units.val_one, Int.cast_one, one_mul] at h
      rw [hθ1 p.2 h]⟩
  have hα1 := hstat (q := qα)
  have hγ1 := hstat (q := qγ)
  rw [hα0] at hα1
  rw [hγ0] at hγ1
  obtain ⟨j, W, hW, hWu, hWe, hWl, hWr, hWs⟩ := exists_fill (d := d)
    (a := fun p => qγ (Real.smoothTransition p.2))
    (b := fun p => TR.endRotation φ 1 * qα (Real.smoothTransition p.2)) (θm := φ) (θp := φ')
    (hγ.comp hθ) (contDiff_const.mul (hα.comp hθ)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨(hγ' _).isUnit, (hγ' _).commute⟩) (fun _ =>
      ⟨(isUnit_endRotation _ _).mul (hα' _).isUnit,
        (commute_endRotation _ _).mul_left (hα' _).commute⟩) hγ1.1
    ((EndLimit.const _ _).mul hα1.1) hγ1.2 ((EndLimit.const _ _).mul hα1.2) isUnit_one
    (hγ' 1).isUnit (by rw [one_mul, mul_one]) hrot
  obtain ⟨R, hR⟩ := hWs 1 fun t => ⟨fun ht => by simp [hθ0 t ht, hα0, hγ0], fun ht => by
    simp [hθ1 t ht]⟩
  have hlim : ∀ σ, EndLimit (fun p => TR.endRotation (-φ) p.1) (TR.endRotation (-φ)) σ :=
    EndLimit.of_fst (TR.contDiff_endRotation _).contDiffOn
  have h1 : ∀ t, TR.endRotation (-φ) 1 * W (1, t) = qα (Real.smoothTransition t) := fun t => by
    rw [(hWe t).2, ← mul_assoc, hinv, one_mul]
  have h0 : ∀ t, TR.endRotation (-φ) 0 * W (0, t) = qγ (Real.smoothTransition t) := fun t => by
    rw [(hWe t).1, TR.endRotation_zero, one_mul]
  refine ⟨fun p => TR.endRotation (-φ) p.1 * W p, max R 0, j, le_max_right _ _, ?_,
    fun t => ⟨h1 t, h0 t⟩⟩
  exact
    { contDiffOn := ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn.mul hW
      isUnit := fun p hp => (isUnit_endRotation _ _).mul (hWu p hp).1
      commute := fun p hp => (commute_endRotation _ _).mul_left (hWu p hp).2
      mem_realVectors := by
        rintro ⟨s, t⟩ - (rfl | rfl) v hv
        · simp only [h0]
          exact (hγ' _).mem_realVectors v hv
        · simp only [h1]
          exact (hα' _).mem_realVectors v hv
      left := ((hlim _).mul hWl).congr_limit fun s _ => by
        beta_reduce
        rw [one_mul, hinv]
      right := (hlim _).mul hWr
      isUnit_left := fun _ _ => isUnit_one
      isUnit_right := fun s _ =>
        (isUnit_endRotation _ _).mul ((hγ' 1).isUnit.mul (isUnit_endRotation _ _))
      early := fun p _ h => by
        rw [show p = (p.1, p.2) from rfl, (hR p.1 p.2).1 (by linarith [le_max_left R 0]), one_mul,
          hinv]
      late := fun p _ h => by
        rw [show p = (p.1, p.2) from rfl, (hR p.1 p.2).2 (by linarith [le_max_left R 0])]
      eq := fun s hs => by
        have hz : diagI (0 : Fin d → ℝ) = 0 := by
          ext
          simp [diagI]
        have h := derivWithin_rotations (q := fun _ => qγ 1) (a := 0) (b := 0) φ (shiftEnd j φ') hs
          (differentiableWithinAt_const _) (by simp [hz])
        rwa [zero_add, zero_add] at h }

end RefinedNotions.SignedNaturality

end
