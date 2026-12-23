import Canon.Other.Proofs.Knot.Diagram.Components
import Canon.Other.Proofs.KnotPolynomial.MelvinMorton
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.ConstantTerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Knot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Minors
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.DoubleSeries
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.MacMahon
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Planar

/-!
# The transfer matrix of a knot diagram and the Alexander polynomial

The transfer matrix passes weight from each visit to the ones that follow at its crossing. Cut at
one edge and conjugated by the powers of `u` given by the winding numbers beside the edges, it
becomes the colouring matrix at `t = u²`, so its determinant is a Conway polynomial up to a power
of `u²`. At `u = exp (x / 2)` the power is fixed by the linear term.
-/

noncomputable section

open scoped LaurentPolynomial PowerSeries

namespace Canon.MelvinMorton

open SkeinState LaurentPolynomial KnotPolynomial

variable (D : LinkDiagram) {R : Type*} [CommRing R] (u : Rˣ)

/-- The transfer matrix at `g = u ^ (-ε)`, `ε` the sign of the crossing: the upper visit passes
`g` to the next one, the lower visit `g` to the next one and `1 - g²` to the one after the upper
visit. -/
def transferMatrix : Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) R :=
  crossingMatrix D.nextVisit (fun c => ↑(u ^ (-D.sign c))) (fun c => ↑(u ^ (-D.sign c)))
    fun c => 1 - (↑(u ^ (-D.sign c)) : R) ^ 2

/-- From visits marked by the upper strand to visits marked by the slots. -/
def visitFlip : Equiv.Perm (Fin D.numCrossings × Bool) :=
  Function.Involutive.toPerm (fun v => (v.1, xor v.2 (D.isPositive v.1)))
    fun ⟨_, b⟩ => by simp

/-- The flip exchanges the two visits of a crossing exactly when it is positive. -/
lemma visitFlip_apply (c : Fin D.numCrossings) (b : Bool) :
    visitFlip D (c, b) = (c, xor b (D.isPositive c)) := rfl

/-- The two successor maps of a diagram agree. -/
theorem visitPerm_visitFlip (v : Fin D.numCrossings × Bool) :
    D.visitPerm (visitFlip D v) = visitFlip D (D.nextVisit v) := by
  obtain ⟨c, b⟩ := v
  have h : D.visitOut (visitFlip D (c, b)) = (c, D.outSlot c b) := by
    simp [LinkDiagram.visitOut, visitFlip_apply]
  show D.slotVisit (D.edge (D.visitOut _)) = _
  rw [h]
  show _ = visitFlip D (D.visitOfSlot (D.edge (c, D.outSlot c b)))
  generalize D.edge (c, D.outSlot c b) = x
  obtain ⟨d, s⟩ := x
  fin_cases s <;> simp [LinkDiagram.slotVisit, LinkDiagram.visitOfSlot, visitFlip_apply]

variable {D}

/-- The cut transfer determinant is the cut colouring determinant at `t = u²`. -/
theorem det_one_sub_transferMatrix (hD : D.IsPlanar) (hk : D.IsKnotDiagram)
    (v₀ : Fin D.numCrossings × Bool) :
    (1 - (transferMatrix D u).updateCol v₀ 0).det =
      (cutMatrix (u ^ 2) (visitFlip D v₀) D.visitPerm Finset.univ D.upperVisit).det := by
  obtain ⟨h₁, -⟩ := LinkDiagram.numCycles_visitPerm_eq_one hk v₀
  obtain ⟨L, -, hL⟩ := (D.isFlat_visitPerm hD).exists_winding h₁
  let p : Fin D.numCrossings × Bool → R := fun v => ↑(u ^ L (visitFlip D v))
  let q : Fin D.numCrossings × Bool → R := fun v => ↑(u ^ (-L (visitFlip D v)))
  have hpq : ∀ v, p v * q v = 1 := fun v => by
    simp only [p, q, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  -- the winding numbers at a crossing
  have hupper : ∀ c, L (visitFlip D (D.nextVisit (c, true))) = L (visitFlip D (c, false)) ∧
      L (visitFlip D (c, true)) = L (visitFlip D (c, false)) + D.sign c ∧
      L (visitFlip D (D.nextVisit (c, false))) = L (visitFlip D (c, false)) + D.sign c := by
    intro c
    obtain ⟨e₁, e₂, e₃⟩ := hL c (Finset.mem_univ c)
    rw [← visitPerm_visitFlip, ← visitPerm_visitFlip, visitFlip_apply, visitFlip_apply]
    cases h : D.isPositive c <;> simp [LinkDiagram.sign, h] <;> omega
  have hM : (cutMatrix (u ^ 2) (visitFlip D v₀) D.visitPerm Finset.univ D.upperVisit).submatrix
      (visitFlip D) (visitFlip D) =
        Matrix.diagonal p * (1 - (transferMatrix D u).updateCol v₀ 0) * Matrix.diagonal q := by
    ext v w
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, cutMatrix_row,
      Pi.sub_apply, Matrix.sub_apply, mul_sub, sub_mul]
    congr 1
    · rcases eq_or_ne v w with rfl | hvw
      · simp [hpq]
      · simp [hvw, hvw.symm]
    rcases eq_or_ne w v₀ with rfl | hw
    · simp
    rw [Function.update_of_ne (by simpa using hw), Matrix.updateCol_ne hw]
    obtain ⟨c, b⟩ := v
    obtain ⟨e₁, e₂, e₃⟩ := hupper c
    have hsign : crossingSign D.upperVisit c = D.sign c := by
      cases h : D.isPositive c <;> simp [crossingSign, LinkDiagram.upperVisit, LinkDiagram.sign, h]
    have hup : (c, !(visitFlip D (c, false)).2) = visitFlip D (c, true) := by simp [visitFlip_apply]
    cases b
    · have hlow : ¬(visitFlip D (c, false)).2 = D.upperVisit c := by
        simp [visitFlip_apply, LinkDiagram.upperVisit]
      rw [colourMix, if_pos ⟨Finset.mem_univ _, hlow⟩]
      simp only [show (visitFlip D (c, false)).1 = c from rfl]
      rw [hup, hsign, visitPerm_visitFlip, visitPerm_visitFlip]
      simp only [transferMatrix, crossingMatrix, Matrix.of_apply, Bool.false_eq_true, if_false,
        Pi.add_apply, Pi.smul_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      have hne : D.nextVisit (c, false) ≠ D.nextVisit (c, true) := by simp
      by_cases ha : w = D.nextVisit (c, false)
      · subst ha
        simp only [if_true, if_neg hne, add_zero, p, q, e₃, ← Units.val_mul, ← zpow_add, sq]
        congr 1
        rw [← sq, ← zpow_natCast, ← zpow_mul]
        congr 1
        push_cast
        ring
      by_cases hb : w = D.nextVisit (c, true)
      · subst hb
        simp only [if_true, if_neg hne.symm, zero_add, p, q, e₁, mul_assoc]
        rw [mul_comm (1 - _) _, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
          zpow_zero, Units.val_one, one_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        congr 3
        push_cast
        ring
      simp [ha, hb]
    · have hupv : (visitFlip D (c, true)).2 = D.upperVisit c := by
        simp [visitFlip_apply, LinkDiagram.upperVisit]
      rw [colourMix, if_neg (fun h => h.2 hupv), visitPerm_visitFlip]
      simp only [transferMatrix, crossingMatrix, Matrix.of_apply, if_true, Pi.single_apply,
        Equiv.apply_eq_iff_eq, mul_ite, mul_zero]
      by_cases ha : w = D.nextVisit (c, true)
      · subst ha
        simp only [if_true, p, q, e₁, e₂, ← Units.val_mul, ← zpow_add]
        rw [← Units.val_one, ← zpow_zero u]
        congr 2
        ring
      simp [ha]
  symm
  rw [← Matrix.det_submatrix_equiv_self (visitFlip D), hM, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, mul_comm (∏ v, p v), mul_assoc,
    ← Finset.prod_mul_distrib]
  simp [hpq]

/-- Replacing `T` by its inverse changes the sign of `h`. -/
theorem expSubst_invert (c : ℚ) (p : ℤ[T;T⁻¹]) :
    expSubst c (invert p) = PowerSeries.rescale (-1) (expSubst c p) := by
  rw [rescale_expSubst]
  simpa using expSubst_comp_eq invert.toRingHom (-1) (by simp) c p

/-- At `T = exp (x / 2)` the variable `T - T⁻¹` becomes `exp (x / 2) - exp (-x / 2)`. -/
theorem expSubst_conwayToAlexander (p : Polynomial ℤ) :
    expSubst (1 / 2) (conwayToAlexander p) = Polynomial.aeval halfExpDiff p := by
  have h : (expSubst (1 / 2)).comp conwayToAlexander.toRingHom =
      (Polynomial.aeval halfExpDiff : Polynomial ℤ →ₐ[ℤ] ℚ⟦X⟧).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => by simp) ?_
    show expSubst (1 / 2) (conwayToAlexander Polynomial.X) = Polynomial.aeval halfExpDiff _
    rw [conwayToAlexander_X, Polynomial.aeval_X, map_sub, halfExpDiff]
    simp [expSubst, expUnit]
  exact RingHom.congr_fun h p

/-- Substituting `t = T²` and `T = exp (x / 2)` is substituting `t = exp x`. -/
theorem expSubst_sqVar (p : ℤ[T;T⁻¹]) : expSubst (1 / 2) (sqVar p) = expSubst 1 p := by
  rw [expSubst_comp_eq sqVar 2 sqVar_T]
  norm_num

variable {C : NonemptyLinkType → Polynomial ℤ} (hC : IsConwayInvariant C) (K : Knot)
  (hK : K.1.numComponents ≠ 0)
include hC

/-- At `u = exp (x / 2)` the Conway series of a knot is a power of `u` times the cut transfer
determinant. -/
theorem exists_zpow_mul_det_eq_aeval {D : LinkDiagram} (hD : D.Represents K.1)
    (v₀ : Fin D.numCrossings × Bool) :
    ∃ k : ℤ, Polynomial.aeval halfExpDiff (C (.of K.1 hK)) =
      ↑(expUnit (1 / 2) ^ k) *
        (1 - (transferMatrix D (expUnit (1 / 2))).updateCol v₀ 0).det := by
  obtain ⟨k, hk⟩ := hC.exists_eq_det_cutMatrix K hK hD (visitFlip D v₀)
  refine ⟨2 * k, ?_⟩
  rw [det_one_sub_transferMatrix _ hD.isPlanar (hD.isKnotDiagram_iff.2 K.2),
    ← expSubst_conwayToAlexander, hk, map_mul]
  congr 1
  · simp [expSubst]
  set f := (expSubst (1 / 2)).comp sqVar
  have hmap : Units.map (f : ℤ[T;T⁻¹] →* ℚ⟦X⟧) (isUnit_T (R := ℤ) 1).unit =
      expUnit (1 / 2) ^ 2 := Units.ext <| by
    show expSubst (1 / 2) (sqVar (T 1)) = _
    rw [sqVar_T, expSubst, eval₂_T]
    rfl
  show f _ = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_cutMatrix, hmap]

/-- The Conway series of a knot has no linear term. -/
theorem coeff_one_aeval_halfExpDiff :
    PowerSeries.coeff 1 (Polynomial.aeval halfExpDiff (C (.of K.1 hK))) = 0 := by
  have h := congrArg (expSubst (1 / 2)) (hC.invert_conwayToAlexander K hK)
  rw [expSubst_invert, expSubst_conwayToAlexander] at h
  have := congrArg (PowerSeries.coeff 1) h
  simp only [PowerSeries.coeff_rescale, pow_one] at this
  linarith

/-- A series without linear term whose product with the cut transfer determinant is a power of
`u` is the inverse of the Conway series. -/
theorem mul_aeval_eq_one_of_mul_det_eq {D : LinkDiagram} (hD : D.Represents K.1)
    (v₀ : Fin D.numCrossings × Bool) {H : ℚ⟦X⟧} {m : ℤ}
    (hH : H * (1 - (transferMatrix D (expUnit (1 / 2))).updateCol v₀ 0).det =
      ↑(expUnit (1 / 2) ^ m))
    (hlin : PowerSeries.coeff 1 H = 0) :
    H * Polynomial.aeval halfExpDiff (C (.of K.1 hK)) = 1 := by
  obtain ⟨k, hk⟩ := exists_zpow_mul_det_eq_aeval hC K hK hD v₀
  have h : H * Polynomial.aeval halfExpDiff (C (.of K.1 hK)) =
      ↑(expUnit (1 / 2) ^ (k + m)) := by
    rw [hk, mul_left_comm, hH, zpow_add, Units.val_mul]
  have h' := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, hlin, coeff_one_aeval_halfExpDiff hC K hK,
    expUnit_zpow, coeff_expUnit] at h'
  have h0 : ((k + m : ℤ) : ℚ) = 0 := by simpa using h'.symm
  rw [h, Int.cast_eq_zero.1 h0, zpow_zero, Units.val_one]

omit hC in
/-- The product with the Alexander–Conway series, after multiplication by
`(exp (x / 2) - exp (-x / 2)) / x`. -/
theorem mul_alexanderConwaySeries_eq_one {H : ℚ⟦X⟧}
    (h : H * Polynomial.aeval halfExpDiff (C (.of K.1 hK)) = 1) :
    halfExpDiffDivX * H * alexanderConwaySeries (C (.of K.1 hK)) = 1 := by
  have h0 : PowerSeries.constantCoeff halfExpDiffDivX ≠ 0 := by
    rw [constantCoeff_halfExpDiffDivX]; exact one_ne_zero
  rw [alexanderConwaySeries, mul_mul_mul_comm, PowerSeries.mul_inv_cancel _ h0, h, one_mul]

/-- The normalised Alexander polynomial at `t = T²` is the Conway polynomial in `T - T⁻¹`. -/
theorem conwayToAlexander_eq_sqVar {D : LinkDiagram} (hD : D.Represents K.1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomial K Δ) :
    conwayToAlexander (C (.of K.1 hK)) = sqVar Δ := by
  obtain ⟨hA, hsym, hone⟩ := hΔ
  obtain ⟨e, k, he⟩ := (hC.alexander_of_mulEquiv K hK hD
    fun x => hD.nonempty_wirtingerGroup_mulEquiv x).2 Δ hA
  have hne := IsConwayInvariant.conwayToAlexander_ne_zero hC K hK
  -- the power of `T` is trivial as both sides are symmetric
  have hk : k = 0 := by
    have hs := hC.invert_conwayToAlexander K hK
    rw [he, zsmul_eq_mul, map_mul, map_intCast, map_mul, invert_T, invert_sqVar, hsym] at hs
    rw [he, zsmul_eq_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hne
    have hT := mul_right_cancel₀ hne.2.2 (mul_left_cancel₀ hne.1 hs)
    have := AddMonoidAlgebra.single_left_inj (R := ℤ) one_ne_zero |>.1 hT
    omega
  -- the sign is trivial as both sides are `1` at `T = 1`
  have hev : ∀ p : ℤ[T;T⁻¹], LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (sqVar p) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) p := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, sqVar_T]
      simp [sqVar]
  have hev0 : ∀ p : Polynomial ℤ, LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
      (conwayToAlexander p) = p.coeff 0 := fun p => by
    have h : (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)).comp conwayToAlexander.toRingHom =
        Polynomial.evalRingHom 0 := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp [conwayToAlexander]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact RingHom.congr_fun h p
  have h1 := hev0 (C (.of K.1 hK))
  rw [he, map_zsmul, map_mul, hev, hone, eval₂_T, one_zpow, Units.val_one, mul_one,
    hC.coeff_zero K.1 hK, if_pos (show K.1.numComponents = 1 from K.2), smul_eq_mul, mul_one] at h1
  rw [he, hk, h1, mul_zero, T_zero, one_mul, one_smul]

/-- The inverse of the Conway series is the inverse of the normalised Alexander polynomial at
`exp x`. -/
theorem eq_inv_expSubst_of_mul_aeval_eq_one {D : LinkDiagram} (hD : D.Represents K.1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsNormalizedAlexanderPolynomial K Δ) {H : ℚ⟦X⟧}
    (h : H * Polynomial.aeval halfExpDiff (C (.of K.1 hK)) = 1) :
    H = (expSubst 1 Δ)⁻¹ := by
  rw [← expSubst_conwayToAlexander, conwayToAlexander_eq_sqVar hC K hK hD hΔ, expSubst_sqVar] at h
  have h0 : PowerSeries.constantCoeff (expSubst 1 Δ) ≠ 0 := fun hz => by
    simpa [hz] using congrArg PowerSeries.constantCoeff h
  exact (PowerSeries.eq_inv_iff_mul_eq_one h0).2 h

end Canon.MelvinMorton
