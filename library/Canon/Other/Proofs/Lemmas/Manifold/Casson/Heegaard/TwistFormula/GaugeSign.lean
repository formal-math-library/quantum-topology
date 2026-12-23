import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.FrameChange

/-!
# The local sign in a gauge on the first handle

Let `G` be three functionals on the tangent vectors of the surface which are positive on the
conjugation orbit. At a meeting of two handlebodies the equations "`G` of the first, `G` of the
second, difference on the other handles" have a Jacobian whose sign, times that of `G` completed
by the relation and the other handles, is the local sign.

## Main definitions

* `Canon.CassonHeegaard.meetingMatrix`, `Canon.CassonHeegaard.gaugeCompletion`

## Main results

* `Canon.CassonHeegaard.det_gauge_eq`
* `Canon.CassonHeegaard.IsFrameSign.eq_sign_gauge`
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The differentials `X`, `Y` of the two handlebodies as one square matrix, the columns of the
first first: in the slot `a₀` the gauge `G` of `X`, in the slot `b₀` that of `Y`, in the others
`X - Y`. -/
def meetingMatrix (G : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ)
    (X Y : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ) :
    Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun r c =>
    if h : position c < g then
      if position r = 0 then (G * X) r.2 (⟨position c, h⟩, c.2)
      else if position r = 1 then 0 else X r (⟨position c, h⟩, c.2)
    else
      let k : Fin g × Fin 3 := (⟨position c - g, by have := position_lt c; omega⟩, c.2)
      if position r = 0 then 0 else if position r = 1 then (G * Y) r.2 k else -Y r k

/-- The gauge `G` in the slot `a₀`, the relation `P` in the slot `b₀`, the coordinates in the
others. -/
def gaugeCompletion (G P : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) :
    Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun r c => if position r = 0 then G r.2 c else if position r = 1 then P r.2 c
    else (1 : Matrix _ _ ℝ) r c

variable {G P : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}
  {D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ}
  {A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
  {J N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
  {Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ}

/-- A pair of framings acts on each of the differentials. -/
theorem meetingMatrix_mul_pairBasis :
    meetingMatrix G D E * pairBasis A B = meetingMatrix G (D * A) (E * B) := by
  ext r c
  have hc' := position_lt c
  have hx : c.1 = slot (position c) hc' :=
    congrArg Prod.fst (eq_of_position (c := c) (c' := (slot (position c) hc', c.2))
      (by rw [position_slot]) rfl)
  rw [Matrix.mul_apply, sum_slots]
  by_cases hc : position c < g
  · have hs : sumSlot.symm c.1 = Sum.inl ⟨position c, hc⟩ := by
      rw [Equiv.symm_apply_eq, sumSlot_inl]; exact hx
    simp only [pairBasis, submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      ← sumSlot_inl, ← sumSlot_inr, Equiv.symm_apply_apply, hs, Equiv.refl_apply,
      Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right, fromBlocks_apply₁₁,
      fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    simp [meetingMatrix, sumSlot_inl, position_slot, hc]
    split_ifs <;> simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_comm (γ := Fin g × Fin 3), mul_assoc]
  · have hs : sumSlot.symm c.1 = Sum.inr ⟨position c - g, by omega⟩ := by
      rw [Equiv.symm_apply_eq, sumSlot_inr]; exact hx.trans (by simp only []; congr 1; omega)
    simp only [pairBasis, submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      ← sumSlot_inl, ← sumSlot_inr, Equiv.symm_apply_apply, hs, Equiv.refl_apply,
      Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right, fromBlocks_apply₁₂,
      fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    simp [meetingMatrix, sumSlot_inr, position_slot, hc]
    split_ifs <;> simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc,
      Finset.sum_comm (γ := Fin g × Fin 3)]

/-- The frame with the gauge and the coordinates of the handlebodies have proportional
determinants. -/
theorem det_gauge_eq (hg : 0 < g) (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = Ju r l)
    (hB : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = Jv r l) (hD : D * Ju = J)
    (hE : E * Jv = J) (hPD : P * D = 0) (hPE : P * E = 0) (hPJ : P * J = 0) :
    (gaugeCompletion G P).det * (intersectionFrame D E A B J N).det * (G * J).det =
      (P * N).det * ((meetingMatrix G D E).det * (A.det * B.det)) := by
  classical
  have hDA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → (D * A) r (i, l) = J r l := fun r l i hi => by
    rw [mul_last_eq hA r l i hi, hD]
  have hEB : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → (E * B) r (i, l) = J r l := fun r l i hi => by
    rw [mul_last_eq hB r l i hi, hE]
  have hGA : ∀ k l, ∀ i : Fin g, (i : ℕ) + 1 = g → (G * (D * A)) k (i, l) = (G * J) k l :=
    fun k l i hi => by simp only [Matrix.mul_apply (M := G), hDA _ l i hi]
  have hGB : ∀ k l, ∀ i : Fin g, (i : ℕ) + 1 = g → (G * (E * B)) k (i, l) = (G * J) k l :=
    fun k l i hi => by simp only [Matrix.mul_apply (M := G), hEB _ l i hi]
  set F := intersectionFrame D E A B J N
  set Γ := meetingMatrix G (D * A) (E * B) * (frameColumns ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have hΓdet : Γ.det = (meetingMatrix G D E).det * (A.det * B.det) := by
    simp only [Γ, ← meetingMatrix_mul_pairBasis, Matrix.det_mul, det_pairBasis,
      Matrix.det_kronecker, det_frameColumns, Matrix.det_one, one_pow, mul_one]
  set a : Fin g × Fin 2 := slot 0 (by omega)
  set b : Fin g × Fin 2 := slot 1 (by omega)
  set z : Fin g × Fin 2 := slot (2 * g - 1) (by omega)
  have eq_b : ∀ r, position r = 1 ↔ r = (b, r.2) := fun r =>
    ⟨fun h => eq_of_position (by rw [position_slot]; exact h) rfl,
      fun h => by rw [h, position_slot]⟩
  have eq_z : ∀ r, position r + 1 = 2 * g ↔ r = (z, r.2) := fun r =>
    ⟨fun h => eq_of_position (by rw [position_slot]; omega) rfl, fun h => by
      rw [h, position_slot]; omega⟩
  -- subtract the gauge of the second handlebody from that of the first
  let Rop : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ := Matrix.of fun r r' =>
    (1 : Matrix _ _ ℝ) r r' - if position r = 0 ∧ r' = (b, r.2) then 1 else 0
  have hRop : Rop.det = 1 := by
    rw [Matrix.twoBlockTriangular_det Rop (fun r => position r = 0)]
    · have e0 : Rop.toSquareBlockProp (fun r => position r = 0) = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        have : j ≠ (b, i.2) := fun h => by rw [h, position_slot] at hj; omega
        simp [Rop, toSquareBlockProp_def, Matrix.one_apply, this]
      have e1 : Rop.toSquareBlockProp (fun r => ¬ position r = 0) = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp [Rop, toSquareBlockProp_def, Matrix.one_apply, hi]
      rw [e0, e1, det_one, det_one, one_mul]
    · intro i hi j hj
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [Rop, hi, Matrix.one_apply, this]
  set Γ' := Rop * Γ
  have hΓ' : ∀ r c, Γ' r c = Γ r c - if position r = 0 then Γ (b, r.2) c else 0 := fun r c => by
    simp only [Γ', Matrix.mul_apply, Rop, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : position r = 0 <;> simp [h]
  have hΘF : ∀ r c, (gaugeCompletion G P * F) r c = if position r = 0 then (G * F) r.2 c
      else if position r = 1 then (P * F) r.2 c else F r c := fun r c => by
    rw [Matrix.mul_apply]
    simp only [gaugeCompletion, Matrix.of_apply]
    split_ifs <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have hGF : ∀ k c, (G * F) k c =
      if h : position c + 1 < g then (G * (D * A)) k (⟨position c, by omega⟩, c.2)
      else if h' : position c + 2 < 2 * g then (G * (E * B)) k (⟨position c + 1 - g, by omega⟩, c.2)
      else if position c + 2 = 2 * g then (G * J) k c.2 else (G * N) k c.2 := fun k c => by
    simp only [F, Matrix.mul_apply (M := G), intersectionFrame_apply]
    split_ifs <;> rfl
  have hPF : ∀ k c, (P * F) k c = if position c + 1 = 2 * g then (P * N) k c.2 else 0 := by
    intro k c
    have hPDA : P * (D * A) = 0 := by rw [← Matrix.mul_assoc, hPD, Matrix.zero_mul]
    have hPEB : P * (E * B) = 0 := by rw [← Matrix.mul_assoc, hPE, Matrix.zero_mul]
    have := position_lt c
    simp only [F, Matrix.mul_apply (M := P), intersectionFrame_apply]
    split_ifs <;> first
      | omega
      | simp only [← Matrix.mul_apply, hPDA, hPEB, hPJ, Matrix.zero_apply]
  -- away from `b₀` and the last columns the two matrices agree; there the second vanishes
  have hsame : ∀ r, position r ≠ 1 → ∀ c,
      Γ' r c = if position c + 1 = 2 * g then 0 else (gaugeCompletion G P * F) r c := by
    intro r hr c
    have hc := position_lt c
    rw [hΓ', hΘF]
    simp only [Γ, mul_frameColumns_apply, if_neg hr]
    by_cases h1 : position c + 1 < g
    · have hne : position c + 1 ≠ 2 * g := by omega
      simp only [if_pos h1, if_neg hne, hGF, dif_pos h1]
      by_cases hr0 : position r = 0
      · simp [meetingMatrix, hr0, position_slot, b, show position c < g by omega]
      · simp [meetingMatrix, hr0, hr, F, intersectionFrame_apply, h1, show position c < g by omega]
    by_cases h2 : position c + 2 < 2 * g
    · have hne : position c + 1 ≠ 2 * g := by omega
      have hslot : ¬ position (slot (g := g) (position c + 1) (by omega), c.2) < g := by
        rw [position_slot]; omega
      simp only [if_neg h1, dif_pos h2, if_neg hne, hGF, dif_neg h1]
      by_cases hr0 : position r = 0
      · simp [meetingMatrix, hr0, position_slot, b, show ¬ position c + 1 < g from h1]
      · simp [meetingMatrix, hr0, hr, F, intersectionFrame_apply, h1, h2, position_slot]
    simp only [if_neg h1, dif_neg h2, hGF, dif_neg h1]
    have eA : ∀ k h, (G * (D * A)) k (⟨g - 1, h⟩, c.2) = (G * J) k c.2 := fun k h =>
      hGA k c.2 ⟨g - 1, h⟩ (by simp only []; omega)
    have eD : ∀ h, (D * A) r (⟨g - 1, h⟩, c.2) = J r c.2 := fun h =>
      hDA r c.2 ⟨g - 1, h⟩ (by simp only []; omega)
    by_cases h3 : position c + 1 = 2 * g
    · have hc' : ¬ position c < g := by omega
      have eB : ∀ k h, (G * (E * B)) k (⟨position c - g, h⟩, c.2) = (G * J) k c.2 := fun k h =>
        hGB k c.2 ⟨position c - g, h⟩ (by simp only []; omega)
      have eE : ∀ h, (E * B) r (⟨position c - g, h⟩, c.2) = J r c.2 := fun h =>
        hEB r c.2 ⟨position c - g, h⟩ (by simp only []; omega)
      simp only [if_pos h3]
      by_cases hr0 : position r = 0
      · simp [meetingMatrix, hr0, position_slot, b, hc', show g - 1 < g by omega, eA, eB]
      · simp [meetingMatrix, hr0, hr, hc', position_slot, show g - 1 < g by omega, eD, eE]
    · have hJ : position c + 2 = 2 * g := by omega
      simp only [if_neg h3, if_pos hJ, add_zero]
      by_cases hr0 : position r = 0
      · simp [meetingMatrix, hr0, position_slot, b, show g - 1 < g by omega, eA]
      · simp [meetingMatrix, hr0, hr, F, intersectionFrame_apply, h1, hJ, position_slot,
          show g - 1 < g by omega, eD]
  let X₀ : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ := Matrix.of fun r c =>
    if position r = 1 then (if c = (z, r.2) then 1 else 0)
    else if position c + 1 = 2 * g then 0 else (gaugeCompletion G P * F) r c
  let Lx : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ := Matrix.of fun r r' =>
    if position r' = 1 then (gaugeCompletion G P * F) r (z, r'.2) else (1 : Matrix _ _ ℝ) r r'
  let Ry : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ := Matrix.of fun c c' =>
    if position c + 1 = 2 * g then Γ' (b, c.2) c' else (1 : Matrix _ _ ℝ) c c'
  have hX : gaugeCompletion G P * F = Lx * X₀ := by
    ext r c
    rw [Matrix.mul_apply (M := Lx)]
    simp only [Lx, X₀, Matrix.of_apply, ite_mul, mul_ite, mul_zero, mul_one, zero_mul,
      Matrix.one_apply]
    by_cases hz : position c + 1 = 2 * g
    · rw [Finset.sum_eq_single (b, c.2)]
      · simp [position_slot, b, ← (eq_z c).1 hz]
      · intro r' _ hr'
        split_ifs with h h' <;> try rfl
        · exact absurd (((eq_b r').1 h).trans (by rw [h'])) hr'
      · simp
    · rw [Finset.sum_eq_single r]
      · by_cases h : position r = 1
        · rw [if_pos h, if_neg fun e => hz (by rw [e, position_slot]; omega), hΘF, hPF, if_neg hz,
            h]
          simp
        · simp [h, hz]
      · intro r' _ hr'
        by_cases h : position r' = 1
        · have : c ≠ (z, r'.2) := fun e => hz (by rw [e, position_slot]; omega)
          simp [h, this]
        · simp [h, Ne.symm hr']
      · simp
  have hY : Γ' = X₀ * Ry := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hr : position r = 1
    · rw [Finset.sum_eq_single (z, r.2)]
      · simp [X₀, Ry, hr, position_slot, z, show 2 * g - 1 + 1 = 2 * g by omega, ← (eq_b r).1 hr]
      · intro c' _ hc'
        simp [X₀, hr, hc']
      · simp
    · rw [Finset.sum_eq_single c]
      · by_cases hz : position c + 1 = 2 * g <;> simp [X₀, Ry, hr, hz, hsame r hr c]
      · intro c' _ hc'
        by_cases hz : position c' + 1 = 2 * g <;> simp [X₀, Ry, hr, hz, hc', Matrix.one_apply]
      · simp
  have hLx : Lx.det = (P * N).det := by
    rw [Matrix.twoBlockTriangular_det Lx (fun r => position r ≠ 1)]
    · have e0 : Lx.toSquareBlockProp (fun r => position r ≠ 1) = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp [Lx, toSquareBlockProp_def, hj, Matrix.one_apply]
      let e : Fin 3 ≃ {r : (Fin g × Fin 2) × Fin 3 // ¬ position r ≠ 1} :=
        { toFun := fun l => ⟨(b, l), not_not.2 (position_slot _ _ _)⟩
          invFun := fun r => r.1.2
          left_inv := fun l => rfl
          right_inv := fun r => Subtype.ext ((eq_b r.1).1 (not_not.1 r.2)).symm }
      have e1 : (Lx.toSquareBlockProp fun r => ¬ position r ≠ 1).submatrix e e = P * N := by
        ext l l'
        simp [Lx, e, toSquareBlockProp_def, position_slot, b, hΘF, hPF, z,
          show 2 * g - 1 + 1 = 2 * g by omega]
      rw [e0, det_one, one_mul, ← det_submatrix_equiv_self e, e1]
    · intro i hi j hj
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [Lx, hj, Matrix.one_apply, this]
  have hRy : Ry.det = (G * J).det := by
    rw [Matrix.twoBlockTriangular_det Ry (fun c => position c + 1 = 2 * g)]
    · have e1 : Ry.toSquareBlockProp (fun c => ¬ position c + 1 = 2 * g) = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp [Ry, toSquareBlockProp_def, hi, Matrix.one_apply]
      let e : Fin 3 ≃ {c : (Fin g × Fin 2) × Fin 3 // position c + 1 = 2 * g} :=
        { toFun := fun l => ⟨(z, l), by rw [position_slot]; omega⟩
          invFun := fun c => c.1.2
          left_inv := fun l => rfl
          right_inv := fun c => Subtype.ext ((eq_z c.1).1 c.2).symm }
      have e0 : (Ry.toSquareBlockProp fun c => position c + 1 = 2 * g).submatrix e e = G * J := by
        ext l l'
        simp [Ry, e, toSquareBlockProp_def, position_slot, b, z, hΓ', Γ, mul_frameColumns_apply,
          meetingMatrix, show 2 * g - 1 + 1 = 2 * g by omega, show ¬ 2 * g < g by omega,
          show ¬ 2 * g - 1 + 2 < 2 * g by omega, show ¬ 2 * g - 1 < g by omega,
          show g - 1 < g by omega,
          hGB _ _ ⟨2 * g - 1 - g, by omega⟩ (show 2 * g - 1 - g + 1 = g by omega)]
      rw [e1, det_one, mul_one, ← det_submatrix_equiv_self e, e0]
    · intro i hi j hj
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [Ry, hi, Matrix.one_apply, this]
  have h1 := congrArg det hX
  have h2 := congrArg det hY
  simp only [Γ', det_mul, hLx, hRy, hRop, one_mul, hΓdet] at h1 h2
  rw [h1, h2]
  ring

/-- **The sign in a gauge.** With positive gauge of the orbit the meeting is transversal in the
gauge and the local sign is that of the gauge completed times that of the meeting. -/
theorem IsFrameSign.eq_sign_gauge {R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ} {s : ℤ}
    (H : IsFrameSign D E Ju Jv J R s) (hg : 0 < g) (hD : D * Ju = J) (hE : E * Jv = J)
    (hRD : R * D = 0) (hRE : R * E = 0) (hRJ : R * J = 0) (hGJ : 0 < (G * J).det)
    (hΘ : (gaugeCompletion G R).det ≠ 0) :
    (meetingMatrix G D E).det ≠ 0 ∧
      s = (SignType.sign (gaugeCompletion G R).det : ℤ) *
        SignType.sign (meetingMatrix G D E).det := by
  obtain ⟨A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  have e := congrArg SignType.sign
    (det_gauge_eq (G := G) (N := N) hg hA hB hD hE hRD hRE hRJ)
  simp only [sign_mul, sign_pos hGJ, sign_pos dN, sign_pos dA, sign_pos dB, mul_one,
    one_mul] at e
  rcases hd with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp only [sign_pos, sign_neg, h] at e <;>
    rcases hΘ.lt_or_gt with hθ | hθ <;> simp only [sign_pos, sign_neg, hθ] at e <;>
    exact ⟨fun h0 => by rw [h0, sign_zero] at e; exact absurd e (by decide),
      by simp [← e, hθ]⟩

end Canon.CassonHeegaard

end
