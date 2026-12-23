import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign

/-!
# The frames of a meeting after a change of coordinates

An invertible change of the coordinates of either handlebody, carrying orbit to orbit, multiplies
the sign of the frame of a meeting by that of its determinant. So does one of the surface which
carries the kernel of the relation to that of the new one by a positive map.

## Main results

* `Canon.CassonHeegaard.IsFrameSign.changeFramings`
* `Canon.CassonHeegaard.IsFrameSign.changeSurface`
-/

noncomputable section

open Matrix

namespace Canon.CassonHeegaard

variable {g : ℕ} {D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ}
  {Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ} {J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
  {R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ} {s : ℤ}

/-- A factor of the sign `e` takes the sign `s` to `e * s`. -/
theorem sign_mul_cases {d c : ℝ} {e : ℤ} (he : (e = 1 ∧ 0 < c) ∨ (e = -1 ∧ c < 0))
    (hd : (0 < d ∧ s = 1) ∨ (d < 0 ∧ s = -1)) :
    (0 < c * d ∧ e * s = 1) ∨ (c * d < 0 ∧ e * s = -1) := by
  rcases he with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rcases hd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  · exact Or.inl ⟨mul_pos hc hd, rfl⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hc hd, rfl⟩
  · exact Or.inr ⟨mul_neg_of_neg_of_pos hc hd, rfl⟩
  · exact Or.inl ⟨mul_pos_of_neg_of_neg hc hd, rfl⟩

/-- The framing which has the first column stretched by `c`. -/
def stretch (g : ℕ) (c : ℝ) : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) = 0 ∧ p.2 = 0 then c else 1

theorem det_stretch (hg : 0 < g) (c : ℝ) : (stretch g c).det = c := by
  rw [stretch, Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hg⟩, 0)]
  · simp
  · rintro ⟨i, l⟩ - h
    rw [if_neg]
    rintro ⟨hi, hl⟩
    exact h (Prod.ext (Fin.ext hi) hl)
  · simp

/-- A stretched framing of coordinates changed by `P` is a framing of the new coordinates. -/
theorem framing_change (hg : 2 ≤ g) {P A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
    {O O' : Matrix (Fin g × Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det) (hO : P * O' = O)
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = O r l) :
    (P⁻¹ * A * stretch g P.det).det = A.det ∧
      ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g →
        (P⁻¹ * A * stretch g P.det) r (i, l) = O' r l := by
  refine ⟨?_, fun r l i hi => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      det_stretch (by omega), mul_assoc, mul_comm A.det, ← mul_assoc,
      inv_mul_cancel₀ hP.ne_zero, one_mul]
  · rw [stretch, Matrix.mul_diagonal, if_neg (by simp only; omega), mul_one]
    calc (P⁻¹ * A) r (i, l) = (P⁻¹ * O) r l := by simp only [Matrix.mul_apply, hA _ l i hi]
      _ = O' r l := by rw [← hO, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

/-- Changed coordinates of the two handlebodies multiply the sign by those of their
determinants. -/
theorem IsFrameSign.changeFramings (hg : 2 ≤ g) (H : IsFrameSign D E Ju Jv J R s)
    {P Q : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    {Ju' Jv' : Matrix (Fin g × Fin 3) (Fin 3) ℝ} (hJu : P * Ju' = Ju) (hJv : Q * Jv' = Jv) {e : ℤ}
    (he : (e = 1 ∧ 0 < P.det * Q.det) ∨ (e = -1 ∧ P.det * Q.det < 0)) :
    IsFrameSign (D * P) (E * Q) Ju' Jv' J R (e * s) := by
  obtain ⟨A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  obtain ⟨eA, hA'⟩ := framing_change hg hP hJu hA
  obtain ⟨eB, hB'⟩ := framing_change hg hQ hJv hB
  refine ⟨_, _, N, eA.symm ▸ dA, eB.symm ▸ dB, dN, hA', hB', ?_⟩
  let f : (Fin g × Fin 2) × Fin 3 → ℝ := fun c =>
    (if position c = 0 ∧ c.2 = 0 then P.det else 1) *
      if position c + 1 = g ∧ c.2 = 0 then Q.det else 1
  have key : intersectionFrame (D * P) (E * Q) (P⁻¹ * A * stretch g P.det)
      (Q⁻¹ * B * stretch g Q.det) J N = intersectionFrame D E A B J N * Matrix.diagonal f := by
    ext r c
    have hlt := position_lt c
    rw [Matrix.mul_diagonal, intersectionFrame_apply, intersectionFrame_apply]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP,
      Matrix.mul_nonsing_inv_cancel_left _ _ hQ]
    simp only [← Matrix.mul_assoc, stretch, Matrix.mul_diagonal, f]
    split_ifs with h₁ h₂ <;> simp_all <;> omega
  have hf : (Matrix.diagonal f).det = P.det * Q.det := by
    have hpos : ∀ m, ∀ hm : m < 2 * g, ∀ c : (Fin g × Fin 2) × Fin 3,
        (position c = m ∧ c.2 = 0) ↔ c = (slot m hm, 0) := fun m hm c =>
      ⟨fun h => eq_of_position (h.1.trans (position_slot m hm 0).symm) h.2,
        fun h => h ▸ ⟨position_slot m hm 0, rfl⟩⟩
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib]
    simp only [hpos 0 (by omega)]
    rw [Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    congr 1
    have : ∀ c : (Fin g × Fin 2) × Fin 3,
        (position c + 1 = g ∧ c.2 = 0) ↔ c = (slot (g - 1) (by omega), 0) := fun c => by
      rw [← hpos (g - 1) (by omega) c]
      omega
    simp only [this]
    rw [Finset.prod_ite_eq']
    simp
  simp only [key, Matrix.det_mul, hf]
  rw [mul_comm _ (P.det * Q.det)]
  exact sign_mul_cases he hd

/-- Changed coordinates of the surface multiply the sign by that of their determinant, if they
carry the relation to the new one by a positive map. -/
theorem IsFrameSign.changeSurface (H : IsFrameSign D E Ju Jv J R s)
    {S : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}
    {R' : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : 0 < U.det) (hR : R' * S = U * R) {e : ℤ}
    (he : (e = 1 ∧ 0 < S.det) ∨ (e = -1 ∧ S.det < 0)) :
    IsFrameSign (S * D) (S * E) Ju Jv (S * J) R' (e * s) := by
  obtain ⟨A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  refine ⟨A, B, S * N, dA, dB, ?_, hA, hB, ?_⟩
  · rw [← Matrix.mul_assoc, hR, Matrix.mul_assoc, Matrix.det_mul]
    exact mul_pos hU dN
  have key : intersectionFrame (S * D) (S * E) A B (S * J) (S * N) =
      S * intersectionFrame D E A B J N := by
    ext r c
    rw [intersectionFrame_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [intersectionFrame_apply]
    split_ifs
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
    · rw [Matrix.mul_apply]
    · rw [Matrix.mul_apply]
  simp only [key, Matrix.det_mul]
  exact sign_mul_cases he hd

end Canon.CassonHeegaard

end
