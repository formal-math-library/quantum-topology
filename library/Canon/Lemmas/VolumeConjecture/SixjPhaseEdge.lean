/-
The exponent at its critical point and the lengths of the edges.
-/
import Canon.Lemmas.VolumeConjecture.SixjPhase

/-!
# Lengths of edges at the critical point of the 6j exponent

At the critical point of `VolumeConjecture.sixjPhase` the combination of logarithms that gives
the derivative in the angle of an edge is, up to the sign of the angle, the length of that edge
between its truncations.

## Main results

* `VolumeConjecture.signedEdgeLog_eq`: the identity for an edge with any naming of the faces.
* `VolumeConjecture.signedEdgeLog_of_nonneg`, `VolumeConjecture.signedEdgeLog_of_nonpos`.
-/

noncomputable section

open Real Set Matrix
open UpperHalfSpace.TruncatedTetrahedron

namespace VolumeConjecture

/-- The length of the edge `eₖ` with the sign of its angle. -/
def signedEdgeLog (α : Fin 6 → ℝ) (k : Fin 6) : ℝ :=
  log (((gramMatrix α).adjugate (edgeEnds k).1 (edgeEnds k).2 +
      sin (α k) * √(-(gramMatrix α).det)) /
    √((gramMatrix α).adjugate (edgeEnds k).1 (edgeEnds k).1 *
      (gramMatrix α).adjugate (edgeEnds k).2 (edgeEnds k).2))

/-- The faces at an edge, followed by the two faces opposite to its ends. -/
def edgeFaces : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 2, 0, 3], ![2, 3, 0, 1], ![1, 3, 0, 2], ![0, 3, 1, 2]]

/-- The faces at an edge and its opposite are all four faces. -/
theorem edgeFaces_bijective (k : Fin 6) : Function.Bijective (edgeFaces k) := by
  fin_cases k <;> decide

/-- `edgeFaces k` as a permutation. -/
def edgePerm (k : Fin 6) : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (edgeFaces_bijective k)

/-- The permutation of an edge lists its faces and its ends. -/
theorem edgePerm_spec (k : Fin 6) :
    edgeIndex (edgePerm k 0) (edgePerm k 1) = k ∧
      (edgePerm k 2, edgePerm k 3) = edgeEnds k := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

/-- Half the angle between two faces after a relabelling. -/
def halfAngle (α : Fin 6 → ℝ) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) : ℝ :=
  α (edgeIndex (e i) (e j)) / 2

/-- The critical function named around an edge is that of the tetrahedron. -/
theorem critFun_edgePerm (α : Fin 6 → ℝ) (k : Fin 6) (y : ℝ) :
    let h := halfAngle α (edgePerm k)
    critFun (h 0 1) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 2 3) y = phaseCrit α y := by
  intro h
  simp only [h, phaseCrit, critFun, halfAngle, edgePerm, Equiv.ofBijective_apply]
  fin_cases k <;> simp [edgeFaces, edgeIndex] <;> ring_nf

/-- The determinant of a symmetric matrix with unit diagonal. -/
theorem det_fin_four_unit {M : Matrix (Fin 4) (Fin 4) ℝ} (hs : M.IsSymm) (hd : ∀ i, M i i = 1) :
    let A := -M 0 1; let B := -M 0 2; let Z := -M 1 2
    let F := -M 0 3; let G := -M 1 3; let W := -M 2 3;
    M.det = 1 - A ^ 2 - B ^ 2 - Z ^ 2 - F ^ 2 - G ^ 2 - W ^ 2 + A ^ 2 * W ^ 2 + B ^ 2 * G ^ 2 +
      Z ^ 2 * F ^ 2 - 2 * (A * B * Z + A * F * G + B * F * W + Z * G * W) -
        2 * (A * B * W * G + A * Z * W * F + B * Z * G * F) := by
  intro A B Z F G W
  simp [A, B, Z, F, G, W, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hd, hs.apply 0 1,
    hs.apply 0 2, hs.apply 0 3, hs.apply 1 2, hs.apply 1 3, hs.apply 2 3]
  ring

/-- The derivative of `phaseCrit` at the critical point is not positive. -/
theorem deriv_phaseCrit_nonpos {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {c d : ℝ}
    (hc : c ∈ Ioo (phaseLower α) (phaseUpper α)) (hc0 : phaseCrit α c = 0)
    (hd : HasDerivAt (phaseCrit α) d c) : d ≤ 0 := by
  by_contra hpos
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt (not_le.1 hpos)
  have hright : ∀ᶠ y in nhdsWithin c (Ioi c), 0 < slope (phaseCrit α) c y ∧ c < y ∧
      y < phaseUpper α :=
    (hev.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds hc.2)))
  obtain ⟨y, hy, hcy, hyu⟩ := hright.exists
  have hy' : y ∈ Ioo (phaseLower α) (phaseUpper α) := ⟨hc.1.trans hcy, hyu⟩
  have hle : ¬0 < phaseCrit α y := fun hp => lt_asymm hcy ((phaseCrit_pos_iff h hc hc0 hy').1 hp)
  rw [slope_def_field, hc0, sub_zero] at hy
  exact hle ((div_pos_iff_of_pos_right (sub_pos.2 hcy)).1 hy)

/-- A cofactor on the diagonal as a product of four cosines. -/
theorem vertex_gram_eq_mul (a b z : ℝ) :
    1 - cos (2 * a) ^ 2 - cos (2 * b) ^ 2 - cos (2 * z) ^ 2 -
        2 * cos (2 * a) * cos (2 * b) * cos (2 * z) =
      -4 * (cos (a + b + z) * cos (b + z - a)) * (cos (a + b - z) * cos (a - b + z)) := by
  have h1 : 2 * (cos (a + b + z) * cos (b + z - a)) = cos (2 * a) + cos (2 * b + 2 * z) := by
    rw [← mul_assoc, Real.two_mul_cos_mul_cos]
    congr 1 <;> ring_nf
  have h2 : 2 * (cos (a + b - z) * cos (a - b + z)) = cos (2 * a) + cos (2 * b - 2 * z) := by
    rw [← mul_assoc, Real.two_mul_cos_mul_cos, add_comm]
    congr 1 <;> ring_nf
  rw [show -4 * (cos (a + b + z) * cos (b + z - a)) * (cos (a + b - z) * cos (a - b + z)) =
    -((2 * (cos (a + b + z) * cos (b + z - a))) * (2 * (cos (a + b - z) * cos (a - b + z)))) by
    ring, h1, h2, Real.cos_add, Real.cos_sub]
  linear_combination -sin (2 * z) ^ 2 * Real.sin_sq_add_cos_sq (2 * b) -
    (1 - cos (2 * b) ^ 2) * Real.sin_sq_add_cos_sq (2 * z)

/-- Small angles give positive cosines of all four sums. -/
theorem cos_excess_pos {a b z : ℝ} (h : |a| + |b| + |z| < π / 2) :
    0 < cos (a + b + z) ∧ 0 < cos (b + z - a) ∧ 0 < cos (a + b - z) ∧ 0 < cos (a - b + z) := by
  have ha := abs_le.1 (le_refl |a|); have hb := abs_le.1 (le_refl |b|)
  have hz := abs_le.1 (le_refl |z|)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.cos_pos_of_mem_Ioo <;> constructor <;>
    linarith [ha.1, ha.2, hb.1, hb.2, hz.1, hz.2]

/-- **The edge at the critical point**: with the faces `i, j` at the edge and `p, q` opposite to
its ends, the logarithms of the derivative in its angle make up the signed length. -/
theorem signedEdgeLog_eq {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {c : ℝ}
    (hc : c ∈ Ioo (phaseLower α) (phaseUpper α)) (hc0 : phaseCrit α c = 0) (k : Fin 6) :
    let m := halfAngle α (edgePerm k)
    let a := m 0 1; let b := m 0 2; let z := m 1 2; let f := m 0 3; let g := m 1 3; let w := m 2 3;
    0 < cos (c + (a + b + z)) → 0 < cos (c + (a + f + g)) →
    0 < sin (c + (a + w + b + g)) → 0 < sin (c + (a + w + f + z)) →
    signedEdgeLog α k = log (sin (c + (a + w + b + g))) + log (sin (c + (a + w + f + z))) -
      log (cos (c + (a + b + z))) - log (cos (c + (a + f + g))) -
      1 / 2 * (log (cos (a + b - z)) + log (cos (a - b + z)) - log (cos (a + b + z)) -
        log (cos (b + z - a)) + (log (cos (a + f - g)) + log (cos (a - f + g)) -
          log (cos (a + f + g)) - log (cos (f + g - a)))) := by
  intro m a b z f g w hP hQ hA hB
  set e := edgePerm k with he
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have habs : ∀ i j, |m i j| = |α (edgeIndex (e i) (e j))| / 2 := fun i j => by
    rw [show m i j = α (edgeIndex (e i) (e j)) / 2 from rfl, abs_div, abs_two]
  obtain ⟨p1, p2, p3, p4⟩ := cos_excess_pos (a := a) (b := b) (z := z) (by
    simp only [a, b, z, habs]
    linarith [h _ _ _ (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))])
  obtain ⟨q1, q2, q3, q4⟩ := cos_excess_pos (a := a) (b := f) (z := g) (by
    simp only [a, f, g, habs]
    linarith [h _ _ _ (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide))])
  obtain ⟨hk, hends⟩ := edgePerm_spec k
  rw [← he] at hk hends
  have h2 : ∀ i j, 2 * m i j = α (edgeIndex (e i) (e j)) := fun i j => by
    rw [show m i j = α (edgeIndex (e i) (e j)) / 2 from rfl]; ring
  obtain ⟨h33, h23, -, -⟩ := adjugate_gramMatrix_perm α e
  obtain ⟨h22, -, -, -⟩ := adjugate_gramMatrix_perm α ((Equiv.swap 2 3).trans e)
  simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 2 by decide)
    (show (0 : Fin 4) ≠ 3 by decide), Equiv.swap_apply_of_ne_of_ne
    (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide),
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h22
  dsimp only at h33 h23 h22
  rw [← h2, ← h2, ← h2, vertex_gram_eq_mul] at h33
  rw [← h2, ← h2, ← h2, vertex_gram_eq_mul] at h22
  -- the determinant
  have hdet : -(gramMatrix α).det = 4 * critFunDeriv a b z f g w c ^ 2 := by
    have hd := det_fin_four_unit (M := (gramMatrix α).submatrix e e)
      ((gramMatrix_isSymm α).submatrix e) (fun i => by simp [gramMatrix])
    have hM : ∀ i j, i ≠ j → -(gramMatrix α).submatrix e e i j = cos (2 * m i j) :=
      fun i j hij => by simp [gramMatrix, h2, hij]
    dsimp only at hd
    rw [det_submatrix_equiv_self, hM 0 1 (by decide), hM 0 2 (by decide), hM 1 2 (by decide),
      hM 0 3 (by decide), hM 1 3 (by decide), hM 2 3 (by decide)] at hd
    have hid := discriminant_identity a b z f g w c
    rw [critFun_edgePerm α k c, hc0, mul_zero, zero_mul, add_zero] at hid
    dsimp only [a, b, z, f, g, w] at hid ⊢
    rw [← hd] at hid
    exact hid
  have hder : critFunDeriv a b z f g w c ≤ 0 :=
    deriv_phaseCrit_nonpos h hc hc0 ((hasDerivAt_critFun a b z f g w c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (critFun_edgePerm α k y).symm))
  have hsqrt : √(-(gramMatrix α).det) = -2 * critFunDeriv a b z f g w c := by
    rw [hdet, show 4 * critFunDeriv a b z f g w c ^ 2 =
      (-2 * critFunDeriv a b z f g w c) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hid := edge_identity a b z f g w c
  rw [critFun_edgePerm α k c, hc0, mul_zero, sub_eq_zero, Real.sin_sq] at hid
  -- the numerator
  have hnum : (gramMatrix α).adjugate (e 2) (e 3) + sin (α k) * √(-(gramMatrix α).det) =
      4 * (cos (a + b + z) * cos (b + z - a)) * (cos (a + f + g) * cos (f + g - a)) *
        (sin (c + (a + w + b + g)) * sin (c + (a + w + f + z))) /
        (cos (c + (a + b + z)) * cos (c + (a + f + g))) := by
    rw [eq_div_iff (mul_pos hP hQ).ne', hid, hsqrt, h23]
    conv_lhs => rw [← hk]
    simp only [← h2]
    ring
  have hden : √((gramMatrix α).adjugate (e 2) (e 2) * (gramMatrix α).adjugate (e 3) (e 3)) =
      4 * √((cos (a + b + z) * cos (b + z - a) * (cos (a + b - z) * cos (a - b + z))) *
        (cos (a + f + g) * cos (f + g - a) * (cos (a + f - g) * cos (a - f + g)))) := by
    have hX : 0 ≤ cos (a + b + z) * cos (b + z - a) * (cos (a + b - z) * cos (a - b + z)) := by
      positivity
    have hY : 0 ≤ cos (a + f + g) * cos (f + g - a) * (cos (a + f - g) * cos (a - f + g)) := by
      positivity
    rw [h22, h33, show ∀ p q u v : ℝ, -4 * p * q * (-4 * u * v) = (u * v) * (p * q) * 4 ^ 2 from
      fun p q u v => by ring, Real.sqrt_mul (mul_nonneg hX hY),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
  rw [signedEdgeLog, ← hends]
  dsimp only
  rw [hnum, hden, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hA.ne' hB.ne', Real.log_mul hP.ne' hQ.ne', Real.log_mul p1.ne' p2.ne',
    Real.log_mul q1.ne' q2.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul p1.ne' p2.ne',
    Real.log_mul p3.ne' p4.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul q1.ne' q2.ne', Real.log_mul q3.ne' q4.ne']
  ring

/-- An edge whose angle is not negative has its length as signed length; one with angle zero has
length zero. -/
theorem signedEdgeLog_of_nonneg {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {k : Fin 6}
    (hk : 0 ≤ α k) : signedEdgeLog α k = edgeLength α k ∧ (α k = 0 → edgeLength α k = 0) := by
  obtain ⟨hkk, hends⟩ := edgePerm_spec k
  have hid := adjugate_sq_sub_mul α (edgePerm k)
  rw [hkk, show edgePerm k 2 = (edgeEnds k).1 from congrArg Prod.fst hends,
    show edgePerm k 3 = (edgeEnds k).2 from congrArg Prod.snd hends] at hid
  have hne : (edgeEnds k).1 ≠ (edgeEnds k).2 := by fin_cases k <;> decide
  set C := (gramMatrix α).adjugate (edgeEnds k).1 (edgeEnds k).2
  set P := (gramMatrix α).adjugate (edgeEnds k).1 (edgeEnds k).1 *
    (gramMatrix α).adjugate (edgeEnds k).2 (edgeEnds k).2 with hP
  have hPpos : 0 < P := mul_pos_of_neg_of_neg (h.adjugate_self_neg _) (h.adjugate_self_neg _)
  have hC := h.adjugate_pos hne
  have hs : 0 ≤ sin (α k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hk ((le_abs_self _).trans (h.abs_lt_pi k).le)
  have hsq : √((C / √P) ^ 2 - 1) = sin (α k) * √(-(gramMatrix α).det) / √P := by
    rw [Real.sqrt_eq_iff_eq_sq (by
      rw [sub_nonneg, one_le_sq_iff₀ (div_pos hC (Real.sqrt_pos.2 hPpos)).le,
        one_le_div (Real.sqrt_pos.2 hPpos), Real.sqrt_le_left hC.le]
      exact h.mul_self_le_adjugate_sq hne) (by positivity), div_pow, div_pow, mul_pow,
      Real.sq_sqrt hPpos.le, Real.sq_sqrt (neg_nonneg.2 h.det_gramMatrix_neg.le)]
    field_simp
    linear_combination hid
  refine ⟨?_, fun h0 => ?_⟩
  · rw [signedEdgeLog, edgeLength, arcosh, hsq, ← add_div]
  · have hCP : C / √P = 1 := by
      rw [h0, Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hid
      rw [div_eq_one_iff_eq (Real.sqrt_pos.2 hPpos).ne', ← hid, Real.sqrt_sq hC.le]
    rw [edgeLength, hCP, arcosh]
    simp

/-- The cosines alone determine the Gram matrix. -/
theorem gramMatrix_congr {α β : Fin 6 → ℝ} (h : ∀ i, cos (α i) = cos (β i)) :
    gramMatrix α = gramMatrix β := by
  ext i j
  simp [gramMatrix, h]

/-- An edge whose angle is not positive has minus its length as signed length. -/
theorem signedEdgeLog_of_nonpos {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {k : Fin 6}
    (hk : α k ≤ 0) : signedEdgeLog α k = -edgeLength α k ∧ (α k = 0 → edgeLength α k = 0) := by
  have hG : gramMatrix (-α) = gramMatrix α :=
    gramMatrix_congr fun i => by simp [Pi.neg_apply, Real.cos_neg]
  have hl : edgeLength (-α) k = edgeLength α k := by simp only [edgeLength, hG]
  have h' : IsHyperidealAngles (-α) := fun i j l hij hil hjl => by
    simpa [Pi.neg_apply, abs_neg] using h i j l hij hil hjl
  obtain ⟨h1, h2⟩ := signedEdgeLog_of_nonneg h' (k := k) (by simpa using hk)
  refine ⟨?_, fun h0 => by rw [← hl]; exact h2 (by simp [h0])⟩
  rw [← hl, ← h1]
  obtain ⟨hkk, hends⟩ := edgePerm_spec k
  have hid := adjugate_sq_sub_mul α (edgePerm k)
  rw [hkk, show edgePerm k 2 = (edgeEnds k).1 from congrArg Prod.fst hends,
    show edgePerm k 3 = (edgeEnds k).2 from congrArg Prod.snd hends] at hid
  simp only [signedEdgeLog, hG, Pi.neg_apply, Real.sin_neg]
  rw [← Real.log_inv]
  refine congrArg log ?_
  have hPpos := mul_pos_of_neg_of_neg (h.adjugate_self_neg (edgeEnds k).1)
    (h.adjugate_self_neg (edgeEnds k).2)
  have hs := Real.mul_self_sqrt hPpos.le
  have hd := Real.mul_self_sqrt (neg_nonneg.2 h.det_gramMatrix_neg.le)
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [div_mul_div_comm, hs, div_eq_one_iff_eq hPpos.ne']
  linear_combination hid - sin (α k) ^ 2 * hd

end VolumeConjecture
