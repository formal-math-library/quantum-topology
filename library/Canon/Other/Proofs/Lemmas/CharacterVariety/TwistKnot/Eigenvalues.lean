import Canon.Other.Proofs.Lemmas.CharacterVariety.Trefoil.Eigenvalues
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Curve

/-!
# The eigenvalue pairs of the group of a twist knot

Let a group have two elements `x` and `y` with `w ^ n x = y w ^ n`, and let every two matrices
of `SL₂(ℂ)` with this relation be their images. The eigenvalue pairs of the longitude and of
`x` lie on `l = 1` or on the cleared Riley polynomial, and every pair of the latter with
`m ^ 4 ≠ 1` occurs.
-/

noncomputable section

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.TwistKnot

/-- Powers of a matrix fix what it fixes. -/
theorem zpow_mulVec_of_fixed {M : SL(2, ℂ)} {u : Fin 2 → ℂ} (h : M.1 *ᵥ u = u) (k : ℤ) :
    (M ^ k).1 *ᵥ u = u := by
  have h' : (M⁻¹).1 *ᵥ u = u := by
    conv_lhs => rw [← h]
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mulVec]
  induction k with
  | zero => simp
  | succ k ih => rw [zpow_add_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h, ih]
  | pred k ih => rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h', ih]

/-- On a common eigenvector of the generators the longitude acts as the identity. -/
theorem longitude_mulVec_common (n : ℤ) {X Y : SL(2, ℂ)} {u : Fin 2 → ℂ} {a b : ℂ}
    (hu : u ≠ 0) (hX : X.1 *ᵥ u = a • u) (hY : Y.1 *ᵥ u = b • u) :
    (longitude n X Y).1 *ᵥ u = u := by
  have key : ∀ (X Y : SL(2, ℂ)) (a b : ℂ), X.1 *ᵥ u = a • u → Y.1 *ᵥ u = b • u →
      (word X Y).1 *ᵥ u = u := by
    intro X Y a b hX hY
    have hi : ∀ (M : SL(2, ℂ)) (c : ℂ), M.1 *ᵥ u = c • u → (M⁻¹).1 *ᵥ u = c⁻¹ • u := by
      intro M c h
      have hc := TrefoilGroup.eigenvalue_ne_zero hu h
      have e := congrArg ((M⁻¹).1 *ᵥ ·) h
      simp only [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mulVec, mulVec_smul] at e
      rw [eq_inv_smul_iff₀ hc]
      exact e.symm
    have ha := TrefoilGroup.eigenvalue_ne_zero hu hX
    have hb := TrefoilGroup.eigenvalue_ne_zero hu hY
    simp only [word, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hX, hY, hi X a hX, hi Y b hY,
      mulVec_smul, smul_smul]
    rw [show a * (b⁻¹ * (a⁻¹ * b)) = 1 by field_simp, one_smul]
  rw [longitude, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
    zpow_mulVec_of_fixed (key X Y a b hX hY), zpow_mulVec_of_fixed (key Y X b a hY hX)]

/-- Two elements of equal trace without a common eigenvector become triangular with
off-diagonal entries `1` and `z` in a basis that starts at a given eigenvector. -/
theorem exists_triangular {X Y : SL(2, ℂ)} {v : Fin 2 → ℂ} {m : ℂ} (hv : v ≠ 0)
    (hm : X.1 *ᵥ v = m • v) (htr : Y.1.trace = X.1.trace) :
    (∃ (u : Fin 2 → ℂ) (a b : ℂ), u ≠ 0 ∧ X.1 *ᵥ u = a • u ∧ Y.1 *ᵥ u = b • u) ∨
    ∃ (P : SL(2, ℂ)) (z : ℂ), (P⁻¹ * X * P).1 = !![m, 1; 0, m⁻¹] ∧
      (P⁻¹ * Y * P).1 = !![m, 0; z, m⁻¹] ∧
      ∀ (M : SL(2, ℂ)) (l : ℂ), M.1 *ᵥ v = l • v →
        (P⁻¹ * M * P).1 *ᵥ ![1, 0] = l • ![1, 0] := by
  have hm0 := TrefoilGroup.eigenvalue_ne_zero hv hm
  obtain ⟨w, hw0, hw⟩ := TrefoilGroup.exists_eigenvector (M := Y) (a := m⁻¹) (by
    have hd := (TrefoilGroup.det_sub_smul_one X m).symm.trans (exists_mulVec_eq_zero_iff.1
      ⟨v, hv, by rw [sub_mulVec, hm, smul_mulVec, one_mulVec, sub_self]⟩)
    rw [htr]; field_simp; linear_combination hd)
  rcases eq_or_ne (v 0 * w 1 - w 0 * v 1) 0 with hd | hd
  · -- the two eigenvectors span one line
    refine .inl ⟨w, m, m⁻¹, hw0, ?_, hw⟩
    have hvw : ∀ i j, v i * w j = v j * w i := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        first | rfl | linear_combination hd | linear_combination -hd
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
    have e : w = (w i / v i) • v := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
      linear_combination hvw i j
    rw [e, mulVec_smul, hm, smul_comm]
  set d := v 0 * w 1 - w 0 * v 1 with hdd
  -- conjugations by matrices with columns along `v` and `w`
  have key : ∀ c : ℂ, c ≠ 0 → ∃ P : SL(2, ℂ), P.1 *ᵥ ![1, 0] = (c / d) • v ∧
      P.1 *ᵥ ![0, 1] = c⁻¹ • w := fun c hc => by
    refine ⟨⟨!![c / d * v 0, c⁻¹ * w 0; c / d * v 1, c⁻¹ * w 1], ?_⟩, ?_, ?_⟩
    · rw [det_fin_two_of]; field_simp; linear_combination -hdd
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  have hconj : ∀ (P M : SL(2, ℂ)) (e u : Fin 2 → ℂ) (c r : ℂ), M.1 *ᵥ u = c • u →
      P.1 *ᵥ e = r • u → (P⁻¹ * M * P).1 *ᵥ e = c • e := fun P M e u c r h he => by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, he,
      mulVec_smul, ← mulVec_mulVec, h, mulVec_smul, smul_comm, ← mulVec_smul, ← he,
      mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mulVec]
  have shape : ∀ (P : SL(2, ℂ)) (c : ℂ), P.1 *ᵥ ![1, 0] = (c / d) • v →
      P.1 *ᵥ ![0, 1] = c⁻¹ • w →
      (P⁻¹ * X * P).1 = !![m, (P⁻¹ * X * P).1 0 1; 0, m⁻¹] ∧
      (P⁻¹ * Y * P).1 = !![m, 0; (P⁻¹ * Y * P).1 1 0, m⁻¹] := by
    intro P c e0 e1
    have cX := hconj P X _ v m _ hm e0
    have cY := hconj P Y _ w m⁻¹ _ hw e1
    have X00 : (P⁻¹ * X * P).1 0 0 = m := by simpa [mulVec, dotProduct] using congrFun cX 0
    have X10 : (P⁻¹ * X * P).1 1 0 = 0 := by simpa [mulVec, dotProduct] using congrFun cX 1
    have Y01 : (P⁻¹ * Y * P).1 0 1 = 0 := by simpa [mulVec, dotProduct] using congrFun cY 0
    have Y11 : (P⁻¹ * Y * P).1 1 1 = m⁻¹ := by simpa [mulVec, dotProduct] using congrFun cY 1
    have dX := (P⁻¹ * X * P).2
    have dY := (P⁻¹ * Y * P).2
    rw [det_fin_two, X00, X10] at dX
    rw [det_fin_two, Y01, Y11] at dY
    have X11 : (P⁻¹ * X * P).1 1 1 = m⁻¹ := by field_simp; linear_combination dX
    have Y00 : (P⁻¹ * Y * P).1 0 0 = m := by field_simp at dY; linear_combination dY
    constructor
    · conv_lhs => rw [eta_fin_two (P⁻¹ * X * P).1, X00, X10, X11]
    · conv_lhs => rw [eta_fin_two (P⁻¹ * Y * P).1, Y00, Y01, Y11]
  obtain ⟨P₁, e0, e1⟩ := key 1 one_ne_zero
  obtain ⟨hX1, -⟩ := shape P₁ 1 e0 e1
  set a := (P₁⁻¹ * X * P₁).1 0 1 with ha
  rcases eq_or_ne a 0 with ha0 | ha0
  · refine .inl ⟨w, m⁻¹, m⁻¹, hw0, ?_, hw⟩
    have h := congrArg (P₁.1 *ᵥ ·) (show (P₁⁻¹ * X * P₁).1 *ᵥ ![0, 1] = m⁻¹ • ![0, 1] by
      ext i; fin_cases i <;> simp [hX1, ha0])
    rwa [mulVec_smul, e1, inv_one, one_smul, mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      show P₁ * (P₁⁻¹ * X * P₁) = X * P₁ by group, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
      e1, inv_one, one_smul] at h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have hc0 : c ≠ 0 := fun h => ha0 (by simp [← hc, h])
  obtain ⟨P, f0, f1⟩ := key c hc0
  obtain ⟨hX, hY⟩ := shape P c f0 f1
  refine .inr ⟨P, (P⁻¹ * Y * P).1 1 0, ?_, hY, fun M l hl => hconj P M _ v l _ hl f0⟩
  -- rescaling divides the corner by `c ^ 2`
  have hQ : P.1 = P₁.1 * !![c, 0; 0, c⁻¹] := by
    ext i j
    have h0 := congrFun e0 i
    have h1 := congrFun e1 i
    have g0 := congrFun f0 i
    have g1 := congrFun f1 i
    simp [mulVec, dotProduct] at h0 h1 g0 g1
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, g0, g1] <;> ring
  have h01 : (P⁻¹ * X * P).1 0 1 = 1 := by
    have hQX : !![c, 0; 0, c⁻¹] * (P⁻¹ * X * P).1 = (P₁⁻¹ * X * P₁).1 * !![c, 0; 0, c⁻¹] := by
      have h : P.1 * (P⁻¹ * X * P).1 = X.1 * P.1 := by
        rw [← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
        exact congrArg _ (by group)
      rw [hQ, mul_assoc] at h
      calc !![c, 0; 0, c⁻¹] * (P⁻¹ * X * P).1
          = (P₁⁻¹).1 * (P₁.1 * (!![c, 0; 0, c⁻¹] * (P⁻¹ * X * P).1)) := by
            rw [← mul_assoc (P₁⁻¹).1, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
              SpecialLinearGroup.coe_one, one_mul]
        _ = _ := by
          rw [h, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
          simp [mul_assoc]
    rw [hX, hX1] at hQX
    generalize (P⁻¹ * X * P).1 0 1 = t at hQX ⊢
    have h := congrFun (congrFun hQX 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [← hc] at h
    field_simp at h
    exact h
  rw [hX, h01]

variable {n : ℤ} {G : Type*} [Group G] {x y : G}

/-- The eigenvalue pairs lie on `l = 1` or on the cleared Riley polynomial. -/
theorem eigenvalueSet_subset (hn : n ≠ 0) (hrel : word x y ^ n * x = y * word x y ^ n) {l m : ℂ}
    (hp : (l, m) ∈ eigenvalueSet x (longitude n x y)) :
    l ≠ 0 ∧ m ≠ 0 ∧
      (l = 1 ∨ (clearedRiley n).eval₂ (eval₂RingHom (Int.castRingHom ℂ) m) l = 0) := by
  obtain ⟨ρ, v, hv, hl, hm⟩ := hp
  simp only at hl hm
  rw [map_longitude] at hl
  have hXY := congrArg ρ hrel
  simp only [map_mul, map_zpow, map_word] at hXY
  set X := ρ x
  set Y := ρ y
  have hm0 := TrefoilGroup.eigenvalue_ne_zero hv hm
  refine ⟨TrefoilGroup.eigenvalue_ne_zero hv hl, hm0, ?_⟩
  have htr : Y.1.trace = X.1.trace := by
    rw [show Y = word X Y ^ n * X * (word X Y ^ n)⁻¹ from eq_mul_inv_of_mul_eq hXY.symm,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, trace_mul_comm, ← mul_assoc,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]
  rcases exists_triangular hv hm htr with ⟨u, a, b, hu, hXu, hYu⟩ | ⟨P, z, hA, hB, hP⟩
  · exact .inl (TrefoilGroup.eq_one_of_fixed hu hv (longitude_mulVec_common n hu hXu hYu) hl)
  right
  set f : SL(2, ℂ) →* SL(2, ℂ) := (MulAut.conj P⁻¹).toMonoidHom
  have hf : ∀ M, f M = P⁻¹ * M * P := fun M => by simp [f]
  rw [← hf] at hA hB
  have hrel' : word (f X) (f Y) ^ n * f X = f Y * word (f X) (f Y) ^ n := by
    simpa only [map_mul, map_zpow, map_word] using congrArg f hXY
  have hr : riley n (m ^ 2 + m⁻¹ ^ 2) z = 0 := by
    rw [← relation_apply_zero_one (n := n) hm0 hA hB, hrel', sub_self]
  obtain ⟨l', hl', he⟩ := exists_longitude_mulVec hm0 hA hB hr
  have hl'' : (longitude n (f X) (f Y)).1 *ᵥ ![1, 0] = l • ![1, 0] := by
    rw [← map_longitude, hf]
    exact hP _ _ hl
  obtain rfl : l' = l :=
    smul_left_injective ℂ (show (![1, 0] : Fin 2 → ℂ) ≠ 0 by simp) (hl'.symm.trans hl'')
  have hadd : (l' + m ^ 2) * (m - m⁻¹ + z * m⁻¹) = (m ^ 4 - 1) * m⁻¹ := by
    field_simp at he ⊢
    linear_combination he
  by_cases h : l' + m ^ 2 = 0
  · rw [h, zero_mul, eq_comm, mul_eq_zero, or_iff_left (inv_ne_zero hm0)] at hadd
    rw [eq_neg_of_add_eq_zero_left h, eval₂_clearedRiley_neg_sq hn hm0, hadd, zero_pow, zero_mul]
    unfold rileyDegree
    split_ifs <;> omega
  · have hz : (l' - 1) * (1 - m ^ 2) / (l' + m ^ 2) = z := by
      rw [div_eq_iff h]
      field_simp at he
      linear_combination -he
    rw [eval₂_clearedRiley hn hm0 h, hz, hr, zero_mul, zero_mul]

/-- The pairs on `l = 1` and, for `m ^ 4 ≠ 1`, on the cleared Riley polynomial are eigenvalue
pairs. -/
theorem mem_eigenvalueSet (hn : n ≠ 0)
    (hlift : ∀ a b : SL(2, ℂ), word a b ^ n * a = b * word a b ^ n →
      ∃ f : G →* SL(2, ℂ), f x = a ∧ f y = b) {l m : ℂ} (hm : m ≠ 0)
    (h : l = 1 ∨
      m ^ 4 ≠ 1 ∧ (clearedRiley n).eval₂ (eval₂RingHom (Int.castRingHom ℂ) m) l = 0) :
    (l, m) ∈ eigenvalueSet x (longitude n x y) := by
  rcases h with rfl | ⟨h4, h⟩
  · let A : SL(2, ℂ) := ⟨!![m, 0; 0, m⁻¹], by simp [det_fin_two_of, hm]⟩
    have hA : A.1 *ᵥ ![1, 0] = m • ![1, 0] := by ext i; fin_cases i <;> simp [A]
    obtain ⟨ρ, hx, hy⟩ := hlift A A (by simp [word])
    refine ⟨ρ, ![1, 0], by simp, ?_, by rw [hx, hA]⟩
    rw [map_longitude, hx, hy, one_smul]
    exact longitude_mulVec_common n (by simp) hA hA
  · have hne : l + m ^ 2 ≠ 0 := fun h0 => by
      rw [eq_neg_of_add_eq_zero_left h0, eval₂_clearedRiley_neg_sq hn hm] at h
      simp [hm, sub_eq_zero, h4] at h
    rw [eval₂_clearedRiley hn hm hne] at h
    simp only [mul_eq_zero, pow_eq_zero_iff', hne, pow_eq_zero_iff two_ne_zero, hm, false_and,
      or_false] at h
    set z := (l - 1) * (1 - m ^ 2) / (l + m ^ 2) with hz
    let A : SL(2, ℂ) := ⟨!![m, 1; 0, m⁻¹], by simp [det_fin_two_of, hm]⟩
    let B : SL(2, ℂ) := ⟨!![m, 0; z, m⁻¹], by simp [det_fin_two_of, hm]⟩
    obtain ⟨ρ, hx, hy⟩ := hlift A B (relation_of_riley hm rfl rfl h)
    obtain ⟨l', hl', he⟩ := exists_longitude_mulVec (A := A) (B := B) hm rfl rfl h
    have hl : l * (m - m⁻¹ + z * m⁻¹) = -(m⁻¹ - m + m * z) := by
      have hz' : z * (l + m ^ 2) = (l - 1) * (1 - m ^ 2) := div_mul_cancel₀ _ hne
      field_simp
      linear_combination hz'
    obtain rfl : l' = l := mul_right_cancel₀ (offDiag_ne_zero hm h) (he.trans hl.symm)
    refine ⟨ρ, ![1, 0], by simp, ?_, ?_⟩
    · rw [map_longitude, hx, hy]
      exact hl'
    · rw [hx]
      ext i; fin_cases i <;> simp [A]

end Canon.CharacterVariety.TwistKnot

end
