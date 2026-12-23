import Canon.Lemmas.QuantumTorus.RankTwoSequence
import Mathlib.Tactic.Module

/-!
# The polygon relations for quantum mutations in rank two

A quantum mutation changes the family `E` of the monomials of a quantum torus to the family
`x ↦ (F_(τ x) (E a))⁻¹ * E (M x)`, where `a` is the direction of the mutation, `M` a monomial
change of lattice and `F` the dilogarithm ratio. This file follows infinitely many such steps,
each followed by an exchange of two directions `a` and `b`, for an exchange matrix that has the
entries `-p` and `1` at the two directions.

For `p = 1`, `2`, `3` the family returns after `5`, `6`, `8` steps. By the periods of
`Skein.IsRankTwoSequence` this holds for the monomials of `a` and `b`. Every vector of the lattice
is, up to a combination of `a` and `b`, orthogonal to `b` and of small product with `a`, and for
such a vector every second step multiplies the monomial by one factor.

## Main definitions and results

* `Skein.IsRankTwoRun`: the sequences of families.
* `Skein.IsRankTwoRun.eq_five`, `Skein.IsRankTwoRun.eq_six`, `Skein.IsRankTwoRun.eq_eight`: the
  polygon relations.
-/

namespace Skein

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D] {L : Type*}
  [AddCommGroup L]

/-- A sequence of families `E n` of elements of a division algebra, twisted by forms `ω n` of a
lattice, each obtained from the one before by a quantum mutation in the direction `a` followed by
the exchange of `a` and `b`. The dilogarithm ratios have the parameters `t ^ c` for even `n` and
`t ^ (p c)` for odd `n`. -/
structure IsRankTwoRun (t : Kˣ) (p : ℕ) (c : ℤ) (a b : L) (ω : ℕ → L →+ L →+ ℤ)
    (M : ℕ → L →+ L) (τ : ℕ → L → ℤ) (E : ℕ → L → D) : Prop where
  /-- The families are twisted by the forms. -/
  twisted : ∀ n, IsTwisted t (ω n) (E n)
  /-- The forms are alternating. -/
  form_self : ∀ n x, ω n x x = 0
  /-- The changes of lattice preserve the forms. -/
  form_map : ∀ n x y, ω n (M n x) (M n y) = ω (n + 1) x y
  /-- The product of the two directions. -/
  form_fst_snd : ∀ n, ω n a b = p * c
  /-- The first direction goes to the second one. -/
  map_fst : ∀ n, M n a = b
  /-- The second direction goes to the opposite of the first one. -/
  map_snd : ∀ n, M n b = -a
  /-- Every vector is moved by a combination of the two directions. -/
  exists_map_eq : ∀ n x, ∃ i j : ℤ, M n x = x + (i • a + j • b)
  /-- The indices of the dilogarithm ratios. -/
  form_snd : ∀ n x, ω (n + 1) x b = -((if Even n then c else p * c) * τ n x)
  /-- The quantum mutation. -/
  apply_succ : ∀ n x, E (n + 1) x =
    (dilogRatio (t ^ (if Even n then c else p * c)) (E n a) (τ n x))⁻¹ * E n (M n x)

namespace IsRankTwoRun

variable {t : Kˣ} {p : ℕ} {c : ℤ} {a b : L} {ω : ℕ → L →+ L →+ ℤ} {M : ℕ → L →+ L}
  {τ : ℕ → L → ℤ} {E : ℕ → L → D}

/-- On the vectors orthogonal to the second direction a step is monomial. -/
theorem apply_succ_of_form_eq_zero (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) (hc : c ≠ 0)
    {n : ℕ} {x : L} (hx : ω (n + 1) x b = 0) : E (n + 1) x = E n (M n x) := by
  have hs : (if Even n then c else p * c) ≠ 0 := by
    split_ifs
    · exact hc
    · exact mul_ne_zero (Int.natCast_ne_zero.2 hp) hc
  have h1 := h.form_snd n x
  rw [hx, zero_eq_neg] at h1
  rw [h.apply_succ, (mul_eq_zero.1 h1).resolve_left hs, dilogRatio_zero, inv_one, one_mul]

/-- The monomial of the first direction in terms of that of the second one after the next step. -/
theorem apply_fst (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    E n a = (E (n + 1) b)⁻¹ := by
  rw [h.apply_succ_of_form_eq_zero hp hc (h.form_self _ _), h.map_snd,
    (h.twisted n).map_neg (h.form_self n), inv_inv]

/-- The inverses of the monomials of the second direction form a rank two sequence. -/
theorem isRankTwoSequence (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) (hc : c ≠ 0) :
    IsRankTwoSequence (t ^ (-c)) p fun n => (E n b)⁻¹ where
  ne_zero n := inv_ne_zero ((h.twisted n).ne_zero b)
  comm n := by
    rw [← h.apply_fst hp hc, ← (h.twisted n).map_neg (h.form_self n),
      (h.twisted n).mul_comm', Units.smul_def, ← zpow_mul]
    congr 3
    rw [map_neg, map_neg, AddMonoidHom.neg_apply, h.form_fst_snd,
      form_antisymm (h.form_self n) b a, h.form_fst_snd]
    ring
  mul_of_even n hn := by
    have h1 := h.form_snd n a
    rw [h.form_fst_snd, if_pos hn] at h1
    have h2 : τ n a = -(p : ℤ) := mul_left_cancel₀ hc (by linear_combination h1)
    rw [← h.apply_fst hp hc (n + 1), ← h.apply_fst hp hc n, h.apply_succ, h.map_fst, h2,
      dilogRatio_neg_natCast, inv_inv, dilogPoly_smul_neg, if_pos hn,
      mul_inv_cancel_right₀ ((h.twisted n).ne_zero b), zpow_neg]
  mul_of_odd n hn := by
    have h1 := h.form_snd n a
    have hn' : ¬Even n := Nat.not_even_iff_odd.2 hn
    rw [h.form_fst_snd, if_neg hn'] at h1
    have h2 : τ n a = -1 := mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.2 hp) hc)
      (by linear_combination h1)
    rw [← h.apply_fst hp hc (n + 1), ← h.apply_fst hp hc n, h.apply_succ, h.map_fst, h2,
      dilogRatio_neg_one, if_neg hn', inv_inv, mul_inv_cancel_right₀ ((h.twisted n).ne_zero b),
      ← zpow_mul, Units.smul_def, ← zpow_neg]
    congr 5
    ring

/-- Two steps on a vector orthogonal to the second direction: the monomial is multiplied by one
dilogarithm ratio, and the product with the first direction changes its sign. -/
theorem two_steps (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : Even n) {y : L} {s : ℤ} (hb : ω (n + 2) y b = 0) (ha : ω (n + 2) y a = c * s) :
    ∃ z, (∃ i j : ℤ, z = y + (i • a + j • b)) ∧ ω n z b = 0 ∧ ω n z a = c * -s ∧
      E (n + 2) y = (dilogRatio (t ^ c) (E n a) (-s))⁻¹ * E n z := by
  obtain ⟨i, j, h1⟩ := h.exists_map_eq (n + 1) y
  obtain ⟨i', j', h2⟩ := h.exists_map_eq n (M (n + 1) y)
  have h3 : ω (n + 1) (M (n + 1) y) b = c * s := by
    rw [← h.map_fst (n + 1), h.form_map, ha]
  have h4 : τ n (M (n + 1) y) = -s := by
    have h5 := h.form_snd n (M (n + 1) y)
    rw [h3, if_pos hn] at h5
    exact mul_left_cancel₀ hc (by linear_combination h5)
  refine ⟨M n (M (n + 1) y), ⟨i + i', j + j', ?_⟩, ?_, ?_, ?_⟩
  · rw [h2, h1]
    module
  · rw [← h.map_fst n, h.form_map, ← neg_neg a, ← h.map_snd (n + 1), map_neg, h.form_map, hb,
      neg_zero]
  · rw [← neg_neg a, ← h.map_snd n, map_neg, h.form_map, h3, mul_neg]
  · rw [h.apply_succ_of_form_eq_zero hp hc hb, h.apply_succ, h4, if_pos hn]

/-- The products of a vector, moved by a combination of the two directions, with them. -/
theorem form_add (h : IsRankTwoRun t p c a b ω M τ E) (y : L) (i j : ℤ) :
    ω 0 (y + (i • a + j • b)) a = ω 0 y a - j * (p * c) ∧
      ω 0 (y + (i • a + j • b)) b = ω 0 y b + i * (p * c) := by
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, h.form_self,
    h.form_fst_snd, form_antisymm (h.form_self 0) b a, smul_eq_mul]
  constructor <;> ring

/-- All steps are monomial on a vector orthogonal to the two directions. -/
theorem steps_of_form_eq_zero (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) (hc : c ≠ 0)
    (n : ℕ) : ∀ y, ω n y a = 0 → ω n y b = 0 →
      ∃ z, (∃ i j : ℤ, z = y + (i • a + j • b)) ∧ ω 0 z a = 0 ∧ ω 0 z b = 0 ∧ E n y = E 0 z := by
  induction n with
  | zero => exact fun y ha hb => ⟨y, ⟨0, 0, by simp⟩, ha, hb, rfl⟩
  | succ n ih =>
    intro y ha hb
    obtain ⟨i, j, h1⟩ := h.exists_map_eq n y
    obtain ⟨z, ⟨i', j', h2⟩, h3, h4, h5⟩ := ih (M n y)
      (by rw [← neg_neg a, ← h.map_snd n, map_neg, h.form_map, hb, neg_zero])
      (by rw [← h.map_fst n, h.form_map, ha])
    refine ⟨z, ⟨i + i', j + j', ?_⟩, h3, h4, ?_⟩
    · rw [h2, h1]
      module
    · rw [h.apply_succ_of_form_eq_zero hp hc hb, h5]

/-- The monomial of a vector orthogonal to the two directions returns with the form. -/
theorem eq_of_form_eq_zero (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : ω n = ω 0) {y : L} (ha : ω n y a = 0) (hb : ω n y b = 0) : E n y = E 0 y := by
  obtain ⟨z, ⟨i, j, rfl⟩, h3, h4, h5⟩ := h.steps_of_form_eq_zero hp hc n y ha hb
  have hpc : (p * c : ℤ) ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.2 hp) hc
  obtain ⟨h6, h7⟩ := h.form_add y i j
  rw [hn] at ha hb
  rw [h3, ha] at h6
  rw [h4, hb] at h7
  have hj : j = 0 := (mul_eq_zero.1 (by linear_combination h6)).resolve_right hpc
  have hi : i = 0 := (mul_eq_zero.1 (by linear_combination -h7)).resolve_right hpc
  rw [h5, hi, hj]
  simp

/-- The inverse of the dilogarithm ratio at `1`. -/
theorem inv_dilogRatio_one (x : D) :
    (dilogRatio (t ^ c) x 1)⁻¹ = (1 + (t ^ (-c)) ^ (-1 : ℤ) • x)⁻¹ := by
  rw [dilogRatio_one, ← zpow_mul, Units.smul_def]
  congr 5
  ring

/-- The inverse of the dilogarithm ratio at `-1`. -/
theorem inv_dilogRatio_neg_one (x : D) :
    (dilogRatio (t ^ c) x (-1))⁻¹ = 1 + (t ^ (-c)) ^ (1 : ℤ) • x := by
  rw [dilogRatio_neg_one, inv_inv, zpow_one, Units.smul_def, zpow_neg]

/-- For `p = 2`, the monomial of a vector orthogonal to `b` with the product `c` with `a`. -/
theorem eq_six_of_form_eq (h : IsRankTwoRun t 2 c a b ω M τ E) (hc : c ≠ 0) (h6 : ω 6 = ω 0)
    {y : L} (ha : ω 6 y a = c) (hb : ω 6 y b = 0) : E 6 y = E 0 y := by
  have hp : (2 : ℕ) ≠ 0 := two_ne_zero
  obtain ⟨z₁, ⟨i₁, j₁, f₁⟩, hb₁, ha₁, e₁⟩ := h.two_steps hp hc (n := 4) (by grind) hb
    (ha.trans (mul_one c).symm)
  obtain ⟨z₂, ⟨i₂, j₂, f₂⟩, hb₂, ha₂, e₂⟩ := h.two_steps hp hc (n := 2) (by grind) hb₁ ha₁
  obtain ⟨z₃, ⟨i₃, j₃, f₃⟩, hb₃, ha₃, e₃⟩ := h.two_steps hp hc (n := 0) (by grind) hb₂ ha₂
  have hz : z₃ = y + ((i₁ + i₂ + i₃) • a + (j₁ + j₂ + j₃) • b) := by
    rw [f₃, f₂, f₁]
    module
  rw [h6] at ha hb
  have hpc : ((2 : ℕ) * c : ℤ) ≠ 0 := mul_ne_zero two_ne_zero hc
  obtain ⟨g₁, g₂⟩ := h.form_add y (i₁ + i₂ + i₃) (j₁ + j₂ + j₃)
  rw [← hz, ha₃, ha] at g₁
  rw [← hz, hb₃, hb] at g₂
  have hi : i₁ + i₂ + i₃ = 0 := (mul_eq_zero.1 (by linear_combination -g₂)).resolve_right hpc
  have hj : j₁ + j₂ + j₃ = 1 := mul_right_cancel₀ hpc (by push_cast; linear_combination g₁)
  rw [hi, hj, zero_smul, one_smul, zero_add, add_comm] at hz
  have hby : ω 0 b y = 0 := by rw [form_antisymm (h.form_self 0), hb, neg_zero]
  rw [neg_neg] at e₂ e₃
  rw [e₁, e₂, e₃, inv_dilogRatio_one, inv_dilogRatio_neg_one, inv_dilogRatio_neg_one,
    h.apply_fst hp hc, h.apply_fst hp hc, h.apply_fst hp hc, ← mul_assoc, ← mul_assoc,
    (h.isRankTwoSequence hp hc).hexagon, hz, (h.twisted 0).map_add, hby, neg_zero, zpow_zero,
    Units.val_one, one_smul, inv_mul_cancel_left₀ ((h.twisted 0).ne_zero b)]

/-- For `p = 3`, the monomial of a vector orthogonal to `b` with the product `-c` with `a`. -/
theorem eq_eight_of_form_eq (h : IsRankTwoRun t 3 c a b ω M τ E) (hc : c ≠ 0) (h8 : ω 8 = ω 0)
    {y : L} (ha : ω 8 y a = -c) (hb : ω 8 y b = 0) : E 8 y = E 0 y := by
  have hp : (3 : ℕ) ≠ 0 := three_ne_zero
  obtain ⟨z₁, ⟨i₁, j₁, f₁⟩, hb₁, ha₁, e₁⟩ := h.two_steps hp hc (n := 6) (by grind) hb
    (ha.trans (mul_neg_one c).symm)
  obtain ⟨z₂, ⟨i₂, j₂, f₂⟩, hb₂, ha₂, e₂⟩ := h.two_steps hp hc (n := 4) (by grind) hb₁ ha₁
  obtain ⟨z₃, ⟨i₃, j₃, f₃⟩, hb₃, ha₃, e₃⟩ := h.two_steps hp hc (n := 2) (by grind) hb₂ ha₂
  obtain ⟨z₄, ⟨i₄, j₄, f₄⟩, hb₄, ha₄, e₄⟩ := h.two_steps hp hc (n := 0) (by grind) hb₃ ha₃
  have hz : z₄ = y + ((i₁ + i₂ + i₃ + i₄) • a + (j₁ + j₂ + j₃ + j₄) • b) := by
    rw [f₄, f₃, f₂, f₁]
    module
  rw [h8] at ha hb
  have hpc : ((3 : ℕ) * c : ℤ) ≠ 0 := mul_ne_zero three_ne_zero hc
  obtain ⟨g₁, g₂⟩ := h.form_add y (i₁ + i₂ + i₃ + i₄) (j₁ + j₂ + j₃ + j₄)
  rw [← hz, ha₄, ha] at g₁
  rw [← hz, hb₄, hb] at g₂
  have hi : i₁ + i₂ + i₃ + i₄ = 0 :=
    (mul_eq_zero.1 (by linear_combination -g₂)).resolve_right hpc
  have hj : j₁ + j₂ + j₃ + j₄ = 0 :=
    (mul_eq_zero.1 (by linear_combination g₁)).resolve_right hpc
  rw [hi, hj, zero_smul, zero_smul, add_zero, add_zero] at hz
  simp only [neg_neg] at e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄, inv_dilogRatio_one, inv_dilogRatio_one, inv_dilogRatio_neg_one,
    inv_dilogRatio_neg_one, h.apply_fst hp hc, h.apply_fst hp hc, h.apply_fst hp hc,
    h.apply_fst hp hc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    (h.isRankTwoSequence hp hc).octagon, one_mul, hz]

/-- The family returns if the monomials of the two directions return, and those of the vectors
orthogonal to `b` with one of the products `0`, `c`, …, `(p - 1) c` with `a`. -/
theorem eq_of_forall_lt (h : IsRankTwoRun t p c a b ω M τ E) (hp : p ≠ 0) {n : ℕ}
    (hn : ω (n + 2) = ω 0) (hs : (if Even n then c else p * c) = c)
    (hs' : (if Even (n + 1) then c else p * c) = p * c) (ha : E (n + 2) a = E 0 a)
    (hb : E (n + 2) b = E 0 b)
    (H : ∀ (y : L) (s : ℤ), 0 ≤ s → s < p → ω (n + 2) y a = c * s → ω (n + 2) y b = 0 →
      E (n + 2) y = E 0 y)
    (x : L) : E (n + 2) x = E 0 x := by
  have h1 := h.form_snd (n + 1) x
  have h2 := h.form_snd n (M (n + 1) x)
  rw [hs, ← h.map_fst (n + 1), h.form_map] at h2
  rw [hs'] at h1
  set i := τ (n + 1) x
  set m := -τ n (M (n + 1) x) with hm
  have hp' : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp
  obtain ⟨h3, h4⟩ := h.form_add x i (m / p)
  rw [← hn] at h3 h4
  have ht : IsTwisted t (ω (n + 2)) (E 0) := hn ▸ h.twisted 0
  have h5 := H (x + (i • a + (m / p) • b)) (m % p) (Int.emod_nonneg _ hp')
    (Int.emod_lt_of_pos _ (by omega))
    (by
      rw [h3, h2]
      linear_combination (-c) * Int.emod_add_mul_ediv m p - c * hm)
    (by rw [h4, h1]; ring)
  have h6 := (h.twisted (n + 2)).eq_zsmul ht (h.form_self (n + 2)) ha (-i)
  have h7 := (h.twisted (n + 2)).eq_zsmul ht (h.form_self (n + 2)) hb (-(m / p))
  have h8 := (h.twisted (n + 2)).eq_add ht ((h.twisted (n + 2)).eq_add ht h5 h6) h7
  have h9 : x + (i • a + (m / p) • b) + -i • a + -(m / p) • b = x := by module
  rwa [h9] at h8

/-- **The pentagon relation**: for `p = 1` the family returns after five steps. -/
theorem eq_five (h : IsRankTwoRun t 1 c a b ω M τ E) (hc : c ≠ 0) (h5 : ω 5 = ω 0) (x : L) :
    E 5 x = E 0 x := by
  have hp : (1 : ℕ) ≠ 0 := one_ne_zero
  obtain ⟨h1, h2⟩ := (h.isRankTwoSequence hp hc).pentagon_period
  refine h.eq_of_forall_lt (n := 3) hp h5 (by simp) (by simp)
    (by rw [h.apply_fst hp hc, h.apply_fst hp hc, h1]) (inv_injective h2)
    (fun y s hs hs' ha hb => ?_) x
  obtain rfl : s = 0 := by push_cast at hs'; omega
  exact h.eq_of_form_eq_zero hp hc h5 (by rw [ha, mul_zero]) hb

/-- **The hexagon relation**: for `p = 2` the family returns after six steps. -/
theorem eq_six (h : IsRankTwoRun t 2 c a b ω M τ E) (hc : c ≠ 0) (h6 : ω 6 = ω 0) (x : L) :
    E 6 x = E 0 x := by
  have hp : (2 : ℕ) ≠ 0 := two_ne_zero
  have hw := h.isRankTwoSequence hp hc
  refine h.eq_of_forall_lt (n := 4) hp h6 (if_pos (by grind)) (if_neg (by grind))
    (by rw [h.apply_fst hp hc, h.apply_fst hp hc]; exact hw.hexagon_period (n := 1) (by grind))
    (inv_injective (hw.eq_zero_of_odd (by grind) fun n hn => hw.hexagon_period hn))
    (fun y s hs hs' ha hb => ?_) x
  obtain rfl | rfl : s = 0 ∨ s = 1 := by push_cast at hs'; omega
  · exact h.eq_of_form_eq_zero hp hc h6 (by rw [ha, mul_zero]) hb
  · exact h.eq_six_of_form_eq hc h6 (by rw [ha, mul_one]) hb

/-- **The octagon relation**: for `p = 3` the family returns after eight steps. -/
theorem eq_eight (h : IsRankTwoRun t 3 c a b ω M τ E) (hc : c ≠ 0) (h8 : ω 8 = ω 0) (x : L) :
    E 8 x = E 0 x := by
  have hp : (3 : ℕ) ≠ 0 := three_ne_zero
  have hw := h.isRankTwoSequence hp hc
  have ht : IsTwisted t (ω 8) (E 0) := h8 ▸ h.twisted 0
  have hb8 : E 8 b = E 0 b :=
    inv_injective (hw.eq_zero_of_odd (by grind) fun n hn => hw.octagon_period hn)
  refine h.eq_of_forall_lt (n := 6) hp h8 (if_pos (by grind)) (if_neg (by grind))
    (by rw [h.apply_fst hp hc, h.apply_fst hp hc]; exact hw.octagon_period (n := 1) (by grind)) hb8
    (fun y s hs hs' ha hb => ?_) x
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by push_cast at hs'; omega
  · exact h.eq_of_form_eq_zero hp hc h8 (by rw [ha, mul_zero]) hb
  · have h1 := h.eq_eight_of_form_eq hc h8 (y := -y)
      (by rw [map_neg, AddMonoidHom.neg_apply, ha, mul_one])
      (by rw [map_neg, AddMonoidHom.neg_apply, hb, neg_zero])
    have h2 := (h.twisted 8).eq_neg ht (h.form_self 8) h1
    rwa [neg_neg] at h2
  · have h1 := h.eq_eight_of_form_eq hc h8 (y := y + b)
      (by
        rw [map_add, AddMonoidHom.add_apply, ha, form_antisymm (h.form_self 8) b a,
          h.form_fst_snd]
        push_cast
        ring)
      (by rw [map_add, AddMonoidHom.add_apply, hb, h.form_self, add_zero])
    have h2 := (h.twisted 8).eq_add ht h1 ((h.twisted 8).eq_neg ht (h.form_self 8) hb8)
    rwa [add_neg_cancel_right] at h2

end IsRankTwoRun

end Skein
