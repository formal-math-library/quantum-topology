import Canon.Lemmas.ModularGroup.Level

/-!
# An abstract congruence lemma for actions of the modular group

Let `SL(2, ℤ)` act on a set `X`, let `n : X`, and let `ΘL ΘR : ℕ → ℕ → X` be two families of
points that the generators `S` and `T` move as

* `ΘL 1 0 = n`,
* `ΘL m (l + m) = T • ΘL m l` for `m ≥ 1`,
* `ΘR l (m + l) = T⁻¹ • ΘR l m` for `l ≥ 1`,
* `ΘR l m = S⁻¹ • ΘL m l` for `m, l ≥ 1`,

and suppose that the lower unitriangular matrices `S * T ^ c * S⁻¹` fix `n`.  Then Euclid's
algorithm computes both families: `ΘL m l = g • n` for every `g` with second column `(l, m)ᵀ`
(`ModularGroup.thetaL_eq_smul`) and `ΘR l m = g • n` for every `g` with second column
`(m, -l)ᵀ` (`ModularGroup.thetaR_eq_smul`).

If moreover `T ^ N` acts trivially on `X` and the second family has the symmetry
`ΘR l (a * m) = ΘR l m` for coprime `l`, `m` and every `a ≡ 1` modulo `N` prime to `l`, then
the principal congruence subgroup `Γ(N)` fixes `n` (`ModularGroup.smul_eq_of_mem_Gamma`).

This is the arithmetic skeleton of the congruence subgroup theorem of Ng and Schauenburg: there
`X` is a space of matrices on which `SL(2, ℤ)` acts by conjugation through the projective
modular representation, `n` is a fusion matrix, the two families are traces of powers of
rotation operators (generalised Frobenius-Schur indicators), and the symmetry comes from the
Galois group of a cyclotomic field.
-/

open Matrix MatrixGroups ModularGroup CongruenceSubgroup

namespace ModularGroup

/-- The upper right entry of `T ^ k * g`. -/
theorem T_zpow_mul_apply_zero_one (k : ℤ) (g : SL(2, ℤ)) :
    (T ^ k * g) 0 1 = g 0 1 + k * g 1 1 := by
  rw [SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The lower right entry of `T ^ k * g`. -/
theorem T_zpow_mul_apply_one_one (k : ℤ) (g : SL(2, ℤ)) :
    (T ^ k * g) 1 1 = g 1 1 := by
  rw [SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The upper right entry of `S * g`. -/
theorem S_mul_apply_zero_one (g : SL(2, ℤ)) : (S * g) 0 1 = - g 1 1 := by
  rw [SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The lower right entry of `S * g`. -/
theorem S_mul_apply_one_one (g : SL(2, ℤ)) : (S * g) 1 1 = g 0 1 := by
  rw [SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The upper right entry of `S⁻¹ * g`. -/
theorem S_inv_mul_apply_zero_one (g : SL(2, ℤ)) : (S⁻¹ * g) 0 1 = g 1 1 := by
  rw [S_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, coe_S, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp

/-- The lower right entry of `S⁻¹ * g`. -/
theorem S_inv_mul_apply_one_one (g : SL(2, ℤ)) : (S⁻¹ * g) 1 1 = - g 0 1 := by
  rw [S_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, coe_S, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp

/-- The upper right entry of `(S * T ^ (-c) * S⁻¹) * g`, where `S * T ^ (-c) * S⁻¹` is the lower
unitriangular matrix with entry `c`. -/
theorem lower_mul_apply_zero_one (c : ℤ) (g : SL(2, ℤ)) :
    (S * T ^ (-c) * S⁻¹ * g) 0 1 = g 0 1 := by
  rw [SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The lower right entry of `(S * T ^ (-c) * S⁻¹) * g`, where `S * T ^ (-c) * S⁻¹` is the lower
unitriangular matrix with entry `c`. -/
theorem lower_mul_apply_one_one (c : ℤ) (g : SL(2, ℤ)) :
    (S * T ^ (-c) * S⁻¹ * g) 1 1 = c * g 0 1 + g 1 1 := by
  rw [SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- The determinant of an element of `SL(2, ℤ)`, written out. -/
theorem det_fin_two_eq_one (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

/-- Two elements of `SL(2, ℤ)` with the same second column differ by a lower unitriangular
matrix on the right. -/
theorem exists_eq_mul_of_col_eq {g g' : SL(2, ℤ)} (h0 : g' 0 1 = g 0 1) (h1 : g' 1 1 = g 1 1) :
    ∃ c : ℤ, g' = g * (S * T ^ c * S⁻¹) := by
  have hD := det_fin_two_eq_one g
  have hD' := det_fin_two_eq_one g'
  rw [h0, h1] at hD'
  refine ⟨-(g 0 0 * g' 1 0 - g 1 0 * g' 0 0), ?_⟩
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g' 0 0)) * hD + g 0 0 * hD'
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g' 1 0)) * hD + g 1 0 * hD'
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h1]

section Congruence

variable {X : Type*} [MulAction SL(2, ℤ) X] {n : X} {ΘL ΘR : ℕ → ℕ → X}

/-- If the lower unitriangular matrices fix `n`, then `g • n` depends only on the second column
of `g`. -/
theorem smul_eq_smul_of_col_eq (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n)
    {g g' : SL(2, ℤ)} (h0 : g' 0 1 = g 0 1) (h1 : g' 1 1 = g 1 1) : g' • n = g • n := by
  obtain ⟨c, rfl⟩ := exists_eq_mul_of_col_eq h0 h1
  rw [mul_smul, hU]

/-- Euclid's algorithm for the first family, by induction on the sum of the two indices. -/
theorem thetaL_eq_smul_aux
    (h0 : ΘL 1 0 = n)
    (hLT : ∀ m l, 1 ≤ m → ΘL m (l + m) = T • ΘL m l)
    (hRT : ∀ l m, 1 ≤ l → ΘR l (m + l) = T⁻¹ • ΘR l m)
    (hS : ∀ m l, 1 ≤ m → 1 ≤ l → ΘR l m = S⁻¹ • ΘL m l)
    (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n) :
    ∀ k m l : ℕ, m + l ≤ k → 1 ≤ m → ∀ g : SL(2, ℤ), g 0 1 = l → g 1 1 = m →
      ΘL m l = g • n := by
  intro k
  induction k with
  | zero => intro m l h hm; omega
  | succ k ih =>
    intro m l hk hm g hg0 hg1
    rcases le_or_gt m l with hml | hml
    · -- `l ≥ m`: subtract `m` from `l`
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hml
      have h1 := ih m l' (by omega) hm (T ^ (-1 : ℤ) * g)
        (by rw [T_zpow_mul_apply_zero_one, hg0, hg1]; push_cast; ring)
        (by rw [T_zpow_mul_apply_one_one, hg1])
      rw [hLT m l' hm, h1, ← mul_smul]
      congr 1
      group
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · -- `l = 0`: then `m = 1`
        have hD := det_fin_two_eq_one g
        rw [hg0, hg1] at hD
        have hm1 : m = 1 := by
          have h2 : g 0 0 * (m : ℤ) = 1 := by simpa using hD
          have h3 : (m : ℤ) ∣ 1 := Dvd.intro_left _ h2
          have h4 : m ∣ 1 := by exact_mod_cast h3
          exact Nat.dvd_one.mp h4
        subst hm1
        rw [h0]
        have := smul_eq_smul_of_col_eq hU (g := 1) (g' := g) (by simpa using hg0) (by simpa using hg1)
        rw [this, one_smul]
      · -- `1 ≤ l < m`: pass to the other family and subtract `l` from `m`
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hml.le
        have hm' : 1 ≤ m' := by omega
        have h1 := ih m' l (by omega) hm' (S * T ^ (-(-1) : ℤ) * S⁻¹ * g)
          (by rw [lower_mul_apply_zero_one, hg0])
          (by rw [lower_mul_apply_one_one, hg0, hg1]; push_cast; ring)
        have e1 := hS (m' + l) l hm hl
        have e2 := hRT l m' hl
        have e3 := hS m' l hm' hl
        have : ΘL (m' + l) l = S • ΘR l (m' + l) := by rw [e1, smul_inv_smul]
        rw [this, e2, e3, h1, ← mul_smul, ← mul_smul, ← mul_smul]
        congr 1
        simp only [neg_neg, zpow_one]
        group

/-- Euclid's algorithm for the first family: `ΘL m l = g • n` for every `g` with second column
`(l, m)ᵀ`, when `m ≥ 1`. -/
theorem thetaL_eq_smul
    (h0 : ΘL 1 0 = n)
    (hLT : ∀ m l, 1 ≤ m → ΘL m (l + m) = T • ΘL m l)
    (hRT : ∀ l m, 1 ≤ l → ΘR l (m + l) = T⁻¹ • ΘR l m)
    (hS : ∀ m l, 1 ≤ m → 1 ≤ l → ΘR l m = S⁻¹ • ΘL m l)
    (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n)
    {m l : ℕ} (hm : 1 ≤ m) {g : SL(2, ℤ)} (hg0 : g 0 1 = l) (hg1 : g 1 1 = m) :
    ΘL m l = g • n :=
  thetaL_eq_smul_aux h0 hLT hRT hS hU (m + l) m l le_rfl hm g hg0 hg1

/-- Euclid's algorithm for the second family: `ΘR l m = g • n` for every `g` with second column
`(m, -l)ᵀ`, when `l, m ≥ 1`. -/
theorem thetaR_eq_smul
    (h0 : ΘL 1 0 = n)
    (hLT : ∀ m l, 1 ≤ m → ΘL m (l + m) = T • ΘL m l)
    (hRT : ∀ l m, 1 ≤ l → ΘR l (m + l) = T⁻¹ • ΘR l m)
    (hS : ∀ m l, 1 ≤ m → 1 ≤ l → ΘR l m = S⁻¹ • ΘL m l)
    (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) {g : SL(2, ℤ)} (hg0 : g 0 1 = m) (hg1 : g 1 1 = -l) :
    ΘR l m = g • n := by
  have h1 := thetaL_eq_smul h0 hLT hRT hS hU hm (g := S * g) (l := l)
    (by rw [S_mul_apply_zero_one, hg1, neg_neg]) (by rw [S_mul_apply_one_one, hg0])
  rw [hS m l hm hl, h1, ← mul_smul, inv_mul_cancel_left]

/-- Adding `k * l` to the second index of `ΘR l` is the action of `T⁻¹ ^ k`. -/
theorem thetaR_add_mul (hRT : ∀ l m, 1 ≤ l → ΘR l (m + l) = T⁻¹ • ΘR l m) {l : ℕ} (hl : 1 ≤ l)
    (m k : ℕ) : ΘR l (m + k * l) = (T⁻¹) ^ k • ΘR l m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, hRT l _ hl, ih, pow_succ', mul_smul]

/-- The first family at `m = 1`: `ΘL 1 l = T ^ l • ΘL 1 0`. -/
theorem thetaL_one (hLT : ∀ m l, 1 ≤ m → ΘL m (l + m) = T • ΘL m l) (l : ℕ) :
    ΘL 1 l = T ^ l • ΘL 1 0 := by
  induction l with
  | zero => simp
  | succ l ih => rw [hLT 1 l le_rfl, ih, pow_succ', mul_smul]

/-- If `T ^ N` acts trivially, so does every power `T ^ (N * j)`. -/
theorem T_zpow_mul_smul_of_pow_smul {N : ℕ} (hN : ∀ x : X, T ^ N • x = x) (j : ℤ) (x : X) :
    T ^ ((N : ℤ) * j) • x = x := by
  have h1 : ∀ j : ℕ, (T ^ N) ^ j • x = x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, ih, hN]
  have h2 : ∀ j : ℕ, ((T ^ N) ^ j)⁻¹ • x = x := fun j => by
    rw [inv_smul_eq_iff, h1]
  rw [zpow_mul, zpow_natCast]
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, h1]
  · rw [zpow_neg, zpow_natCast, h2]

/-- The core of the congruence lemma: an element congruent to the identity modulo `N` whose
second column has entries `≥ 0` and `≥ 1` fixes `n`. -/
theorem smul_eq_of_col_nonneg {N : ℕ}
    (h0 : ΘL 1 0 = n)
    (hLT : ∀ m l, 1 ≤ m → ΘL m (l + m) = T • ΘL m l)
    (hRT : ∀ l m, 1 ≤ l → ΘR l (m + l) = T⁻¹ • ΘR l m)
    (hS : ∀ m l, 1 ≤ m → 1 ≤ l → ΘR l m = S⁻¹ • ΘL m l)
    (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n)
    (hN : ∀ x : X, T ^ N • x = x)
    (hG : ∀ l m a : ℕ, 1 ≤ l → 1 ≤ m → Nat.Coprime l m → a ≡ 1 [MOD N] → Nat.Coprime a l →
      ΘR l (a * m) = ΘR l m)
    {g : SL(2, ℤ)} (hb : 0 ≤ g 0 1) (hd : 1 ≤ g 1 1) (hNb : (N : ℤ) ∣ g 0 1)
    (hNd : (N : ℤ) ∣ g 1 1 - 1) : g • n = n := by
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hb
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_trans zero_le_one hd)
  have hm1 : 1 ≤ m := by omega
  have hD := det_fin_two_eq_one g
  rw [hl, hm] at hD
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · -- second column `(0, 1)ᵀ`
    have hm' : m = 1 := by
      have h2 : g 0 0 * (m : ℤ) = 1 := by simpa using hD
      have h3 : (m : ℤ) ∣ 1 := Dvd.intro_left _ h2
      exact Nat.dvd_one.mp (by exact_mod_cast h3)
    subst hm'
    have := smul_eq_smul_of_col_eq hU (g := 1) (g' := g) (by simpa using hl) (by simpa using hm)
    rw [this, one_smul]
  · have hcop : Nat.Coprime l m := by
      rw [← Nat.isCoprime_iff_coprime]
      exact ⟨-g 1 0, g 0 0, by linear_combination hD⟩
    have hNl : N ∣ l := by
      rw [hl] at hNb
      exact_mod_cast hNb
    have hmN : m ≡ 1 [MOD N] := by
      rw [hm] at hNd
      have : (N : ℤ) ∣ (m : ℤ) - (1 : ℕ) := by simpa using hNd
      exact ((Nat.modEq_iff_dvd' hm1).mpr (by
        have h5 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        exact_mod_cast (h5 ▸ hNd))).symm
    -- an inverse `a` of `m` modulo `l`
    obtain ⟨a, k, hak⟩ : ∃ a k : ℕ, a * m = 1 + k * l := by
      rcases Nat.eq_or_lt_of_le hl1 with h1 | h1
      · exact ⟨1, m - 1, by rw [← h1]; omega⟩
      · obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm h1
        refine ⟨a, m * a / l, ?_⟩
        have := Nat.div_add_mod (m * a) l
        rw [ha] at this
        rw [mul_comm a m]
        calc m * a = l * (m * a / l) + 1 := this.symm
          _ = 1 + m * a / l * l := by ring
    have haN : a ≡ 1 [MOD N] := by
      have h1 : a * m ≡ a * 1 [MOD N] := Nat.ModEq.mul_left a hmN
      have h2 : 1 + k * l ≡ 1 + 0 [MOD N] :=
        Nat.ModEq.add_left 1 ((Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_left hNl k))
      rw [mul_one] at h1
      rw [hak] at h1
      exact h1.symm.trans h2
    have hal : Nat.Coprime a l := by
      rw [← Nat.isCoprime_iff_coprime]
      exact ⟨m, -k, by
        have : ((a * m : ℕ) : ℤ) = ((1 + k * l : ℕ) : ℤ) := by rw [hak]
        push_cast at this
        linear_combination this⟩
    have e1 := thetaR_eq_smul h0 hLT hRT hS hU hl1 hm1 (g := S⁻¹ * g)
      (by rw [S_inv_mul_apply_zero_one, hm]) (by rw [S_inv_mul_apply_one_one, hl])
    have e2 := hG l m a hl1 hm1 hcop haN hal
    have e3 := thetaR_add_mul hRT hl1 1 k
    have e4 := hS 1 l le_rfl hl1
    have e5 := thetaL_one hLT l
    have e6 : T ^ l • n = n := by
      obtain ⟨q, rfl⟩ := hNl
      have := T_zpow_mul_smul_of_pow_smul hN (q : ℤ) n
      rwa [← Nat.cast_mul, zpow_natCast] at this
    rw [hak] at e2
    rw [e5, h0, e6] at e4
    rw [e4] at e3
    rw [e3] at e2
    rw [← e2] at e1
    have : g • n = S • ((S⁻¹ * g) • n) := by rw [← mul_smul, mul_inv_cancel_left]
    rw [this, ← e1, ← mul_smul, ← mul_smul]
    have := hU (-(k : ℤ))
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at this

/-- **Abstract congruence lemma.**  Let `SL(2, ℤ)` act on a set, let `n` be a point and let
`ΘL`, `ΘR` be two families of points indexed by pairs of natural numbers such that
`ΘL 1 0 = n`, `ΘL m (l + m) = T • ΘL m l`, `ΘR l (m + l) = T⁻¹ • ΘR l m` and
`ΘR l m = S⁻¹ • ΘL m l`.  If the lower unitriangular matrices fix `n`, if `T ^ N` acts
trivially, and if `ΘR l (a * m) = ΘR l m` for coprime `l`, `m` and `a ≡ 1` modulo `N` prime to
`l`, then the principal congruence subgroup of level `N` fixes `n`. -/
theorem smul_eq_of_mem_Gamma {N : ℕ}
    (h0 : ΘL 1 0 = n)
    (hLT : ∀ m l, 1 ≤ m → ΘL m (l + m) = T • ΘL m l)
    (hRT : ∀ l m, 1 ≤ l → ΘR l (m + l) = T⁻¹ • ΘR l m)
    (hS : ∀ m l, 1 ≤ m → 1 ≤ l → ΘR l m = S⁻¹ • ΘL m l)
    (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n)
    (hN : ∀ x : X, T ^ N • x = x)
    (hG : ∀ l m a : ℕ, 1 ≤ l → 1 ≤ m → Nat.Coprime l m → a ≡ 1 [MOD N] → Nat.Coprime a l →
      ΘR l (a * m) = ΘR l m)
    {g : SL(2, ℤ)} (hg : g ∈ Gamma N) : g • n = n := by
  have core := fun (g : SL(2, ℤ)) => smul_eq_of_col_nonneg (g := g) h0 hLT hRT hS hU hN hG
  have hT : ∀ (j : ℤ) (x : X), T ^ ((N : ℤ) * j) • x = x := T_zpow_mul_smul_of_pow_smul hN
  have hL : ∀ (j : ℤ) (x : X), (S * T ^ (-((N : ℤ) * j)) * S⁻¹) • x = x := by
    intro j x
    rw [mul_smul, mul_smul, ← mul_neg, hT, smul_inv_smul]
  obtain ⟨-, h01, -, h11⟩ := Gamma_mem.mp hg
  have hNb : (N : ℤ) ∣ g 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h01
  have hNd : (N : ℤ) ∣ g 1 1 - 1 := by
    have : ((g 1 1 - 1 : ℤ) : ZMod N) = 0 := by push_cast; rw [h11]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  -- first make the lower right entry positive
  have step2 : ∀ g : SL(2, ℤ), (N : ℤ) ∣ g 0 1 → (N : ℤ) ∣ g 1 1 - 1 → 1 ≤ g 1 1 → g • n = n := by
    intro g hNb hNd hd
    set j : ℤ := |g 0 1| with hj
    have key := core (T ^ ((N : ℤ) * j) * g)
      (by
        rw [T_zpow_mul_apply_zero_one]
        obtain ⟨q, hq⟩ := hNb
        rcases Nat.eq_zero_or_pos N with h | h
        · simp [hq, h]
        · have h1 : (1 : ℤ) ≤ N := by exact_mod_cast h
          have h2 : (0 : ℤ) ≤ j := abs_nonneg _
          have h3 : -j ≤ g 0 1 := neg_abs_le _
          nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg
            (le_trans zero_le_one h1) h2) (sub_nonneg.mpr hd)])
      (by rw [T_zpow_mul_apply_one_one]; exact hd)
      (by rw [T_zpow_mul_apply_zero_one]; exact dvd_add hNb (Dvd.intro (j * g 1 1) (by ring)))
      (by rw [T_zpow_mul_apply_one_one]; exact hNd)
    rwa [mul_smul, hT] at key
  have step1 : ∀ g : SL(2, ℤ), (N : ℤ) ∣ g 0 1 → (N : ℤ) ∣ g 1 1 - 1 → g 0 1 ≠ 0 → g • n = n := by
    intro g hNb hNd hb
    rcases le_or_gt 1 (g 1 1) with hd | hd
    · exact step2 g hNb hNd hd
    · have hN0 : N ≠ 0 := by
        rintro rfl
        simp at hNb
        exact hb hNb
      have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      set j : ℤ := (1 - g 1 1) * Int.sign (g 0 1) with hj
      have key := step2 (S * T ^ (-((N : ℤ) * j)) * S⁻¹ * g)
        (by rw [lower_mul_apply_zero_one]; exact hNb)
        (by
          rw [lower_mul_apply_one_one, add_sub_assoc]
          exact dvd_add (Dvd.intro (j * g 0 1) (by ring)) hNd)
        (by
          rw [lower_mul_apply_one_one, hj]
          have h1 : Int.sign (g 0 1) * g 0 1 = |g 0 1| := Int.sign_mul_self_eq_abs _
          have h2 : (1 : ℤ) ≤ |g 0 1| := Int.one_le_abs hb
          have h3 : (N : ℤ) * ((1 - g 1 1) * Int.sign (g 0 1)) * g 0 1 =
              N * (1 - g 1 1) * |g 0 1| := by rw [← h1]; ring
          rw [h3]
          nlinarith [mul_le_mul hN1 h2 zero_le_one (le_trans zero_le_one hN1)])
      rwa [mul_smul, hL] at key
  rcases eq_or_ne (g 0 1) 0 with hb | hb
  · rcases le_or_gt 1 (g 1 1) with hd | hd
    · exact step2 g hNb hNd hd
    · -- second column `(0, -1)ᵀ`: move it by `T ^ N`
      have hD := det_fin_two_eq_one g
      rw [hb] at hD
      have hd' : g 1 1 = -1 := by
        have h2 : g 0 0 * g 1 1 = 1 := by simpa using hD
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, h⟩ | ⟨-, h⟩
        · omega
        · exact h
      have hN0 : N ≠ 0 := by
        rintro rfl
        rw [hd'] at hNd
        simp at hNd
      have key := step1 (T ^ ((N : ℤ) * 1) * g)
        (by rw [T_zpow_mul_apply_zero_one]; exact dvd_add hNb (Dvd.intro (1 * g 1 1) (by ring)))
        (by rw [T_zpow_mul_apply_one_one]; exact hNd)
        (by
          rw [T_zpow_mul_apply_zero_one, hb, hd']
          simp [hN0])
      rwa [mul_smul, hT] at key
  · exact step1 g hNb hNd hb

end Congruence

end ModularGroup
