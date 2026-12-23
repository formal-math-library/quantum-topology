import Canon.Lemmas.LowRank.HardCoreIntegral

/-!
# Modular data of rank four without invertible labels: all labels are self-dual

Modular data with Galois symmetry on four labels in which the unit is the only invertible label
have only self-dual labels (`ModularData.IsCongruenceData.dual_eq_self_of_card_eq_four`).

Otherwise the labels are the unit, a dual pair `a`, `b` and a self-dual label `c`.  A Galois
permutation that moves the unit commutes with the duality, so it exchanges the unit and `c`, and
the row of `c` in the `S`-matrix is the row of the unit up to signs.  The orthogonality of the
rows then gives all entries of the `S`-matrix but `S a a` and `S a b`, the sum and the product
of these two, and the Verlinde formula shows that the multiplicities of `a` and of `b` in the
square of `a` add up to zero.  Hence `d a ^ 2 = 1`, the square of `c` is the unit, and `c` is
invertible.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Modular data with Galois symmetry on four labels, in which the unit is the only invertible
label, have no label that differs from its dual. -/
private theorem false_of_dual_ne (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) {a b : I} (hb : dual a = b)
    (hab : a ≠ b) : False := by
  have hdd := h.pre.hdual
  have hba : dual b = a := by rw [← hb, hdd a]
  have ha1 : a ≠ one := fun e => hab (by rw [← hb, e, h.dual_one])
  have hb1 : b ≠ one := fun e => hab (by rw [← hba, e, h.dual_one])
  -- the fourth label
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({one, a, b} : Finset I) := by
    by_contra! hall
    have h3 : (univ : Finset I).card ≤ ({one, a, b} : Finset I).card :=
      card_le_card fun x _ => hall x
    have h4 : ({one, a, b} : Finset I).card ≤ 3 := card_le_three
    rw [card_univ, hcard] at h3
    omega
  simp only [mem_insert, mem_singleton, not_or] at hc
  obtain ⟨hc1, hca, hcb⟩ := hc
  have huniv : ({one, a, b, c} : Finset I) = univ := eq_univ_of_card _ (by
    rw [card_insert_of_notMem (by simp [Ne.symm ha1, Ne.symm hb1, Ne.symm hc1]),
      card_insert_of_notMem (by simp [hab, Ne.symm hca]),
      card_insert_of_notMem (by simp [Ne.symm hcb]), card_singleton, hcard])
  have hsum : ∀ f : I → ℂ, ∑ y, f y = f one + f a + f b + f c := fun f => by
    rw [← huniv, sum_insert (by simp [Ne.symm ha1, Ne.symm hb1, Ne.symm hc1]),
      sum_insert (by simp [hab, Ne.symm hca]), sum_insert (by simp [Ne.symm hcb]),
      sum_singleton]
    ring
  have hmem : ∀ y : I, y = one ∨ y = a ∨ y = b ∨ y = c := fun y => by
    have := mem_univ y
    rw [← huniv] at this
    simpa using this
  have hdc : dual c = c := by
    rcases hmem (dual c) with e | e | e | e
    · exact absurd (by rw [← hdd c, e, h.dual_one]) hc1
    · exact absurd (by rw [← hdd c, e, hb]) hcb
    · exact absurd (by rw [← hdd c, e, hba]) hca
    · exact e
  -- a Galois permutation that moves the unit exchanges it with `c`
  obtain ⟨σ, π, ε, hε, hS, -, hπ1⟩ := h.exists_galois_one_ne_one (by omega) (by omega) hninv
  have hπd : ∀ y, π (dual y) = dual (π y) := fun y => by
    have h1 := h.perm_comm σ starRingAut
    rw [h.perm_starRingAut, h.perm_eq hS] at h1
    have h2 := congrArg (fun p : Equiv.Perm I => p y) h1
    simpa using h2
  have hπone : π one = c := by
    have h1 := hπd one
    rw [h.dual_one] at h1
    rcases hmem (π one) with e | e | e | e
    · exact absurd e hπ1
    · rw [e, hb] at h1
      exact absurd h1 hab
    · rw [e, hba] at h1
      exact absurd h1.symm hab
    · exact e
  have hπc : π c = one := by
    have h1 := hπd c
    rw [hdc] at h1
    rcases hmem (π c) with e | e | e | e
    · exact e
    · rw [e, hb] at h1
      exact absurd h1 hab
    · rw [e, hba] at h1
      exact absurd h1.symm hab
    · exact absurd (π.injective (e.trans hπone.symm)) hc1
  have hdb : d b = d a := by rw [← hb, h.pre.hddual]
  have hπa : d (π a) = d a := by
    rcases hmem (π a) with e | e | e | e
    · exact absurd (π.injective (e.trans hπc.symm)) (Ne.symm hca)
    · rw [e]
    · rw [e, hdb]
    · exact absurd (π.injective (e.trans hπone.symm)) ha1
  -- the entries of the `S`-matrix
  have hrow : ∀ y, S c y = ε one * ε y * d (π y) := fun y => by
    have h1 := h.galois_S_one hε hS y
    rwa [hπone] at h1
  obtain ⟨k, hk⟩ : ∃ k, k = ε one * ε a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ε one * ε c := ⟨_, rfl⟩
  have hk1 : k = 1 ∨ k = -1 := by
    rcases hε one with e | e <;> rcases hε a with e' | e' <;> rw [hk, e, e'] <;> norm_num
  have hw1 : w = 1 ∨ w = -1 := by
    rcases hε one with e | e <;> rcases hε c with e' | e' <;> rw [hw, e, e'] <;> norm_num
  have hk2 : k * k = 1 := by rcases hk1 with e | e <;> rw [e] <;> norm_num
  have hk0 : k ≠ 0 := fun e => by rw [e] at hk2; norm_num at hk2
  have hS1 : ∀ y, S one y = d y := fun y => by rw [h.pre.hsymm, h.pre.hone]
  have hScc : S c c = w := by rw [hrow, hπc, h.pre.hd1, mul_one, hw]
  have hSca : S c a = k * d a := by rw [hrow, hπa, hk]
  have hScb : S c b = k * d a := by
    rw [← hb, ← h.conj_S, hSca, map_mul, h.conj_dim]
    rcases hk1 with e | e <;> rw [e] <;> simp
  have hSac : S a c = k * d a := by rw [h.pre.hsymm, hSca]
  have hSbc : S b c = k * d a := by rw [h.pre.hsymm, hScb]
  have hSba : S b a = S a b := h.pre.hsymm b a
  have hSbb : S b b = S a a := by
    have h1 := h.S_dual_right b a
    rwa [hb, hba] at h1
  have hd1 := h.pre.hd a
  have hd3 := h.pre.hd c
  -- orthogonality of the rows
  have o1 := h.sum_S_mul_S one c
  rw [if_neg (by rw [hdc]; exact Ne.symm hc1)] at o1
  simp only [hsum, hS1, h.pre.hd1, hdb, hSac, hSbc, hScc] at o1
  have hw : w = 1 := by
    rcases hw1 with e | e
    · exact e
    · rw [e] at o1
      have h1 : d a ^ 2 = 0 := by linear_combination (k / 2) * o1 - d a ^ 2 * hk2
      exact absurd ((pow_eq_zero_iff two_ne_zero).1 h1) hd1
  rw [hw] at o1 hScc
  have hdc3 : d c = -k * d a ^ 2 := by linear_combination o1 / 2
  have o2 := h.sum_S_mul_S one a
  rw [if_neg (by rw [hb]; exact Ne.symm hb1)] at o2
  simp only [hsum, hS1, h.pre.hd1, hdb, hSba, hSca] at o2
  have hzsum : S a a + S a b = d a ^ 2 - 1 := by
    have h1 : d a * (S a a + S a b - (d a ^ 2 - 1)) = 0 := by
      linear_combination o2 - k * d a * hdc3 + d a ^ 3 * hk2
    rcases mul_eq_zero.1 h1 with e | e
    · exact absurd e hd1
    · exact sub_eq_zero.1 e
  have o3 := h.sum_S_mul_S a b
  rw [if_pos hba.symm] at o3
  simp only [hsum, hS1, h.pre.hone, hdb, hSbb, hSac, hScb] at o3
  have o4 := h.sq
  simp only [hsum, h.pre.hd1, hdb] at o4
  have hD2 : D ^ 2 = (d a ^ 2 + 1) ^ 2 := by
    linear_combination o4 + (d c - k * d a ^ 2) * hdc3 + d a ^ 4 * hk2
  have hzz : 2 * (S a a * S a b) = 1 + d a ^ 4 := by
    linear_combination o3 + hD2 - d a ^ 2 * hk2
  have hz2 : S a a ^ 2 + S a b ^ 2 = -2 * d a ^ 2 := by
    linear_combination (S a a + S a b + d a ^ 2 - 1) * hzsum - hzz
  have hD0 : D ^ 2 ≠ 0 := pow_ne_zero 2 h.D_ne_zero
  -- the Verlinde formula for the square of `a`
  have v1 := h.verlinde a a a
  simp only [hsum, hS1, h.pre.hd1, hdb, hb, hSba, hSbb, hSca, hScb] at v1
  have v1' : d a * d c * (D ^ 2 * N a a a) = d a ^ 4 * d c + S a a ^ 2 * S a b * d c
      + S a b ^ 2 * S a a * d c + k ^ 3 * d a ^ 4 := by
    rw [← v1]
    field_simp
  have v2 := h.verlinde a a b
  simp only [hsum, hS1, h.pre.hd1, hdb, hba, hSba, hSca] at v2
  have v2' : d a * d c * (D ^ 2 * N a a b) = d a ^ 4 * d c + S a a ^ 3 * d c
      + S a b ^ 3 * d c + k ^ 3 * d a ^ 4 := by
    rw [← v2]
    field_simp
  have hN : N a a a = 0 := by
    have h1 : d a * d c * D ^ 2 * ((N a a a : ℂ) + N a a b) = 0 := by
      linear_combination v1' + v2' + d c * (S a a + S a b) * hz2 - 2 * d a ^ 2 * d c * hzsum
        + 2 * d a ^ 2 * hdc3 + 2 * k * d a ^ 4 * hk2
    have h2 : (N a a a : ℂ) + N a a b = 0 := by
      rcases mul_eq_zero.1 h1 with e | e
      · exact absurd e (mul_ne_zero (mul_ne_zero hd1 hd3) hD0)
      · exact e
    have h3 : N a a a + N a a b = 0 := by exact_mod_cast h2
    omega
  rw [hN, Nat.cast_zero, mul_zero, mul_zero] at v1'
  have hd1sq : d a ^ 2 = 1 := by
    have h1 : k * d a ^ 2 * D ^ 2 * (d a ^ 2 - 1) = 0 := by
      rw [hD2]
      linear_combination 2 * v1' + (d a ^ 6 + d a ^ 4 + d a ^ 2 - 1) * hdc3
        + 2 * k * d a ^ 4 * hk2 + d c * (S a a + S a b) * hzz + d c * (1 + d a ^ 4) * hzsum
    rcases mul_eq_zero.1 h1 with e | e
    · exact absurd e (mul_ne_zero (mul_ne_zero hk0 (pow_ne_zero 2 hd1)) hD0)
    · exact sub_eq_zero.1 e
  have hdck : d c = -k := by rw [hdc3, hd1sq, mul_one]
  have hzs0 : S a a + S a b = 0 := by rw [hzsum, hd1sq, sub_self]
  -- the square of `c` is the unit
  have hca0 : N c c a = 0 := by
    have v := h.verlinde c c a
    simp only [hsum, hS1, h.pre.hd1, hdb, hb, hSac, hSbc, hSbb, hScc, hScb] at v
    have v' : d c * (D ^ 2 * N c c a) = d c ^ 3 * d a + k ^ 2 * d a * d c * (S a b + S a a)
        + k * d a := by
      rw [← v]
      field_simp
      ring
    have h1 : d c * (D ^ 2 * N c c a) = 0 := by
      linear_combination v' + d a * (d c ^ 2 - d c * k + k ^ 2) * hdck - d a * k * hk2
        + k ^ 2 * d a * d c * hzs0
    rcases mul_eq_zero.1 h1 with e | e
    · exact absurd e hd3
    · rcases mul_eq_zero.1 e with e | e
      · exact absurd e hD0
      · exact_mod_cast e
  have hcb0 : N c c b = 0 := by
    have v := h.verlinde c c b
    simp only [hsum, hS1, h.pre.hd1, hdb, hba, hSac, hSbc, hSba, hScc, hSca] at v
    have v' : d c * (D ^ 2 * N c c b) = d c ^ 3 * d a + k ^ 2 * d a * d c * (S a a + S a b)
        + k * d a := by
      rw [← v]
      field_simp
      ring
    have h1 : d c * (D ^ 2 * N c c b) = 0 := by
      linear_combination v' + d a * (d c ^ 2 - d c * k + k ^ 2) * hdck - d a * k * hk2
        + k ^ 2 * d a * d c * hzs0
    rcases mul_eq_zero.1 h1 with e | e
    · exact absurd e hd3
    · rcases mul_eq_zero.1 e with e | e
      · exact absurd e hD0
      · exact_mod_cast e
  have hcc0 : N c c c = 0 := by
    have v := h.verlinde c c c
    simp only [hsum, hS1, h.pre.hd1, hdb, hdc, hSac, hSbc, hScc] at v
    have v' : d c * (D ^ 2 * N c c c) = d c ^ 4 + 2 * k ^ 3 * d a ^ 2 * d c + 1 := by
      rw [← v]
      field_simp
      ring
    have h1 : d c * (D ^ 2 * N c c c) = 0 := by
      linear_combination v' + (d c - k) * (d c ^ 2 + k ^ 2) * hdck + 2 * k ^ 3 * d c * hd1sq
        + 2 * k ^ 3 * hdck - (k ^ 2 + 1) * hk2
    rcases mul_eq_zero.1 h1 with e | e
    · exact absurd e hd3
    · rcases mul_eq_zero.1 e with e | e
      · exact absurd e hD0
      · exact_mod_cast e
  obtain ⟨z, hz1, hz⟩ := hninv c hc1
  rw [hdc] at hz
  rcases hmem z with e | e | e | e
  · exact hz1 e
  · exact hz (by rw [e, hca0])
  · exact hz (by rw [e, hcb0])
  · exact hz (by rw [e, hcc0])

/-- Modular data with Galois symmetry on four labels, in which the unit is the only invertible
label, have only self-dual labels. -/
theorem dual_eq_self_of_card_eq_four (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) (x : I) : dual x = x := by
  by_contra hx
  exact h.false_of_dual_ne hcard hninv rfl (Ne.symm hx)

end ModularData.IsCongruenceData
