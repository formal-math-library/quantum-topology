import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.LowClick

/-!
# The click of the shifted level and the rotations

At an even level `n` of a standard λ-lattice `a ↦ click L 1 n (shift a)` maps `A 0 n` into
`A 1 (n + 1)`, the level `n` of the dual lattice, and carries the rotation of the one to the
rotation of the other: a turn by one string commutes with the half turn. Behind chains up to
depth `n` it carries what the Jones projections kill from the left, of trace zero, to what they
kill from the left, of trace zero, and so does the click in the other direction.

## Main results

* `FarTopology.Subf.rotation_e`, `FarTopology.Subf.rotation_asc`: the rotation of the Jones
  projections and of their ascending words.
* `FarTopology.Subf.rotation_click_shift`: the click of the shifted level commutes with the
  rotations.
* `FarTopology.Subf.click_low_of_isChainOf`, `FarTopology.Subf.click_shift_low_of_isChainOf`: low
  elements go to low elements.
-/

namespace FarTopology.Subf

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- The rotation fixes `1`. -/
theorem rotation_one (k : ℕ) : rotation L k (1 : 𝔄) = 1 := by
  refine rotation_eq ?_
  rw [reflect_eq_of_mul_multiJones_eq (one_mem _) rfl]
  exact Function.iterate_fixed shift_one _

/-- At an even level `M` the rotation sends `e j` to `e (M - j)`. -/
theorem rotation_e {M j : ℕ} (hM : Even M) (hj : 1 ≤ j) (hjM : j + 1 ≤ M) :
    rotation L M (L.e j) = L.e (M - j) := by
  induction M using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more M ih _ =>
    have hM' : Even M := by simpa [Nat.even_add] using hM
    have h0 := Nat.even_iff.1 hM'
    have hmem : L.e j ∈ L.alg 0 (j + 1) :=
      L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem j hj)
    obtain h | rfl | rfl : j + 1 ≤ M ∨ j = M ∨ j = M + 1 := by omega
    · rw [rotation_add_two (L.mem_alg_zero_of_le h hmem), ih hM' h, shift_e (by omega)]
      congr 1
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [show t + 1 + 2 = t + 2 + 1 from rfl,
        rotation_succ_of_odd (Nat.odd_iff.2 (by omega)) hmem, rotation_e_pred]
      congr 1
      omega
    · rw [rotation_e_pred]
      congr 1
      omega

/-- At an even level `M` the rotation sends an ascending word to the mirrored one. -/
theorem rotation_asc (hst : L.IsStandard) {M : ℕ} (hM : Even M) {i : ℕ} :
    ∀ t, i + t + 1 ≤ M → rotation L M (L.asc i t) = L.asc (M - 1 - i - t) t
  | 0, _ => rotation_one M
  | t + 1, h => by
    rw [asc_succ, rotation_mul hst (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.asc_mem i t))
      (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.e_mem (i + t + 1) (by omega))),
      rotation_asc hst hM t (by omega), rotation_e hM (by omega) (by omega),
      asc_succ' L (M - 1 - i - (t + 1)) t]
    congr 2 <;> omega

/-- **The click of the shifted level commutes with the rotations.** -/
theorem rotation_click_shift (hst : L.IsStandard) {n : ℕ} (hn : Even n) (hn0 : 1 ≤ n) {a : 𝔄}
    (ha : a ∈ L.alg 0 n) :
    rotation L (n + 1) (click L 1 n (L.shift a)) = click L 1 n (L.shift (rotation L n a)) := by
  have hn2 : Even (n + 2) := hn.add (by decide)
  have hodd : Odd (n + 1) := hn.add_one
  have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
  set b := rotation L n a with hb
  have hbm : b ∈ L.alg 0 n := rotation_mem_of_even hn a
  set g := click L 1 n (L.shift a) with hg
  set g' := click L 1 n (L.shift b) with hg'
  have hgm : g ∈ L.alg 1 (n + 1) := h1n ▸ click_mem 1 n _
  have hg'm : g' ∈ L.alg 1 (n + 1) := h1n ▸ click_mem 1 n _
  have hg0 : g ∈ L.alg 0 (n + 1) := L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl hgm
  have hdef : ∀ x ∈ L.alg 0 n,
      click L 1 n (L.shift x) * L.e (n + 1) = L.shift x * L.asc 1 n := fun x hx => by
    rw [← h1n]
    exact click_mul_e hn0
      (L.alg_mono _ _ _ _ le_rfl (by omega) (shift_mem (i := 0) (j := n) hx))
  have he : L.e (n + 1) ∈ L.alg 0 (n + 2) :=
    L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (n + 1) (by omega))
  have hsa : L.shift a ∈ L.alg 0 (n + 2) :=
    L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (shift_mem ha)
  have hu : L.asc 1 n ∈ L.alg 0 (n + 2) :=
    L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.asc_mem 1 n)
  have hrot : rotation L (n + 2) (L.shift a) = b := by
    rw [show L.shift a = rotation L (n + 2) b from by
      rw [rotation_add_two hbm, hb, rotation_rotation hst hn ha]]
    exact rotation_rotation hst hn2 (L.mem_alg_zero_of_le (by omega) hbm)
  have hB : L.e 1 * rotation L (n + 1) g = L.asc 0 n * b := by
    have h := congrArg (rotation L (n + 2)) (hdef a ha)
    rwa [← hg, rotation_mul hst (L.mem_alg_zero_of_le (by omega) hg0) he,
      rotation_succ_of_odd hodd hg0, rotation_mul hst hsa hu, hrot,
      rotation_asc hst hn2 n (by omega), rotation_e hn2 (by omega) le_rfl,
      show n + 2 - (n + 1) = 1 by omega, show n + 2 - 1 - 1 - n = 0 by omega] at h
  have hA : (L.e 1 * g' - L.asc 0 n * b) * L.e (n + 1) = 0 := by
    have hsh := isShift_shift hbm
    have hasc : L.e 1 * L.asc 1 n = L.asc 0 (n + 1) := (L.asc_succ' 0 n).symm
    rw [sub_mul, mul_assoc, hdef b hbm, ← mul_assoc,
      L.e_mul_comm_of_mem' le_rfl le_rfl (shift_mem (i := 0) (j := n) hbm), mul_assoc, hasc,
      hsh.2, asc_succ, Nat.zero_add, mul_assoc (L.asc 0 n), L.e_mul_comm_of_mem le_rfl hbm,
      ← mul_assoc, sub_self]
  have hz : L.e 1 * g' - L.asc 0 n * b = 0 :=
    L.eq_zero_of_mul_e_eq_zero (by omega) (sub_mem
      (mul_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.e_mem 1 le_rfl))
        (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl hg'm))
      (mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 0 n))
        (L.mem_alg_zero_of_le (by omega) hbm))) hA
  have hdiff : L.e 1 * (rotation L (n + 1) g - g') = 0 := by
    rw [mul_sub, hB, sub_eq_zero.1 hz, sub_self]
  have hstar := congrArg star hdiff
  rw [star_mul, (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq, star_zero] at hstar
  exact sub_eq_zero.1 (star_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' le_rfl (star_mem (sub_mem
    (rotation_mem_of_odd hodd g) (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) hg'm))) hstar))

variable {n : ℕ} {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}

/-- Behind a chain up to depth `n`, `cond 2 (n + 1)` kills what `e 3`, …, `e n` kill, of trace
zero. -/
theorem cond_two_eq_zero (hn : 2 ≤ n) (hc₁ : L.wgraph.IsChainOf n c₁) {y : 𝔄}
    (hk : ∀ k, 3 ≤ k → k ≤ n → L.e k * y = 0) (ht : L.tr y = 0) :
    L.cond 2 (n + 1) y = 0 :=
  L.cond_eq_of_tr_mul_eq (zero_mem _) fun x hx => by
    rw [show n + 1 = n - 1 + 2 by omega] at hx
    obtain ⟨x, hx₀, rfl⟩ := exists_shift_eq (i := 0) hx
    obtain ⟨r, hr⟩ := L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₁ (by omega) hx₀
    have h := map_basicIdeal_mul_eq_zero L.shiftHom.toAlgHom
      (fun _ hk _ hz => L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₁ (by omega) hz)
      (fun k h1 h2 => show L.shift (L.e k) * y = 0 by
        rw [shift_e h1]
        exact hk (k + 2) (by omega) (by omega)) hr
    rw [map_sub, map_smul, map_one, sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h
    rw [zero_mul, map_zero, L.tr_mul_comm, show L.shift x = L.shiftHom.toAlgHom x from rfl, h,
      map_smul, ht, smul_zero]

/-- Behind chains up to depth `n`, `cond 3 (n + 2)` kills the shift of what `e 2`, …, `e (n - 1)`
kill, of trace zero. -/
theorem cond_three_shift_eq_zero (hn : 2 ≤ n) (hc₂ : L.dual.wgraph.IsChainOf n c₂) {a : 𝔄}
    (hk : ∀ k, 2 ≤ k → k < n → L.e k * a = 0) (ht : L.tr a = 0) :
    L.cond 3 (n + 2) (L.shift a) = 0 :=
  L.cond_eq_of_tr_mul_eq (zero_mem _) fun x hx => by
    obtain ⟨x, hx₀, rfl⟩ := exists_shift_eq (i := 1) (j := n) hx
    have hx₁ : x ∈ L.alg 1 (n - 1 + 1) := by rwa [show n - 1 + 1 = n by omega]
    obtain ⟨r, hr⟩ := L.dual.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₂
      (by omega : n - 1 < n) (x := ⟨x, n - 1 + 1, hx₁⟩) hx₁
    have h : (L.dualCarrier.subtype.toAlgHom
        ((⟨x, n - 1 + 1, hx₁⟩ : L.dualCarrier) - r • 1)) * a = 0 :=
      map_basicIdeal_mul_eq_zero L.dualCarrier.subtype.toAlgHom
        (fun _ hk _ hz => L.dual.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₂ (by omega) hz)
        (fun k h1 h2 => by
          change ((L.dual.e k : L.dualCarrier) : 𝔄) * a = 0
          rw [L.dual_e h1]
          exact hk (k + 1) (by omega) (by omega)) hr
    have h' : (x - r • 1) * a = 0 := h
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h'
    rw [zero_mul, map_zero, ← shift_mul, tr_shift, L.tr_mul_comm, h', map_smul, ht, smul_zero]

/-- **Low to low.** The click of an element of `A 1 (n + 1)` killed by `e 2`, …, `e n`, of trace
zero, is killed by `e 1`, …, `e (n - 1)` and has trace zero. -/
theorem click_low_of_isChainOf (hn : 2 ≤ n) (hc₁ : L.wgraph.IsChainOf n c₁) {y : 𝔄}
    (hy : y ∈ L.alg 1 (n + 1)) (hk : ∀ k, 2 ≤ k → k ≤ n → L.e k * y = 0) (ht : L.tr y = 0) :
    (∀ k, 1 ≤ k → k < n → L.e k * click L 0 n y = 0) ∧ L.tr (click L 0 n y) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := click_mem (L := L) 0 (m + 1) y
  rw [Nat.zero_add] at hm
  have hη : click L 0 (m + 1) y * L.e (m + 1) = y * L.asc 0 (m + 1) := by
    have := click_mul_e (L := L) (i := 0) (k := m + 1) (y := y) (by omega)
      (by rwa [Nat.zero_add, Nat.zero_add])
    rwa [Nat.zero_add] at this
  refine ⟨fun k h1 h4 => L.eq_zero_of_mul_e_eq_zero (by omega)
    (mul_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.e_mem k h1)) hm) ?_, ?_⟩
  · rw [mul_assoc, hη]
    obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · rw [L.asc_succ' 0 m, Nat.zero_add, ← mul_assoc, ← mul_assoc,
        L.e_mul_mul_e' 1 (m + 2) le_rfl (by omega) y hy,
        cond_two_eq_zero hn hc₁ (fun k h3 h4 => hk k (by omega) h4) ht, zero_mul, zero_mul]
    · rw [← mul_assoc, hk k hk2 (by omega), zero_mul]
  · have h := congrArg L.tr hη
    rw [L.tr_mul_e (by omega) hm, L.asc_succ, ← mul_assoc, L.tr_mul_comm, ← mul_assoc,
      Nat.zero_add, hk (m + 1) (by omega) le_rfl, zero_mul, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left L.inv_modulus_sq_ne_zero

/-- **Low to low, back.** The click of the shift of an element of `A 0 n` killed by `e 1`, …,
`e (n - 1)`, of trace zero, is killed by `e 2`, …, `e n` and has trace zero. -/
theorem click_shift_low_of_isChainOf (hn : 2 ≤ n) (hc₂ : L.dual.wgraph.IsChainOf n c₂) {a : 𝔄}
    (ha : a ∈ L.alg 0 n) (hk : ∀ k, 1 ≤ k → k < n → L.e k * a = 0) (ht : L.tr a = 0) :
    (∀ k, 2 ≤ k → k ≤ n → L.e k * click L 1 n (L.shift a) = 0) ∧
      L.tr (click L 1 n (L.shift a)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : L.shift a ∈ L.alg 2 (m + 3) := shift_mem ha
  have hm := click_mem (L := L) 1 (m + 1) (L.shift a)
  rw [show 1 + (m + 1) = m + 2 by omega] at hm
  have hy : click L 1 (m + 1) (L.shift a) * L.e (m + 2) = L.shift a * L.asc 1 (m + 1) := by
    rw [show m + 2 = 1 + (m + 1) by omega]
    exact click_mul_e (by omega) (L.alg_mono _ _ _ _ le_rfl (by omega) hs)
  have hkill : ∀ k, 3 ≤ k → k ≤ m + 2 → L.e k * L.shift a = 0 := fun k h3 h5 => by
    rw [show k = k - 2 + 2 by omega, ← shift_e (by omega), ← shift_mul,
      hk (k - 2) (by omega) (by omega), shift_zero]
  refine ⟨fun k h2 h4 => L.eq_zero_of_mul_e_eq_zero (by omega)
    (mul_mem (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem k (by omega))) hm) ?_, ?_⟩
  · rw [mul_assoc, hy]
    obtain rfl | hk3 : k = 2 ∨ 3 ≤ k := by omega
    · rw [L.asc_succ' 1 m, show (1 : ℕ) + 1 = 2 from rfl, ← mul_assoc, ← mul_assoc,
        L.e_mul_mul_e' 2 (m + 3) (by omega) (by omega) _ hs,
        cond_three_shift_eq_zero hn hc₂ (fun k h1 h2 => hk k (by omega) h2) ht, zero_mul,
        zero_mul]
    · rw [← mul_assoc, hkill k hk3 (by omega), zero_mul]
  · have h := congrArg L.tr hy
    rw [L.tr_mul_e (by omega) (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl hm), L.asc_succ,
      ← mul_assoc, L.tr_mul_comm, ← mul_assoc, show 1 + m + 1 = m + 2 by omega,
      hkill (m + 2) (by omega) le_rfl, zero_mul, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left L.inv_modulus_sq_ne_zero

end FarTopology.Subf
