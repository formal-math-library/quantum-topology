/-
Divided powers of `E_i` and `F_i` on weight vectors of a matrix module: commutation and
singular vectors.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.Word
import Canon.Lemmas.QHolonomic.ProperBinomial
import Canon.Lemmas.QuantumGroup.KBinomialLusztig
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Letters on weight vectors

The rules by which a word in the divided powers `E_i^(a)`, `F_i^(a)` of a quantum group is
brought to normal order on a singular weight vector of a module in matrix form:

* `QuantumGroup.letterElt_E_mul_letterElt_F_of_ne`: `E_i^(a)` and `F_j^(b)` commute for `i ≠ j`;
* `QuantumGroup.letterElt_E_mul_letterElt_F_mulVec`: on a vector `y` of weight `μ`,
  `E_i^(a) F_i^(b) y = ∑_t [μ_i + a - b choose t] F_i^(b - t) E_i^(a - t) y`;
* `QuantumGroup.letterElt_E_mulVec_of_isSingular`: `E_i^(a)` kills a singular vector unless
  `a = 0`;
* `QuantumGroup.wordWeight_ne_zero`: for a datum of finite type, a word in the `F_i^(b)` with
  nonnegative exponents, not all zero, has a nonzero weight.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)

/-! ### The parameters `v_i` -/

omit [Fintype I] [DecidableEq I] in
/-- A unit that is not of finite order has no nonzero integer power equal to `1`. -/
theorem zpow_ne_one_of_not_isOfFinOrder {s : Kˣ} (hs : ¬ IsOfFinOrder s) (n : ℤ) (hn : n ≠ 0) :
    s ^ n ≠ 1 := fun h =>
  hs (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, h⟩)

/-- For a datum of finite type the parameter `v_i = (s ^ D) ^ d i` is a power of `s` with a
positive exponent. -/
theorem exists_pow_index_pow_d_eq (hC : C.IsFiniteType) (i : I) :
    ∃ e : ℕ, e ≠ 0 ∧ (s ^ C.index) ^ C.d i = s ^ e := by
  have h1 : 0 < C.index * (C.d i : ℤ) :=
    mul_pos (C.index_pos hC) (by exact_mod_cast C.d_pos i)
  refine ⟨(C.index * (C.d i : ℤ)).toNat, fun h => ?_, ?_⟩
  · have : (C.index * (C.d i : ℤ)).toNat = 0 := h
    omega
  · rw [← zpow_natCast (s ^ C.index), ← zpow_mul, ← zpow_natCast s, Int.toNat_of_nonneg h1.le]

/-! ### Letters as divided powers -/

/-- A letter is the divided power, with an integer exponent, of a generator. -/
theorem letterElt_eq_zDividedPower (b : Bool) (i : I) (a : ℤ) :
    letterElt C s (b, i, a) = KBinomial.zDividedPower ((s ^ C.index) ^ C.d i)
      (if b then Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i
        else Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) a :=
  rfl

/-- A letter with a natural exponent is a divided power. -/
theorem letterElt_natCast (b : Bool) (i : I) (n : ℕ) :
    letterElt C s (b, i, (n : ℤ)) = dividedPowerB ((s ^ C.index) ^ C.d i)
      (if b then Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i
        else Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) n := by
  rw [letterElt_eq_zDividedPower, KBinomial.zDividedPower_natCast]

/-- A letter with exponent `0` is `1`. -/
theorem letterElt_zero (b : Bool) (i : I) : letterElt C s (b, i, 0) = 1 := by
  have h := letterElt_natCast C s b i 0
  rw [KBinomial.dividedPower_zero] at h
  exact_mod_cast h

/-- A word all of whose exponents are `0` stands for `1`. -/
theorem wordElt_eq_one_of_forall_eq_zero {w : List (Letter I)} (h : ∀ l ∈ w, l.2.2 = 0) :
    wordElt C s w = 1 := by
  induction w with
  | nil => exact wordElt_nil C s
  | cons l w ih =>
    obtain ⟨b, i, a⟩ := l
    have ha : a = 0 := h (b, i, a) List.mem_cons_self
    subst ha
    rw [wordElt_cons, letterElt_zero, one_mul]
    exact ih fun l hl => h l (List.mem_cons_of_mem _ hl)

/-- The letters `E_i^(a)` and `F_j^(b)` commute for `i ≠ j`. -/
theorem letterElt_E_mul_letterElt_F_of_ne {i j : I} (hij : i ≠ j) (a b : ℤ) :
    letterElt C s (true, i, a) * letterElt C s (false, j, b) =
      letterElt C s (false, j, b) * letterElt C s (true, i, a) := by
  have hc : Commute (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)
      (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) j) :=
    Uq.E_mul_F_comm hij
  simp only [letterElt, if_true, Bool.false_eq_true, if_false]
  split_ifs
  · simp only [dividedPowerB, smul_mul_assoc, mul_smul_comm]
    rw [(hc.pow_pow _ _).eq, smul_comm]
  · simp
  · simp
  · simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-! ### Singular vectors -/

/-- On a singular vector the letter `E_i^(a)` is the identity for `a = 0` and zero otherwise. -/
theorem letterElt_E_mulVec_of_isSingular {η : ι → K} (hη : IsSingular C s ρ η) (i : I) (a : ℤ) :
    (ρ (letterElt C s (true, i, a))).mulVec η = if a = 0 then η else 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [letterElt_of_neg C s (l := (true, i, a)) ha, map_zero, Matrix.zero_mulVec, if_neg ha.ne]
  · rw [letterElt_zero, map_one, Matrix.one_mulVec, if_pos rfl]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = ((n + 1 : ℕ) : ℤ) := ⟨(a - 1).toNat, by push_cast; omega⟩
    rw [if_neg ha.ne', letterElt_natCast]
    simp only [if_true, dividedPowerB, map_smul, map_mul, pow_succ, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hη i, Matrix.mulVec_zero, smul_zero]

/-! ### The commutation rule on weight vectors -/

/-- The commutation rule on a vector `y` of weight `μ`, for `a ≥ 0`:
`E_i^(a) F_i^(b) y = ∑_{t = 0}^{a} [μ_i + a - b choose t] F_i^(b - t) E_i^(a - t) y`, where the
Gaussian binomial coefficient at `v_i` is written as `∏_{j < t} [μ_i + a - b - j] / [j + 1]`. -/
theorem letterElt_E_mul_letterElt_F_mulVec (i : I)
    (hq : ∀ n : ℕ, n ≠ 0 → ((s ^ C.index) ^ C.d i) ^ n ≠ 1) {μ : I → ℤ} {y : ι → K}
    (hy : y ∈ weightVectors C s ρ μ) {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    (ρ (letterElt C s (true, i, a) * letterElt C s (false, i, b))).mulVec y =
      ∑ t ∈ Finset.range (a.toNat + 1),
        (∏ j ∈ Finset.range t, (qInt ((s ^ C.index) ^ C.d i) ((j : ℤ) + 1))⁻¹ *
          qInt ((s ^ C.index) ^ C.d i) (μ i + a - b - j)) •
          (ρ (letterElt C s (false, i, b - t) * letterElt C s (true, i, a - t))).mulVec y := by
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  rw [Int.toNat_natCast, letterElt_natCast, letterElt_eq_zDividedPower]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hcomm := KBinomial.dividedPower_mul_zDividedPower hq
    (Uq.K_mul_K_neg (k := K) (q := s ^ C.index) (R := RootDatum.rootLattice C) _)
    (Uq.K_neg_mul_K _) (Uq.K_root_mul_E (s ^ C.index) (RootDatum.rootLattice C) i)
    (Uq.K_root_mul_F (s ^ C.index) (RootDatum.rootLattice C) i)
    (Uq.E_mul_F_sub' (s ^ C.index) (RootDatum.rootLattice C) i) r b
  rw [hcomm, map_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have e1 : (r : ℤ) - (t : ℤ) = ((r - t : ℕ) : ℤ) := by rw [Nat.cast_sub htr]
  rw [e1, letterElt_natCast, letterElt_eq_zDividedPower]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [map_mul, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, map_kBinom]
  set y' := (ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
    (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) (r - t))).mulVec y with hy'
  have hy'mem : y' ∈ weightVectors C s ρ (μ + ((r - t : ℕ) : ℤ) • C.simpleRoot i) :=
    dividedPower_E_mulVec_mem_weightVectors hy i (r - t)
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have hm : (μ + ((r - t : ℕ) : ℤ) • C.simpleRoot i) i = μ i + 2 * ((r - t : ℕ) : ℤ) := by
    simp [CartanDatum.simpleRoot, C.cartan_diag, mul_comm]
  have hK : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i))).mulVec y' =
      (((s ^ C.index) ^ C.d i : Kˣ) : K) ^ (μ i + 2 * ((r - t : ℕ) : ℤ)) • y' := by
    rw [hroot, mem_weightVectors.1 hy'mem i, hm, zpow_mul, zpow_natCast,
      Units.val_zpow_eq_zpow_val]
  have hK' : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
      (-(RootDatum.rootLattice C).root i))).mulVec y' =
      (((s ^ C.index) ^ C.d i : Kˣ) : K) ^ (-(μ i + 2 * ((r - t : ℕ) : ℤ))) • y' := by
    rw [hroot, K_mulVec_of_mem_weightVectors hy'mem]
    have e2 : ∑ j, (-Finsupp.single i (1 : ℤ)) j *
        ((C.d j : ℤ) * (μ + ((r - t : ℕ) : ℤ) • C.simpleRoot i) j) =
        (C.d i : ℤ) * (-(μ i + 2 * ((r - t : ℕ) : ℤ))) := by
      rw [Finset.sum_eq_single i]
      · rw [hm]
        simp
        ring
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [e2, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]
  rw [kBinom_mulVec_eq hq _ hK hK', Matrix.mulVec_smul]
  have hsc : ∀ j : ℕ, μ i + 2 * ((r - t : ℕ) : ℤ) + (2 * (t : ℤ) - r - b) - j =
      μ i + r - b - j := by
    intro j
    rw [Nat.cast_sub htr]
    ring
  simp only [hsc]

/-! ### Words in the `F_i` -/

/-- The weight of a word in the `F_i^(b)` is minus the weight of the element of the root lattice
that counts its exponents. -/
theorem wordWeight_eq_neg_toWeight {w : List (Letter I)}
    (hF : ∀ l ∈ w, l.1 = false) :
    wordWeight C w =
      -C.toWeight (w.map fun l => l.2.2 • (Pi.single l.2.1 1 : I → ℤ)).sum := by
  induction w with
  | nil => simp [CartanDatum.toWeight_zero]
  | cons l w ih =>
    obtain ⟨b, i, a⟩ := l
    have hb : b = false := hF (b, i, a) List.mem_cons_self
    subst hb
    rw [wordWeight_cons, ih fun l hl => hF l (List.mem_cons_of_mem _ hl), List.map_cons,
      List.sum_cons, CartanDatum.toWeight_add, CartanDatum.toWeight_smul,
      CartanDatum.toWeight_single]
    simp only [letterWeight, Bool.false_eq_true, if_false]
    rw [neg_add, neg_smul]

/-- The coordinates of the element of the root lattice that counts the exponents of a word add up
to the sum of the exponents. -/
theorem sum_rootCoord_eq (w : List (Letter I)) :
    ∑ i, (w.map fun l => l.2.2 • (Pi.single l.2.1 1 : I → ℤ)).sum i =
      (w.map fun l => l.2.2).sum := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp [Pi.single_apply]

/-- For a datum of finite type, a word in the `F_i^(b)` with nonnegative exponents, not all
zero, has a nonzero weight. -/
theorem wordWeight_ne_zero (hC : C.IsFiniteType) {w : List (Letter I)}
    (hF : ∀ l ∈ w, l.1 = false) (hnn : ∀ l ∈ w, 0 ≤ l.2.2) (hne : ∃ l ∈ w, l.2.2 ≠ 0) :
    wordWeight C w ≠ 0 := by
  intro h0
  rw [wordWeight_eq_neg_toWeight C hF, neg_eq_zero, ← C.toWeight_zero] at h0
  have hβ := hC.toWeight_injective h0
  have hsum : (w.map fun l => l.2.2).sum = 0 := by
    rw [← sum_rootCoord_eq, hβ]
    simp
  obtain ⟨l, hl, hl0⟩ := hne
  have hle : l.2.2 ≤ (w.map fun l => l.2.2).sum :=
    List.single_le_sum (fun x hx => by
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hx
      exact hnn l' hl') _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  have := hnn l hl
  omega

end QuantumGroup
