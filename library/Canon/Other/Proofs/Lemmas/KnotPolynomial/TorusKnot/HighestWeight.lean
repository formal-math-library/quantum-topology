import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Intertwining
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Fusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Highest weight vectors in weight modules given by matrices

For a parameter that is not a root of unity, a finite weight module satisfying the commutator
relation of quantum `sl₂` is generated from the highest weight vectors by the lowering operator,
and a highest weight vector generates a copy of an irreducible module.

## Main results

* `Canon.QHolonomicity.WeightModule.exists_eq_natCast_of_mem_highest`
* `Canon.QHolonomicity.WeightModule.weightVectors_le_lowered`
* `Canon.QHolonomicity.WeightModule.mem_loweredBelow_of_raise_pow_eq_zero`
* `Canon.QHolonomicity.WeightModule.exists_isHom_irreducible`
-/

open Matrix

namespace Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (M : WeightModule K ι)

/-- The module with the raising and lowering operators exchanged and the weights negated. -/
def flip : WeightModule K ι where
  wt i := -M.wt i
  raise := M.lower
  lower := M.raise
  wt_raise i j h := by have := M.wt_lower i j h; omega
  wt_lower i j h := by have := M.wt_raise i j h; omega

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem flip_flip : M.flip.flip = M := by ext <;> simp [flip]

/-- The commutator relation is unchanged by exchanging the two operators. -/
theorem HasCommutatorRelation.flip {M : WeightModule K ι} (h : M.HasCommutatorRelation A) :
    M.flip.HasCommutatorRelation A := by
  have hw : ∀ k, M.flip.weightPow A k = M.weightPow A (-k) := fun k => by
    simp [weightPow, WeightModule.flip]
  rw [HasCommutatorRelation, hw, hw, neg_neg,
    show M.flip.raise * M.flip.lower - M.flip.lower * M.flip.raise =
      -(M.raise * M.lower - M.lower * M.raise) from (neg_sub _ _).symm, smul_neg,
    show _ = _ from h, neg_sub]

/-- The vectors of one weight. -/
def weightVectors (μ : ℤ) : Submodule K (ι → K) where
  carrier := {x | ∀ i, M.wt i ≠ μ → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_weightVectors {μ : ℤ} {x : ι → K} :
    x ∈ M.weightVectors μ ↔ ∀ i, M.wt i ≠ μ → x i = 0 := Iff.rfl

/-- The highest weight vectors of one weight. -/
def highest (μ : ℤ) : Submodule K (ι → K) :=
  M.weightVectors μ ⊓ (LinearMap.ker M.raise.mulVecLin)

omit [DecidableEq ι] in
theorem mem_highest {μ : ℤ} {h : ι → K} :
    h ∈ M.highest μ ↔ h ∈ M.weightVectors μ ∧ M.raise *ᵥ h = 0 := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem weightVectors_flip (μ : ℤ) : M.flip.weightVectors μ = M.weightVectors (-μ) := by
  ext x
  simp [mem_weightVectors, flip, neg_eq_iff_eq_neg]

variable {M}

omit [DecidableEq ι] in
theorem raise_mem_weightVectors {μ : ℤ} {x : ι → K} (hx : x ∈ M.weightVectors μ) :
    M.raise *ᵥ x ∈ M.weightVectors (μ + 2) := fun i hi => by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : M.raise i j = 0
  · simp [h]
  · have := M.wt_raise i j h
    simp [hx j (by omega)]

omit [DecidableEq ι] in
theorem lower_mem_weightVectors {μ : ℤ} {x : ι → K} (hx : x ∈ M.weightVectors μ) :
    M.lower *ᵥ x ∈ M.weightVectors (μ - 2) := by
  rw [← neg_neg (μ - 2), ← M.weightVectors_flip,
    show -(μ - 2) = -μ + 2 by ring]
  refine M.flip.raise_mem_weightVectors ?_
  rwa [M.weightVectors_flip, neg_neg]

theorem raise_pow_mem_weightVectors {μ : ℤ} {x : ι → K} (hx : x ∈ M.weightVectors μ) :
    ∀ k : ℕ, (M.raise ^ k) *ᵥ x ∈ M.weightVectors (μ + 2 * k)
  | 0 => by simpa using hx
  | k + 1 => by
    rw [pow_succ', ← mulVec_mulVec,
      show μ + 2 * ((k + 1 : ℕ) : ℤ) = μ + 2 * k + 2 by push_cast; ring]
    exact raise_mem_weightVectors (raise_pow_mem_weightVectors hx k)

theorem lower_pow_mem_weightVectors {μ : ℤ} {x : ι → K} (hx : x ∈ M.weightVectors μ) :
    ∀ k : ℕ, (M.lower ^ k) *ᵥ x ∈ M.weightVectors (μ - 2 * k)
  | 0 => by simpa using hx
  | k + 1 => by
    rw [pow_succ', ← mulVec_mulVec,
      show μ - 2 * ((k + 1 : ℕ) : ℤ) = μ - 2 * k - 2 by push_cast; ring]
    exact lower_mem_weightVectors (lower_pow_mem_weightVectors hx k)

omit [DecidableEq ι] in
/-- A non-zero vector of a weight has a basis vector of that weight. -/
theorem exists_wt_eq_of_ne_zero {μ : ℤ} {x : ι → K} (hx : x ∈ M.weightVectors μ) (h0 : x ≠ 0) :
    ∃ i, M.wt i = μ := by
  by_contra h
  push Not at h
  exact h0 (funext fun i => hx i (h i))

variable (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)

include hA

theorem val_sq_sub_inv_ne_zero : (((A ^ 2 : Kˣ)) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) ≠ 0 := by
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact sq_sub_inv_sq_ne_zero hA

/-- Quantum integers other than zero do not vanish. -/
theorem qInt_sq_ne_zero {n : ℤ} (hn : n ≠ 0) : qInt (A ^ 2) n ≠ 0 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [qInt_natCast]; exact qNat_sq_ne_zero hA (by omega)
  · rw [qInt_neg, qInt_natCast, neg_ne_zero]; exact qNat_sq_ne_zero hA (by omega)

/-- The commutator on a vector of weight `μ` is the quantum integer `[μ]`. -/
theorem raise_lower_mulVec (hM : M.HasCommutatorRelation A) {μ : ℤ} {x : ι → K}
    (hx : x ∈ M.weightVectors μ) :
    M.raise *ᵥ (M.lower *ᵥ x) = M.lower *ᵥ (M.raise *ᵥ x) + qInt (A ^ 2) μ • x := by
  have hw : ∀ k : ℤ, M.weightPow A k *ᵥ x = ((A ^ (k * μ) : Kˣ) : K) • x := fun k => by
    funext i
    rw [weightPow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : M.wt i = μ
    · rw [h]
    · rw [hx i h, mul_zero, mul_zero]
  have h := congrArg (· *ᵥ x) (show _ = _ from hM)
  simp only [smul_mulVec, sub_mulVec, ← mulVec_mulVec, hw] at h
  refine sub_eq_iff_eq_add'.1 (smul_right_injective _ (sq_sub_inv_sq_ne_zero hA) ?_)
  simp only at h ⊢
  rw [h, smul_smul, ← sub_smul]
  congr 1
  rw [show (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 =
    ((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) by rw [← inv_pow]; push_cast; rfl,
    sub_inv_mul_qInt, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- The recursion of the coefficients of `EF` along a string. -/
theorem qNat_mul_qInt_add (lam : ℤ) (j : ℕ) :
    qNat (A ^ 2) (j + 1) * qInt (A ^ 2) (lam - j) + qInt (A ^ 2) (lam - 2 * (j + 1 : ℕ)) =
      qNat (A ^ 2) (j + 2) * qInt (A ^ 2) (lam - (j + 1 : ℕ)) := by
  have hq : ∀ n : ℤ, n ≠ 0 → (A ^ 2 : Kˣ) ^ n ≠ 1 := fun n hn h => qInt_sq_ne_zero hA hn <| by
    refine (mul_eq_zero.1 ?_).resolve_left (val_sq_sub_inv_ne_zero hA)
    rw [sub_inv_mul_qInt, h, zpow_neg, h, inv_one, sub_self]
  have h := qInt_add_mul_qInt_add (A ^ 2) hq (j + 1 : ℕ) ((j : ℤ) - lam) 1
  rw [show qInt (A ^ 2) (1 : ℤ) = 1 by simp [qInt, qNat], one_mul,
    show (j : ℤ) - lam + 1 = -(lam - (j + 1 : ℕ)) by push_cast; ring,
    show ((j + 1 : ℕ) : ℤ) + ((j : ℤ) - lam) + 1 = -(lam - 2 * (j + 1 : ℕ)) by push_cast; ring,
    show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
    show (j : ℤ) - lam = -(lam - j) by ring] at h
  simp only [qInt_neg, qInt_natCast] at h
  linear_combination h

/-- The raising operator steps back along the string of a highest weight vector. -/
theorem raise_lower_pow_highest (hM : M.HasCommutatorRelation A) {μ : ℤ} {h : ι → K}
    (hh : h ∈ M.highest μ) : ∀ j : ℕ, M.raise *ᵥ ((M.lower ^ (j + 1)) *ᵥ h) =
      (qNat (A ^ 2) (j + 1) * qInt (A ^ 2) (μ - j)) • ((M.lower ^ j) *ᵥ h)
  | 0 => by
    simp [raise_lower_mulVec hA hM hh.1, (M.mem_highest.1 hh).2, qNat_one]
  | j + 1 => by
    rw [pow_succ' _ (j + 1), ← mulVec_mulVec,
      raise_lower_mulVec hA hM (lower_pow_mem_weightVectors hh.1 (j + 1)),
      raise_lower_pow_highest hM hh j, mulVec_smul, mulVec_mulVec, ← pow_succ', ← add_smul,
      qNat_mul_qInt_add hA]

/-- A non-zero highest weight vector has a natural weight `m` and a string of length `m + 1`. -/
theorem exists_eq_natCast_of_mem_highest (hM : M.HasCommutatorRelation A) {μ : ℤ} {h : ι → K}
    (hh : h ∈ M.highest μ) (h0 : h ≠ 0) :
    ∃ m : ℕ, μ = m ∧ (M.lower ^ m) *ᵥ h ≠ 0 ∧ (M.lower ^ (m + 1)) *ᵥ h = 0 := by
  classical
  have hex : ∃ k, (M.lower ^ k) *ᵥ h = 0 := by
    obtain ⟨B, hB⟩ := (Set.finite_range M.wt).bddBelow
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := exists_wt_eq_of_ne_zero
      (lower_pow_mem_weightVectors hh.1 ((μ - B).toNat + 1)) (hc _)
    have := hB ⟨i, rfl⟩
    omega
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine ⟨Nat.find hex - 1, ?_⟩
    have : Nat.find hex ≠ 0 := fun e => h0 (by simpa [e] using Nat.find_spec hex)
    omega
  have hne : (M.lower ^ m) *ᵥ h ≠ 0 := Nat.find_min hex (by omega)
  have hz : (M.lower ^ (m + 1)) *ᵥ h = 0 := hm ▸ Nat.find_spec hex
  refine ⟨m, ?_, hne, hz⟩
  have hs := raise_lower_pow_highest hA hM hh m
  rw [hz, mulVec_zero, eq_comm, smul_eq_zero] at hs
  by_contra hμ
  exact mul_ne_zero (qNat_sq_ne_zero hA (Nat.succ_ne_zero m))
    (qInt_sq_ne_zero hA (sub_ne_zero.2 hμ)) (hs.resolve_right hne)

/-- A vector beyond the end of a string vanishes. -/
theorem lower_pow_highest_eq_zero (hM : M.HasCommutatorRelation A) {μ : ℤ} {h : ι → K}
    (hh : h ∈ M.highest μ) {j : ℕ} (hj : μ < j) : (M.lower ^ j) *ᵥ h = 0 := by
  by_cases h0 : h = 0
  · simp [h0]
  obtain ⟨m, hm, -, hz⟩ := exists_eq_natCast_of_mem_highest hA hM hh h0
  rw [show j = (j - (m + 1)) + (m + 1) by omega, pow_add, ← mulVec_mulVec, hz, mulVec_zero]

omit hA

variable (M) in
/-- The span of the `j`-fold lowerings, `j < J`, of highest weight vectors, landing in weight
`μ`. -/
def loweredBelow (μ : ℤ) (J : ℕ) : Submodule K (ι → K) :=
  ⨆ j : Fin J, (M.highest (μ + 2 * (j : ℕ))).map (M.lower ^ (j : ℕ)).mulVecLin

variable (M) in
/-- The span of all lowerings of highest weight vectors that land in weight `μ`. -/
def lowered (μ : ℤ) : Submodule K (ι → K) :=
  ⨆ j : ℕ, (M.highest (μ + 2 * j)).map (M.lower ^ j).mulVecLin

theorem lower_pow_mem_lowered {μ ν : ℤ} {h : ι → K} (hh : h ∈ M.highest ν) (j : ℕ)
    (hν : ν = μ + 2 * j) : (M.lower ^ j) *ᵥ h ∈ M.lowered μ :=
  Submodule.mem_iSup_of_mem j ⟨h, hν ▸ hh, rfl⟩

theorem lower_mem_lowered {μ : ℤ} {x : ι → K} (hx : x ∈ M.lowered (μ + 2)) :
    M.lower *ᵥ x ∈ M.lowered μ := by
  suffices M.lowered (μ + 2) ≤ (M.lowered μ).comap M.lower.mulVecLin from this hx
  refine iSup_le fun j => ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← pow_succ']
  exact lower_pow_mem_lowered hh (j + 1) (by push_cast; ring)

include hA

theorem raise_mem_lowered (hM : M.HasCommutatorRelation A) {μ : ℤ} {x : ι → K}
    (hx : x ∈ M.lowered μ) : M.raise *ᵥ x ∈ M.lowered (μ + 2) := by
  suffices M.lowered μ ≤ (M.lowered (μ + 2)).comap M.raise.mulVecLin from this hx
  refine iSup_le fun j => ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply]
  cases j with
  | zero =>
    rw [pow_zero, one_mulVec, (M.mem_highest.1 hh).2]
    exact zero_mem _
  | succ j =>
    rw [raise_lower_pow_highest hA hM hh j]
    exact Submodule.smul_mem _ _ (lower_pow_mem_lowered hh j (by push_cast; ring))

/-- In positive weights every sum of lowered highest weight vectors is `EF` of another. -/
theorem exists_raise_lower_eq (hM : M.HasCommutatorRelation A) {μ : ℤ} (hμ : 0 < μ) {x : ι → K}
    (hx : x ∈ M.lowered μ) : ∃ y ∈ M.lowered μ, M.raise *ᵥ (M.lower *ᵥ y) = x := by
  suffices M.lowered μ ≤ (M.lowered μ).map (M.raise * M.lower).mulVecLin by
    obtain ⟨y, hy, he⟩ := this hx
    exact ⟨y, hy, by rw [mulVec_mulVec]; exact he⟩
  refine iSup_le fun j => ?_
  rintro _ ⟨h, hh, rfl⟩
  set c := qNat (A ^ 2) (j + 1) * qInt (A ^ 2) (μ + 2 * (j : ℤ) - j)
  have hc : c ≠ 0 :=
    mul_ne_zero (qNat_sq_ne_zero hA (Nat.succ_ne_zero j)) (qInt_sq_ne_zero hA (by omega))
  refine ⟨c⁻¹ • ((M.lower ^ j) *ᵥ h),
    Submodule.smul_mem _ _ (lower_pow_mem_lowered hh j rfl), ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, ← mulVec_mulVec, mulVec_mulVec _ M.lower,
    ← pow_succ', raise_lower_pow_highest hA hM hh j, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Weights at least `-1` are generated by lowering highest weight vectors. -/
theorem weightVectors_le_lowered_of_neg_one_le (hM : M.HasCommutatorRelation A) :
    ∀ μ : ℤ, -1 ≤ μ → M.weightVectors μ ≤ M.lowered μ := by
  obtain ⟨B, hB⟩ := (Set.finite_range M.wt).bddAbove
  suffices ∀ (d : ℕ) (μ : ℤ), -1 ≤ μ → B < μ + d → M.weightVectors μ ≤ M.lowered μ from
    fun μ hμ => this ((B - μ).toNat + 1) μ hμ (by omega)
  intro d
  induction d with
  | zero =>
    intro μ _ hBμ x hx
    rcases eq_or_ne x 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨i, hi⟩ := exists_wt_eq_of_ne_zero hx h0
    have := hB ⟨i, rfl⟩
    omega
  | succ d ih =>
    intro μ hμ hBμ x hx
    have hEx : M.raise *ᵥ x ∈ M.lowered (μ + 2) :=
      ih (μ + 2) (by omega) (by push_cast at hBμ; omega) (raise_mem_weightVectors hx)
    obtain ⟨y, hy, he⟩ := exists_raise_lower_eq hA hM (by omega) hEx
    have hyw : y ∈ M.weightVectors (μ + 2) := by
      refine (iSup_le fun j => ?_ : M.lowered (μ + 2) ≤ _) hy
      rintro _ ⟨h, hh, rfl⟩
      simpa using lower_pow_mem_weightVectors hh.1 j
    have hh : x - M.lower *ᵥ y ∈ M.highest μ :=
      M.mem_highest.2 ⟨sub_mem hx (by simpa using lower_mem_weightVectors hyw),
        by rw [mulVec_sub, he, sub_self]⟩
    rw [← sub_add_cancel x (M.lower *ᵥ y)]
    refine add_mem ?_ (lower_mem_lowered hy)
    simpa using lower_pow_mem_lowered hh 0 (by simp)

/-- A lowest weight vector is a lowering of a highest weight vector. -/
theorem highest_flip_le_lowered (hM : M.HasCommutatorRelation A) {μ : ℤ} {l : ι → K}
    (hl : l ∈ M.flip.highest μ) : l ∈ M.lowered (-μ) := by
  rcases eq_or_ne l 0 with rfl | h0
  · exact zero_mem _
  obtain ⟨m, rfl, hne, hz⟩ := exists_eq_natCast_of_mem_highest hA hM.flip hl h0
  have hh : (M.raise ^ m) *ᵥ l ∈ M.highest (m : ℤ) := by
    refine M.mem_highest.2 ⟨?_, by rw [mulVec_mulVec, ← pow_succ']; exact hz⟩
    have hlw : l ∈ M.weightVectors (-(m : ℤ)) := M.weightVectors_flip m ▸ hl.1
    simpa [two_mul] using raise_pow_mem_weightVectors hlw m
  have hback : ∀ k, k ≤ m → ∃ c : K, c ≠ 0 ∧
      (M.lower ^ k) *ᵥ ((M.raise ^ m) *ᵥ l) = c • ((M.raise ^ (m - k)) *ᵥ l) := by
    intro k hk
    induction k with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc, he⟩ := ih (by omega)
      have hs := raise_lower_pow_highest hA hM.flip hl (m - (k + 1))
      refine ⟨c * (qNat (A ^ 2) (m - (k + 1) + 1) * qInt (A ^ 2) ((m : ℤ) - (m - (k + 1) : ℕ))),
        mul_ne_zero hc (mul_ne_zero (qNat_sq_ne_zero hA (Nat.succ_ne_zero _))
          (qInt_sq_ne_zero hA (by omega))), ?_⟩
      rw [pow_succ' M.lower, ← mulVec_mulVec, he, mulVec_smul,
        show m - k = m - (k + 1) + 1 by omega]
      erw [hs]
      rw [smul_smul]
      rfl
  obtain ⟨c, hc, he⟩ := hback m le_rfl
  rw [Nat.sub_self, pow_zero, one_mulVec] at he
  rw [← inv_smul_smul₀ hc l, ← he]
  exact Submodule.smul_mem _ _ (lower_pow_mem_lowered hh m (by ring))

/-- Every weight is generated by lowering highest weight vectors. -/
theorem weightVectors_le_lowered (hM : M.HasCommutatorRelation A) (μ : ℤ) :
    M.weightVectors μ ≤ M.lowered μ := by
  rcases le_or_gt (-1) μ with h | h
  · exact weightVectors_le_lowered_of_neg_one_le hA hM μ h
  intro x hx
  have hx' : x ∈ M.flip.lowered (-μ) :=
    weightVectors_le_lowered_of_neg_one_le hA hM.flip (-μ) (by omega)
      (by rwa [M.weightVectors_flip, neg_neg])
  refine (iSup_le fun j => ?_ : M.flip.lowered (-μ) ≤ _) hx'
  rintro _ ⟨l, hl, rfl⟩
  have key : ∀ (k : ℕ) (ν : ℤ) (y : ι → K), y ∈ M.lowered ν →
      (M.raise ^ k) *ᵥ y ∈ M.lowered (ν + 2 * k) := by
    intro k
    induction k with
    | zero => intro ν y hy; simpa using hy
    | succ k ih =>
      intro ν y hy
      rw [pow_succ', ← mulVec_mulVec,
        show ν + 2 * ((k + 1 : ℕ) : ℤ) = ν + 2 * k + 2 by push_cast; ring]
      exact raise_mem_lowered hA hM (ih ν y hy)
  have := key j _ l (highest_flip_le_lowered hA hM hl)
  rwa [show -(-μ + 2 * (j : ℤ)) + 2 * j = μ by ring] at this

/-- A vector killed by `E ^ N` only involves strings entered at depth less than `N`. -/
theorem mem_loweredBelow_of_raise_pow_eq_zero (hM : M.HasCommutatorRelation A) {μ : ℤ} {N : ℕ}
    {x : ι → K} (hx : x ∈ M.weightVectors μ) (hN : (M.raise ^ N) *ᵥ x = 0) :
    x ∈ M.loweredBelow μ N := by
  have hzero : ∀ (j : ℕ) (ν : ℤ) (h : ι → K), h ∈ M.highest ν →
      (M.raise ^ (j + 1)) *ᵥ ((M.lower ^ j) *ᵥ h) = 0 := by
    intro j
    induction j with
    | zero => intro ν h hh; simpa using (M.mem_highest.1 hh).2
    | succ j ih =>
      intro ν h hh
      rw [pow_succ, ← mulVec_mulVec, raise_lower_pow_highest hA hM hh, mulVec_smul, ih ν h hh,
        smul_zero]
  have hmono : ∀ J, M.loweredBelow μ J ≤ M.loweredBelow μ (J + 1) := fun J =>
    iSup_le fun j => le_iSup (fun i : Fin (J + 1) =>
      (M.highest (μ + 2 * (i : ℕ))).map (M.lower ^ (i : ℕ)).mulVecLin) j.castSucc
  have hsplit : ∀ (J : ℕ), ∀ y ∈ M.loweredBelow μ (J + 1), ∃ h ∈ M.highest (μ + 2 * (J : ℕ)),
      y - (M.lower ^ J) *ᵥ h ∈ M.loweredBelow μ J := by
    intro J y hy
    suffices M.loweredBelow μ (J + 1) ≤
        M.loweredBelow μ J ⊔ (M.highest (μ + 2 * (J : ℕ))).map (M.lower ^ J).mulVecLin by
      obtain ⟨a, ha, b, ⟨h, hh, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this hy)
      exact ⟨h, hh, by simpa using ha⟩
    refine iSup_le fun j => ?_
    rcases j.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · exact le_sup_of_le_left (le_iSup (fun i : Fin J =>
        (M.highest (μ + 2 * (i : ℕ))).map (M.lower ^ (i : ℕ)).mulVecLin) i)
    · exact le_sup_right
  have hkill : ∀ J, M.loweredBelow μ J ≤ LinearMap.ker (M.raise ^ J).mulVecLin := by
    intro J
    refine iSup_le fun j => ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r + ((j : ℕ) + 1) = J := ⟨J - ((j : ℕ) + 1), by omega⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← hr, pow_add _ r, ← mulVec_mulVec,
      hzero _ _ h hh, mulVec_zero]
  have hcoef : ∀ (J : ℕ) (ν : ℤ) (h : ι → K), h ∈ M.highest ν → (J : ℤ) ≤ ν → ∃ c : K, c ≠ 0 ∧
      (M.raise ^ J) *ᵥ ((M.lower ^ J) *ᵥ h) = c • h := by
    intro J
    induction J with
    | zero => intro ν h _ _; exact ⟨1, one_ne_zero, by simp⟩
    | succ J ih =>
      intro ν h hh hJ
      obtain ⟨c, hc, he⟩ := ih ν h hh (by omega)
      refine ⟨qNat (A ^ 2) (J + 1) * qInt (A ^ 2) (ν - J) * c,
        mul_ne_zero (mul_ne_zero (qNat_sq_ne_zero hA (Nat.succ_ne_zero J))
          (qInt_sq_ne_zero hA (by omega))) hc, ?_⟩
      rw [pow_succ, ← mulVec_mulVec, raise_lower_pow_highest hA hM hh, mulVec_smul, he,
        smul_smul]
  have hdown : ∀ d : ℕ, x ∈ M.loweredBelow μ (N + d) → x ∈ M.loweredBelow μ N := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro hd
      apply ih
      obtain ⟨h, hh, hy⟩ := hsplit (N + d) x hd
      suffices (M.lower ^ (N + d)) *ᵥ h = 0 by simpa [this] using hy
      rcases lt_or_ge (μ + 2 * ((N + d : ℕ) : ℤ)) (N + d : ℕ) with hlt | hge
      · exact lower_pow_highest_eq_zero hA hM hh hlt
      obtain ⟨c, hc, he⟩ := hcoef (N + d) _ h hh hge
      have h1 : (M.raise ^ (N + d)) *ᵥ (x - (M.lower ^ (N + d)) *ᵥ h) = 0 := hkill _ hy
      rw [mulVec_sub, add_comm N d, pow_add, ← mulVec_mulVec, hN, mulVec_zero, zero_sub,
        neg_eq_zero, ← pow_add, add_comm d N, he, smul_eq_zero] at h1
      rw [h1.resolve_left hc, mulVec_zero]
  obtain ⟨B, hB⟩ := (Set.finite_range M.wt).bddAbove
  have hall : x ∈ M.loweredBelow μ (N + ((B - μ).toNat + 1)) := by
    refine (iSup_le fun j => ?_ : M.lowered μ ≤ _) (weightVectors_le_lowered hA hM μ hx)
    rintro _ ⟨h, hh, rfl⟩
    by_cases hj : j < N + ((B - μ).toNat + 1)
    · exact Submodule.mem_iSup_of_mem (⟨j, hj⟩ : Fin _) ⟨h, hh, rfl⟩
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    obtain ⟨i, hi⟩ := exists_wt_eq_of_ne_zero hh.1 h0
    have := hB ⟨i, rfl⟩
    omega
  exact hdown _ hall

/-- A highest weight vector of weight `m` gives a map from the module of dimension `m + 1`. -/
theorem exists_isHom_irreducible (hM : M.HasCommutatorRelation A) {m : ℕ} {h : ι → K}
    (hh : h ∈ M.highest m) :
    ∃ g : Matrix ι (Fin (m + 1)) K, IsHom (irreducible A (m + 1)) M g ∧
      ∀ j : Fin (m + 1), (fun i => g i j) = (M.lower ^ (j : ℕ)) *ᵥ h := by
  let f : ℕ → ι → K := fun j => (M.lower ^ j) *ᵥ h
  refine ⟨of fun i j => f j i, ⟨fun i j hij => ?_, ?_, ?_⟩, fun j => rfl⟩
  · have hmem := lower_pow_mem_weightVectors hh.1 (j : ℕ)
    by_contra hne
    refine hij (hmem i ?_)
    simp only [irreducible] at hne
    push_cast at hne
    omega
  · ext i j
    rw [Matrix.mul_apply]
    simp only [of_apply, sum_mul_raise_irreducible A (fun x => f x i)]
    change _ = (M.raise *ᵥ f j) i
    rcases hj : (j : ℕ) with _ | k
    · simp [f, (M.mem_highest.1 hh).2]
    · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      simp only [f]
      rw [raise_lower_pow_highest hA hM hh, Pi.smul_apply, smul_eq_mul,
        show (m : ℤ) - k = ((m + 1 - (k + 1) : ℕ) : ℤ) by omega, qInt_natCast]
      ring
  · ext i j
    rw [Matrix.mul_apply]
    simp only [of_apply, sum_mul_lower_irreducible A (fun x => f x i)]
    change _ = (M.lower *ᵥ f j) i
    rw [show M.lower *ᵥ f j = f ((j : ℕ) + 1) by simp [f, pow_succ', mulVec_mulVec]]
    split_ifs with hlt
    · rfl
    · rw [show (j : ℕ) + 1 = m + 1 by omega]
      simp [f, lower_pow_highest_eq_zero hA hM hh (show (m : ℤ) < ((m + 1 : ℕ) : ℤ) by omega)]

end Canon.QHolonomicity.WeightModule
