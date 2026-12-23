import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTwistedBialgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.KashiwaraStrings
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# Divided powers on the integral form of `V(λ)`

The parts of the integral form of `V(λ)` in each degree are carried into one another by the divided
powers of `E i` and `F i`; below the top of a string a divided power of `F i` is an integral
combination of higher ones; and in a degree below the dominant weight off one index the kernel of
`P ↦ P v_λ` is a single left ideal.
-/

noncomputable section

namespace Canon

variable {R : Type*} [CommRing R] (q : Rˣ)

lemma qChoose_mem {S : Subring R} (hS : ∀ a : ℤ, ((q ^ a : Rˣ) : R) ∈ S) (x : ℤ) (t : ℕ) :
    qChoose q x t ∈ S := by
  have h : ∀ n k : ℕ, qBinom q n k ∈ S := fun n => by
    induction n with
    | zero => rintro (_ | k) <;> simp [qBinom_zero_succ]
    | succ n ih =>
      rintro (_ | k)
      · simp
      · rw [qBinom_succ_succ]
        exact add_mem (mul_mem (hS _) (ih _)) (mul_mem (hS _) (ih _))
  unfold qChoose
  split_ifs
  exacts [h _ _, mul_mem (pow_mem (neg_mem (one_mem _)) _) (h _ _)]

/-- If the sums of the products of `[-1 - d, ·]` with a sequence vanish from some point on, then so
does its alternating sum weighted by the powers of `q ^ d`. -/
lemma sum_neg_one_pow_smul_eq_zero {V : Type*} [AddCommGroup V] [Module R V] :
    ∀ (d M₀ : ℕ) (X : ℕ → V), (∀ M, M₀ ≤ M → ∑ m ∈ Finset.range (M + 1),
      qChoose q (-1 - d) (M - m) • X m = 0) →
      ∀ M, M₀ + d ≤ M → ∑ m ∈ Finset.range (M + 1), ((-1 : R) ^ (M - m) *
        ((q ^ ((d : ℤ) * m) : Rˣ) : R)) • X m = 0
  | 0, M₀, X, h, M, hM => by
    simpa [qChoose] using h M (by omega)
  | d + 1, M₀, X, h, M, hM => by
    have h' : ∀ M, M₀ + 1 ≤ M → ∑ m ∈ Finset.range (M + 1),
        qChoose q (-1 - (d : ℤ)) (M - m) • ((q ^ (m : ℤ) : Rˣ) : R) • X m = 0 := fun M hM => by
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have e₁ := congrArg (((q ^ ((M : ℤ) + 1) : Rˣ) : R) • ·) (h (M + 1) (by omega))
      have e₂ := congrArg (((q ^ ((M : ℤ) + ((d : ℤ) + 2)) : Rˣ) : R) • ·) (h M (by omega))
      simp only [smul_zero, Finset.smul_sum, smul_smul] at e₁ e₂
      rw [Finset.sum_range_succ, Nat.sub_self, qChoose_zero_right, mul_one] at e₁
      rw [Finset.sum_range_succ, Nat.sub_self, qChoose_zero_right, one_smul]
      calc _ = (∑ m ∈ Finset.range (M + 1), (((q ^ ((M : ℤ) + 1) : Rˣ) : R) *
              qChoose q (-1 - ((d + 1 : ℕ) : ℤ)) (M + 1 - m)) • X m +
            ((q ^ ((M : ℤ) + 1) : Rˣ) : R) • X (M + 1)) +
          ∑ m ∈ Finset.range (M + 1), (((q ^ ((M : ℤ) + ((d : ℤ) + 2)) : Rˣ) : R) *
              qChoose q (-1 - ((d + 1 : ℕ) : ℤ)) (M - m)) • X m := by
            rw [add_right_comm, ← Finset.sum_add_distrib, Nat.cast_succ]
            congr 1
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
            rw [← add_smul, smul_smul, Nat.sub_add_comm hm,
              show (-1 : ℤ) - d = -1 - ((d + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
              qChoose_add_one, add_mul, Nat.cast_sub hm]
            congr 1
            simp only [mul_right_comm _ _ ((q ^ (m : ℤ) : Rˣ) : R), ← Units.val_mul, ← zpow_add]
            push_cast
            ring_nf
        _ = 0 := by rw [e₁, e₂, add_zero]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
      (sum_neg_one_pow_smul_eq_zero d (M₀ + 1) _ h' M (by omega))
    rw [smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 4
    push_cast
    ring

namespace QuantumGroup

open VermaModule Finset

variable {I : Type*} (D : CartanDatum I) (i : I)

section Module

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (QuantumGroup D.rootLattice qVar) V]
  [IsScalarTower (RatFunc ℚ) (QuantumGroup D.rootLattice qVar) V] {k : ℤ} {v : V}

lemma dividedE_smul_mem_weightLine (hv : v ∈ weightLine D V i k) : ∀ r : ℕ,
    (dividedE i r : QuantumGroup D.rootLattice qVar) • v ∈ weightLine D V i (k + 2 * r) :=
  fun r => by
  rw [dividedE, smul_assoc]
  refine Submodule.smul_mem _ _ ?_
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [pow_succ', mul_smul, show k + 2 * ((r + 1 : ℕ) : ℤ) = k + 2 * r + 2 by push_cast; ring]
    exact E_mem_weightLine i _ ih

/-- `E^(m) F^(a)` on a vector of weight `k`. -/
lemma dividedE_smul_dividedF_smul (hv : v ∈ weightLine D V i k) (m a : ℕ) :
    (dividedE i m : QuantumGroup D.rootLattice qVar) •
        (dividedF i a : QuantumGroup D.rootLattice qVar) • v =
      ∑ j ∈ range (min m a + 1),
        qChoose (qVar ^ D.d i) (k + m - a) j •
          (dividedF i (a - j) : QuantumGroup D.rootLattice qVar) •
            (dividedE i (m - j) : QuantumGroup D.rootLattice qVar) • v := by
  rw [← mul_smul, dividedE_mul_dividedF, sum_smul]
  refine sum_congr rfl fun j hj => ?_
  have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [mul_smul, mul_smul,
    kBinom_smul_of_Ki_smul
      ((mem_weightLine i).1 (dividedE_smul_mem_weightLine D i hv _)),
    smul_comm (dividedF i (a - j) : QuantumGroup _ _), Nat.cast_sub (hj.trans (min_le_left _ _))]
  congr 2
  ring

/-- For a vector `v` of weight `k < s` on which `F i` is nilpotent, `F^(s) v` is a combination,
with signed powers of `q_i` as coefficients, of the `F^(s+m) E^(m) v` with `m ≥ 1`. -/
lemma exists_dividedF_smul_eq_sum (hv : v ∈ weightLine D V i k)
    (hF : ∃ N : ℕ, (F i : QuantumGroup D.rootLattice qVar) ^ N • v = 0) {s : ℕ} (hs : k < s) :
    ∃ M, ∀ M' ≥ M, (dividedF i s : QuantumGroup D.rootLattice qVar) • v =
      -∑ m ∈ range M',
        ((-(((qVar ^ D.d i) ^ ((s : ℤ) - k - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ (m + 1)) •
        (dividedF i (s + (m + 1)) : QuantumGroup D.rootLattice qVar) •
          (dividedE i (m + 1) : QuantumGroup D.rootLattice qVar) • v := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k - s = -1 - (d : ℤ) := ⟨((s : ℤ) - k - 1).toNat, by omega⟩
  refine ⟨N + d, fun M hM => ?_⟩
  have h : ∀ M, N ≤ M → ∑ m ∈ range (M + 1),
      qChoose (qVar ^ D.d i) (-1 - (d : ℤ)) (M - m) •
        (dividedF i (s + m) : QuantumGroup D.rootLattice qVar) •
          (dividedE i m : QuantumGroup D.rootLattice qVar) • v = 0 := fun M hM => by
    have h := dividedE_smul_dividedF_smul D i hv M (s + M)
    rw [show (dividedF i (s + M) : QuantumGroup D.rootLattice qVar) • v = 0 by
        rw [dividedF, smul_assoc, ← Nat.sub_add_cancel (hM.trans (Nat.le_add_left M s)), pow_add,
          mul_smul, hN, smul_zero, smul_zero],
      smul_zero, min_eq_left (Nat.le_add_left M s), ← sum_range_reflect] at h
    refine Eq.trans (sum_congr rfl fun m hm => ?_) h.symm
    have hm := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [← hd, show M + 1 - 1 - m = M - m by omega, show s + M - (M - m) = s + m by omega,
      show M - (M - m) = m by omega,
      show k + (M : ℤ) - ((s + M : ℕ) : ℤ) = k - s by push_cast; ring]
  have h' := congrArg ((-1 : RatFunc ℚ) ^ M • ·)
    (sum_neg_one_pow_smul_eq_zero _ d N _ h M hM)
  simp only [smul_zero, smul_sum, smul_smul] at h'
  rw [sum_range_succ'] at h'
  convert eq_neg_of_add_eq_zero_right h' using 1
  · simp [dividedE, qFactorial_zero, ← pow_add, ← two_mul, pow_mul]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  rw [← mul_smul (dividedF i (s + (m + 1)) : QuantumGroup D.rootLattice qVar)]
  congr 1
  rw [← mul_assoc, ← pow_add, show M + (M - (m + 1)) = (m + 1) + 2 * (M - (m + 1)) by omega,
    neg_pow, show (d : ℤ) = (s : ℤ) - k - 1 by omega, zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val, pow_add (-1 : RatFunc ℚ) (m + 1), pow_mul, neg_one_sq, one_pow,
    mul_one]

end Module

variable (n : I → ℕ)

/-- The part in degree `ν` of the integral form of `V(λ)`: the span over `ℤ[q, q⁻¹]` of the
`P v_λ` for the products `P` of divided powers of weight `ν`. -/
def integralDegreePart (ν : I →₀ ℕ) : Submodule integralLaurent (HighestWeightModule D n) :=
  Submodule.span integralLaurent
    {v | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
      projHighestWeight D n (NegativeHalf.dividedWord D w) = v}

variable {D n} {i}

lemma mem_integralDegreePart {ν : I →₀ ℕ} {v : HighestWeightModule D n} :
    v ∈ integralDegreePart D n ν ↔ ∃ x ∈ NegativeHalf.integralForm D,
      x ∈ NegativeHalf.weightSpace ν ∧ projHighestWeight D n x = v := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, rfl, rfl⟩ := hv
      exact ⟨_, NegativeHalf.dividedWord_mem w, NegativeHalf.dividedWord_mem_weightSpace w, rfl⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, hx', rfl⟩ := ha
      obtain ⟨y, hy, hy', rfl⟩ := hb
      exact ⟨x + y, add_mem hx hy, add_mem hx' hy', map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨x, hx, hx', rfl⟩ := ha
      obtain ⟨_, p, rfl⟩ := c
      exact ⟨p • x, Subalgebra.smul_mem _ hx p, Submodule.smul_mem _ _ hx', by
        rw [NegativeHalf.laurent_smul_def, map_smul]; rfl⟩
  · rintro ⟨x, hx, hx', rfl⟩
    have h : (⟨x, hx⟩ : NegativeHalf.integralForm D) ∈ _ :=
      NegativeHalf.mem_span_dividedWord (show ⟨x, hx⟩ ∈ NegativeHalf.integralWeightSpace D ν
        from hx')
    suffices ∀ y : NegativeHalf.integralForm D, y ∈ Submodule.span (LaurentPolynomial ℤ)
        {y : NegativeHalf.integralForm D | ∃ w : List (I × ℕ),
          (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧ (y : NegativeHalf D) =
            NegativeHalf.dividedWord D w} →
        projHighestWeight D n y ∈ integralDegreePart D n ν from this _ h
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, e⟩ := hy
      exact Submodule.subset_span ⟨w, hw, by rw [e]⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul p a _ ha =>
      rw [SetLike.val_smul, NegativeHalf.laurent_smul_def, map_smul]
      exact Submodule.smul_mem _ (⟨_, p, rfl⟩ : integralLaurent) ha

lemma integralDegreePart_le_degreeSpace {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ integralDegreePart D n ν) : v ∈ degreeSpace D n ν := by
  obtain ⟨x, -, hx, rfl⟩ := mem_integralDegreePart.1 hv
  exact ⟨x, hx, rfl⟩

variable (i) in
lemma mem_weightLine_of_mem_integralDegreePart {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ integralDegreePart D n ν) :
    v ∈ weightLine D (HighestWeightModule D n) i (degreeWeight D n ν i) :=
  degreeSpace_le_weightLine D n i ν (integralDegreePart_le_degreeSpace hv)

lemma projHighestWeight_dividedPower_mul (l : I) (a : ℕ) (x : NegativeHalf D) :
    projHighestWeight D n (NegativeHalf.dividedPower l a * x) =
      (dividedF l a : QuantumGroup D.rootLattice qVar) • projHighestWeight D n x := by
  simp [projHighestWeight_apply, NegativeHalf.dividedPower, dividedF, mul_smul]

lemma dividedF_smul_mem_integralDegreePart (l : I) (a : ℕ) {ν : I →₀ ℕ}
    {v : HighestWeightModule D n} (hv : v ∈ integralDegreePart D n ν) :
    (dividedF l a : QuantumGroup D.rootLattice qVar) • v ∈
      integralDegreePart D n (Finsupp.single l a + ν) := by
  obtain ⟨x, hx, hx', rfl⟩ := mem_integralDegreePart.1 hv
  rw [← projHighestWeight_dividedPower_mul]
  exact mem_integralDegreePart.2 ⟨_,
    mul_mem (NegativeHalf.dividedPower_mem_integralForm l a) hx,
    NegativeHalf.mul_mem_weightSpace (NegativeHalf.dividedPower_mem_weightSpace l a) hx', rfl⟩

variable (i) in
/-- `E^(m)` lowers the degree of an integral vector by `m` at `i`, and kills it if it has less. -/
lemma dividedE_smul_mem_integralDegreePart {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ integralDegreePart D n ν) (m : ℕ) :
    ((dividedE i m : QuantumGroup D.rootLattice qVar) • v ∈
        integralDegreePart D n (ν - Finsupp.single i m)) ∧
      (ν i < m → (dividedE i m : QuantumGroup D.rootLattice qVar) • v = 0) := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, rfl, rfl⟩ := hv
    induction w generalizing m with
    | nil =>
      rcases m with _ | m
      · refine ⟨?_, by simp⟩
        simpa [dividedE, qFactorial_zero] using
          (mem_integralDegreePart.2 ⟨1, one_mem _, NegativeHalf.one_mem_weightSpace, rfl⟩ :
            projHighestWeight D n 1 ∈ integralDegreePart D n 0)
      · have : (dividedE i (m + 1) : QuantumGroup D.rootLattice qVar) •
            projHighestWeight D n (NegativeHalf.dividedWord D []) = 0 := by
          rw [NegativeHalf.dividedWord_nil, projHighestWeight_one, dividedE, smul_assoc, pow_succ,
            mul_smul, E_smul_highestWeightVector, smul_zero, smul_zero]
        exact ⟨this ▸ zero_mem _, fun _ => this⟩
    | cons p w ih =>
      obtain ⟨l, a⟩ := p
      rw [NegativeHalf.dividedWord_cons, List.map_cons, List.sum_cons,
        projHighestWeight_dividedPower_mul]
      set y := projHighestWeight D n (NegativeHalf.dividedWord D w)
      set μ := (w.map fun p => Finsupp.single p.1 p.2).sum
      by_cases hl : l = i
      · subst hl
        have hy : y ∈ weightLine D (HighestWeightModule D n) l (degreeWeight D n μ l) :=
          mem_weightLine_of_mem_integralDegreePart l (Submodule.subset_span ⟨w, rfl, rfl⟩)
        rw [dividedE_smul_dividedF_smul D l hy]
        refine ⟨sum_mem fun j hj => ?_, fun hm => sum_eq_zero fun j hj => ?_⟩
        · have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
          refine Submodule.smul_mem _
            (⟨_, qChoose_mem _ (NegativeHalf.qi_zpow_mem_integralLaurent D l) _ j⟩ :
              integralLaurent) ?_
          rcases lt_or_ge (μ l) (m - j) with h | h
          · rw [(ih (m - j)).2 h, smul_zero]
            exact zero_mem _
          · convert dividedF_smul_mem_integralDegreePart l (a - j) (ih (m - j)).1 using 2
            ext e
            by_cases he : l = e
            · subst he
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            · simp [Finsupp.single_eq_of_ne (Ne.symm he)]
        · have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
          rw [(ih (m - j)).2 (by simp at hm; omega), smul_zero, smul_zero]
      · rw [← mul_smul, dividedE_mul_dividedF_of_ne (Ne.symm hl), mul_smul]
        refine ⟨?_, fun hm => ?_⟩
        · rcases lt_or_ge (μ i) m with h | h
          · rw [(ih m).2 h, smul_zero]
            exact zero_mem _
          · convert dividedF_smul_mem_integralDegreePart l a (ih m).1 using 2
            ext e
            by_cases he : e = i
            · subst he
              simp [Finsupp.single_eq_of_ne (Ne.symm hl)]
            · simp [Finsupp.single_eq_of_ne he]
        · rw [(ih m).2 (by simpa [Finsupp.single_eq_of_ne (Ne.symm hl)] using hm), smul_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨by rw [smul_add]; exact add_mem ha.1 hb.1,
      fun h => by rw [smul_add, ha.2 h, hb.2 h, add_zero]⟩
  | smul c a _ ha =>
    rw [Subring.smul_def, smul_comm]
    exact ⟨Submodule.smul_mem _ c ha.1, fun h => by rw [ha.2 h, smul_zero]⟩

/-- Below the top of a string, `F^(s)` of an integral vector is a combination of higher divided
powers of `F i` of integral vectors. -/
lemma exists_dividedF_smul_eq_sum_integralDegreePart {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ integralDegreePart D n ν) {s : ℕ} (hs : degreeWeight D n ν i < s) :
    ∃ w : ℕ → HighestWeightModule D n,
      (∀ m, w m ∈ integralDegreePart D n (ν - Finsupp.single i (m + 1))) ∧
      (dividedF i s : QuantumGroup D.rootLattice qVar) • v = ∑ m ∈ range (ν i),
        (dividedF i (s + (m + 1)) : QuantumGroup D.rootLattice qVar) • w m := by
  obtain ⟨M, hM⟩ := exists_dividedF_smul_eq_sum D i
    (mem_weightLine_of_mem_integralDegreePart i hv)
    (((highestWeightModule_isIntegrable D n).2 i v).2) hs
  set c : ℕ → RatFunc ℚ := fun m =>
    -(-(((qVar ^ D.d i) ^ ((s : ℤ) - degreeWeight D n ν i - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^
      (m + 1)
  refine ⟨fun m => c m • (dividedE i (m + 1) : QuantumGroup D.rootLattice qVar) • v, fun m => ?_,
    ?_⟩
  · exact Submodule.smul_mem _ (⟨_, neg_mem (pow_mem (neg_mem
      (NegativeHalf.qi_zpow_mem_integralLaurent D i _)) _)⟩ : integralLaurent)
      (dividedE_smul_mem_integralDegreePart i hv (m + 1)).1
  · rw [hM (max M (ν i)) (le_max_left _ _), ← sum_neg_distrib]
    refine (sum_subset (range_mono (le_max_right M (ν i))) fun m _ hm => ?_).symm.trans
      (sum_congr rfl fun m _ => ?_)
    · rw [(dividedE_smul_mem_integralDegreePart i hv (m + 1)).2 (by simp at hm; omega),
        smul_zero, smul_zero, neg_zero]
    · rw [smul_comm]
      simp only [c, neg_smul, smul_neg]

/-- In a degree `η` with `η j ≤ n j` for `j ≠ i`, the kernel of `P ↦ P v_λ` is the part of that
degree of the left ideal generated by `θ_i ^ (n i + 1)`. -/
lemma projHighestWeight_eq_zero_iff_mem_powerIdeal {η : I →₀ ℕ} (hη : ∀ j ≠ i, η j ≤ n j)
    {x : NegativeHalf D} (hx : x ∈ NegativeHalf.weightSpace η) :
    projHighestWeight D n x = 0 ↔ x ∈ powerIdeal D i (n i + 1) := by
  classical
  rw [projHighestWeight_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => Submodule.mem_iSup_of_mem i h⟩
  suffices (NegativeHalf.gradeHom D x).coeff η ∈ powerIdeal D i (n i + 1) by
    simpa [NegativeHalf.gradeHom_of_mem hx] using this
  refine Submodule.iSup_induction (motive := fun y => (NegativeHalf.gradeHom D y).coeff η ∈
    powerIdeal D i (n i + 1)) _ h (fun j y hy => ?_) (by simp) fun a b ha hb => by
      simpa using add_mem ha hb
  obtain ⟨z, rfl⟩ := hy
  have hp : NegativeHalf.theta (D := D) j ^ (n j + 1) ∈
      NegativeHalf.weightSpace (Finsupp.single j (n j + 1)) := by
    rw [NegativeHalf.theta_pow_eq]
    exact Submodule.smul_mem _ _ (NegativeHalf.dividedPower_mem_weightSpace j _)
  rw [LinearMap.mulRight_apply, map_mul, NegativeHalf.gradeHom_of_mem hp]
  by_cases hle : Finsupp.single j (n j + 1) ≤ η
  · obtain rfl : j = i := by
      by_contra hj
      have := hle j
      simp only [Finsupp.single_eq_same] at this
      have := hη j hj
      omega
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (η - Finsupp.single j (n j + 1))
      fun m' _ => ⟨fun h => by rw [← h, add_tsub_cancel_right],
        fun h => by rw [h, tsub_add_cancel_of_le hle]⟩]
    exact ⟨_, rfl⟩
  · rw [AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne _ _
      fun d h => hle (le_add_self.trans_eq h)]
    exact zero_mem _

end QuantumGroup

end Canon

end
