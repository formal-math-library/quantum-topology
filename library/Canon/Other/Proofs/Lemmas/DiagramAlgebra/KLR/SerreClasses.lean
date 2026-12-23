import Canon.Other.Proofs.Lemmas.Category.GradedProjective.SplitComplex
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreGeneral
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The quantum Serre relations in the Grothendieck group for all parameters

The idempotents of the split complex of `i ≠ j` cut out the projectives of `i^(a) j i^(n - a)`,
`n = 1 - a i j`, so the alternating sum of their classes vanishes. As `[P_(i^n)]` is `[n]!` times
`[P_(i^(n))]`, induction with single strands satisfies the quantum Serre relations.

## Main statements

* `Canon.KLR.sum_of_seqModule_eq_zero`: the alternating sum of the classes vanishes.
* `Canon.KLR.strandsSatisfySerre`: the quantum Serre relations, for all parameters over a field.
-/

noncomputable section

namespace Canon.KLR

open scoped TensorProduct

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section idempotents

variable [CommRing k] (P : KLRParameters D k) {ν μ : I →₀ ℕ}

/-- The divided power idempotent beside other strands. -/
lemma juxtapose_dividedPowerIdempotent_mul (i : I) (m : ℕ)
    (z : KLRAlgebra P (Finsupp.single i m)) (w : KLRAlgebra P μ) :
    juxtapose P (Finsupp.single i m) μ ((dividedPowerIdempotent P i m * z) ⊗ₜ w) =
      blockIdempotent P _ 0 m * juxtapose P (Finsupp.single i m) μ (z ⊗ₜ w) := by
  let f : KLRAlgebra P (Finsupp.single i m) →+ KLRAlgebra P (Finsupp.single i m + μ) :=
    AddMonoidHom.mk' (fun z => juxtapose P (Finsupp.single i m) μ (z ⊗ₜ w)) fun a b => by
      simp only [TensorProduct.add_tmul, map_add]
  show f _ = _ * f z
  rw [dividedPowerIdempotent, mul_assoc,
    map_longestWord_mul f (u := fun p => tau P _ (0 + p)) fun p hp z => by
      rw [Nat.zero_add]
      exact juxtapose_tau_mul P (by rwa [size_single]) z w,
    map_staircase_mul f (u := fun p => x P _ (0 + p)) fun p hp z => by
      rw [Nat.zero_add]
      exact juxtapose_x_mul P (by rwa [size_single]) z w]
  exact (mul_assoc _ _ _).symm

/-- A block idempotent to the right of other strands. -/
lemma juxtapose_mul_blockIdempotent (c m : ℕ) (z : KLRAlgebra P ν) (w : KLRAlgebra P μ) :
    juxtapose P ν μ (z ⊗ₜ (blockIdempotent P μ c m * w)) =
      blockIdempotent P _ (size ν + c) m * juxtapose P ν μ (z ⊗ₜ w) := by
  let f : KLRAlgebra P μ →+ KLRAlgebra P (ν + μ) :=
    AddMonoidHom.mk' (fun w => juxtapose P ν μ (z ⊗ₜ w)) fun a b => by
      simp only [TensorProduct.tmul_add, map_add]
  show f _ = _ * f w
  rw [blockIdempotent, mul_assoc, blockLongest, blockStaircase,
    map_longestWord_mul f (u := fun p => tau P _ (size ν + c + p)) fun p _ w => by
      rw [Nat.add_assoc]
      exact juxtapose_mul_tau P _ z w,
    map_staircase_mul f (u := fun p => x P _ (size ν + c + p)) fun p _ w => by
      rw [Nat.add_assoc]
      exact juxtapose_mul_x P _ z w]
  exact (mul_assoc _ _ _).symm

/-- The idempotent of `i^(a) j i^(b)` is made of the idempotents of its two blocks. -/
lemma seqIdempotent_eq_blockIdempotent {i j : I} {a b : ℕ}
    (h : seqWeight [(i, a), (j, 1), (i, b)] = ν) (s : Seq ν)
    (hs : s.1 = List.replicate a i ++ j :: List.replicate b i) :
    weightCast P h (reflectedSeqIdempotent P [(i, a), (j, 1), (i, b)]) =
      blockIdempotent P ν 0 a * blockIdempotent P ν (a + 1) b * e P s := by
  subst h
  rw [weightCast_rfl]
  let o : Seq (0 : I →₀ ℕ) := ⟨[], by simp⟩
  have ho : (1 : KLRAlgebra P (0 : I →₀ ℕ)) = e P o := (sum_e P).symm.trans
    (Fintype.sum_eq_single o fun u hu => absurd (Seq.eq_of_weight_zero rfl u o) hu)
  show juxtapose P (Finsupp.single i a) (Finsupp.single j 1 + (Finsupp.single i b + 0))
    (dividedPowerIdempotent P i a ⊗ₜ juxtapose P (Finsupp.single j 1) (Finsupp.single i b + 0)
      (dividedPowerIdempotent P j 1 ⊗ₜ
        juxtapose P (Finsupp.single i b) 0 (dividedPowerIdempotent P i b ⊗ₜ 1))) = _
  rw [dividedPowerIdempotent_one, ← mul_one (dividedPowerIdempotent P i b),
    juxtapose_dividedPowerIdempotent_mul, ← e_const P (i := i) (m := b), ho, juxtapose_e,
    juxtapose_mul_blockIdempotent, ← e_const P (i := j) (m := 1), juxtapose_e,
    ← mul_one (dividedPowerIdempotent P i a), juxtapose_dividedPowerIdempotent_mul,
    juxtapose_mul_blockIdempotent, ← e_const P (i := i) (m := a), juxtapose_e, size_single,
    size_single, ← mul_assoc, Nat.add_zero]
  refine congrArg (fun t => blockIdempotent P _ 0 a * blockIdempotent P _ (a + 1) b * e P t)
    (Seq.ext ?_)
  rw [hs]
  simp [o]

end idempotents

section field

variable [Field k] (P : KLRParameters D k)

/-- The alternating sum of the classes of `i^(a) j i^(n - a)`, `n = 1 - a i j`, vanishes. -/
theorem sum_of_seqModule_eq_zero {i j : I} (hij : i ≠ j) {d : ℕ} (hd : D.a i j = -d) :
    ∑ a ∈ Finset.range (d + 1 + 1), (-1 : LaurentPolynomial ℤ) ^ a •
      K0.of P (seqModule P [(i, a), (j, 1), (i, d + 1 - a)]) = 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_serre_sequences (d + 1) i j
  obtain ⟨hE, U, V, hU0, -, -, hV, hrel, hUU, hUV⟩ := exists_serreSplitting P hij hd s hs
  let t : ℕ → ℤ := fun a =>
    -((D.d i : ℤ) * a.choose 2) - (D.d i : ℤ) * (d + 1 - a).choose 2
  have hshift : ∀ a < d + 1, t a - t (a + 1) = -(D.d i * (((d + 1 : ℕ) : ℤ) - 1 - 2 * a)) := by
    intro a ha
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt ha
    simp only [t, show d + 1 - a = b + 1 by omega, show d + 1 - (a + 1) = b by omega,
      Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    rw [hb]
    push_cast
    ring
  have h0 := GradedProjective.K0.sum_of_ofIdempotent_eq_zero (𝒜 := degreePiece P _) (d + 1) t
    (fun a ha => ⟨(hE a ha).1.eq, (hE a ha).2⟩) hU0 hV (fun a ha => by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hrel a ha
      have e := hshift a ha
      refine ⟨h₁, h₂, h₃, h₄, ?_, ?_⟩
      · rwa [show t (a + 1) - t a = D.d i * (((d + 1 : ℕ) : ℤ) - 1 - 2 * a) by omega]
      · rwa [e]) hUU hUV
  have h1 := congrArg (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
    (fun μ => GradedProjective.K0 (degreePiece P μ)) _) h0
  rw [map_sum, map_zero] at h1
  rw [← h1, ← Finset.sum_attach (Finset.range (d + 1 + 1))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  refine congrArg _ ?_
  have ha : (a : ℕ) ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)
  have hν : seqWeight [(i, (a : ℕ)), (j, 1), (i, d + 1 - (a : ℕ))] =
      Finsupp.single i (d + 1) + Finsupp.single j 1 := by
    show Finsupp.single i (a : ℕ) + (Finsupp.single j 1 +
      (Finsupp.single i (d + 1 - (a : ℕ)) + 0)) = _
    rw [add_zero, add_left_comm, ← Finsupp.single_add, Nat.add_sub_cancel' ha, add_comm]
  refine K0.of_eq_of_presentation P hν _ _ (Equiv.refl Unit) (fun _ => ?_) fun _ _ =>
    (seqIdempotent_eq_blockIdempotent P hν (s a) (hs a ha)).symm
  show t a = -(D.d i * (a : ℕ).choose 2 + (D.d j * (1 : ℕ).choose 2 +
    (D.d i * (d + 1 - (a : ℕ)).choose 2 + 0)) : ℤ)
  simp only [t, Nat.choose_eq_zero_of_lt (show 1 < 2 by norm_num)]
  push_cast
  ring

lemma strandMul_pow_apply (i : I) (n : ℕ) (z : K0 P) :
    (strandMul P i ^ n) z =
      indProduct P (K0.of P (seqModule P (List.replicate n (i, 1)))) z := by
  induction n with
  | zero => rw [List.replicate_zero, of_seqModule_nil, one_indProduct, pow_zero,
      Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, List.replicate_succ, ← List.singleton_append,
      of_seqModule_append, indProduct_assoc]
    rfl

/-- The product of strands of a Serre term, by divided powers. -/
lemma of_seqModule_serre_term (i j : I) (p q : ℕ) :
    K0.of P (seqModule P (List.replicate p (i, 1) ++ (j, 1) :: List.replicate q (i, 1))) =
      (qFactorial (qUnit (D.d i)) p * qFactorial (qUnit (D.d i)) q) •
        K0.of P (seqModule P [(i, p), (j, 1), (i, q)]) := by
  rw [of_seqModule_append, ← List.singleton_append, of_seqModule_append, of_seqModule_replicate,
    of_seqModule_replicate, map_smul, map_smul, map_smul, LinearMap.smul_apply,
    ← of_seqModule_append, ← of_seqModule_append, smul_smul, mul_comm]
  rfl

/-- The classes of single strands satisfy the quantum Serre relations, for all parameters. -/
theorem strandsSatisfySerre : StrandsSatisfySerre P := by
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d : ℕ, D.a i j = -d :=
    ⟨(-D.a i j).toNat, by have := D.a_nonpos hij; omega⟩
  refine LinearMap.ext fun z => ?_
  have hu : (qUnit 1 : (LaurentPolynomial ℤ)ˣ) ^ D.d i = qUnit (D.d i) := by
    ext : 1
    rw [← zpow_natCast, qUnit_zpow, one_mul]
    rfl
  rw [CartanDatum.quantumSerre, show (1 - D.a i j).toNat = d + 1 by omega,
    LinearMap.sum_apply, LinearMap.zero_apply, hu]
  have key := congrArg (fun u => indProduct P (((-1 : LaurentPolynomial ℤ) ^ (d + 1) *
    qFactorial (qUnit (D.d i)) (d + 1)) • u) z) (sum_of_seqModule_eq_zero P hij hd)
  simp only [smul_zero, map_zero, LinearMap.zero_apply] at key
  refine Eq.trans ?_ key
  rw [← Finset.sum_range_reflect, Finset.smul_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self ha', LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.mul_apply, strandMul_pow_apply, strandMul_pow_apply, strandMul,
    ← indProduct_assoc, ← indProduct_assoc, ← of_seqModule_append, ← of_seqModule_append,
    List.append_assoc, List.singleton_append, of_seqModule_serre_term, ← LinearMap.smul_apply,
    ← map_smul, smul_smul, smul_smul]
  congr 3
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha'
  rw [hb, Nat.add_sub_cancel_left, ← qBinom_mul_qFactorial (qUnit (D.d i : ℤ)) a b,
    ← qBinom_symm (k := a) _ (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  have hsign : (-1 : LaurentPolynomial ℤ) ^ (a + b) * (-1) ^ a = (-1) ^ b := by
    rw [pow_add, mul_right_comm, ← pow_add, Even.neg_one_pow ⟨a, rfl⟩, one_mul]
  rw [← hsign]
  ring

end field

end Canon.KLR

end
