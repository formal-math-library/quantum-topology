/-
The antipode of the restricted quantum group on the binomial elements.
-/
import Canon.Lemmas.QuantumGroup.RestrictedAntipodeHom
import Canon.Lemmas.QuantumGroup.RestrictedCommutation

/-!
# The antipode on the binomial elements of the torus

An algebra map to the opposite algebra that exchanges `K` and `K⁻¹`, such as the antipode of a
quantum group, sends the binomial element `[K; c choose t]` to `(-1)^t [K; t - 1 - c choose t]`
(`KBinomial.unop_map_kBinom`). For the antipode `RestrictedUq.antipodeHom` of the restricted
quantum group over any commutative ring this is `RestrictedUq.antipodeHom_kBinomial`.
-/

namespace QuantumGroup

open TensorProduct

namespace KBinomial

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ}

/-- Exchanging `K` and `K'` in `[K; c]` gives `-[K; -c]`. -/
theorem kBracket_swap (K K' : U) (c : ℤ) : kBracket v K' K c = -kBracket v K K' (-c) := by
  unfold kBracket
  rw [neg_neg, ← smul_neg, neg_sub]

/-- An algebra map to the opposite algebra that exchanges `K` and `K'` sends `[K; c]` to the
element `[K'; c]` written with `K'` in the place of `K`. -/
theorem unop_map_kBracket (f : U →ₐ[k] Uᵐᵒᵖ) {K K' : U} (hK : f K = MulOpposite.op K')
    (hK' : f K' = MulOpposite.op K) (c : ℤ) :
    (f (kBracket v K K' c)).unop = kBracket v K' K c := by
  unfold kBracket
  rw [map_smul, map_sub, map_smul, map_smul, hK, hK']
  rfl

/-- An algebra map to the opposite algebra that exchanges `K` and `K'`, such as the antipode,
sends `[K; c choose t]` to `(-1)^t [K; t - 1 - c choose t]`. -/
theorem unop_map_kBinom (f : U →ₐ[k] Uᵐᵒᵖ) {K K' : U} (hK : f K = MulOpposite.op K')
    (hK' : f K' = MulOpposite.op K) (c : ℤ) (t : ℕ) :
    (f (kBinom v K K' c t)).unop = (-1 : k) ^ t • kBinom v K K' ((t : ℤ) - 1 - c) t := by
  induction t generalizing c with
  | zero => rw [kBinom, kBinom, map_one, MulOpposite.unop_one, pow_zero, one_smul]
  | succ t ih =>
    have h1 : kBinom v K K' c (t + 1) =
        kBinom v K K' c t * ((qInt v ((t : ℤ) + 1))⁻¹ • kBracket v K K' (c - t)) := rfl
    have e1 : ((t + 1 : ℕ) : ℤ) - 1 - c = (t : ℤ) - c := by push_cast; ring
    have e2 : (t : ℤ) - c - 1 = (t : ℤ) - 1 - c := by ring
    rw [h1, map_mul, MulOpposite.unop_mul, ih, map_smul, MulOpposite.unop_smul,
      unop_map_kBracket f hK hK', kBracket_swap, neg_sub, e1, kBinom_succ_left, e2, smul_neg,
      neg_mul, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

end KBinomial

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- `S [K_i; c choose t] = (-1)^t [K_i; t - 1 - c choose t]` in the restricted quantum group over
any commutative ring. -/
theorem antipodeHom_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    antipodeHom R B ζ (kBinomial R B ζ i c t) =
      MulOpposite.op (((-1 : ℤ) ^ t) • kBinomial R B ζ i ((t : ℤ) - 1 - c) t) := by
  let _ := specializationAlgebra B ζ
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have key := antipodeHom_tmul R B ζ 1
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c t⟩
    (((-1 : ℤ) ^ t) •
      (⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) ((t : ℤ) - 1 - c) t,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv _ t⟩ :
        Uq.lusztigForm ℤ ℚ R))
    (by
      change (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R _).unop = _
      rw [KBinomial.unop_map_kBinom (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R)
        (Uq.antipode_K _) (by rw [Uq.antipode_K, neg_neg]) c t]
      rw [AddSubgroupClass.coe_zsmul, ← Int.cast_smul_eq_zsmul (RatFunc ℚ)]
      push_cast
      rfl)
  refine key.trans (congrArg MulOpposite.op ?_)
  rw [TensorProduct.tmul_smul]
  rfl

end RestrictedUq

end QuantumGroup
