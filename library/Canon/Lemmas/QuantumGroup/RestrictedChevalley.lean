/-
The Chevalley involution of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.LusztigRep.Dual
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# The Chevalley involution of the restricted quantum group

The Chevalley involution `ω` of `U_q(𝔤)` exchanges `E_i` and `F_i` and sends `K_μ` to `K_{-μ}`.
It maps Lusztig's integral form over `ℤ[X, X⁻¹]` into itself (`Uq.chevalleyLusztigForm`), so it
can be base changed to the restricted quantum group at a unit `ζ` of any commutative ring `B`.

* `QuantumGroup.RestrictedUq.chevalley R B ζ`: the involution, with its values
  `chevalley_E`, `chevalley_F`, `chevalley_K`, `chevalley_kBinomial` and `chevalley_chevalley`.
* `QuantumGroup.RestrictedUq.mem_weightSpace_comp_chevalley`: in the module twisted by the
  involution a vector of weight `x` has weight `-x`.
* `QuantumGroup.RestrictedUq.IsTypeOne.comp_chevalley`: the twist of a module of type 1 is of
  type 1.
-/

namespace QuantumGroup

open TensorProduct

namespace KBinomial

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ} {K K' : U}

/-- Exchanging `K` and its inverse `K'` in `[K; c choose t]` gives
`(-1)^t [K; t - 1 - c choose t]`. -/
theorem kBinom_swap (hKK' : K * K' = 1) (hK'K : K' * K = 1) (c : ℤ) (t : ℕ) :
    kBinom v K' K c t = (-1 : k) ^ t • kBinom v K K' ((t : ℤ) - 1 - c) t := by
  induction t generalizing c with
  | zero => rw [kBinom, kBinom, pow_zero, one_smul]
  | succ t ih =>
    have h1 : kBinom v K' K c (t + 1) =
        kBinom v K' K c t * ((qInt v ((t : ℤ) + 1))⁻¹ • kBracket v K' K (c - t)) := rfl
    have e1 : ((t + 1 : ℕ) : ℤ) - 1 - c = (t : ℤ) - c := by push_cast; ring
    have e2 : (t : ℤ) - c - 1 = (t : ℤ) - 1 - c := by ring
    have e3 : -(c - (t : ℤ)) = (t : ℤ) - c := by ring
    have hc := (commute_kBracket_kBinom v hKK' hK'K ((t : ℤ) - c) ((t : ℤ) - 1 - c) t).eq
    rw [h1, ih, kBracket_swap, e3, e1, kBinom_succ_left, e2, smul_mul_assoc, mul_smul_comm,
      mul_neg, smul_mul_assoc, hc, pow_succ, smul_neg, smul_neg, mul_neg_one, neg_smul]

end KBinomial

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The Chevalley involution of the restricted quantum group at a unit `ζ` of a commutative ring
`B`: the base change of the Chevalley involution of Lusztig's integral form over `ℤ[X, X⁻¹]`,
so that `ω (b ⊗ x) = b ⊗ ω x`.  It exchanges `E_i^(n)` and `F_i^(n)` and sends `K_μ` to
`K_{-μ}`. -/
noncomputable def chevalley : RestrictedUq R B ζ →ₐ[B] RestrictedUq R B ζ :=
  letI := specializationAlgebra B ζ
  Algebra.TensorProduct.map (AlgHom.id B B)
    (Uq.chevalleyLusztigFormHom (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R)

/-- The Chevalley involution on `b ⊗ x`. -/
theorem chevalley_tmul (b : B) (x : Uq.lusztigForm ℤ ℚ R) :
    letI := specializationAlgebra B ζ
    chevalley R B ζ (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      (b ⊗ₜ[laurentSubalgebra ℤ ℚ]
        Uq.chevalleyLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R x :
        RestrictedUq R B ζ) :=
  letI := specializationAlgebra B ζ
  Algebra.TensorProduct.map_tmul _ _ b x

/-- The Chevalley involution of the restricted quantum group on the image of an element of the
integral form. -/
theorem chevalley_ofLusztigForm (u : Uq.lusztigForm ℤ ℚ R) :
    chevalley R B ζ (ofLusztigForm R B ζ u) =
      ofLusztigForm R B ζ
        (Uq.chevalleyLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R u) :=
  chevalley_tmul R B ζ 1 u

/-- The Chevalley involution sends `E_i^(n)` to `F_i^(n)`. -/
@[simp]
theorem chevalley_E (i : I) (n : ℕ) : chevalley R B ζ (E R B ζ i n) = F R B ζ i n := by
  refine (chevalley_ofLusztigForm R B ζ _).trans (congrArg (ofLusztigForm R B ζ) ?_)
  apply Subtype.ext
  rw [Uq.coe_chevalleyLusztigForm]
  change Uq.chevalleyHom _ _ R (dividedPowerB _ _ n) = dividedPowerB _ _ n
  rw [map_dividedPower, Uq.chevalleyHom_E]

/-- The Chevalley involution sends `F_i^(n)` to `E_i^(n)`. -/
@[simp]
theorem chevalley_F (i : I) (n : ℕ) : chevalley R B ζ (F R B ζ i n) = E R B ζ i n := by
  refine (chevalley_ofLusztigForm R B ζ _).trans (congrArg (ofLusztigForm R B ζ) ?_)
  apply Subtype.ext
  rw [Uq.coe_chevalleyLusztigForm]
  change Uq.chevalleyHom _ _ R (dividedPowerB _ _ n) = dividedPowerB _ _ n
  rw [map_dividedPower, Uq.chevalleyHom_F]

/-- The Chevalley involution sends `K_μ` to `K_{-μ}`. -/
@[simp]
theorem chevalley_K (μ : Λ) : chevalley R B ζ (K R B ζ μ) = K R B ζ (-μ) := by
  refine (chevalley_ofLusztigForm R B ζ _).trans (congrArg (ofLusztigForm R B ζ) ?_)
  apply Subtype.ext
  rw [Uq.coe_chevalleyLusztigForm]
  exact Uq.chevalleyHom_K μ

/-- The Chevalley involution sends `[K_i; c choose t]` to `(-1)^t [K_i; t - 1 - c choose t]`. -/
theorem chevalley_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    chevalley R B ζ (kBinomial R B ζ i c t) =
      ((-1 : ℤ) ^ t) • kBinomial R B ζ i ((t : ℤ) - 1 - c) t := by
  let _ := specializationAlgebra B ζ
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have key : Uq.chevalleyLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
      ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c t⟩ =
      ((-1 : ℤ) ^ t) •
        (⟨kBinom ((genericParameter ℚ) ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) ((t : ℤ) - 1 - c) t,
          Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv _ t⟩ :
          Uq.lusztigForm ℤ ℚ R) := by
    apply Subtype.ext
    rw [Uq.coe_chevalleyLusztigForm]
    change Uq.chevalleyHom _ _ R (kBinom _ _ _ c t) = _
    rw [map_kBinom, Uq.chevalleyHom_K, Uq.chevalleyHom_K, neg_neg,
      KBinomial.kBinom_swap (by rw [Uq.K_mul_K, add_neg_cancel, Uq.K_zero])
        (by rw [Uq.K_mul_K, neg_add_cancel, Uq.K_zero]) c t,
      AddSubgroupClass.coe_zsmul, ← Int.cast_smul_eq_zsmul (RatFunc ℚ)]
    push_cast
    rfl
  refine (chevalley_ofLusztigForm R B ζ _).trans ?_
  rw [key, map_zsmul]
  rfl

/-- The Chevalley involution of the restricted quantum group is an involution. -/
@[simp]
theorem chevalley_chevalley (a : RestrictedUq R B ζ) :
    chevalley R B ζ (chevalley R B ζ a) = a := by
  let _ := specializationAlgebra B ζ
  induction a using TensorProduct.induction_on with
  | zero =>
    exact (congrArg (chevalley R B ζ) (map_zero (chevalley R B ζ))).trans
      (map_zero (chevalley R B ζ))
  | tmul b x =>
    refine (congrArg (chevalley R B ζ) (chevalley_tmul R B ζ b x)).trans
      ((chevalley_tmul R B ζ b _).trans ?_)
    congr 1
    apply Subtype.ext
    rw [Uq.coe_chevalleyLusztigForm, Uq.coe_chevalleyLusztigForm]
    exact congrArg (fun f : Uq (RatFunc ℚ) (genericParameter ℚ) R →ₐ[RatFunc ℚ] _ => f x)
      Uq.chevalleyHom_comp_self
  | add a b ha hb =>
    exact (congrArg (chevalley R B ζ) (map_add (chevalley R B ζ) a b)).trans
      ((map_add (chevalley R B ζ) _ _).trans (congrArg₂ (· + ·) ha hb))

end RestrictedUq

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {M : Type*}
  [AddCommGroup M] [Module B M]
  {τ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B M}

/-- A vector of weight `x` has weight `-x` for the module twisted by the Chevalley
involution. -/
theorem mem_weightSpace_comp_chevalley {x : I → ℤ} {v : M} (hv : v ∈ weightSpace τ x) :
    v ∈ weightSpace (τ.comp (chevalley (RootDatum.rootLattice C) B ζ)) (-x) := by
  intro i
  refine ⟨?_, fun t => ?_⟩
  · rw [AlgHom.comp_apply, chevalley_K, K_neg_root_apply_of_mem_weightSpace hv, Pi.neg_apply,
      zpow_neg]
  · rw [AlgHom.comp_apply, chevalley_kBinomial, map_zsmul, LinearMap.smul_apply,
      kBinomial_apply_of_mem_weightSpace hv, Pi.neg_apply]
    have h := qBinomialInt_sub_one_sub (ζ ^ C.d i) (-(x i)) t
    have e : (t : ℤ) - 1 - -(x i) = x i + ((t : ℤ) - 1 - 0) := by ring
    rw [e] at h
    rw [h, ← Int.cast_smul_eq_zsmul B, smul_smul, ← mul_assoc]
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The twist of a module of type 1 by the Chevalley involution is of type 1. -/
theorem IsTypeOne.comp_chevalley (h : IsTypeOne τ) :
    IsTypeOne (τ.comp (chevalley (RootDatum.rootLattice C) B ζ)) := by
  rw [IsTypeOne, eq_top_iff] at h ⊢
  refine h.trans (iSup_le fun x => le_trans ?_ (le_iSup _ (-x)))
  exact fun v hv => mem_weightSpace_comp_chevalley hv

end RestrictedUq

end QuantumGroup
