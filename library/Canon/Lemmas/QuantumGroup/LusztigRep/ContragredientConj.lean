/-
The contragredient action of the restricted quantum group twisted by the conjugation by `K_ν`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement

/-!
# The contragredient action twisted by the conjugation by `K_ν`

Let `V` be an object of `Rep_q(G)` and `ν` a coweight.  The conjugation `a ↦ K_ν a K_ν⁻¹` is an
automorphism `RestrictedUq.conjK` of the restricted quantum group; composed with the
contragredient action it gives a second action on the dual module `V*`,
`(a • f) v = f (S (K_ν a K_ν⁻¹) • v)`.  For `ν = -2ρ` this is the action through the inverse of
the antipode, because `S (S (K_{2ρ}⁻¹ a K_{2ρ})) = a`
(`RestrictedUq.antipodeHom_antipodeHom_conjK`).

* `RestrictedUq.conjK`, with its values on the generators `K_μ`, `E_i^(n)`, `F_i^(n)`;
* the twisted action satisfies, for the grading `V.dualWeight`, the conditions asked of an
  object of `Rep_q(G)`: `LusztigRep.contragredient_conjK_K_apply`, `…_kBinomial_apply`,
  `…_E_mem`, `…_F_mem`, `LusztigRep.finite_contragredient_conjK_E`, `…_F`;
* `LusztigRep.contragredientKEquiv`: the action of `K_μ` on `V*`, a linear equivalence that
  preserves the degree and carries the action twisted by `K_(-μ)` to the contragredient action
  (`LusztigRep.contragredient_K_comp_conjK`).
-/

universe u

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The conjugation `a ↦ K_ν a K_ν⁻¹` of the restricted quantum group by the element `K_ν`. -/
noncomputable def conjK (ν : Λ) : RestrictedUq R B ζ →ₐ[B] RestrictedUq R B ζ where
  toFun a := K R B ζ ν * a * K R B ζ (-ν)
  map_one' := by rw [mul_one, K_mul_K, add_neg_cancel, K_zero]
  map_mul' a b := by
    have h : K R B ζ (-ν) * K R B ζ ν = 1 := by rw [K_mul_K, neg_add_cancel, K_zero]
    calc K R B ζ ν * (a * b) * K R B ζ (-ν)
        = K R B ζ ν * a * (K R B ζ (-ν) * K R B ζ ν) * b * K R B ζ (-ν) := by
          rw [h, mul_one, mul_assoc (K R B ζ ν) a b]
      _ = K R B ζ ν * a * K R B ζ (-ν) * (K R B ζ ν * b * K R B ζ (-ν)) := by
          simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by rw [mul_add, add_mul]
  commutes' r := by
    rw [(Algebra.commutes r (K R B ζ ν)).symm, mul_assoc, K_mul_K, add_neg_cancel, K_zero,
      mul_one]

/-- The conjugation by `K_ν` sends `a` to `K_ν a K_(-ν)`. -/
theorem conjK_apply (ν : Λ) (a : RestrictedUq R B ζ) :
    conjK R B ζ ν a = K R B ζ ν * a * K R B ζ (-ν) :=
  rfl

/-- The conjugation by `K_ν` fixes every `K_μ`. -/
theorem conjK_K (ν μ : Λ) : conjK R B ζ ν (K R B ζ μ) = K R B ζ μ := by
  rw [conjK_apply, K_mul_K, K_mul_K, add_neg_cancel_comm]

/-- The conjugation by `K_ν` multiplies `E_i^(n)` by `(ζ ^ ⟨ν, α_i⟩) ^ n`. -/
theorem conjK_E (ν : Λ) (i : I) (n : ℕ) :
    conjK R B ζ ν (E R B ζ i n) = ((ζ ^ R.pairing i ν : Bˣ) : B) ^ n • E R B ζ i n := by
  rw [conjK_apply, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

/-- The conjugation by `K_ν` multiplies `F_i^(n)` by `(ζ ^ (-⟨ν, α_i⟩)) ^ n`. -/
theorem conjK_F (ν : Λ) (i : I) (n : ℕ) :
    conjK R B ζ ν (F R B ζ i n) = ((ζ ^ (-R.pairing i ν) : Bˣ) : B) ^ n • F R B ζ i n := by
  rw [conjK_apply, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

/-- The antipode followed by the conjugation by the inverse of `K_μ` is the inverse of the
antipode, for every `μ` whose pairing with each simple root `α_i` is `2 d_i`:
`S (S (K_μ⁻¹ a K_μ)) = a`. -/
theorem antipodeHom_antipodeHom_conjK (μ : Λ) (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
    (a : RestrictedUq R B ζ) :
    antipodeHom R B ζ (antipodeHom R B ζ (conjK R B ζ (-μ) a)).unop = MulOpposite.op a := by
  rw [antipodeHom_antipodeHom R B ζ μ hμ, conjK_apply, neg_neg]
  refine congrArg MulOpposite.op ?_
  rw [← mul_assoc, ← mul_assoc, K_mul_K, add_neg_cancel, K_zero, one_mul, mul_assoc, K_mul_K,
    add_neg_cancel, K_zero, mul_one]

end RestrictedUq

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q) (ν : Λ →+ ℤ)

/-- On the dual, `K_μ` preserves the degree of a linear form. -/
theorem contragredient_K_mem (μ : Λ →+ ℤ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    RestrictedUq.contragredient V.ρ (RestrictedUq.K G.latticeDatum k q μ) f ∈
      V.dualWeight x := by
  rw [V.contragredient_K_apply μ x f hf]
  exact (V.dualWeight x).smul_mem _ hf

/-- For the contragredient action twisted by `K_ν`, the element `K_μ` multiplies the linear
forms of degree `x` by `q ^ ⟨x, μ⟩`. -/
theorem contragredient_conjK_K_apply (μ : Λ →+ ℤ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q ν)
        (RestrictedUq.K G.latticeDatum k q μ) f = ((q ^ μ x : kˣ) : k) • f := by
  rw [AlgHom.comp_apply, RestrictedUq.conjK_K]
  exact V.contragredient_K_apply μ x f hf

/-- For the contragredient action twisted by `K_ν`, the element `[K_i; c choose t]` multiplies
the linear forms of degree `x` by the Gaussian binomial coefficient
`[⟨x, α_i^∨⟩ + c choose t]`. -/
theorem contragredient_conjK_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) (x : Λ)
    (f : Module.Dual k V.V) (hf : f ∈ V.dualWeight x) :
    (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q ν)
        (RestrictedUq.kBinomial G.latticeDatum k q i c t) f =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • f := by
  have h : ((q ^ ν x : kˣ) : k) * ((q ^ (-ν) x : kˣ) : k) = 1 := by
    rw [AddMonoidHom.neg_apply, zpow_neg, Units.mul_inv]
  rw [AlgHom.comp_apply, RestrictedUq.conjK_apply, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply, V.contragredient_K_apply (-ν) x f hf, map_smul,
    V.contragredient_kBinomial_apply i c t x f hf, map_smul, map_smul,
    V.contragredient_K_apply ν x f hf, smul_smul, smul_smul, mul_right_comm,
    mul_comm ((q ^ (-ν) x : kˣ) : k), h, one_mul]

/-- For the contragredient action twisted by `K_ν`, the element `E_i^(r)` raises the degree by
`r α_i`. -/
theorem contragredient_conjK_E_mem (i : I) (r : ℕ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q ν)
        (RestrictedUq.E G.latticeDatum k q i r) f ∈ V.dualWeight (x + r • G.root i) := by
  rw [AlgHom.comp_apply, RestrictedUq.conjK_E, map_smul, LinearMap.smul_apply]
  exact (V.dualWeight _).smul_mem _ (V.contragredient_E_mem i r x f hf)

/-- For the contragredient action twisted by `K_ν`, the element `F_i^(r)` lowers the degree by
`r α_i`. -/
theorem contragredient_conjK_F_mem (i : I) (r : ℕ) (x : Λ) (f : Module.Dual k V.V)
    (hf : f ∈ V.dualWeight x) :
    (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q ν)
        (RestrictedUq.F G.latticeDatum k q i r) f ∈ V.dualWeight (x - r • G.root i) := by
  rw [AlgHom.comp_apply, RestrictedUq.conjK_F, map_smul, LinearMap.smul_apply]
  exact (V.dualWeight _).smul_mem _ (V.contragredient_F_mem i r x f hf)

/-- For the contragredient action twisted by `K_ν` on the dual of a finitely generated object,
only finitely many divided powers of `E_i` do not kill a given linear form. -/
theorem finite_contragredient_conjK_E [Module.Finite k V.V] (i : I) (f : Module.Dual k V.V) :
    {r : ℕ | (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q ν)
      (RestrictedUq.E G.latticeDatum k q i r) f ≠ 0}.Finite := by
  refine (V.finite_contragredient_E i f).subset fun r hr h0 => hr ?_
  rw [AlgHom.comp_apply, RestrictedUq.conjK_E, map_smul, LinearMap.smul_apply, h0, smul_zero]

/-- For the contragredient action twisted by `K_ν` on the dual of a finitely generated object,
only finitely many divided powers of `F_i` do not kill a given linear form. -/
theorem finite_contragredient_conjK_F [Module.Finite k V.V] (i : I) (f : Module.Dual k V.V) :
    {r : ℕ | (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q ν)
      (RestrictedUq.F G.latticeDatum k q i r) f ≠ 0}.Finite := by
  refine (V.finite_contragredient_F i f).subset fun r hr h0 => hr ?_
  rw [AlgHom.comp_apply, RestrictedUq.conjK_F, map_smul, LinearMap.smul_apply, h0, smul_zero]

/-- The action of `K_μ` on the dual of `V`, as a linear equivalence: its inverse is the action
of `K_(-μ)`. -/
noncomputable def contragredientKEquiv (μ : Λ →+ ℤ) : Module.Dual k V.V ≃ₗ[k] Module.Dual k V.V :=
  LinearEquiv.ofLinearMap
    (RestrictedUq.contragredient V.ρ (RestrictedUq.K G.latticeDatum k q μ))
    (RestrictedUq.contragredient V.ρ (RestrictedUq.K G.latticeDatum k q (-μ)))
    (by
      rw [← Module.End.mul_eq_comp, ← map_mul, RestrictedUq.K_mul_K, add_neg_cancel,
        RestrictedUq.K_zero, map_one]
      rfl)
    (by
      rw [← Module.End.mul_eq_comp, ← map_mul, RestrictedUq.K_mul_K, neg_add_cancel,
        RestrictedUq.K_zero, map_one]
      rfl)

/-- The action of `K_μ` on the dual of `V` carries the contragredient action twisted by
`K_(-μ)` to the contragredient action. -/
theorem contragredient_K_comp_conjK (μ : Λ →+ ℤ) (a : RestrictedUq G.latticeDatum k q) :
    (V.contragredientKEquiv μ).toLinearMap ∘ₗ
        (RestrictedUq.contragredient V.ρ).comp (RestrictedUq.conjK G.latticeDatum k q (-μ)) a =
      RestrictedUq.contragredient V.ρ a ∘ₗ (V.contragredientKEquiv μ).toLinearMap := by
  change RestrictedUq.contragredient V.ρ (RestrictedUq.K G.latticeDatum k q μ) ∘ₗ
      RestrictedUq.contragredient V.ρ (RestrictedUq.conjK G.latticeDatum k q (-μ) a) =
    RestrictedUq.contragredient V.ρ a ∘ₗ
      RestrictedUq.contragredient V.ρ (RestrictedUq.K G.latticeDatum k q μ)
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
    RestrictedUq.conjK_apply, neg_neg, ← mul_assoc, ← mul_assoc, RestrictedUq.K_mul_K,
    add_neg_cancel, RestrictedUq.K_zero, one_mul]

end LusztigRep

end QuantumGroup
