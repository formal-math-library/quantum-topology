import Canon.Lemmas.Lie.Sl2VermaDual
import Canon.Lie.DualVermaModule

/-!
# Tests for the contravariant duality and the dual Verma modules

* The antiautomorphism `τ` is `x ↦ -σ(x)` on `g`, it is an involution when `σ` is, and it is the
  identity on a subalgebra on which `σ` is `-1`.
* The action on `M~` is `(ξ f)(v) = f(τ(ξ) v)`; when `σ` is `-1` on the Cartan subalgebra, the
  Cartan subalgebra acts on a linear form through its action on `M`.
* A linear form of `M~` is not zero on finitely many weight spaces only, and for a module that
  is the direct sum of its weight spaces these are all the linear forms of `M~`.
* For `sl₂` with `e` a positive root vector and `σ(x) = -xᵗ`: the coordinates `δ_k` in the basis
  `fᵏ v` of the Verma module of highest weight `λ` are in `I(λ)`, with `h δ_k = (λ(h) - 2 k) δ_k`,
  `e δ_(k+1) = δ_k`, `e δ_0 = 0` and `f δ_k = (k + 1) (λ(h) - k) δ_(k+1)`. So `δ_0` is a highest
  weight vector of weight `λ`, it lies in every nonzero submodule, and `f^(n+1) δ_0 = 0` when
  `λ(h) = n`, while `f^(n+1) v ≠ 0` in the Verma module. The sum of all coordinates is a linear
  form that is not in `I(λ)`. The coordinates `δ_k` are a basis of `I(λ)`. For the identity in
  place of `σ`, which is not `-1` on the Cartan subalgebra, `h` acts on `δ_0` by `-λ(h)`.
* Such a system of positive roots of `sl₂` exists, and for it every `I(λ)` has a highest weight
  vector of weight `λ` (`exists_base_forall_exists_highestWeightVector`).
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

namespace DualVermaSanity

open LieModule Module UniversalEnvelopingAlgebra

section anti

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (σ : L ≃ₗ⁅K⁆ L)

/-- The antiautomorphism `τ` is `x ↦ -σ(x)` on the Lie algebra. -/
theorem twistedPrincipalAnti_ι (x : L) :
    (twistedPrincipalAnti σ (ι K x)).unop = -ι K (σ x) := by
  rw [twistedPrincipalAnti, lift_ι_apply]
  rfl

/-- The antiautomorphism `τ` reverses products. -/
theorem twistedPrincipalAnti_mul (ξ η : UniversalEnvelopingAlgebra K L) :
    (twistedPrincipalAnti σ (ξ * η)).unop =
      (twistedPrincipalAnti σ η).unop * (twistedPrincipalAnti σ ξ).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- When `σ` is an involution, so is `τ`: it is an antiautomorphism of `U(g)`. -/
theorem twistedPrincipalAnti_twistedPrincipalAnti (hσ : ∀ x, σ (σ x) = x)
    (ξ : UniversalEnvelopingAlgebra K L) :
    (twistedPrincipalAnti σ (twistedPrincipalAnti σ ξ).unop).unop = ξ := by
  induction ξ using UniversalEnvelopingAlgebra.induction_left with
  | one => rw [map_one, MulOpposite.unop_one, map_one, MulOpposite.unop_one]
  | add a c ha hc =>
    rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hc]
  | smul c a ha =>
    rw [map_smul, MulOpposite.unop_smul, map_smul, MulOpposite.unop_smul, ha]
  | ι_mul x a ha =>
    rw [twistedPrincipalAnti_mul, twistedPrincipalAnti_mul, ha, twistedPrincipalAnti_ι, map_neg,
      MulOpposite.unop_neg, twistedPrincipalAnti_ι, hσ, neg_neg]

/-- When `σ` is `-1` on a subalgebra `H`, the antiautomorphism `τ` is the identity on `H`. -/
theorem twistedPrincipalAnti_ι_of_mem (H : LieSubalgebra K L) (hH : ∀ h : H, σ h = -(h : L))
    (h : H) : (twistedPrincipalAnti σ (ι K (h : L))).unop = ι K (h : L) := by
  rw [twistedPrincipalAnti_ι, hH, map_neg, neg_neg]

end anti

section carrier

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)
  (M : Type*) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- The weight space `M^μ`: the vectors on which `H` acts by the linear form `μ`. -/
def weightSpaceOf (μ : Dual K H) : Submodule K M where
  carrier := {v | ∀ h : H, ι K (h : L) • v = μ h • v}
  add_mem' {v w} hv hw h := by rw [smul_add, smul_add, hv h, hw h]
  zero_mem' h := by rw [smul_zero, smul_zero]
  smul_mem' c v hv h := by rw [smul_comm, hv h, smul_comm]

/-- A linear form that vanishes on all weight spaces but one is in `M~`. -/
theorem mem_weightDual_of_forall_ne {f : Dual K M} (μ : Dual K H)
    (hf : ∀ ν : Dual K H, ν ≠ μ → ∀ v ∈ weightSpaceOf H M ν, f v = 0) : f ∈ weightDual H M :=
  Submodule.subset_span ⟨μ, hf⟩

omit [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] in
/-- A linear form of `M~` is not zero on finitely many weight spaces only. -/
theorem finite_of_mem_weightDual {f : Dual K M} (hf : f ∈ weightDual H M) :
    {μ : Dual K H | ∃ v : M, (∀ h : H, ι K (h : L) • v = μ h • v) ∧ f v ≠ 0}.Finite := by
  refine Submodule.span_induction (p := fun f _ =>
    {μ : Dual K H | ∃ v : M, (∀ h : H, ι K (h : L) • v = μ h • v) ∧ f v ≠ 0}.Finite) ?_ ?_ ?_ ?_ hf
  · rintro f ⟨μ, hμ⟩
    refine (Set.finite_singleton μ).subset ?_
    rintro ν ⟨v, hv, hfv⟩
    by_contra hν
    exact hfv (hμ ν hν v hv)
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro ν ⟨v, -, hfv⟩
    exact hfv (LinearMap.zero_apply v)
  · intro f g _ _ hf hg
    refine (hf.union hg).subset ?_
    rintro ν ⟨v, hv, hfv⟩
    by_contra hν
    rw [Set.mem_union, not_or] at hν
    have h1 : f v = 0 := by
      by_contra h0
      exact hν.1 ⟨v, hv, h0⟩
    have h2 : g v = 0 := by
      by_contra h0
      exact hν.2 ⟨v, hv, h0⟩
    exact hfv (by rw [LinearMap.add_apply, h1, h2, add_zero])
  · intro c f _ hf
    refine hf.subset ?_
    rintro ν ⟨v, hv, hfv⟩
    refine ⟨v, hv, fun h0 => hfv ?_⟩
    rw [LinearMap.smul_apply, h0, smul_zero]

open scoped Classical in
/-- For a module that is the direct sum of its weight spaces, `M~` is the direct sum of the duals
of the weight spaces: its linear forms are those that are not zero on finitely many weight spaces
only. -/
theorem mem_weightDual_iff_of_isInternal (hM : DirectSum.IsInternal (weightSpaceOf H M))
    (f : Dual K M) :
    f ∈ weightDual H M ↔ {μ : Dual K H | ∃ v ∈ weightSpaceOf H M μ, f v ≠ 0}.Finite := by
  refine ⟨finite_of_mem_weightDual H M, fun hfin => ?_⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpaceOf H M)) hM
  let π : Dual K H → M →ₗ[K] M := fun μ =>
    (weightSpaceOf H M μ).subtype ∘ₗ DirectSum.component K _ _ μ ∘ₗ e.symm.toLinearMap
  have hπ : ∀ (μ ν : Dual K H) (v : M), v ∈ weightSpaceOf H M ν →
      π μ v = if ν = μ then v else 0 := by
    intro μ ν v hv
    have h1 : e.symm v = DirectSum.lof K _ (fun μ => weightSpaceOf H M μ) ν ⟨v, hv⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of (weightSpaceOf H M) ν ⟨v, hv⟩).symm
    change ((DirectSum.component K _ _ μ (e.symm v) : weightSpaceOf H M μ) : M) = _
    rw [h1, DirectSum.component.of]
    split_ifs with hνμ
    · subst hνμ
      rfl
    · rfl
  have hsum : f = ∑ μ ∈ hfin.toFinset, f ∘ₗ π μ := by
    have htop : ∀ v : M, v ∈ ⨆ μ, weightSpaceOf H M μ := fun v => by
      rw [hM.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine LinearMap.ext fun v => ?_
    refine Submodule.iSup_induction (weightSpaceOf H M)
      (motive := fun v => f v = (∑ μ ∈ hfin.toFinset, f ∘ₗ π μ) v) (htop v) ?_ ?_ ?_
    · intro ν v hv
      rw [LinearMap.sum_apply]
      by_cases hν : ν ∈ hfin.toFinset
      · rw [Finset.sum_eq_single ν (fun μ _ hμ => ?_) (fun h => (h hν).elim),
          LinearMap.comp_apply, hπ ν ν v hv, if_pos rfl]
        rw [LinearMap.comp_apply, hπ μ ν v hv, if_neg (Ne.symm hμ), map_zero]
      · have h0 : f v = 0 := by
          by_contra h0
          exact hν (hfin.mem_toFinset.2 ⟨v, hv, h0⟩)
        rw [h0]
        refine (Finset.sum_eq_zero fun μ hμ => ?_).symm
        rw [LinearMap.comp_apply, hπ μ ν v hv]
        split_ifs with hνμ
        · exact h0
        · exact map_zero f
    · rw [map_zero, map_zero]
    · intro v w hv hw
      rw [map_add, map_add, hv, hw]
  rw [hsum]
  refine Submodule.sum_mem _ fun μ _ => mem_weightDual_of_forall_ne H M μ fun ν hν v hv => ?_
  rw [LinearMap.comp_apply, hπ μ ν v hv, if_neg hν, map_zero]

end carrier

section action

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (σ : L ≃ₗ⁅K⁆ L) (M : Type*) [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- The action on `M~`: `(ξ f)(v) = f(τ(ξ) v)`. -/
theorem contravariantDual_apply (ξ : UniversalEnvelopingAlgebra K L) (f : weightDual H M)
    (v : M) :
    (contravariantDual H σ M ξ f : Dual K M) v =
      (f : Dual K M) ((twistedPrincipalAnti σ ξ).unop • v) :=
  rfl

/-- An element `x` of `g` acts on `M~` by `(x f)(v) = -f(σ(x) v)`. -/
theorem contravariantDual_ι_apply (x : L) (f : weightDual H M) (v : M) :
    (contravariantDual H σ M (ι K x) f : Dual K M) v = -(f : Dual K M) (ι K (σ x) • v) := by
  rw [contravariantDual_apply, twistedPrincipalAnti_ι, neg_smul, map_neg]

/-- When `σ` is `-1` on the Cartan subalgebra, the Cartan subalgebra acts on the linear forms of
`M~` through its action on `M`: `(h f)(v) = f(h v)`. -/
theorem contravariantDual_ι_apply_of_mem (hH : ∀ h : H, σ h = -(h : L)) (h : H)
    (f : weightDual H M) (v : M) :
    (contravariantDual H σ M (ι K (h : L)) f : Dual K M) v =
      (f : Dual K M) (ι K (h : L) • v) := by
  rw [contravariantDual_apply, twistedPrincipalAnti_ι_of_mem σ H hH]

/-- When `σ` is `-1` on the Cartan subalgebra and `M` is spanned by its weight spaces, a linear
form that vanishes on all weight spaces but `M^μ` has weight `μ` in `M~`: the duality keeps the
weights. -/
theorem contravariantDual_ι_eq_smul (hH : ∀ h : H, σ h = -(h : L))
    (hM : ⨆ μ, weightSpaceOf H M μ = ⊤) (μ : Dual K H) (f : weightDual H M)
    (hf : ∀ ν : Dual K H, ν ≠ μ → ∀ v ∈ weightSpaceOf H M ν, (f : Dual K M) v = 0) (h : H) :
    contravariantDual H σ M (ι K (h : L)) f = μ h • f := by
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  rw [contravariantDual_ι_apply_of_mem H σ M hH]
  have hv : v ∈ ⨆ μ, weightSpaceOf H M μ := by
    rw [hM]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (weightSpaceOf H M)
    (motive := fun v =>
      (f : Dual K M) (ι K (h : L) • v) = ((μ h • f : weightDual H M) : Dual K M) v) hv ?_ ?_ ?_
  · intro ν v hv
    rw [hv h, map_smul, Submodule.coe_smul, LinearMap.smul_apply]
    by_cases hν : ν = μ
    · rw [hν]
    · rw [hf ν hν v hv, smul_zero, smul_zero]
  · rw [smul_zero, map_zero, map_zero]
  · intro v w hv hw
    rw [smul_add, map_add, map_add, hv, hw]

variable (b : (rootSystem H).Base) (l : Dual K H)

/-- The action on the dual Verma module: `(ξ f)(v) = f(τ(ξ) v)` for the linear forms `f` of
`I(λ)` and the vectors `v` of the Verma module. -/
theorem dualVermaRep_apply (hσ : ∀ x : L, σ (σ x) = x) (hH : ∀ h : H, σ h = -(h : L))
    (ξ : UniversalEnvelopingAlgebra K L)
    (f : weightDual H (ShiftedVermaModule H b (l + halfSumPos H b)))
    (v : ShiftedVermaModule H b (l + halfSumPos H b)) :
    (dualVermaRep H b σ hσ hH l ξ f : Dual K (ShiftedVermaModule H b (l + halfSumPos H b))) v =
      (f : Dual K (ShiftedVermaModule H b (l + halfSumPos H b)))
        ((twistedPrincipalAnti σ ξ).unop • v) :=
  rfl

/-- The Cartan subalgebra acts on the value of a linear form of `I(λ)` at the generator of the
Verma module by `λ`: `(h f)(v) = λ(h) f(v)`, as `σ` is `-1` on the Cartan subalgebra. -/
theorem dualVermaRep_ι_apply_mk_one (hσ : ∀ x : L, σ (σ x) = x) (hH : ∀ h : H, σ h = -(h : L))
    (h : H) (f : weightDual H (ShiftedVermaModule H b (l + halfSumPos H b))) :
    (dualVermaRep H b σ hσ hH l (ι K (h : L)) f :
        Dual K (ShiftedVermaModule H b (l + halfSumPos H b))) (Submodule.Quotient.mk 1) =
      l h * (f : Dual K (ShiftedVermaModule H b (l + halfSumPos H b)))
        (Submodule.Quotient.mk 1) := by
  have h1 : ι K (h : L) • (Submodule.Quotient.mk 1 :
      ShiftedVermaModule H b (l + halfSumPos H b)) =
        l h • (Submodule.Quotient.mk 1 : ShiftedVermaModule H b (l + halfSumPos H b)) := by
    have h2 : ι K (h : L) - algebraMap K _ (l h) ∈ vermaIdeal H b (l + halfSumPos H b) :=
      Ideal.subset_span (Or.inr ⟨h, by rw [add_sub_cancel_right]⟩)
    rw [← algebraMap_smul (UniversalEnvelopingAlgebra K L) (l h), ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.eq _).2 h2
  exact (contravariantDual_ι_apply_of_mem H σ _ hH h f _).trans
    ((congrArg _ h1).trans (LinearMap.map_smul _ _ _))

end action

section sl2

open Sl2Chevalley SpecialLinear Polynomial

variable {K : Type*} [Field K] [CharZero K]

section coordinates

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
  {l : Dual K (cartan K)} {v : M}

/-- For `sl₂` and `σ(x) = -xᵗ`, `τ(e) = f`: `(e g)(m) = g(f m)`. -/
theorem contravariantDual_ι_e_apply (g : weightDual (cartan K) M) (m : M) :
    (contravariantDual (cartan K) (negTranspose K) M (ι K (e K)) g : Dual K M) m =
      (g : Dual K M) (ι K (f K) • m) := by
  rw [contravariantDual_ι_apply, negTranspose_e, map_neg, neg_smul, map_neg, neg_neg]

/-- For `sl₂` and `σ(x) = -xᵗ`, `τ(f) = e`: `(f g)(m) = g(e m)`. -/
theorem contravariantDual_ι_f_apply (g : weightDual (cartan K) M) (m : M) :
    (contravariantDual (cartan K) (negTranspose K) M (ι K (f K)) g : Dual K M) m =
      (g : Dual K M) (ι K (e K) • m) := by
  rw [contravariantDual_ι_apply, negTranspose_f, map_neg, neg_smul, map_neg, neg_neg]

/-- For `sl₂` and `σ(x) = -xᵗ`, `τ(h) = h`: `(h g)(m) = g(h m)`. -/
theorem contravariantDual_ι_h_apply (g : weightDual (cartan K) M) (m : M) :
    (contravariantDual (cartan K) (negTranspose K) M (ι K (h K)) g : Dual K M) m =
      (g : Dual K M) (ι K (h K) • m) := by
  rw [contravariantDual_ι_apply, negTranspose_h, map_neg, neg_smul, map_neg, neg_neg]

/-- For `sl₂` and `σ(x) = -xᵗ`, `(eⁿ g)(m) = g(fⁿ m)`. -/
theorem contravariantDual_ι_e_pow_apply (n : ℕ) (g : weightDual (cartan K) M) (m : M) :
    (contravariantDual (cartan K) (negTranspose K) M (ι K (e K) ^ n) g : Dual K M) m =
      (g : Dual K M) (ι K (f K) ^ n • m) := by
  induction n generalizing g with
  | zero => rw [pow_zero, map_one, pow_zero, one_smul, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, ih, contravariantDual_ι_e_apply, ← mul_smul,
      ← pow_succ']

/-- The coordinate `δ_k` in the basis `fʲ v` of a Verma module `M` of `sl₂` is in `M~`: it
vanishes on the weight spaces of all weights but `λ - k α`. -/
theorem coeffForm_mem_weightDual (hv : IsVermaVector l v) (k : ℕ) :
    coeffForm hv k ∈ weightDual (cartan K) M :=
  mem_weightDual_of_forall_ne (cartan K) M (wt K l k) fun _ hν _ hm =>
    coeffForm_eq_zero_of_ne hv k hν hm

/-- The coordinate `δ_k` in the basis `fʲ v` of a Verma module `M` of `sl₂`, as a member of
`M~`. -/
def δ (hv : IsVermaVector l v) (k : ℕ) : weightDual (cartan K) M :=
  ⟨coeffForm hv k, coeffForm_mem_weightDual hv k⟩

theorem δ_pow_smul (hv : IsVermaVector l v) (k j : ℕ) :
    (δ hv k : Dual K M) (ι K (f K) ^ j • v) = if k = j then 1 else 0 :=
  coeffForm_pow_smul hv k j

/-- Two members of `M~` that agree on the vectors `fʲ v` are equal. -/
theorem weightDual_ext (hv : IsVermaVector l v) {g₁ g₂ : weightDual (cartan K) M}
    (hg : ∀ j : ℕ, (g₁ : Dual K M) (ι K (f K) ^ j • v) = (g₂ : Dual K M) (ι K (f K) ^ j • v)) :
    g₁ = g₂ :=
  Subtype.ext (hv.dual_ext hg)

/-- In `M~`, `h δ_k = (λ(h) - 2 k) δ_k`: the weights of `M~` are those of `M`. -/
theorem contravariantDual_ι_h_δ (hv : IsVermaVector l v) (k : ℕ) :
    contravariantDual (cartan K) (negTranspose K) M (ι K (h K)) (δ hv k) =
      (l (hCartan K) - 2 * k) • δ hv k := by
  refine weightDual_ext hv fun j => ?_
  rw [contravariantDual_ι_h_apply, hv.h_smul_pow, map_smul, Submodule.coe_smul,
    LinearMap.smul_apply, δ_pow_smul]
  split_ifs with hkj
  · rw [hkj]
  · rw [smul_zero, smul_zero]

/-- In `M~`, `e δ_(k+1) = δ_k`. -/
theorem contravariantDual_ι_e_δ_succ (hv : IsVermaVector l v) (k : ℕ) :
    contravariantDual (cartan K) (negTranspose K) M (ι K (e K)) (δ hv (k + 1)) = δ hv k := by
  refine weightDual_ext hv fun j => ?_
  rw [contravariantDual_ι_e_apply, ← mul_smul, ← pow_succ', δ_pow_smul, δ_pow_smul]
  simp only [Nat.add_right_cancel_iff]

/-- In `M~`, `e δ_0 = 0`. -/
theorem contravariantDual_ι_e_δ_zero (hv : IsVermaVector l v) :
    contravariantDual (cartan K) (negTranspose K) M (ι K (e K)) (δ hv 0) = 0 := by
  refine weightDual_ext hv fun j => ?_
  rw [contravariantDual_ι_e_apply, ← mul_smul, ← pow_succ', δ_pow_smul,
    if_neg (Nat.succ_ne_zero j).symm]
  rfl

/-- In `M~`, `f δ_k = (k + 1) (λ(h) - k) δ_(k+1)`. -/
theorem contravariantDual_ι_f_δ (hv : IsVermaVector l v) (k : ℕ) :
    contravariantDual (cartan K) (negTranspose K) M (ι K (f K)) (δ hv k) =
      ((k + 1) * (l (hCartan K) - k)) • δ hv (k + 1) := by
  refine weightDual_ext hv fun j => ?_
  rw [contravariantDual_ι_f_apply, Submodule.coe_smul, LinearMap.smul_apply, δ_pow_smul]
  rcases j with _ | j
  · rw [pow_zero, one_smul, hv.e_smul, map_zero, if_neg (Nat.succ_ne_zero k), smul_zero]
  · rw [hv.e_smul_pow_succ, map_smul, δ_pow_smul]
    by_cases hkj : k = j
    · rw [if_pos hkj, if_pos (congrArg Nat.succ hkj), hkj]
    · rw [if_neg hkj, if_neg fun h => hkj (Nat.succ_injective h), smul_zero, smul_zero]

/-- The coordinate `δ_0` is not zero. -/
theorem δ_zero_ne_zero (hv : IsVermaVector l v) : δ hv 0 ≠ 0 := by
  intro h0
  have h1 := δ_pow_smul hv 0 0
  rw [h0, if_pos rfl] at h1
  exact zero_ne_one h1

/-- In `M~` the Cartan subalgebra acts on `δ_0` by `λ`: with `e δ_0 = 0`, the coordinate `δ_0` is
a highest weight vector of weight `λ`. -/
theorem contravariantDual_ι_δ_zero (hv : IsVermaVector l v) (x : cartan K) :
    contravariantDual (cartan K) (negTranspose K) M (ι K (x : sl (Fin 2) K)) (δ hv 0) =
      l x • δ hv 0 := by
  have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K := congrArg Subtype.val (eq_smul_hCartan K x)
  have hl : l x = x.1.val 0 0 * l (hCartan K) := by
    conv_lhs => rw [eq_smul_hCartan K x]
    rw [map_smul, smul_eq_mul]
  rw [hx, map_smul, map_smul, LinearMap.smul_apply, contravariantDual_ι_h_δ, Nat.cast_zero,
    mul_zero, sub_zero, smul_smul, hl]

/-- In `M~`, `fʲ δ_0` is a multiple of `δ_j`. -/
theorem exists_contravariantDual_ι_f_pow_δ_zero (hv : IsVermaVector l v) (j : ℕ) :
    ∃ c : K, contravariantDual (cartan K) (negTranspose K) M (ι K (f K) ^ j) (δ hv 0) =
      c • δ hv j := by
  induction j with
  | zero => exact ⟨1, by rw [pow_zero, map_one, one_smul, Module.End.one_apply]⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c * ((j + 1) * (l (hCartan K) - j)), by
      rw [pow_succ', map_mul, Module.End.mul_apply, hc, map_smul, contravariantDual_ι_f_δ,
        smul_smul]⟩

/-- When `λ(h) = n` is a natural number, `f^(n+1)` kills the highest weight vector `δ_0` of `M~`,
while no power of `f` kills the highest weight vector `v` of `M`: the vector `δ_0` generates a
module of finite dimension, the simple module of highest weight `λ`, and `M~` is not `M`. -/
theorem contravariantDual_ι_f_pow_succ_δ_zero (hv : IsVermaVector l v) (n : ℕ)
    (hl : l (hCartan K) = n) :
    contravariantDual (cartan K) (negTranspose K) M (ι K (f K) ^ (n + 1)) (δ hv 0) = 0 ∧
      ι K (f K) ^ (n + 1) • v ≠ 0 := by
  refine ⟨?_, hv.pow_smul_ne_zero (n + 1)⟩
  obtain ⟨c, hc⟩ := exists_contravariantDual_ι_f_pow_δ_zero hv n
  rw [pow_succ', map_mul, Module.End.mul_apply, hc, map_smul, contravariantDual_ι_f_δ, hl,
    sub_self, mul_zero, zero_smul, smul_zero]

/-- The element `h` has no eigenvalues on `M~` but the numbers `λ(h) - 2 k`. -/
theorem eq_zero_of_contravariantDual_ι_h_eq_smul (hv : IsVermaVector l v) {c : K}
    (hc : ∀ k : ℕ, c ≠ l (hCartan K) - 2 * k) {g : weightDual (cartan K) M}
    (hg : contravariantDual (cartan K) (negTranspose K) M (ι K (h K)) g = c • g) : g = 0 := by
  refine weightDual_ext hv fun j => ?_
  have h1 : (contravariantDual (cartan K) (negTranspose K) M (ι K (h K)) g : Dual K M)
      (ι K (f K) ^ j • v) = ((c • g : weightDual (cartan K) M) : Dual K M) (ι K (f K) ^ j • v) := by
    rw [hg]
  rw [contravariantDual_ι_h_apply, hv.h_smul_pow, map_smul, Submodule.coe_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  by_contra h0
  exact hc j (mul_right_cancel₀ h0 h1).symm

/-- A member of `M~` is not zero on finitely many of the vectors `fʲ v` only. -/
theorem finite_setOf_apply_pow_ne_zero (hv : IsVermaVector l v) (g : weightDual (cartan K) M) :
    {j : ℕ | (g : Dual K M) (ι K (f K) ^ j • v) ≠ 0}.Finite := by
  have h1 := finite_of_mem_weightDual (cartan K) M g.2
  refine (h1.preimage (wt_injective K l).injOn).subset fun j hj => ?_
  exact ⟨_, hv.smul_pow j, hj⟩

/-- Every subspace of `M~` that is not zero and is stable under `e` contains the highest weight
vector `δ_0`: the submodule generated by `δ_0` lies in every submodule that is not zero. -/
theorem δ_zero_mem (hv : IsVermaVector l v) (N : Submodule K (weightDual (cartan K) M))
    (hN : ∀ g ∈ N, contravariantDual (cartan K) (negTranspose K) M (ι K (e K)) g ∈ N)
    (hne : N ≠ ⊥) : δ hv 0 ∈ N := by
  obtain ⟨g, hgN, hg0⟩ := (Submodule.ne_bot_iff N).1 hne
  have hfin := finite_setOf_apply_pow_ne_zero hv g
  have hS : hfin.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine hg0 (weightDual_ext hv fun j => ?_)
    by_contra hj
    have hmem : j ∈ hfin.toFinset := hfin.mem_toFinset.2 hj
    rw [hempty] at hmem
    exact Finset.notMem_empty j hmem
  have hm : (g : Dual K M) (ι K (f K) ^ hfin.toFinset.max' hS • v) ≠ 0 :=
    hfin.mem_toFinset.1 (Finset.max'_mem _ hS)
  have key : contravariantDual (cartan K) (negTranspose K) M
      (ι K (e K) ^ hfin.toFinset.max' hS) g =
        (g : Dual K M) (ι K (f K) ^ hfin.toFinset.max' hS • v) • δ hv 0 := by
    refine weightDual_ext hv fun j => ?_
    rw [contravariantDual_ι_e_pow_apply, Submodule.coe_smul, LinearMap.smul_apply, δ_pow_smul,
      ← mul_smul, ← pow_add]
    rcases j with _ | j
    · rw [add_zero, if_pos rfl, smul_eq_mul, mul_one]
    · rw [if_neg (Nat.succ_ne_zero j).symm, smul_zero]
      by_contra hj
      have hle := Finset.le_max' _ _ (hfin.mem_toFinset.2 hj)
      omega
  have hpow : ∀ n : ℕ,
      contravariantDual (cartan K) (negTranspose K) M (ι K (e K) ^ n) g ∈ N := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, map_one, Module.End.one_apply]
      exact hgN
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply]
      exact hN _ ih
  have h1 := hpow (hfin.toFinset.max' hS)
  rw [key] at h1
  exact (N.smul_mem_iff hm).1 h1

/-- The sum of all coordinates is a linear form on `M` that is not in `M~`: it is not zero on
infinitely many weight spaces. -/
theorem sumForm_notMem_weightDual (hv : IsVermaVector l v) :
    sumForm hv ∉ weightDual (cartan K) M := by
  intro hmem
  refine Set.infinite_of_injective_forall_mem (wt_injective K l) (fun j => ?_)
    (finite_of_mem_weightDual (cartan K) M hmem)
  refine ⟨_, hv.smul_pow j, ?_⟩
  rw [sumForm_pow_smul]
  exact one_ne_zero

/-- For the identity in place of `σ`, that is for the antiautomorphism `x ↦ -x`, the element `h`
acts on `δ_0` by `-λ(h)`: this dual has the weights of `M` with the opposite sign. -/
theorem contravariantDual_refl_ι_h_δ_zero (hv : IsVermaVector l v) :
    contravariantDual (cartan K) LieEquiv.refl M (ι K (h K)) (δ hv 0) =
      (-l (hCartan K)) • δ hv 0 := by
  refine weightDual_ext hv fun j => ?_
  rw [contravariantDual_ι_apply, LieEquiv.refl_apply, hv.h_smul_pow, map_smul,
    Submodule.coe_smul, LinearMap.smul_apply, δ_pow_smul]
  split_ifs with hj
  · rw [← hj, Nat.cast_zero, mul_zero, sub_zero, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  · rw [smul_zero, smul_zero, neg_zero]

/-- The value of a linear combination of the coordinates `δ_j` at the vector `fⁱ v`. -/
theorem sum_smul_δ_apply (hv : IsVermaVector l v) (s : Finset ℕ) (c : ℕ → K) (i : ℕ) :
    ((∑ j ∈ s, c j • δ hv j : weightDual (cartan K) M) : Dual K M) (ι K (f K) ^ i • v) =
      if i ∈ s then c i else 0 := by
  have h1 : ((∑ j ∈ s, c j • δ hv j : weightDual (cartan K) M) : Dual K M)
      (ι K (f K) ^ i • v) = ∑ j ∈ s, if j = i then c j else 0 := by
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, LinearMap.smul_apply, δ_pow_smul, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  rw [h1, Finset.sum_ite_eq']

/-- The coordinates `δ_k` are linearly independent in `M~`. -/
theorem linearIndependent_δ (hv : IsVermaVector l v) : LinearIndependent K (δ hv) := by
  rw [linearIndependent_iff'ₛ]
  intro s c c' hc i hi
  have h1 := sum_smul_δ_apply hv s c i
  rw [hc, sum_smul_δ_apply hv s c' i, if_pos hi, if_pos hi] at h1
  exact h1.symm

/-- The coordinates `δ_k` span `M~`: they are a basis of `M~`, dual to the basis `fᵏ v` of
`M`. -/
theorem span_range_δ (hv : IsVermaVector l v) : Submodule.span K (Set.range (δ hv)) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hfin := finite_setOf_apply_pow_ne_zero hv g
  have hg : g = ∑ j ∈ hfin.toFinset, (g : Dual K M) (ι K (f K) ^ j • v) • δ hv j := by
    refine weightDual_ext hv fun i => ?_
    rw [sum_smul_δ_apply hv hfin.toFinset (fun j => (g : Dual K M) (ι K (f K) ^ j • v)) i]
    split_ifs with hi
    · rfl
    · by_contra h0
      exact hi (hfin.mem_toFinset.2 h0)
  rw [hg]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

end coordinates

section verma

variable (K) (b : (rootSystem (cartan K)).Base) (l : Dual K (cartan K))

/-- For `sl₂` with `e` a positive root vector, the generator of the Verma module of highest
weight `λ` is killed by `e`, the Cartan subalgebra acts on it by `λ`, without shift, and the
vectors `fᵏ v` are a basis of the module. -/
theorem isVermaVector_generator (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    IsVermaVector l
      (Submodule.Quotient.mk 1 :
        ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)) := by
  have h1 := isVermaVector_mk_one K b (l + halfSumPos (cartan K) b) hb
  rwa [add_sub_cancel_right] at h1

/-- For `sl₂` with `e` a positive root vector and `σ(x) = -xᵗ`, the dual Verma module `I(λ)` has
a highest weight vector of weight `λ`: a vector that is not zero, is killed by `e`, and on which
the Cartan subalgebra acts by `λ`. It lies in every subspace of `I(λ)` that is not zero and is
stable under `e`, so in every submodule that is not zero: the submodule that it generates is the
only simple submodule of `I(λ)`. -/
theorem exists_highestWeightVector_dualVermaRep
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ∃ g : weightDual (cartan K) (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)),
      g ≠ 0 ∧
      dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (e K)) g = 0 ∧
      (∀ x : cartan K,
        dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
          (negTranspose_of_mem_cartan K) l (ι K (x : sl (Fin 2) K)) g = l x • g) ∧
      ∀ N : Submodule K
          (weightDual (cartan K) (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b))),
        (∀ g' ∈ N, dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
          (negTranspose_of_mem_cartan K) l (ι K (e K)) g' ∈ N) → N ≠ ⊥ →
          g ∈ N :=
  ⟨δ (isVermaVector_generator K b l hb) 0, δ_zero_ne_zero _, contravariantDual_ι_e_δ_zero _,
    contravariantDual_ι_δ_zero _, δ_zero_mem _⟩

/-- For `sl₂` with `e` a positive root vector and `σ(x) = -xᵗ`, the eigenvalues of `h` on the dual
Verma module `I(λ)` are among the numbers `λ(h) - 2 k`: the highest weight is `λ`, not `λ - ρ`. -/
theorem exists_eq_of_dualVermaRep_ι_h_eq_smul
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) {c : K}
    {g : weightDual (cartan K) (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b))}
    (hg0 : g ≠ 0)
    (hg : dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
      (negTranspose_of_mem_cartan K) l (ι K (h K)) g = c • g) :
    ∃ k : ℕ, c = l (hCartan K) - 2 * k := by
  by_contra hc
  rw [not_exists] at hc
  exact hg0 (eq_zero_of_contravariantDual_ι_h_eq_smul (isVermaVector_generator K b l hb) hc hg)

/-- For `sl₂` with `e` a positive root vector and `σ(x) = -xᵗ`, when `λ(h) = n` is a natural
number the dual Verma module `I(λ)` has a highest weight vector that is killed by `f^(n+1)`,
while `f^(n+1)` does not kill the generator of the Verma module. -/
theorem exists_dualVermaRep_ι_f_pow_succ_eq_zero
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (n : ℕ)
    (hl : l (hCartan K) = n) :
    (∃ g : weightDual (cartan K)
        (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)),
      g ≠ 0 ∧
      dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (e K)) g = 0 ∧
      dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (f K) ^ (n + 1)) g = 0) ∧
      ι K (f K) ^ (n + 1) • (Submodule.Quotient.mk 1 :
        ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)) ≠ 0 :=
  ⟨⟨δ (isVermaVector_generator K b l hb) 0, δ_zero_ne_zero _, contravariantDual_ι_e_δ_zero _,
    (contravariantDual_ι_f_pow_succ_δ_zero _ n hl).1⟩,
    (isVermaVector_generator K b l hb).pow_smul_ne_zero (n + 1)⟩

/-- For `sl₂` with `e` a positive root vector and `σ(x) = -xᵗ`, the dual Verma module `I(λ)` has
a basis `δ_0, δ_1, …` with `h δ_k = (λ(h) - 2 k) δ_k`, `e δ_0 = 0`, `e δ_(k+1) = δ_k` and
`f δ_k = (k + 1) (λ(h) - k) δ_(k+1)`: the formulas of the basis `fᵏ v` of the Verma module, with
`e` and `f` exchanged. -/
theorem exists_basis_dualVermaRep (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ∃ d : ℕ →
        weightDual (cartan K) (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)),
      LinearIndependent K d ∧ Submodule.span K (Set.range d) = ⊤ ∧
      (∀ k : ℕ, dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (h K)) (d k) = (l (hCartan K) - 2 * k) • d k) ∧
      dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (e K)) (d 0) = 0 ∧
      (∀ k : ℕ, dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (e K)) (d (k + 1)) = d k) ∧
      ∀ k : ℕ, dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
        (negTranspose_of_mem_cartan K) l (ι K (f K)) (d k) =
          ((k + 1) * (l (hCartan K) - k)) • d (k + 1) :=
  ⟨δ (isVermaVector_generator K b l hb), linearIndependent_δ _, span_range_δ _,
    contravariantDual_ι_h_δ _, contravariantDual_ι_e_δ_zero _, contravariantDual_ι_e_δ_succ _,
    contravariantDual_ι_f_δ _⟩

/-- For `sl₂` with `e` a positive root vector and the identity in place of `σ`, the dual of the
Verma module of highest weight `λ` has a vector on which `h` acts by `-λ(h)`: it has not the
weights of the Verma module. The identity is not `-1` on the Cartan subalgebra, and this dual
is not a dual Verma module. -/
theorem exists_contravariantDual_refl_ι_h_eq_smul
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ∃ g : weightDual (cartan K) (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)),
      g ≠ 0 ∧
      contravariantDual (cartan K) LieEquiv.refl
          (ShiftedVermaModule (cartan K) b (l + halfSumPos (cartan K) b)) (ι K (h K)) g =
        (-l (hCartan K)) • g :=
  ⟨δ (isVermaVector_generator K b l hb) 0, δ_zero_ne_zero _,
    contravariantDual_refl_ι_h_δ_zero _⟩

/-- For `sl₂` there is a system of positive roots for which `e` is a positive root vector; then,
for `σ(x) = -xᵗ` and every `λ`, the dual Verma module `I(λ)` has a vector that is killed by `e`,
is not zero, and on which `h` acts by `λ(h)`: its highest weight is `λ`, with no shift by `ρ`. -/
theorem exists_base_forall_exists_highestWeightVector :
    ∃ b : (rootSystem (cartan K)).Base,
      (∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) ∧
      ∀ l : Dual K (cartan K),
        ∃ g ∈ LinearMap.ker (dualVermaRep (cartan K) b (negTranspose K)
            (negTranspose_negTranspose K) (negTranspose_of_mem_cartan K) l (ι K (e K))),
          g ≠ 0 ∧
          dualVermaRep (cartan K) b (negTranspose K) (negTranspose_negTranspose K)
            (negTranspose_of_mem_cartan K) l (ι K (h K)) g = l (hCartan K) • g := by
  refine (exists_base_isPos_iff K).elim fun b hb => ⟨b, hb, fun l => ?_⟩
  refine (exists_highestWeightVector_dualVermaRep K b l hb).elim fun g hg => ?_
  exact ⟨g, LinearMap.mem_ker.2 hg.2.1, hg.1, hg.2.2.1 (hCartan K)⟩

end verma

end sl2

end DualVermaSanity

end LieAlgebra.IsKilling

end
