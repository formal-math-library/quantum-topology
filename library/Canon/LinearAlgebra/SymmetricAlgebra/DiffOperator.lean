import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Differential operators on a symmetric algebra

For a vector space `g` over a field `K`, the elements of the symmetric algebra `S(g*)` of the
dual space act on `S(g)` as differential operators with constant coefficients, as in Chmutov,
Duzhin and Mostovoy, *Introduction to Vassiliev knot invariants*, Appendix A.1.7: a linear form
acts as the derivation that extends its pairing with `g`, and products act by composition.

## Main definitions

* `SymmetricAlgebra.symPower K g k`: the part `S^k(g)` of the symmetric algebra.
* `SymmetricAlgebra.dualAction K g`: the action of `S(g*)` on `S(g)`.
* `SymmetricAlgebra.diffOperator K g`: the action on `S(g)` of the differential operators of
  finite or infinite order, the families `(D₀, D₁, …)` with `D_k` in `S^k(g*)`.
-/

open Polynomial

namespace SymmetricAlgebra

variable (K g : Type*) [Field K] [AddCommGroup g] [Module K g]

/-- The part `S^k(g)` of the symmetric algebra of `g`: the span of the products of `k` elements
of `g`. -/
def symPower (k : ℕ) : Submodule K (SymmetricAlgebra K g) :=
  LinearMap.range (ι K g) ^ k

variable {K g}

/-- The homomorphism `S(g) → S(g)[X]` that sends `v` in `g` to `v + ξ(v) X`: on polynomial
functions on `g*` it is the translation `f ↦ f(· + X ξ)` by the multiple `X ξ` of `ξ`. -/
noncomputable def translateAlong (ξ : Module.Dual K g) :
    SymmetricAlgebra K g →ₐ[K] (SymmetricAlgebra K g)[X] :=
  lift ((IsScalarTower.toAlgHom K (SymmetricAlgebra K g) (SymmetricAlgebra K g)[X]).toLinearMap ∘ₗ
    ι K g + ξ.smulRight (X : (SymmetricAlgebra K g)[X]))

theorem translateAlong_ι (ξ : Module.Dual K g) (v : g) :
    translateAlong ξ (ι K g v) = C (ι K g v) + ξ v • (X : (SymmetricAlgebra K g)[X]) := by
  simp [translateAlong]

theorem coeff_zero_translateAlong (ξ : Module.Dual K g) (a : SymmetricAlgebra K g) :
    (translateAlong ξ a).coeff 0 = a := by
  have h : ((aeval (0 : SymmetricAlgebra K g)).restrictScalars K).comp (translateAlong ξ) =
      AlgHom.id K (SymmetricAlgebra K g) := by
    refine algHom_ext (LinearMap.ext fun v => ?_)
    simp [translateAlong_ι, Algebra.smul_def]
  have h' := AlgHom.congr_fun h a
  simpa [coeff_zero_eq_aeval_zero] using h'

/-- The derivation `∂_ξ` of `S(g)` that extends the linear form `ξ` on `g`: it sends `v` in `g`
to the scalar `ξ(v)`, and `∂_ξ (a b) = a ∂_ξ b + b ∂_ξ a`. It is the coefficient of `X` in the
translate along `ξ`. -/
noncomputable def pairingDerivation (ξ : Module.Dual K g) :
    Derivation K (SymmetricAlgebra K g) (SymmetricAlgebra K g) :=
  Derivation.mk'
    ((lcoeff (SymmetricAlgebra K g) 1).restrictScalars K ∘ₗ (translateAlong ξ).toLinearMap)
    fun a b => by
      simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
        Function.comp_apply, lcoeff_apply, map_mul, coeff_mul, Finset.Nat.antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons,
        Finset.sum_singleton, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
        Prod.map_apply, Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add,
        coeff_zero_translateAlong, smul_eq_mul]
      ring

theorem pairingDerivation_ι (ξ : Module.Dual K g) (v : g) :
    pairingDerivation ξ (ι K g v) = algebraMap K (SymmetricAlgebra K g) (ξ v) := by
  simp [pairingDerivation, translateAlong_ι, Algebra.smul_def, coeff_C]

/-- Two derivations of `S(g)` that agree on `g` are equal. -/
theorem derivation_ext {D₁ D₂ : Derivation K (SymmetricAlgebra K g) (SymmetricAlgebra K g)}
    (h : ∀ v, D₁ (ι K g v) = D₂ (ι K g v)) : D₁ = D₂ := by
  ext a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι v => exact h v
  | mul a b ha hb => simp [Derivation.leibniz, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The derivations that extend linear forms commute with each other. -/
theorem pairingDerivation_comm (ξ η : Module.Dual K g) (a : SymmetricAlgebra K g) :
    pairingDerivation ξ (pairingDerivation η a) = pairingDerivation η (pairingDerivation ξ a) := by
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [pairingDerivation_ι]
  | mul a b ha hb =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, ha, hb]
    ring
  | add a b ha hb => simp [ha, hb]

/-- The derivation `∂_ξ`, as an endomorphism of the vector space `S(g)`, depends linearly on
the linear form `ξ`. -/
noncomputable def pairingEnd : Module.Dual K g →ₗ[K] Module.End K (SymmetricAlgebra K g) where
  toFun ξ := (pairingDerivation ξ : SymmetricAlgebra K g →ₗ[K] SymmetricAlgebra K g)
  map_add' ξ η := by
    rw [← Derivation.coe_add_linearMap]
    exact congrArg _ (derivation_ext fun v => by simp [pairingDerivation_ι])
  map_smul' c ξ := by
    rw [RingHom.id_apply, ← Derivation.coe_smul_linearMap]
    exact congrArg _ (derivation_ext fun v => by simp [pairingDerivation_ι, Algebra.smul_def])

variable (K g)

/-- The subalgebra of the endomorphisms of the vector space `S(g)` generated by the derivations
`∂_ξ` that extend the linear forms `ξ` on `g`. -/
def pairingSubalgebra : Subalgebra K (Module.End K (SymmetricAlgebra K g)) :=
  Algebra.adjoin K (Set.range (pairingEnd (K := K) (g := g)))

/-- The derivations `∂_ξ` commute, so the subalgebra that they generate is commutative. -/
instance : IsMulCommutative (pairingSubalgebra K g) :=
  Algebra.isMulCommutative_adjoin K <| by
    rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩
    exact LinearMap.ext fun a => pairingDerivation_comm _ _ a

section

open scoped IsMulCommutative

/-- The action of `S(g*)` on `S(g)`: the homomorphism of algebras from the symmetric algebra of
the dual space to the endomorphisms of the vector space `S(g)` that sends a linear form `ξ` to
the derivation `∂_ξ`. Products in `S(g*)` act by composition: `(x y) a = x (y a)`. It is given
by the universal property of `S(g*)`, with values in the commutative subalgebra that the
derivations `∂_ξ` generate. -/
noncomputable def dualAction :
    SymmetricAlgebra K (Module.Dual K g) →ₐ[K] Module.End K (SymmetricAlgebra K g) :=
  (pairingSubalgebra K g).val.comp <|
    lift <| (pairingEnd (K := K) (g := g)).codRestrict
      (Subalgebra.toSubmodule (pairingSubalgebra K g)) fun ξ => Algebra.subset_adjoin ⟨ξ, rfl⟩

variable {K g}

theorem dualAction_ι (ξ : Module.Dual K g) (a : SymmetricAlgebra K g) :
    dualAction K g (ι K (Module.Dual K g) ξ) a = pairingDerivation ξ a := by
  rw [dualAction, AlgHom.comp_apply, lift_ι_apply]
  rfl

end

variable {K g}

/-! ### Orders -/

theorem algebraMap_mem_symPower_zero (r : K) :
    algebraMap K (SymmetricAlgebra K g) r ∈ symPower K g 0 := by
  rw [symPower, pow_zero]
  exact Submodule.algebraMap_mem r

theorem ι_mem_symPower_one (v : g) : ι K g v ∈ symPower K g 1 := by
  rw [symPower, pow_one]
  exact LinearMap.mem_range_self _ v

theorem ι_pow_mem_symPower (v : g) (k : ℕ) : ι K g v ^ k ∈ symPower K g k :=
  Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ v) k

theorem mul_mem_symPower {k l : ℕ} {a b : SymmetricAlgebra K g} (ha : a ∈ symPower K g k)
    (hb : b ∈ symPower K g l) : a * b ∈ symPower K g (k + l) := by
  rw [symPower, pow_add]
  exact Submodule.mul_mem_mul ha hb

/-- Every element of `S(g)` is a sum of elements of the parts `S^k(g)`. -/
theorem iSup_symPower : ⨆ k, symPower K g k = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro a -
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact Submodule.mem_iSup_of_mem 0 (algebraMap_mem_symPower_zero r)
  | ι v => exact Submodule.mem_iSup_of_mem 1 (ι_mem_symPower_one v)
  | mul a b ha hb =>
    have key : ∀ k l, symPower K g k * symPower K g l ≤ ⨆ n, symPower K g n := fun k l => by
      have h : symPower K g k * symPower K g l = symPower K g (k + l) := by
        simp only [symPower, pow_add]
      rw [h]
      exact le_iSup (symPower K g) (k + l)
    have h : (⨆ k, symPower K g k) * ⨆ k, symPower K g k ≤ ⨆ k, symPower K g k := by
      simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
      exact fun k l => key _ _
    exact h (Submodule.mul_mem_mul ha hb)
  | add a b ha hb => exact add_mem ha hb

theorem pairingDerivation_eq_zero_of_mem_symPower_zero (ξ : Module.Dual K g)
    {a : SymmetricAlgebra K g} (ha : a ∈ symPower K g 0) : pairingDerivation ξ a = 0 := by
  rw [symPower, pow_zero] at ha
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
  exact Derivation.map_algebraMap _ r

/-- The derivation `∂_ξ` lowers the degree by one: it sends `S^(m+1)(g)` to `S^m(g)`. -/
theorem pairingDerivation_mem_symPower (ξ : Module.Dual K g) {m : ℕ}
    {a : SymmetricAlgebra K g} (ha : a ∈ symPower K g (m + 1)) :
    pairingDerivation ξ a ∈ symPower K g m := by
  induction m generalizing a with
  | zero =>
    rw [zero_add, symPower, pow_one] at ha
    obtain ⟨v, rfl⟩ := ha
    rw [pairingDerivation_ι]
    exact algebraMap_mem_symPower_zero _
  | succ m ih =>
    rw [symPower, pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun x y hx hy => ?_
    · obtain ⟨v, rfl⟩ := hc
      rw [Derivation.leibniz, pairingDerivation_ι, smul_eq_mul, smul_eq_mul, ← Algebra.commutes,
        ← Algebra.smul_def, mul_comm]
      refine add_mem (Submodule.smul_mem _ _ hb) ?_
      have h := mul_mem_symPower (ih hb) (ι_mem_symPower_one v)
      exact h
    · rw [map_add]
      exact add_mem hx hy

/-- A differential operator of order `k` lowers the degree by `k`: an element of `S^k(g*)` sends
`S^(k+m)(g)` to `S^m(g)`, and it kills `S^m(g)` for `m < k`. -/
theorem dualAction_mem_symPower_and {k : ℕ} {D : SymmetricAlgebra K (Module.Dual K g)}
    (hD : D ∈ symPower K (Module.Dual K g) k) (m : ℕ) (a : SymmetricAlgebra K g) :
    (a ∈ symPower K g (k + m) → dualAction K g D a ∈ symPower K g m) ∧
      (a ∈ symPower K g m → m < k → dualAction K g D a = 0) := by
  induction hD using Submodule.pow_induction_on_left' generalizing m a with
  | algebraMap r =>
    refine ⟨fun ha => ?_, fun _ h => absurd h (Nat.not_lt_zero m)⟩
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    rw [zero_add] at ha
    exact Submodule.smul_mem _ _ ha
  | add x y i hx hy ihx ihy =>
    refine ⟨fun ha => ?_, fun ha h => ?_⟩
    · rw [map_add, LinearMap.add_apply]
      exact add_mem ((ihx m a).1 ha) ((ihy m a).1 ha)
    · rw [map_add, LinearMap.add_apply, (ihx m a).2 ha h, (ihy m a).2 ha h, add_zero]
  | mem_mul x hx i y hy ih =>
    obtain ⟨ξ, rfl⟩ := hx
    have hmul : dualAction K g (ι K (Module.Dual K g) ξ * y) a =
        pairingDerivation ξ (dualAction K g y a) := by
      rw [map_mul, Module.End.mul_apply, dualAction_ι]
    rw [hmul]
    refine ⟨fun ha => ?_, fun ha h => ?_⟩
    · refine pairingDerivation_mem_symPower ξ ((ih (m + 1) a).1 ?_)
      rwa [Nat.succ_eq_add_one, add_right_comm, add_assoc] at ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
      · rw [(ih m a).2 ha h', map_zero]
      · exact pairingDerivation_eq_zero_of_mem_symPower_zero ξ ((ih 0 a).1 ha)

theorem dualAction_mem_symPower {k m : ℕ} {D : SymmetricAlgebra K (Module.Dual K g)}
    (hD : D ∈ symPower K (Module.Dual K g) k) {a : SymmetricAlgebra K g}
    (ha : a ∈ symPower K g (k + m)) : dualAction K g D a ∈ symPower K g m :=
  (dualAction_mem_symPower_and hD m a).1 ha

theorem dualAction_eq_zero_of_lt {k m : ℕ} {D : SymmetricAlgebra K (Module.Dual K g)}
    (hD : D ∈ symPower K (Module.Dual K g) k) {a : SymmetricAlgebra K g}
    (ha : a ∈ symPower K g m) (h : m < k) : dualAction K g D a = 0 :=
  (dualAction_mem_symPower_and hD m a).2 ha h

/-- For every element `a` of `S(g)` the differential operators of large order kill `a`. -/
theorem exists_forall_dualAction_eq_zero (a : SymmetricAlgebra K g) :
    ∃ N : ℕ, ∀ k, N < k → ∀ D ∈ symPower K (Module.Dual K g) k, dualAction K g D a = 0 := by
  have ha : a ∈ ⨆ k, symPower K g k := by
    rw [iSup_symPower]
    exact Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | mem m x hx => exact ⟨m, fun k hk D hD => dualAction_eq_zero_of_lt hD hx hk⟩
  | zero => exact ⟨0, fun k _ D _ => map_zero _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨N, hN⟩ := ihx
    obtain ⟨N', hN'⟩ := ihy
    refine ⟨max N N', fun k hk D hD => ?_⟩
    rw [map_add, hN k (lt_of_le_of_lt (le_max_left _ _) hk) D hD,
      hN' k (lt_of_le_of_lt (le_max_right _ _) hk) D hD, add_zero]

/-- The sum over all orders of the terms `D_k a` of a family `D = (D₀, D₁, …)` with `D_k` in
`S^k(g*)` is a finite sum. -/
theorem finsum_dualAction_eq_sum (D : ∀ k : ℕ, symPower K (Module.Dual K g) k)
    {a : SymmetricAlgebra K g} {N : ℕ}
    (hN : ∀ k, N < k → ∀ E ∈ symPower K (Module.Dual K g) k, dualAction K g E a = 0) :
    ∑ᶠ k, dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a =
      ∑ k ∈ Finset.range (N + 1), dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hk (hN k (not_le.1 h) _ (D k).2)

variable (K g)

/-- The action of the **differential operators** on the symmetric algebra `S(g)` of a vector
space `g` over a field `K`. A differential operator on `S(g)` is an element of the symmetric
algebra `S(g*)` of the dual space. It acts on `S(g)` by extending the pairing of `g*` and `g`:
a linear form `x` acts as the derivation with `x (a b) = x(a) b + a x(b)` whose value on `v` in
`g` is the scalar `x(v)`, and a product acts by composition, `(x y) a = x (y a)`. An element
of `S^k(g*)` is a differential operator of order `k`. A differential operator of infinite
order is an element of the graded completion of `S(g*)`: a family `D = (D₀, D₁, …)` with `D_k`
of order `k`. It sends `a` to the sum of the `D_k a`, of which only finitely many are not zero,
since an operator of order `k` kills the parts `S^m(g)` with `m < k`. An operator of finite
order is the family of its homogeneous parts.

See more: cdm-vassiliev-book p.469
See more: cdm-vassiliev-book p.469
Convention: the operators are given as the families of their homogeneous parts, so that those of finite and of infinite order are treated at once; the value is the endomorphism of the vector space S(g) by which the family acts. -/
noncomputable def diffOperator :
    (∀ k : ℕ, symPower K (Module.Dual K g) k) →ₗ[K] Module.End K (SymmetricAlgebra K g) where
  toFun D :=
    { toFun := fun a => ∑ᶠ k, dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a
      map_add' := fun a b => by
        obtain ⟨N, hN⟩ := exists_forall_dualAction_eq_zero a
        obtain ⟨N', hN'⟩ := exists_forall_dualAction_eq_zero b
        have ha : ∀ k, max N N' < k → ∀ E ∈ symPower K (Module.Dual K g) k,
            dualAction K g E a = 0 :=
          fun k hk => hN k (lt_of_le_of_lt (le_max_left _ _) hk)
        have hb : ∀ k, max N N' < k → ∀ E ∈ symPower K (Module.Dual K g) k,
            dualAction K g E b = 0 :=
          fun k hk => hN' k (lt_of_le_of_lt (le_max_right _ _) hk)
        rw [finsum_dualAction_eq_sum D ha, finsum_dualAction_eq_sum D hb,
          finsum_dualAction_eq_sum D fun k hk E hE => by rw [map_add, ha k hk E hE,
            hb k hk E hE, add_zero], ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => map_add _ a b
      map_smul' := fun c a => by
        obtain ⟨N, hN⟩ := exists_forall_dualAction_eq_zero a
        rw [finsum_dualAction_eq_sum D hN, finsum_dualAction_eq_sum D fun k hk E hE => by
          rw [map_smul, hN k hk E hE, smul_zero], RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul _ c a }
  map_add' D E := by
    refine LinearMap.ext fun a => ?_
    show ∑ᶠ k, dualAction K g ((D + E) k : SymmetricAlgebra K (Module.Dual K g)) a =
      ∑ᶠ k, dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a +
        ∑ᶠ k, dualAction K g (E k : SymmetricAlgebra K (Module.Dual K g)) a
    obtain ⟨N, hN⟩ := exists_forall_dualAction_eq_zero a
    rw [finsum_dualAction_eq_sum _ hN, finsum_dualAction_eq_sum _ hN,
      finsum_dualAction_eq_sum _ hN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : ((D + E) k : SymmetricAlgebra K (Module.Dual K g)) =
      (D k : SymmetricAlgebra K (Module.Dual K g)) + E k := rfl
    rw [h, map_add, LinearMap.add_apply]
  map_smul' c D := by
    refine LinearMap.ext fun a => ?_
    show ∑ᶠ k, dualAction K g ((c • D) k : SymmetricAlgebra K (Module.Dual K g)) a =
      c • ∑ᶠ k, dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a
    obtain ⟨N, hN⟩ := exists_forall_dualAction_eq_zero a
    rw [finsum_dualAction_eq_sum _ hN, finsum_dualAction_eq_sum _ hN, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : ((c • D) k : SymmetricAlgebra K (Module.Dual K g)) =
      c • (D k : SymmetricAlgebra K (Module.Dual K g)) := rfl
    rw [h, map_smul, LinearMap.smul_apply]

variable {K g}

theorem diffOperator_apply (D : ∀ k : ℕ, symPower K (Module.Dual K g) k)
    (a : SymmetricAlgebra K g) :
    diffOperator K g D a = ∑ᶠ k, dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a :=
  rfl

/-- On the part `S^m(g)` a family acts by its terms of order at most `m`. -/
theorem diffOperator_apply_of_mem (D : ∀ k : ℕ, symPower K (Module.Dual K g) k) {m : ℕ}
    {a : SymmetricAlgebra K g} (ha : a ∈ symPower K g m) :
    diffOperator K g D a =
      ∑ k ∈ Finset.range (m + 1), dualAction K g (D k : SymmetricAlgebra K (Module.Dual K g)) a :=
  finsum_dualAction_eq_sum D fun _ hk _ hE => dualAction_eq_zero_of_lt hE ha hk

/-- A differential operator of order `k`, as the family with only one term, acts as the element
of `S^k(g*)` does. -/
theorem diffOperator_single (k : ℕ) (D : symPower K (Module.Dual K g) k) :
    diffOperator K g (Pi.single k D) = dualAction K g (D : SymmetricAlgebra K (Module.Dual K g)) := by
  refine LinearMap.ext fun a => ?_
  rw [diffOperator_apply, finsum_eq_single _ k fun j hj => by
    rw [Pi.single_eq_of_ne hj, Submodule.coe_zero, map_zero, LinearMap.zero_apply],
    Pi.single_eq_same]

end SymmetricAlgebra
