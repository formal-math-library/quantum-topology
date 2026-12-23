/-
The operators of the quasi-R-matrix are invertible.
-/
import Canon.Lemmas.QuantumGroup.CanonicalCommutator
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finsupp.Weight

/-!
# The operators `∑_ν c_ν ∑ b⁻ (b*)⁺` with `c_0 = 1` are invertible

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` let `A_ν = ∑ b⁻ (b*)⁺` be the operator of weight `ν` between the first
`m` factors and the factor `m`.  The vectors killed by `b⁺` on the factor `m` for all `b` of
degree at least `n` form an increasing and exhaustive chain of subspaces
(`QuantumGroup.IntegrableModule.RootForm.raiseKer`), starting from `0`, and `A_ν` with `ν ≠ 0` maps each
of them into the one before.  So `1 - ∑_ν c_ν A_ν` is locally nilpotent when `c_0 = 1`, and
`∑_ν c_ν A_ν` is invertible (`isUnit_canonicalSum`).
-/

open scoped TensorProduct

/-- An endomorphism `f` of a module such that `1 - f` is locally nilpotent is invertible. -/
theorem Module.End.isUnit_of_forall_exists_one_sub_pow_apply_eq_zero {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] (f : Module.End R M)
    (h : ∀ w : M, ∃ n : ℕ, ((1 - f) ^ n) w = 0) : IsUnit f := by
  rw [Module.End.isUnit_iff]
  constructor
  · refine (injective_iff_map_eq_zero f).2 fun w hw => ?_
    obtain ⟨n, hn⟩ := h w
    have key := LinearMap.congr_fun (geom_sum_mul_neg (1 - f) n) w
    rw [sub_sub_cancel, Module.End.mul_apply, hw, map_zero, LinearMap.sub_apply,
      Module.End.one_apply, hn, sub_zero] at key
    exact key.symm
  · intro w
    obtain ⟨n, hn⟩ := h w
    have key := LinearMap.congr_fun (mul_neg_geom_sum (1 - f) n) w
    rw [sub_sub_cancel, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, hn,
      sub_zero] at key
    exact ⟨_, key⟩

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The vectors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` that are killed by `b⁺` on the factor `m`, for all `b`
in `f` of a weight of degree at least `n`. -/
noncomputable def raiseKer (m : Fin l) (n : ℕ) :
    Submodule (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  ⨅ (ν : I →₀ ℕ) (_ : n ≤ ν.degree) (b : LusztigAlgebraB.weightSpace C ν),
    LinearMap.ker (raiseAt C lam m (b : LusztigAlgebraB C))

variable {C lam} in
theorem mem_raiseKer {m : Fin l} {n : ℕ}
    {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)} :
    w ∈ raiseKer C lam m n ↔ ∀ ν : I →₀ ℕ, n ≤ ν.degree →
      ∀ b ∈ LusztigAlgebraB.weightSpace C ν, raiseAt C lam m b w = 0 := by
  simp only [raiseKer, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

/-- No vector other than `0` is killed by all `b⁺`: the unit of `f` acts as the identity. -/
theorem raiseKer_zero (m : Fin l) : raiseKer C lam m 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
  have h := mem_raiseKer.1 hw 0 (Nat.zero_le _) 1 (LusztigAlgebraB.one_mem_weightSpace C)
  rwa [raiseAt_one, Module.End.one_apply] at h

/-- Every vector is killed by `b⁺` on the factor `m` for all `b` of large degree. -/
theorem exists_mem_raiseKer (m : Fin l)
    (w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    ∃ n : ℕ, w ∈ raiseKer C lam m n := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have hfin := finite_setOf_raiseHom_ne_zero C (lam m) (x m)
    refine ⟨hfin.toFinset.sup (fun ν => ν.degree) + 1, ?_⟩
    refine Submodule.smul_mem _ c (mem_raiseKer.2 fun ν hν b hb => ?_)
    have hzero : raiseHom C (lam m) b (x m) = 0 := by
      by_contra hne
      have hmem : ν ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨b, hb, hne⟩
      have hle := Finset.le_sup (f := fun ν : I →₀ ℕ => ν.degree) hmem
      have hle' : ν.degree ≤ hfin.toFinset.sup (fun ν => ν.degree) := hle
      omega
    rw [raiseAt_tprod, hzero, (PiTensorProduct.tprod (RatFunc ℚ)).map_update_zero]
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨max n n', Submodule.add_mem _ ?_ ?_⟩
    · exact mem_raiseKer.2 fun ν hν b hb =>
        mem_raiseKer.1 hn ν (le_trans (le_max_left n n') hν) b hb
    · exact mem_raiseKer.2 fun ν hν b hb =>
        mem_raiseKer.1 hn' ν (le_trans (le_max_right n n') hν) b hb

/-- The operator `a⁻ b⁺` with `a`, `b` of weight `ν ≠ 0` maps the vectors killed in degrees at
least `n + 1` to vectors killed in degrees at least `n`. -/
theorem lowerRaise_mem_raiseKer (m : Fin l) {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (s : LusztigAlgebraB.weightSpace C ν ⊗[RatFunc ℚ] LusztigAlgebraB.weightSpace C ν) {n : ℕ}
    {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hw : w ∈ raiseKer C lam m (n + 1)) :
    lowerRaise C lam m (TensorProduct.map (LusztigAlgebraB.weightSpace C ν).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype s) w ∈ raiseKer C lam m n := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | tmul a b =>
    rw [TensorProduct.map_tmul, lowerRaise_tmul, Submodule.subtype_apply, Submodule.subtype_apply,
      Module.End.mul_apply]
    refine mem_raiseKer.2 fun ν' hν' b' hb' => ?_
    have hc := LinearMap.congr_fun
      (lowerUpTo_commute C lam m (a : LusztigAlgebraB C) m le_rfl (raiseHom C (lam m) b')).eq
      (raiseAt C lam m (b : LusztigAlgebraB C) w)
    have hraise : raiseAt C lam m b' = factorEnd C lam m (raiseHom C (lam m) b') := rfl
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hraise] at hc
    have hdeg : n + 1 ≤ (ν' + ν).degree := by
      have h0 : ν.degree ≠ 0 := fun h => hν ((Finsupp.degree_eq_zero_iff ν).1 h)
      rw [map_add]
      omega
    have hzero := mem_raiseKer.1 hw (ν' + ν) hdeg _
      (LusztigAlgebraB.mul_mem_weightSpace C hb' b.2)
    rw [raiseAt_mul, Module.End.mul_apply] at hzero
    rw [← hc, hzero, map_zero]
  | add s t hs ht =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hs ht

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν ≠ 0` maps the vectors killed in degrees at least
`n + 1` to vectors killed in degrees at least `n`. -/
theorem canonicalAction_mem_raiseKer (m : Fin l) {ν : I →₀ ℕ} (hν : ν ≠ 0) {n : ℕ}
    {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hw : w ∈ raiseKer C lam m (n + 1)) : canonicalAction C lam m ν w ∈ raiseKer C lam m n := by
  obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  rw [canonicalAction_eq_lowerRaise, ← hs]
  exact lowerRaise_mem_raiseKer C lam m hν s hw

/-- With `c_0 = 1`, the operator `1 - ∑_ν c_ν ∑ b⁻ (b*)⁺` maps the vectors killed in degrees at
least `n + 1` to vectors killed in degrees at least `n`. -/
theorem one_sub_canonicalSum_mem_raiseKer (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (h0 : c 0 = 1)
    {n : ℕ} {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hw : w ∈ raiseKer C lam m (n + 1)) :
    (1 - canonicalSum C lam m c) w ∈ raiseKer C lam m n := by
  classical
  have hfin := finite_support_canonicalAction C lam m w
  have hsum := canonicalSum_apply_eq_sum C lam m c w (insert 0 (hfin.toFinset.erase 0))
    (fun ν hν => by
      by_contra hne
      refine hν (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hν ?_, ?_⟩))
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact hfin.mem_toFinset.2 hne)
  rw [Finset.sum_insert (Finset.notMem_erase 0 _), h0, one_smul, canonicalAction_zero,
    Module.End.one_apply] at hsum
  rw [LinearMap.sub_apply, Module.End.one_apply, hsum, sub_add_cancel_left]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_)
  exact canonicalAction_mem_raiseKer C lam m (Finset.mem_erase.1 hν).1 hw

/-- With `c_0 = 1`, the `n`-th power of `1 - ∑_ν c_ν ∑ b⁻ (b*)⁺` kills the vectors killed in
degrees at least `n`. -/
theorem one_sub_canonicalSum_pow_apply_eq_zero (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (h0 : c 0 = 1) {n : ℕ} {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hw : w ∈ raiseKer C lam m n) : ((1 - canonicalSum C lam m c) ^ n) w = 0 := by
  induction n generalizing w with
  | zero =>
    rw [raiseKer_zero, Submodule.mem_bot] at hw
    rw [hw, map_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (one_sub_canonicalSum_mem_raiseKer C lam m c h0 hw)

/-- With `c_0 = 1`, the operator `∑_ν c_ν ∑ b⁻ (b*)⁺` between the first factors and the factor
`m` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is invertible. -/
theorem isUnit_canonicalSum (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (h0 : c 0 = 1) :
    IsUnit (canonicalSum C lam m c) := by
  refine Module.End.isUnit_of_forall_exists_one_sub_pow_apply_eq_zero _ fun w => ?_
  obtain ⟨n, hn⟩ := exists_mem_raiseKer C lam m w
  exact ⟨n, one_sub_canonicalSum_pow_apply_eq_zero C lam m c h0 hn⟩

end IntegrableModule.RootForm

end QuantumGroup
