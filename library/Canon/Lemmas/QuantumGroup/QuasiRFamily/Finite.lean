/-
Only finitely many components of the quasi-R-matrix act on a tensor product of modules.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Restricted
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# The action of the components of the quasi-R-matrix on a tensor product

The component `Θ_ν` of the quasi-R-matrix at a unit `ζ` is a sum of tensors `x ⊗ y` of images
of elements of the integral form, with `y` in the piece `U⁺_ν` of the positive part.  Such a
`y` raises the weights of a module by `ν`, so it acts by zero on a module with finitely many
weights unless `ν` is the difference of two of them.

* `RestrictedUq.kBinomial_mul_ofLusztigForm`: a commutation relation `K_l x = q_l ^ a • x K_l`
  in the integral form gives `[K_l; c choose t] x = x [K_l; c + a choose t]` at `ζ`.
* `RestrictedUq.ofLusztigForm_apply_mem_weightSpace`: an element of the integral form in the
  piece `U⁺_ν` sends vectors of weight `x` to vectors of weight `x + ν`.
* `RestrictedUq.IsQuasiRMatrix.map_eq_zero`: over a field, `Θ_ν` acts by zero on `V ⊗ W`, `W`
  of type 1, unless `ν` is the difference of two weights of `W`.
* `RestrictedUq.IsQuasiRMatrix.finite_setOf_map_ne_zero`: in finite type, over a field, all but
  finitely many components of the quasi-R-matrix act by zero on `V ⊗ W`, for any module `V` and
  any finite-dimensional module `W` of type 1.
-/

namespace QuantumGroup

namespace RestrictedUq

open scoped TensorProduct

section Transfer

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A commutation relation `K_l x = q_l ^ a • x K_l` in the integral form, `q_l = X ^ d_l`,
gives `[K_l; c choose t] x = x [K_l; c + a choose t]` in the restricted quantum group at `ζ`. -/
theorem kBinomial_mul_ofLusztigForm (l : I) {x : Uq.lusztigForm ℤ ℚ R} {a : ℤ}
    (h : Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l) * x.1 =
      ((genericParameter ℚ ^ C.d l : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ a •
        (x.1 * Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))) (c : ℤ) (t : ℕ) :
    kBinomial R B ζ l c t * ofLusztigForm R B ζ x =
      ofLusztigForm R B ζ x * kBinomial R B ζ l (c + a) t := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d l) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos l).ne'
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d l)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root l)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ l hv c s⟩
  have key : β c t * x = x * β (c + a) t :=
    Subtype.ext (KBinomial.kBinom_mul_of_mul_eq (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _) h c t)
  have h2 := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h2
  exact h2

end Transfer

section Weight

variable {I : Type*} [Fintype I] {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- The exponent of the commutation of `K_l` with the piece `U⁺_ν`: `(α_l, ν) = d_l ⟨ν, α_l^∨⟩`,
where `⟨ν, α_l^∨⟩` is the `l`-th coordinate of the weight of `ν`. -/
theorem sum_mul_pairing_root (ν : I →₀ ℤ) (l : I) :
    (ν.sum fun j n => n * (RootDatum.rootLattice C).pairing j
      ((RootDatum.rootLattice C).root l)) = (C.d l : ℤ) * C.toWeight ν l := by
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), CartanDatum.toWeight_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LatticeDatum.pairing_root]
  ring

/-- An element of the integral form that lies in the piece `U⁺_ν` of the positive part sends
the vectors of weight `x` of a module of the restricted quantum group to vectors of weight
`x + ν`. -/
theorem ofLusztigForm_apply_mem_weightSpace {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x)
    {ν : I →₀ ℤ} {y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (hy : y.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ν) :
    ρ (ofLusztigForm (RootDatum.rootLattice C) B ζ y) v ∈
      weightSpace ρ (x + C.toWeight ν) := by
  intro l
  have hK := Uq.K_mul_of_mem_monomialSpan_E ((RootDatum.rootLattice C).root l) hy
  rw [sum_mul_pairing_root] at hK
  refine ⟨?_, fun t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_ofLusztigForm _ B ζ _ hK, map_smul,
      LinearMap.smul_apply, map_mul, Module.End.mul_apply, (hv l).1, map_smul, smul_smul]
    congr 1
    rw [← Units.val_mul]
    congr 1
    rw [Pi.add_apply, zpow_add, zpow_mul, zpow_natCast, mul_comm]
  · have hK' : Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          ((RootDatum.rootLattice C).root l) * y.1 =
        ((genericParameter ℚ ^ C.d l : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (C.toWeight ν l) •
          (y.1 * Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root l)) := by
      rw [hK, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]
    rw [← Module.End.mul_apply, ← map_mul, kBinomial_mul_ofLusztigForm _ B ζ l hK', map_mul,
      Module.End.mul_apply, kBinomial_apply_of_mem_weightSpace hv, map_smul]
    congr 2
    rw [Pi.add_apply]
    ring

end Weight

section Finite

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    RestrictedUq (RootDatum.rootLattice C) k ζ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An element of the integral form that lies in the piece `U⁺_ν` acts by zero on a module of
type 1 over a field unless `ν` is the difference of two weights of the module. -/
theorem ofLusztigForm_eq_zero_of_forall_weightSpace_eq_bot
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W} (hρ : IsTypeOne ρ)
    {ν : I →₀ ℤ} {y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (hy : y.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ν)
    (h : ∀ x, weightSpace ρ x ≠ ⊥ → weightSpace ρ (x + C.toWeight ν) = ⊥) :
    ρ (ofLusztigForm (RootDatum.rootLattice C) k ζ y) = 0 := by
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ ⨆ x : I → ℤ, weightSpace ρ x := by
    rw [show ⨆ x : I → ℤ, weightSpace ρ x = ⊤ from hρ]
    exact Submodule.mem_top
  rw [LinearMap.zero_apply]
  refine Submodule.iSup_induction (motive := fun w =>
    ρ (ofLusztigForm (RootDatum.rootLattice C) k ζ y) w = 0) _ hw (fun x v hv => ?_)
    (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  by_cases hx : weightSpace ρ x = ⊥
  · rw [hx, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  · have h1 := ofLusztigForm_apply_mem_weightSpace hv hy
    rw [h x hx, Submodule.mem_bot] at h1
    exact h1

/-- A component `Θ_ν` of the quasi-R-matrix at a unit `ζ` of a field acts by zero on `V ⊗ W`,
for any module `V` and any module `W` of type 1, unless `ν` is the difference of two weights of
`W`. -/
theorem IsQuasiRMatrix.map_eq_zero (h : IsQuasiRMatrix C k ζ Θ)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W} (hρ : IsTypeOne ρ)
    {ν : I →₀ ℤ} (hν : ∀ x, weightSpace ρ x ≠ ⊥ → weightSpace ρ (x + C.toWeight ν) = ⊥) :
    Algebra.TensorProduct.map σ ρ (Θ ν) = 0 := by
  obtain ⟨Θ₀, ⟨-, hΘ⟩, -⟩ := h
  obtain ⟨d, hd, n, x, y, hxy, -, h2⟩ := hΘ ν
  change specializationHom k ζ d • _ = ∑ s, ofLusztigForm (RootDatum.rootLattice C) k ζ (x s) ⊗ₜ[k]
    ofLusztigForm (RootDatum.rootLattice C) k ζ (y s) at h2
  refine (hd.smul_eq_zero (x := Algebra.TensorProduct.map σ ρ (Θ ν))).1
    ((map_smul _ _ _).symm.trans ((congrArg _ h2).trans ?_))
  rw [map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Algebra.TensorProduct.map_tmul,
    ofLusztigForm_eq_zero_of_forall_weightSpace_eq_bot hρ (hxy s).2.2.2 hν,
    TensorProduct.tmul_zero]

/-- **Only finitely many components of the quasi-R-matrix act on a tensor product.**  For a
Cartan datum of finite type and a quasi-R-matrix `Θ` at a unit `ζ` of a field, let `V` be any
module of the restricted quantum group at `ζ` and `W` a finite-dimensional module of type 1.
Then all but finitely many components `Θ_ν` act by zero on `V ⊗ W`. -/
theorem IsQuasiRMatrix.finite_setOf_map_ne_zero (h : IsQuasiRMatrix C k ζ Θ)
    (hC : C.IsFiniteType)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W) [Module.Finite k W]
    (hρ : IsTypeOne ρ) :
    {ν : I →₀ ℤ | Algebra.TensorProduct.map σ ρ (Θ ν) ≠ 0}.Finite := by
  have hS := finite_setOf_weightSpace_ne_bot ρ
  have hinj : Function.Injective fun ν : I →₀ ℤ => C.toWeight ν :=
    hC.toWeight_injective.comp DFunLike.coe_injective
  have hfin : {ν : I →₀ ℤ | C.toWeight ν ∈ (fun p : (I → ℤ) × (I → ℤ) => p.2 - p.1) ''
      ({x | weightSpace ρ x ≠ ⊥} ×ˢ {x | weightSpace ρ x ≠ ⊥})}.Finite :=
    ((hS.prod hS).image _).preimage hinj.injOn
  refine hfin.subset fun ν hν => ?_
  by_contra hcon
  refine hν (h.map_eq_zero σ hρ fun x0 hx0 => ?_)
  by_contra hz
  exact hcon ⟨(x0, x0 + C.toWeight ν), ⟨hx0, hz⟩, by simp⟩

end Finite

end RestrictedUq

end QuantumGroup
