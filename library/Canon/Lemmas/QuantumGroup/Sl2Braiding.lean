import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The braiding of the two-dimensional module of quantum `sl₂` with itself

Let `s` be a unit of a field `k` which is not a root of unity and `q = s ^ 2`. The quantum group
of the Cartan datum of `sl₂` at the parameter `q` has the module `V` with basis `e₀`, `e₁`,
`K e₀ = q e₀`, `K e₁ = q⁻¹ e₁`, `E e₁ = e₀`, `F e₀ = e₁`. This file gives the braiding of `V`
with itself in the basis `e_i ⊗ e_j` and proves that it commutes with the action of the quantum
group on `V ⊗ V` through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`,
`Δ K = K ⊗ K`, that it is determined by the action of `F` and its values on `e₀ ⊗ e₀` and
`e₀ ⊗ e₁`, and that it sends `v ⊗ w` to `s ^ (x y) • w ⊗ v` for `v` a highest weight vector of
weight `x` and `w` a vector of weight `y`.

## Main definitions

* `QuantumGroup.Sl2Braiding.datum`: the Cartan datum of `sl₂`.
* `QuantumGroup.Sl2Braiding.V`, `QuantumGroup.Sl2Braiding.e`: the two-dimensional module and its
  basis vectors.
* `QuantumGroup.Sl2Braiding.braid`: the braiding of `V` with itself.
-/

namespace QuantumGroup

namespace Sl2Braiding

open scoped TensorProduct

open Sl2Weyl

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The Cartan datum of `sl₂`: one index, Cartan matrix `(2)`, symmetrizer `1`. -/
abbrev datum : CartanDatum Unit := CartanDatum.rankOne 1 Nat.one_pos

/-- The determinant of the Cartan matrix of `sl₂` is `2`. -/
theorem index_datum : datum.index = 2 := by
  rw [CartanDatum.index, Matrix.det_unique]
  rfl

/-- For the Cartan datum of `sl₂` the scaled form on weights is the product. -/
theorem scaledWeightForm_datum (x y : Unit → ℤ) : datum.scaledWeightForm x y = x () * y () := by
  rw [CartanDatum.scaledWeightForm, Matrix.adjugate_subsingleton]
  simp [dotProduct, Matrix.mulVec, CartanDatum.rankOne]

/-- The weight with coordinate `x` takes the value `x m` on `m α`. -/
theorem weight_datum (x : Unit → ℤ) (μ : Unit →₀ ℤ) : datum.weight x μ = x () * μ () := by
  simp [CartanDatum.weight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype, CartanDatum.rankOne]
  ring

/-- Powers of `q = s ^ D` are powers of `s`, with `D = 2`. -/
theorem zpow_index (m : ℤ) : (s ^ datum.index) ^ m = s ^ (2 * m) := by
  rw [index_datum, ← zpow_mul]

include hs in
/-- The parameter `q = s ^ D` is not a root of unity. -/
theorem sq_pow_ne_one (m : ℕ) (hm : m ≠ 0) : (s ^ datum.index) ^ m ≠ 1 := by
  rw [index_datum]
  intro h
  refine hs (2 * m) (by omega) ?_
  rw [pow_mul]
  exact_mod_cast h

include hs in
/-- `q - q⁻¹ ≠ 0`. -/
theorem weyl_hv :
    (((s ^ datum.index) ^ datum.d default : kˣ) : k) -
      ((((s ^ datum.index) ^ datum.d default)⁻¹ : kˣ) : k) ≠ 0 :=
  val_pow_sub_inv_ne_zero (sq_pow_ne_one s hs) Nat.one_pos

/-- The weight with coordinate `1` takes the value `1` on the simple root. -/
theorem weyl_hwt :
    datum.weight (fun _ => 1) ((RootDatum.rootLattice datum).root default) =
      (datum.d default : ℤ) * ((1 : ℕ) : ℤ) := by
  rw [weight_datum]
  simp [RootDatum.rootLattice, CartanDatum.rankOne]

/-- The two-dimensional module of quantum `sl₂` at `q = s ^ 2`. -/
abbrev V : Type _ :=
  WeylModule (s ^ datum.index) (RootDatum.rootLattice datum) (datum.weight fun _ => 1) 1
    (weyl_hv s hs) weyl_hwt

/-- The basis vectors `e₀` (of highest weight) and `e₁` of the two-dimensional module. -/
noncomputable def e (j : Fin 2) : V s hs :=
  basisVec (s ^ datum.index) (RootDatum.rootLattice datum) (datum.weight fun _ => 1) 1
    (weyl_hv s hs) weyl_hwt j

variable {s hs}

/-- `K_μ e₀ = q ^ m e₀` for `μ = m α`. -/
theorem K_smul_e_zero (μ : Unit →₀ ℤ) :
    Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ • e s hs 0 =
      ((s ^ (2 * μ ()) : kˣ) : k) • e s hs 0 := by
  rw [e, K_smul_basisVec, weight_datum, zpow_index]
  congr 3
  simp

/-- `K_μ e₁ = q ^ (-m) e₁` for `μ = m α`. -/
theorem K_smul_e_one (μ : Unit →₀ ℤ) :
    Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ • e s hs 1 =
      ((s ^ (-(2 * μ ())) : kˣ) : k) • e s hs 1 := by
  rw [e, K_smul_basisVec, weight_datum, show (default : Unit) = () from rfl,
    LatticeDatum.rootLattice_rankOne_pairing, zpow_index]
  congr 3
  simp
  ring

/-- `E e₀ = 0`. -/
theorem E_smul_e_zero :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 0 = 0 :=
  E_smul_basisVec_zero ()

/-- `E e₁ = e₀`. -/
theorem E_smul_e_one :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 1 = e s hs 0 := by
  have h := E_smul_basisVec_succ (q := s ^ datum.index) (R := RootDatum.rootLattice datum)
    (wt := datum.weight fun _ => 1) (n := 1) (hv := weyl_hv s hs) (hwt := weyl_hwt) () 0
    (by norm_num)
  rw [show ((1 - 0 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul] at h
  exact h

/-- `F e₀ = e₁`. -/
theorem F_smul_e_zero :
    Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 0 = e s hs 1 := by
  have h := F_smul_basisVec (q := s ^ datum.index) (R := RootDatum.rootLattice datum)
    (wt := datum.weight fun _ => 1) (n := 1) (hv := weyl_hv s hs) (hwt := weyl_hwt) () 0
    (by norm_num)
  rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul] at h
  exact h

/-- `F e₁ = 0`. -/
theorem F_smul_e_one :
    Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 1 = 0 :=
  F_smul_basisVec_last ()

variable (s hs)

/-- The basis `e₀`, `e₁` of the two-dimensional module. -/
noncomputable def basis : Module.Basis (Fin 2) k (V s hs) :=
  (Pi.basisFun k (Fin 2)).map (RepModule.of _)

/-- The vectors of the basis are `e₀` and `e₁`. -/
theorem basis_apply (j : Fin 2) : basis s hs j = e s hs j := by
  simp [basis, e, basisVec]

/-- The braiding of the two-dimensional module of quantum `sl₂` with itself, in the basis
`e_i ⊗ e_j`, for `q = s ^ 2`:
`e₀ ⊗ e₀ ↦ s e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ s⁻¹ e₁ ⊗ e₀`,
`e₁ ⊗ e₀ ↦ s⁻¹ (e₀ ⊗ e₁ + (q - q⁻¹) e₁ ⊗ e₀)`, `e₁ ⊗ e₁ ↦ s e₁ ⊗ e₁`. -/
noncomputable def braid : V s hs ⊗[k] V s hs →ₗ[k] V s hs ⊗[k] V s hs :=
  ((basis s hs).tensorProduct (basis s hs)).constr k fun p =>
    ![![(s : k) • e s hs 0 ⊗ₜ[k] e s hs 0, ((s⁻¹ : kˣ) : k) • e s hs 1 ⊗ₜ[k] e s hs 0],
      ![((s⁻¹ : kˣ) : k) • (e s hs 0 ⊗ₜ[k] e s hs 1 +
          (((s ^ 2 : kˣ) : k) - ((s ^ 2)⁻¹ : kˣ)) • e s hs 1 ⊗ₜ[k] e s hs 0),
        (s : k) • e s hs 1 ⊗ₜ[k] e s hs 1]] p.1 p.2

/-- The values of the braiding on the tensors `e_i ⊗ e_j`. -/
theorem braid_tmul (i j : Fin 2) :
    braid s hs (e s hs i ⊗ₜ[k] e s hs j) =
      ![![(s : k) • e s hs 0 ⊗ₜ[k] e s hs 0, ((s⁻¹ : kˣ) : k) • e s hs 1 ⊗ₜ[k] e s hs 0],
      ![((s⁻¹ : kˣ) : k) • (e s hs 0 ⊗ₜ[k] e s hs 1 +
          (((s ^ 2 : kˣ) : k) - ((s ^ 2)⁻¹ : kˣ)) • e s hs 1 ⊗ₜ[k] e s hs 0),
        (s : k) • e s hs 1 ⊗ₜ[k] e s hs 1]] i j := by
  rw [← basis_apply, ← basis_apply, ← Module.Basis.tensorProduct_apply, braid,
    Module.Basis.constr_basis]

/-- `e₀ ⊗ e₀ ↦ s e₀ ⊗ e₀`. -/
theorem braid_zero_zero :
    braid s hs (e s hs 0 ⊗ₜ[k] e s hs 0) = (s : k) • e s hs 0 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 0 0

/-- `e₀ ⊗ e₁ ↦ s⁻¹ e₁ ⊗ e₀`. -/
theorem braid_zero_one :
    braid s hs (e s hs 0 ⊗ₜ[k] e s hs 1) = ((s⁻¹ : kˣ) : k) • e s hs 1 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 0 1

/-- `e₁ ⊗ e₀ ↦ s⁻¹ (e₀ ⊗ e₁ + (q - q⁻¹) e₁ ⊗ e₀)`. -/
theorem braid_one_zero :
    braid s hs (e s hs 1 ⊗ₜ[k] e s hs 0) =
      ((s⁻¹ : kˣ) : k) • (e s hs 0 ⊗ₜ[k] e s hs 1 +
        (((s ^ 2 : kˣ) : k) - ((s ^ 2)⁻¹ : kˣ)) • e s hs 1 ⊗ₜ[k] e s hs 0) :=
  braid_tmul s hs 1 0

/-- `e₁ ⊗ e₁ ↦ s e₁ ⊗ e₁`. -/
theorem braid_one_one :
    braid s hs (e s hs 1 ⊗ₜ[k] e s hs 1) = (s : k) • e s hs 1 ⊗ₜ[k] e s hs 1 :=
  braid_tmul s hs 1 1

/-- Two linear maps on the tensor square of the two-dimensional module are equal when they agree
on the four tensors `e_i ⊗ e_j`. -/
theorem ext_tmul {M : Type*} [AddCommGroup M] [Module k M]
    {f g : V s hs ⊗[k] V s hs →ₗ[k] M}
    (h : ∀ i j : Fin 2, f (e s hs i ⊗ₜ[k] e s hs j) = g (e s hs i ⊗ₜ[k] e s hs j)) : f = g := by
  refine ((basis s hs).tensorProduct (basis s hs)).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply, basis_apply, basis_apply]
  exact h _ _

/-- A scalar of the field moves out of the first tensor factor. -/
theorem smul_tmul_left {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (c : k) (v : M) (w : N) : (c • v) ⊗ₜ[k] w = c • v ⊗ₜ[k] w :=
  (TensorProduct.smul_tmul' c v w).symm

/-- The braiding commutes with the action of `E` through `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem braid_comp_E :
    braid s hs ∘ₗ
        (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) ()))
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) (Finsupp.single () 1))) +
          TensorProduct.map LinearMap.id
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) ()))) =
      (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) ()))
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) (Finsupp.single () 1))) +
          TensorProduct.map LinearMap.id
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) ()))) ∘ₗ braid s hs := by
  refine ext_tmul s hs ?_
  simp only [Fin.forall_fin_two, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, LinearMap.id_apply, braid_zero_zero, braid_zero_one, braid_one_zero,
    braid_one_one, K_smul_e_zero, K_smul_e_one, E_smul_e_zero, E_smul_e_one,
    map_add, map_smul, TensorProduct.tmul_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    TensorProduct.map_tmul, smul_zero, add_zero, zero_add, map_zero, Finsupp.single_eq_same,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, true_and,
    mul_one]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> ring

/-- The braiding commutes with the action of `F` through `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem braid_comp_F :
    braid s hs ∘ₗ
        (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ())) LinearMap.id +
          TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) (-Finsupp.single () 1)))
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ()))) =
      (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ())) LinearMap.id +
          TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) (-Finsupp.single () 1)))
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ()))) ∘ₗ braid s hs := by
  refine ext_tmul s hs ?_
  simp only [Fin.forall_fin_two, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, LinearMap.id_apply, braid_zero_zero, braid_zero_one, braid_one_zero,
    braid_one_one, K_smul_e_zero, K_smul_e_one, F_smul_e_zero, F_smul_e_one,
    map_add, map_smul, smul_tmul_left, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    TensorProduct.map_tmul, smul_zero, add_zero, zero_add, map_zero, Finsupp.single_eq_same,
    Finsupp.coe_neg, Pi.neg_apply,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    mul_one, mul_neg, neg_neg]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ⟨⟨?_, ?_⟩, ?_, trivial⟩ <;> match_scalars <;> field_simp <;> ring

/-- The braiding commutes with the action of `K_μ` through `Δ K_μ = K_μ ⊗ K_μ`. -/
theorem braid_comp_K (μ : Unit →₀ ℤ) :
    braid s hs ∘ₗ
        TensorProduct.map
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ))
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ)) =
      TensorProduct.map
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ))
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ)) ∘ₗ braid s hs := by
  refine ext_tmul s hs ?_
  simp only [Fin.forall_fin_two, LinearMap.comp_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, braid_zero_zero, braid_zero_one, braid_one_zero,
    braid_one_one, K_smul_e_zero, K_smul_e_one,
    map_add, map_smul, TensorProduct.tmul_smul, smul_tmul_left]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> match_scalars <;> ring

/-- A linear map on the tensor square that commutes with the action of `F` and has the values
of the braiding on `e₀ ⊗ e₀` and `e₀ ⊗ e₁` is the braiding. -/
theorem eq_braid (c : V s hs ⊗[k] V s hs →ₗ[k] V s hs ⊗[k] V s hs)
    (hF : c ∘ₗ
        (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ())) LinearMap.id +
          TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) (-Finsupp.single () 1)))
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ()))) =
      (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ())) LinearMap.id +
          TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) (-Finsupp.single () 1)))
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) ()))) ∘ₗ c)
    (h00 : c (e s hs 0 ⊗ₜ[k] e s hs 0) = (s : k) • e s hs 0 ⊗ₜ[k] e s hs 0)
    (h01 : c (e s hs 0 ⊗ₜ[k] e s hs 1) = ((s⁻¹ : kˣ) : k) • e s hs 1 ⊗ₜ[k] e s hs 0) :
    c = braid s hs := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have h1 := LinearMap.congr_fun hF (e s hs 0 ⊗ₜ[k] e s hs 0)
  have h2 := LinearMap.congr_fun hF (e s hs 0 ⊗ₜ[k] e s hs 1)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, LinearMap.id_apply, K_smul_e_zero, K_smul_e_one, F_smul_e_zero,
    F_smul_e_one, map_add, map_smul, smul_tmul_left, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, zero_add, Finsupp.single_eq_same,
    Finsupp.coe_neg, Pi.neg_apply, h00, h01, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val, mul_one, mul_neg, neg_neg] at h1 h2
  refine ext_tmul s hs ?_
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h00, braid_zero_zero]
  · rw [h01, braid_zero_one]
  · rw [eq_sub_of_add_eq h1, braid_one_zero]
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    match_scalars <;> field_simp
  · rw [h2, braid_one_one]
    match_scalars
    field_simp

/-- Every vector of the two-dimensional module is a combination of `e₀` and `e₁`. -/
theorem exists_eq_smul_add (v : V s hs) : ∃ a b : k, v = a • e s hs 0 + b • e s hs 1 := by
  refine ⟨(basis s hs).repr v 0, (basis s hs).repr v 1, ?_⟩
  have h := (basis s hs).sum_repr v
  rw [Fin.sum_univ_two, basis_apply, basis_apply] at h
  exact h.symm

/-- The vectors `e₀` and `e₁` are linearly independent. -/
theorem smul_add_eq_zero {a b : k} (h : a • e s hs 0 + b • e s hs 1 = 0) : a = 0 ∧ b = 0 := by
  have hli := (basis s hs).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h' : ∑ i, ![a, b] i • basis s hs i = 0 := by
    rw [Fin.sum_univ_two, basis_apply, basis_apply]
    exact h
  exact ⟨hli ![a, b] h' 0, hli ![a, b] h' 1⟩

/-- The tensors `e_i ⊗ e_j` are not zero. -/
theorem e_tmul_e_ne_zero (i j : Fin 2) : e s hs i ⊗ₜ[k] e s hs j ≠ 0 := by
  rw [← basis_apply, ← basis_apply, ← Module.Basis.tensorProduct_apply]
  exact Module.Basis.ne_zero _ _

/-- A vector is killed by `E` exactly when it is a multiple of `e₀`. -/
theorem E_smul_eq_zero_iff (a b : k) :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () •
      (a • e s hs 0 + b • e s hs 1) = 0 ↔ b = 0 := by
  rw [smul_add, smul_algebra_smul_comm, smul_algebra_smul_comm, E_smul_e_zero, E_smul_e_one,
    smul_zero, zero_add]
  constructor
  · intro h
    have h' : b • e s hs 0 + (0 : k) • e s hs 1 = 0 := by rw [zero_smul, add_zero, h]
    exact (smul_add_eq_zero s hs h').1
  · rintro rfl
    rw [zero_smul]

include hs in
/-- Different integer powers of `s` are different. -/
theorem zpow_injective {a b : ℤ} (h : ((s ^ a : kˣ) : k) = ((s ^ b : kˣ) : k)) : a = b :=
  val_zpow_injective hs h

/-- The vector `a e₀ + b e₁` has the weight with coordinate `y` exactly when `a = 0` or `y = 1`,
and `b = 0` or `y = -1`. -/
theorem mem_weightSpace_iff (y : Unit → ℤ) (a b : k) :
    a • e s hs 0 + b • e s hs 1 ∈
        weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs) (datum.weight y) ↔
      (a = 0 ∨ y () = 1) ∧ (b = 0 ∨ y () = -1) := by
  have key : ∀ μ : Unit →₀ ℤ,
      Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ • (a • e s hs 0 + b • e s hs 1) =
          (((s ^ datum.index) ^ datum.weight y μ : kˣ) : k) • (a • e s hs 0 + b • e s hs 1) ↔
        a * (((s ^ (2 * μ ()) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k)) = 0 ∧
          b * (((s ^ (-(2 * μ ())) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k)) = 0 := by
    intro μ
    rw [smul_add, smul_algebra_smul_comm, smul_algebra_smul_comm, K_smul_e_zero, K_smul_e_one,
      zpow_index, weight_datum, ← sub_eq_zero]
    constructor
    · intro h
      refine smul_add_eq_zero s hs ?_
      rw [← h]
      module
    · rintro ⟨h1, h2⟩
      have h3 : a • ((s ^ (2 * μ ()) : kˣ) : k) • e s hs 0 +
          b • ((s ^ (-(2 * μ ())) : kˣ) : k) • e s hs 1 -
          ((s ^ (2 * (y () * μ ())) : kˣ) : k) • (a • e s hs 0 + b • e s hs 1) =
          (a * (((s ^ (2 * μ ()) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k))) • e s hs 0 +
          (b * (((s ^ (-(2 * μ ())) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k))) •
            e s hs 1 := by
        module
      rw [h3, h1, h2, zero_smul, zero_smul, add_zero]
  constructor
  · intro h
    have h1 := (key (Finsupp.single () 1)).1 (h (Finsupp.single () 1))
    simp only [Finsupp.single_eq_same, mul_one, mul_eq_zero, sub_eq_zero] at h1
    refine ⟨h1.1.imp id fun h2 => ?_, h1.2.imp id fun h2 => ?_⟩
    · have := zpow_injective s hs h2
      omega
    · have := zpow_injective s hs h2
      omega
  · rintro ⟨h1, h2⟩ μ
    rw [key]
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | h1
      · rw [zero_mul]
      · rw [h1, one_mul, sub_self, mul_zero]
    · rcases h2 with rfl | h2
      · rw [zero_mul]
      · rw [h2, neg_one_mul, mul_neg, sub_self, mul_zero]

/-- The vector `e₀` has the weight with coordinate `1`. -/
theorem e_zero_mem_weightSpace :
    e s hs 0 ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight fun _ => 1) := by
  have h := (mem_weightSpace_iff s hs (fun _ => 1) 1 0).2 ⟨Or.inr rfl, Or.inl rfl⟩
  rwa [one_smul, zero_smul, add_zero] at h

/-- The vector `e₁` has the weight with coordinate `-1`. -/
theorem e_one_mem_weightSpace :
    e s hs 1 ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight fun _ => -1) := by
  have h := (mem_weightSpace_iff s hs (fun _ => -1) 0 1).2 ⟨Or.inl rfl, Or.inr rfl⟩
  rwa [one_smul, zero_smul, zero_add] at h

/-- The braiding sends `v ⊗ w` to `s ^ (x y) • w ⊗ v` when `v` is a vector of weight `x` killed
by `E` and `w` is a vector of weight `y`. -/
theorem braid_highest (x y : Unit → ℤ) (v w : V s hs)
    (hv : v ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight x))
    (hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • v = 0)
    (hw : w ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight y)) :
    braid s hs (v ⊗ₜ[k] w) = ((s ^ (x () * y ()) : kˣ) : k) • w ⊗ₜ[k] v := by
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_add s hs v
  obtain ⟨c, d, rfl⟩ := exists_eq_smul_add s hs w
  rw [E_smul_eq_zero_iff] at hE
  subst hE
  rw [mem_weightSpace_iff] at hv hw
  rw [zero_smul, add_zero]
  rcases hv.1 with rfl | hx
  · rw [zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  · rcases hw.1 with rfl | hy
    · rcases hw.2 with rfl | hy'
      · rw [zero_smul, zero_smul, add_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
          map_zero, smul_zero]
      · rw [hx, hy', zero_smul, zero_add, TensorProduct.tmul_smul, smul_tmul_left,
          TensorProduct.tmul_smul, smul_tmul_left, map_smul, map_smul, braid_zero_one]
        simp only [mul_neg, mul_one, zpow_neg, zpow_one]
        module
    · have hd : d = 0 := hw.2.resolve_right (by omega)
      subst hd
      rw [hx, hy, zero_smul, add_zero, TensorProduct.tmul_smul, smul_tmul_left,
        TensorProduct.tmul_smul, smul_tmul_left, map_smul, map_smul, braid_zero_zero]
      simp only [mul_one, zpow_one]
      module

end Sl2Braiding

end QuantumGroup
