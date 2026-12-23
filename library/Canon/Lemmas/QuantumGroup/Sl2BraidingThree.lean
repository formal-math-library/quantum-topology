import Canon.Lemmas.QuantumGroup.Sl2Braiding

/-!
# The braiding of the three-dimensional module of quantum `sl₂` with itself

Let `s` be a unit of a field `k` which is not a root of unity, `q = s ^ 2` and `[2] = q + q⁻¹`.
The quantum group of the Cartan datum of `sl₂` at the parameter `q` has the module `V` with basis
`e₀`, `e₁`, `e₂`, `K e₀ = q² e₀`, `K e₁ = e₁`, `K e₂ = q⁻² e₂`, `E e₁ = [2] e₀`, `E e₂ = e₁`,
`F e₀ = e₁`, `F e₁ = [2] e₂`. On this module `E ^ 2` and `F ^ 2` do not vanish, so the braiding
of `V` with itself has the term `n = 2` of the series
`R = R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]! E ^ n ⊗ F ^ n` of the universal R-matrix: it
sends `e₂ ⊗ e₀` to `q⁻² e₀ ⊗ e₂ + (q - q⁻¹) e₁ ⊗ e₁ + q⁻¹ (q - q⁻¹)² [2] e₂ ⊗ e₀`.

This file gives the braiding in the basis `e_i ⊗ e_j` and proves that it commutes with the action
of the quantum group on `V ⊗ V` through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`,
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, `Δ K = K ⊗ K`, that it sends `v ⊗ w` to `s ^ (x y) • w ⊗ v` for `v` a
highest weight vector of weight `x` and `w` a vector of weight `y`, and that it satisfies the
cubic relation with the eigenvalues `q²`, `-q⁻²`, `q⁻⁴`.

## Main definitions

* `QuantumGroup.Sl2BraidingThree.V`, `QuantumGroup.Sl2BraidingThree.e`: the three-dimensional
  module and its basis vectors.
* `QuantumGroup.Sl2BraidingThree.braid`: the braiding of `V` with itself.
-/

namespace QuantumGroup

namespace Sl2BraidingThree

open scoped TensorProduct

open Sl2Weyl Sl2Braiding

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The weight with coordinate `2` takes the value `2` on the simple root. -/
theorem weyl_hwt :
    datum.weight (fun _ => 2) ((RootDatum.rootLattice datum).root default) =
      (datum.d default : ℤ) * ((2 : ℕ) : ℤ) := by
  rw [weight_datum]
  simp [RootDatum.rootLattice, CartanDatum.rankOne]

/-- The three-dimensional module of quantum `sl₂` at `q = s ^ 2`. -/
abbrev V : Type _ :=
  WeylModule (s ^ datum.index) (RootDatum.rootLattice datum) (datum.weight fun _ => 2) 2
    (weyl_hv s hs) weyl_hwt

/-- The basis vectors `e₀` (of highest weight), `e₁` and `e₂` of the three-dimensional module. -/
noncomputable def e (j : Fin 3) : V s hs :=
  basisVec (s ^ datum.index) (RootDatum.rootLattice datum) (datum.weight fun _ => 2) 2
    (weyl_hv s hs) weyl_hwt j

variable {s hs}

/-- `K_μ e₀ = q ^ (2 m) e₀` for `μ = m α`. -/
theorem K_smul_e_zero (μ : Unit →₀ ℤ) :
    Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ • e s hs 0 =
      ((s ^ (4 * μ ()) : kˣ) : k) • e s hs 0 := by
  rw [e, K_smul_basisVec, weight_datum, zpow_index]
  congr 3
  simp
  ring

/-- `K_μ e₁ = e₁`. -/
theorem K_smul_e_one (μ : Unit →₀ ℤ) :
    Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ • e s hs 1 = e s hs 1 := by
  rw [e, K_smul_basisVec, weight_datum, show (default : Unit) = () from rfl,
    LatticeDatum.rootLattice_rankOne_pairing, zpow_index]
  have h : 2 * (2 * μ () - (((1 : Fin 3) : ℕ) : ℤ) * (2 * ((1 : ℕ) : ℤ) * μ ())) = 0 := by
    simp
  rw [h, zpow_zero, Units.val_one, one_smul]

/-- `K_μ e₂ = q ^ (-2 m) e₂` for `μ = m α`. -/
theorem K_smul_e_two (μ : Unit →₀ ℤ) :
    Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ • e s hs 2 =
      ((s ^ (-(4 * μ ())) : kˣ) : k) • e s hs 2 := by
  rw [e, K_smul_basisVec, weight_datum, show (default : Unit) = () from rfl,
    LatticeDatum.rootLattice_rankOne_pairing, zpow_index]
  congr 3
  simp
  ring

/-- The quantum integer `[2] = q + q⁻¹` at `q = s ^ 2`. -/
theorem qInt_two_datum :
    qInt ((s ^ datum.index) ^ datum.d default) 2 = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ := by
  rw [qInt_two, index_datum]
  simp [CartanDatum.rankOne]

/-- `E e₀ = 0`. -/
theorem E_smul_e_zero :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 0 = 0 :=
  E_smul_basisVec_zero ()

/-- `E e₁ = [2] e₀`. -/
theorem E_smul_e_one :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 1 =
      ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • e s hs 0 := by
  have h := E_smul_basisVec_succ (q := s ^ datum.index) (R := RootDatum.rootLattice datum)
    (wt := datum.weight fun _ => 2) (n := 2) (hv := weyl_hv s hs) (hwt := weyl_hwt) () 0
    (by norm_num)
  rw [show ((2 - 0 : ℕ) : ℤ) = 2 by norm_num, qInt_two_datum] at h
  exact h

/-- `E e₂ = e₁`. -/
theorem E_smul_e_two :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 2 = e s hs 1 := by
  have h := E_smul_basisVec_succ (q := s ^ datum.index) (R := RootDatum.rootLattice datum)
    (wt := datum.weight fun _ => 2) (n := 2) (hv := weyl_hv s hs) (hwt := weyl_hwt) () 1
    (by norm_num)
  rw [show ((2 - 1 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul] at h
  exact h

/-- `F e₀ = e₁`. -/
theorem F_smul_e_zero :
    Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 0 = e s hs 1 := by
  have h := F_smul_basisVec (q := s ^ datum.index) (R := RootDatum.rootLattice datum)
    (wt := datum.weight fun _ => 2) (n := 2) (hv := weyl_hv s hs) (hwt := weyl_hwt) () 0
    (by norm_num)
  rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul] at h
  exact h

/-- `F e₁ = [2] e₂`. -/
theorem F_smul_e_one :
    Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 1 =
      ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • e s hs 2 := by
  have h := F_smul_basisVec (q := s ^ datum.index) (R := RootDatum.rootLattice datum)
    (wt := datum.weight fun _ => 2) (n := 2) (hv := weyl_hv s hs) (hwt := weyl_hwt) () 1
    (by norm_num)
  rw [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, qInt_two_datum] at h
  exact h

/-- `F e₂ = 0`. -/
theorem F_smul_e_two :
    Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () • e s hs 2 = 0 :=
  F_smul_basisVec_last ()

variable (s hs)

/-- The basis `e₀`, `e₁`, `e₂` of the three-dimensional module. -/
noncomputable def basis : Module.Basis (Fin 3) k (V s hs) :=
  (Pi.basisFun k (Fin 3)).map (RepModule.of _)

/-- The vectors of the basis are `e₀`, `e₁` and `e₂`. -/
theorem basis_apply (j : Fin 3) : basis s hs j = e s hs j := by
  simp [basis, e, basisVec]

/-- The braiding of the three-dimensional module of quantum `sl₂` with itself, in the basis
`e_i ⊗ e_j`, for `q = s ^ 2` and `[2] = q + q⁻¹`:
`e₀ ⊗ e₀ ↦ q² e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ e₁ ⊗ e₀`, `e₀ ⊗ e₂ ↦ q⁻² e₂ ⊗ e₀`,
`e₁ ⊗ e₀ ↦ e₀ ⊗ e₁ + (q² - q⁻²) e₁ ⊗ e₀`,
`e₁ ⊗ e₁ ↦ e₁ ⊗ e₁ + [2] (1 - q⁻⁴) e₂ ⊗ e₀`, `e₁ ⊗ e₂ ↦ e₂ ⊗ e₁`,
`e₂ ⊗ e₀ ↦ q⁻² e₀ ⊗ e₂ + (q - q⁻¹) e₁ ⊗ e₁ + q⁻¹ (q - q⁻¹)² [2] e₂ ⊗ e₀`,
`e₂ ⊗ e₁ ↦ e₁ ⊗ e₂ + (q² - q⁻²) e₂ ⊗ e₁`, `e₂ ⊗ e₂ ↦ q² e₂ ⊗ e₂`. -/
noncomputable def braid : V s hs ⊗[k] V s hs →ₗ[k] V s hs ⊗[k] V s hs :=
  ((basis s hs).tensorProduct (basis s hs)).constr k fun p =>
    ![![(s : k) ^ 4 • e s hs 0 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 0,
        ((s : k) ^ 4)⁻¹ • e s hs 2 ⊗ₜ[k] e s hs 0],
      ![e s hs 0 ⊗ₜ[k] e s hs 1 + ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) * (1 - ((s : k) ^ 8)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0,
        e s hs 2 ⊗ₜ[k] e s hs 1],
      ![((s : k) ^ 4)⁻¹ • e s hs 0 ⊗ₜ[k] e s hs 2 +
          ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2 *
            ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 2 + ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹) • e s hs 2 ⊗ₜ[k] e s hs 1,
        (s : k) ^ 4 • e s hs 2 ⊗ₜ[k] e s hs 2]] p.1 p.2

/-- The values of the braiding on the tensors `e_i ⊗ e_j`. -/
theorem braid_tmul (i j : Fin 3) :
    braid s hs (e s hs i ⊗ₜ[k] e s hs j) =
    ![![(s : k) ^ 4 • e s hs 0 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 0,
        ((s : k) ^ 4)⁻¹ • e s hs 2 ⊗ₜ[k] e s hs 0],
      ![e s hs 0 ⊗ₜ[k] e s hs 1 + ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) * (1 - ((s : k) ^ 8)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0,
        e s hs 2 ⊗ₜ[k] e s hs 1],
      ![((s : k) ^ 4)⁻¹ • e s hs 0 ⊗ₜ[k] e s hs 2 +
          ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2 *
            ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 2 + ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹) • e s hs 2 ⊗ₜ[k] e s hs 1,
        (s : k) ^ 4 • e s hs 2 ⊗ₜ[k] e s hs 2]] i j := by
  rw [← basis_apply, ← basis_apply, ← Module.Basis.tensorProduct_apply, braid,
    Module.Basis.constr_basis]

/-- `e₀ ⊗ e₀ ↦ q² e₀ ⊗ e₀`. -/
theorem braid_zero_zero :
    braid s hs (e s hs 0 ⊗ₜ[k] e s hs 0) = (s : k) ^ 4 • e s hs 0 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 0 0

/-- `e₀ ⊗ e₁ ↦ e₁ ⊗ e₀`. -/
theorem braid_zero_one :
    braid s hs (e s hs 0 ⊗ₜ[k] e s hs 1) = e s hs 1 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 0 1

/-- `e₀ ⊗ e₂ ↦ q⁻² e₂ ⊗ e₀`. -/
theorem braid_zero_two :
    braid s hs (e s hs 0 ⊗ₜ[k] e s hs 2) = ((s : k) ^ 4)⁻¹ • e s hs 2 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 0 2

/-- `e₁ ⊗ e₀ ↦ e₀ ⊗ e₁ + (q² - q⁻²) e₁ ⊗ e₀`. -/
theorem braid_one_zero :
    braid s hs (e s hs 1 ⊗ₜ[k] e s hs 0) =
      e s hs 0 ⊗ₜ[k] e s hs 1 + ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 1 0

/-- `e₁ ⊗ e₁ ↦ e₁ ⊗ e₁ + [2] (1 - q⁻⁴) e₂ ⊗ e₀`. -/
theorem braid_one_one :
    braid s hs (e s hs 1 ⊗ₜ[k] e s hs 1) =
      e s hs 1 ⊗ₜ[k] e s hs 1 +
        (((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) * (1 - ((s : k) ^ 8)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 1 1

/-- `e₁ ⊗ e₂ ↦ e₂ ⊗ e₁`. -/
theorem braid_one_two :
    braid s hs (e s hs 1 ⊗ₜ[k] e s hs 2) = e s hs 2 ⊗ₜ[k] e s hs 1 :=
  braid_tmul s hs 1 2

/-- `e₂ ⊗ e₀ ↦ q⁻² e₀ ⊗ e₂ + (q - q⁻¹) e₁ ⊗ e₁ + q⁻¹ (q - q⁻¹)² [2] e₂ ⊗ e₀`. -/
theorem braid_two_zero :
    braid s hs (e s hs 2 ⊗ₜ[k] e s hs 0) =
      ((s : k) ^ 4)⁻¹ • e s hs 0 ⊗ₜ[k] e s hs 2 +
        ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 1 +
        (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2 *
          ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 0 :=
  braid_tmul s hs 2 0

/-- `e₂ ⊗ e₁ ↦ e₁ ⊗ e₂ + (q² - q⁻²) e₂ ⊗ e₁`. -/
theorem braid_two_one :
    braid s hs (e s hs 2 ⊗ₜ[k] e s hs 1) =
      e s hs 1 ⊗ₜ[k] e s hs 2 + ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹) • e s hs 2 ⊗ₜ[k] e s hs 1 :=
  braid_tmul s hs 2 1

/-- `e₂ ⊗ e₂ ↦ q² e₂ ⊗ e₂`. -/
theorem braid_two_two :
    braid s hs (e s hs 2 ⊗ₜ[k] e s hs 2) = (s : k) ^ 4 • e s hs 2 ⊗ₜ[k] e s hs 2 :=
  braid_tmul s hs 2 2

/-- A statement about the three indices is the conjunction of its three cases. -/
theorem forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩

/-- Two linear maps on the tensor square of the three-dimensional module are equal when they
agree on the nine tensors `e_i ⊗ e_j`. -/
theorem ext_tmul {M : Type*} [AddCommGroup M] [Module k M]
    {f g : V s hs ⊗[k] V s hs →ₗ[k] M}
    (h : ∀ i j : Fin 3, f (e s hs i ⊗ₜ[k] e s hs j) = g (e s hs i ⊗ₜ[k] e s hs j)) : f = g := by
  refine ((basis s hs).tensorProduct (basis s hs)).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply, basis_apply, basis_apply]
  exact h _ _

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
  simp only [forall_fin_three, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, LinearMap.id_apply, braid_zero_zero, braid_zero_one, braid_zero_two,
    braid_one_zero, braid_one_one, braid_one_two, braid_two_zero, braid_two_one, braid_two_two,
    K_smul_e_zero, K_smul_e_one, K_smul_e_two, E_smul_e_zero, E_smul_e_one, E_smul_e_two,
    map_add, map_smul, TensorProduct.tmul_smul, smul_tmul_left, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, TensorProduct.map_tmul, smul_zero, add_zero, zero_add, map_zero,
    Finsupp.single_eq_same, mul_one, zpow_neg, zpow_ofNat]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  and_intros <;> first | trivial | (match_scalars <;> (try field_simp) <;> (try ring))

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
  simp only [forall_fin_three, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, LinearMap.id_apply, braid_zero_zero, braid_zero_one, braid_zero_two,
    braid_one_zero, braid_one_one, braid_one_two, braid_two_zero, braid_two_one, braid_two_two,
    K_smul_e_zero, K_smul_e_one, K_smul_e_two, F_smul_e_zero, F_smul_e_one, F_smul_e_two,
    map_add, map_smul, TensorProduct.tmul_smul, smul_tmul_left, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, TensorProduct.map_tmul, smul_zero, add_zero, zero_add, map_zero,
    Finsupp.single_eq_same, Finsupp.coe_neg, Pi.neg_apply, mul_one, mul_neg, neg_neg, zpow_neg,
    zpow_ofNat]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  and_intros <;> first | trivial | (match_scalars <;> (try field_simp) <;> (try ring))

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
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have h2 : ((s ^ (-(4 * μ ())) : kˣ) : k) = ((s ^ (4 * μ ()) : kˣ) : k)⁻¹ := by
    rw [zpow_neg, Units.val_inv_eq_inv_val]
  have ha : ((s ^ (4 * μ ()) : kˣ) : k) ≠ 0 := Units.ne_zero _
  simp only [forall_fin_three, LinearMap.comp_apply, TensorProduct.map_tmul,
    Algebra.lsmul_coe, braid_zero_zero, braid_zero_one, braid_zero_two,
    braid_one_zero, braid_one_one, braid_one_two, braid_two_zero, braid_two_one, braid_two_two,
    K_smul_e_zero, K_smul_e_one, K_smul_e_two, h2,
    map_add, map_smul, TensorProduct.tmul_smul, smul_tmul_left]
  generalize ((s ^ (4 * μ ()) : kˣ) : k) = a at ha
  and_intros <;> first | trivial | (match_scalars <;> field_simp)

/-- Every vector of the three-dimensional module is a combination of `e₀`, `e₁` and `e₂`. -/
theorem exists_eq_smul_add (v : V s hs) :
    ∃ a b c : k, v = a • e s hs 0 + b • e s hs 1 + c • e s hs 2 := by
  refine ⟨(basis s hs).repr v 0, (basis s hs).repr v 1, (basis s hs).repr v 2, ?_⟩
  have h := (basis s hs).sum_repr v
  rw [Fin.sum_univ_three, basis_apply, basis_apply, basis_apply] at h
  exact h.symm

/-- The vectors `e₀`, `e₁` and `e₂` are linearly independent. -/
theorem smul_add_eq_zero {a b c : k} (h : a • e s hs 0 + b • e s hs 1 + c • e s hs 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hli := (basis s hs).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h' : ∑ i, ![a, b, c] i • basis s hs i = 0 := by
    rw [Fin.sum_univ_three, basis_apply, basis_apply, basis_apply]
    exact h
  exact ⟨hli ![a, b, c] h' 0, hli ![a, b, c] h' 1, hli ![a, b, c] h' 2⟩

include hs in
/-- The quantum integer `[2] = q + q⁻¹` does not vanish. -/
theorem two_ne_zero : (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ ≠ 0 := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  intro h
  have h1 : (s : k) ^ 4 = -1 := by
    field_simp at h
    linear_combination h
  refine hs 8 (by norm_num) (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination ((s : k) ^ 4 - 1) * h1

/-- A vector is killed by `E` exactly when it is a multiple of `e₀`. -/
theorem E_smul_eq_zero_iff (a b c : k) :
    Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () •
      (a • e s hs 0 + b • e s hs 1 + c • e s hs 2) = 0 ↔ b = 0 ∧ c = 0 := by
  rw [smul_add, smul_add, smul_algebra_smul_comm, smul_algebra_smul_comm,
    smul_algebra_smul_comm, E_smul_e_zero, E_smul_e_one, E_smul_e_two, smul_zero, zero_add,
    smul_smul]
  constructor
  · intro h
    have h' : (b * ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) • e s hs 0 + c • e s hs 1 +
        (0 : k) • e s hs 2 = 0 := by rw [zero_smul, add_zero, h]
    obtain ⟨h1, h2, -⟩ := smul_add_eq_zero s hs h'
    exact ⟨(mul_eq_zero.1 h1).resolve_right (two_ne_zero s hs), h2⟩
  · rintro ⟨rfl, rfl⟩
    rw [zero_mul, zero_smul, zero_smul, add_zero]

include hs in
/-- Different integer powers of `s` are different. -/
theorem zpow_injective {a b : ℤ} (h : ((s ^ a : kˣ) : k) = ((s ^ b : kˣ) : k)) : a = b :=
  val_zpow_injective hs h

/-- The vector `a e₀ + b e₁ + c e₂` has the weight with coordinate `y` exactly when `a = 0` or
`y = 2`, `b = 0` or `y = 0`, and `c = 0` or `y = -2`. -/
theorem mem_weightSpace_iff (y : Unit → ℤ) (a b c : k) :
    a • e s hs 0 + b • e s hs 1 + c • e s hs 2 ∈
        weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs) (datum.weight y) ↔
      (a = 0 ∨ y () = 2) ∧ (b = 0 ∨ y () = 0) ∧ (c = 0 ∨ y () = -2) := by
  have key : ∀ μ : Unit →₀ ℤ,
      Uq.K k (s ^ datum.index) (RootDatum.rootLattice datum) μ •
          (a • e s hs 0 + b • e s hs 1 + c • e s hs 2) =
          (((s ^ datum.index) ^ datum.weight y μ : kˣ) : k) •
            (a • e s hs 0 + b • e s hs 1 + c • e s hs 2) ↔
        a * (((s ^ (4 * μ ()) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k)) = 0 ∧
          b * (1 - ((s ^ (2 * (y () * μ ())) : kˣ) : k)) = 0 ∧
          c * (((s ^ (-(4 * μ ())) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k)) = 0 := by
    intro μ
    rw [smul_add, smul_add, smul_algebra_smul_comm, smul_algebra_smul_comm,
      smul_algebra_smul_comm, K_smul_e_zero, K_smul_e_one, K_smul_e_two, zpow_index,
      weight_datum, ← sub_eq_zero]
    constructor
    · intro h
      refine smul_add_eq_zero s hs ?_
      rw [← h]
      module
    · rintro ⟨h1, h2, h3⟩
      have h4 : a • ((s ^ (4 * μ ()) : kˣ) : k) • e s hs 0 + b • e s hs 1 +
          c • ((s ^ (-(4 * μ ())) : kˣ) : k) • e s hs 2 -
          ((s ^ (2 * (y () * μ ())) : kˣ) : k) •
            (a • e s hs 0 + b • e s hs 1 + c • e s hs 2) =
          (a * (((s ^ (4 * μ ()) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k))) • e s hs 0 +
          (b * (1 - ((s ^ (2 * (y () * μ ())) : kˣ) : k))) • e s hs 1 +
          (c * (((s ^ (-(4 * μ ())) : kˣ) : k) - ((s ^ (2 * (y () * μ ())) : kˣ) : k))) •
            e s hs 2 := by
        module
      rw [h4, h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  constructor
  · intro h
    have h1 := (key (Finsupp.single () 1)).1 (h (Finsupp.single () 1))
    simp only [Finsupp.single_eq_same, mul_one, mul_eq_zero, sub_eq_zero] at h1
    refine ⟨h1.1.imp id fun h2 => ?_, h1.2.1.imp id fun h2 => ?_, h1.2.2.imp id fun h2 => ?_⟩
    · have := zpow_injective s hs h2
      omega
    · have h3 : ((s ^ (0 : ℤ) : kˣ) : k) = ((s ^ (2 * y ()) : kˣ) : k) := by
        rw [zpow_zero, Units.val_one]
        exact h2
      have := zpow_injective s hs h3
      omega
    · have := zpow_injective s hs h2
      omega
  · rintro ⟨h1, h2, h3⟩ μ
    rw [key]
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with rfl | h1
      · rw [zero_mul]
      · rw [h1, show (2 : ℤ) * (2 * μ ()) = 4 * μ () by ring, sub_self, mul_zero]
    · rcases h2 with rfl | h2
      · rw [zero_mul]
      · rw [h2, zero_mul, mul_zero, zpow_zero, Units.val_one, sub_self, mul_zero]
    · rcases h3 with rfl | h3
      · rw [zero_mul]
      · rw [h3, show (2 : ℤ) * (-2 * μ ()) = -(4 * μ ()) by ring, sub_self, mul_zero]

/-- The vector `e₀` has the weight with coordinate `2`. -/
theorem e_zero_mem_weightSpace :
    e s hs 0 ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight fun _ => 2) := by
  have h := (mem_weightSpace_iff s hs (fun _ => 2) 1 0 0).2
    ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
  rwa [one_smul, zero_smul, zero_smul, add_zero, add_zero] at h

/-- The vector `e₁` has the weight with coordinate `0`. -/
theorem e_one_mem_weightSpace :
    e s hs 1 ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight fun _ => 0) := by
  have h := (mem_weightSpace_iff s hs (fun _ => 0) 0 1 0).2
    ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
  rwa [one_smul, zero_smul, zero_smul, zero_add, add_zero] at h

/-- The vector `e₂` has the weight with coordinate `-2`. -/
theorem e_two_mem_weightSpace :
    e s hs 2 ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight fun _ => -2) := by
  have h := (mem_weightSpace_iff s hs (fun _ => -2) 0 0 1).2
    ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩
  rwa [one_smul, zero_smul, zero_smul, zero_add, zero_add] at h

/-- The braiding sends `v ⊗ w` to `s ^ (x y) • w ⊗ v` when `v` is a vector of weight `x` killed
by `E` and `w` is a vector of weight `y`. -/
theorem braid_highest (x y : Unit → ℤ) (v w : V s hs)
    (hv : v ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight x))
    (hE : Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () • v = 0)
    (hw : w ∈ weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) (V s hs)
      (datum.weight y)) :
    braid s hs (v ⊗ₜ[k] w) = ((s ^ (x () * y ()) : kˣ) : k) • w ⊗ₜ[k] v := by
  obtain ⟨v0, v1, v2, rfl⟩ := exists_eq_smul_add s hs v
  obtain ⟨a, b, c, rfl⟩ := exists_eq_smul_add s hs w
  rw [E_smul_eq_zero_iff] at hE
  obtain ⟨rfl, rfl⟩ := hE
  rw [mem_weightSpace_iff] at hv hw
  rw [zero_smul, zero_smul, add_zero, add_zero]
  rcases hv.1 with rfl | hx
  · rw [zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  · have ha : a * (s : k) ^ 4 = ((s ^ (x () * y ()) : kˣ) : k) * a := by
      rcases hw.1 with rfl | hy
      · rw [zero_mul, mul_zero]
      · rw [hx, hy, mul_comm]
        norm_num
    have hb : b = ((s ^ (x () * y ()) : kˣ) : k) * b := by
      rcases hw.2.1 with rfl | hy
      · rw [mul_zero]
      · rw [hy, mul_zero, zpow_zero, Units.val_one, one_mul]
    have hc : c * ((s : k) ^ 4)⁻¹ = ((s ^ (x () * y ()) : kˣ) : k) * c := by
      rcases hw.2.2 with rfl | hy
      · rw [zero_mul, mul_zero]
      · rw [hx, hy, mul_comm]
        norm_num [zpow_neg]
    generalize ((s ^ (x () * y ()) : kˣ) : k) = t at ha hb hc
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
      smul_tmul_left, map_add, map_smul, braid_zero_zero, braid_zero_one, braid_zero_two]
    match_scalars
    · linear_combination v0 * ha
    · linear_combination v0 * hb
    · linear_combination v0 * hc

/-- The braiding of the three-dimensional module of quantum `sl₂` with itself satisfies the
cubic relation `(c - q²) (c + q⁻²) (c - q⁻⁴) = 0`, `q = s ^ 2`: its eigenvalues on the summands
of dimensions `5`, `3` and `1` of the tensor square are `q²`, `-q⁻²` and `q⁻⁴`. -/
theorem braid_cubic :
    (braid s hs - (s : k) ^ 4 • LinearMap.id) ∘ₗ (braid s hs + ((s : k) ^ 4)⁻¹ • LinearMap.id) ∘ₗ
      (braid s hs - ((s : k) ^ 8)⁻¹ • LinearMap.id) = 0 := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul s hs ?_
  simp only [forall_fin_three, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, braid_zero_zero,
    braid_zero_one, braid_zero_two, braid_one_zero, braid_one_one, braid_one_two, braid_two_zero,
    braid_two_one, braid_two_two, map_add, map_sub, map_smul]
  and_intros <;> first | trivial | (match_scalars <;> (try field_simp) <;> (try ring))

end Sl2BraidingThree

end QuantumGroup
