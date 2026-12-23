import Canon.Lemmas.CliffordAlgebra.Injective
import Canon.Lemmas.SatakeTheory.Existence.Spinor.FockModule
import Mathlib.LinearAlgebra.Reflection

/-!
# Spinors that move one Lagrangian submodule to another

A spinor is a homogeneous element of the Clifford algebra with scalar norm that moves the vectors
by a linear map, up to the sign of its parity.  Anisotropic vectors are spinors of reflections, and
`1 + x y` is one for orthogonal isotropic vectors `x` and `y`.  A spinor that moves `L₀` to `L₁`
generates the vectors of the Fock module of `L₀` killed by `L₁`.

## Main definitions

* `SatakeTheory.IsSpinor Q ρ ν ε c`: the spinor `c` moves vectors by `ρ`, with norm `ν`, parity `ε`.
* `SatakeTheory.vacuumLine Q L₀ L₁`: the vectors of the Fock module of `L₀` killed by `L₁`.

## Main results

* `SatakeTheory.IsSpinor.exists_eq_smul`: the vacuum line of two submodules is free on a spinor.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V)

/-- A unit `c` of the Clifford algebra of parity `ε` and norm `ν` with `c v = ε ρ(v) c` for
vectors `v`. -/
structure IsSpinor (ρ : V ≃ₗ[R] V) (ν ε : Rˣ) (c : (CliffordAlgebra Q)ˣ) : Prop where
  parity_mul_self : ε * ε = 1
  involute_eq : involute (c : CliffordAlgebra Q) = ε • (c : CliffordAlgebra Q)
  reverse_eq : reverse (c : CliffordAlgebra Q) = ν • (↑c⁻¹ : CliffordAlgebra Q)
  mul_ι : ∀ v, c * ι Q v = ε • (ι Q (ρ v) * c)

variable {Q}

namespace IsSpinor

variable {ρ ρ' : V ≃ₗ[R] V} {ν ν' ε ε' : Rˣ} {c c' : (CliffordAlgebra Q)ˣ}

theorem one : IsSpinor Q 1 1 1 1 where
  parity_mul_self := one_mul 1
  involute_eq := by simp
  reverse_eq := by simp
  mul_ι v := by simp

theorem mul (h : IsSpinor Q ρ ν ε c) (h' : IsSpinor Q ρ' ν' ε' c') :
    IsSpinor Q (ρ * ρ') (ν * ν') (ε * ε') (c * c') where
  parity_mul_self := by rw [mul_mul_mul_comm, h.parity_mul_self, h'.parity_mul_self, one_mul]
  involute_eq := by
    rw [Units.val_mul, map_mul, h.involute_eq, h'.involute_eq, smul_mul_smul_comm]
  reverse_eq := by
    rw [Units.val_mul, reverse.map_mul, h.reverse_eq, h'.reverse_eq, smul_mul_smul_comm,
      mul_comm ν', mul_inv_rev, Units.val_mul]
  mul_ι v := by
    rw [Units.val_mul, mul_assoc, h'.mul_ι, mul_smul_comm, ← mul_assoc, h.mul_ι, smul_mul_assoc,
      mul_assoc, smul_smul, mul_comm ε']
    rfl

/-- A spinor in terms of its inverse. -/
theorem ι_mul (h : IsSpinor Q ρ ν ε c) (v : V) : ι Q (ρ v) * c = ε • (c * ι Q v) := by
  rw [h.mul_ι, smul_smul, h.parity_mul_self, one_smul]

theorem inv (h : IsSpinor Q ρ ν ε c) : IsSpinor Q ρ⁻¹ ν⁻¹ ε c⁻¹ where
  parity_mul_self := h.parity_mul_self
  involute_eq := by
    have hc : (c : CliffordAlgebra Q) = ε • involute (c : CliffordAlgebra Q) := by
      rw [h.involute_eq, smul_smul, h.parity_mul_self, one_smul]
    refine (Units.mul_right_inj c).1 ?_
    rw [mul_smul_comm, Units.mul_inv]
    nth_rw 1 [hc]
    rw [smul_mul_assoc, ← map_mul, Units.mul_inv, map_one]
  reverse_eq := by
    have hc : (↑c⁻¹ : CliffordAlgebra Q) = ν⁻¹ • reverse (c : CliffordAlgebra Q) := by
      rw [h.reverse_eq, smul_smul, inv_mul_cancel, one_smul]
    refine (Units.mul_left_inj c⁻¹).1 ?_
    rw [smul_mul_assoc, inv_inv, Units.mul_inv]
    nth_rw 2 [hc]
    rw [mul_smul_comm, ← reverse.map_mul, Units.mul_inv, reverse.map_one]
  mul_ι v := by
    refine (Units.mul_right_inj c).1 ((Units.mul_left_inj c).1 ?_)
    have hv := h.mul_ι (ρ⁻¹ v)
    rw [show ρ (ρ⁻¹ v) = v from ρ.apply_symm_apply v] at hv
    rw [Units.mul_inv_cancel_left, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
      Units.inv_mul, mul_one, hv, smul_smul, h.parity_mul_self, one_smul]

/-- A spinor preserves the form. -/
theorem map_form [Invertible (2 : R)] (h : IsSpinor Q ρ ν ε c) (v : V) : Q (ρ v) = Q v := by
  refine algebraMap_injective_of_invertible_two Q ((Units.mul_left_inj c).1 ?_)
  rw [← ι_sq_scalar, ← ι_sq_scalar, mul_assoc, h.ι_mul, mul_smul_comm, ← mul_assoc, h.ι_mul,
    smul_mul_assoc, smul_smul, h.parity_mul_self, one_smul, mul_assoc, ι_sq_scalar,
    Algebra.commutes]

theorem polar_eq [Invertible (2 : R)] (h : IsSpinor Q ρ ν ε c) (v w : V) :
    polar Q (ρ v) (ρ w) = polar Q v w := by
  simp only [polar, ← map_add, h.map_form]

end IsSpinor

/-- An anisotropic vector is an odd spinor of its reflection. -/
theorem exists_isSpinor_reflection {v : V} {u : Rˣ} (hu : Q v = u) :
    ∃ (ρ : V ≃ₗ[R] V) (c : (CliffordAlgebra Q)ˣ), IsSpinor Q ρ u (-1) c ∧
      (c : CliffordAlgebra Q) = ι Q v ∧ ∀ w, ρ w = w - (↑u⁻¹ * polar Q v w) • v := by
  have hv : ((↑u⁻¹ : R) • polarBilin Q v) v = 2 := by
    rw [LinearMap.smul_apply, polarBilin_apply_apply, polar_self, hu, smul_eq_mul, two_nsmul,
      mul_add, Units.inv_mul, one_add_one_eq_two]
  have hsq : ι Q v * ι Q v = (u : R) • (1 : CliffordAlgebra Q) := by
    rw [ι_sq_scalar, hu, Algebra.algebraMap_eq_smul_one]
  let c : (CliffordAlgebra Q)ˣ :=
    { val := ι Q v
      inv := (↑u⁻¹ : R) • ι Q v
      val_inv := by rw [mul_smul_comm, hsq, smul_smul, Units.inv_mul, one_smul]
      inv_val := by rw [smul_mul_assoc, hsq, smul_smul, Units.inv_mul, one_smul] }
  have hρ (w : V) : Module.reflection hv w = w - (↑u⁻¹ * polar Q v w) • v := by
    rw [Module.reflection_apply]
    rfl
  refine ⟨Module.reflection hv, c, ⟨by simp, by simp [c, Units.smul_def], ?_, fun w => ?_⟩, rfl,
    hρ⟩
  · change reverse (ι Q v) = (u : R) • (↑u⁻¹ : R) • ι Q v
    rw [reverse_ι, smul_smul, Units.mul_inv, one_smul]
  · change ι Q v * ι Q w = (-1 : Rˣ) • (ι Q (Module.reflection hv w) * ι Q v)
    rw [hρ, map_sub, map_smul, sub_mul, smul_mul_assoc, hsq, smul_smul, mul_right_comm,
      Units.inv_mul, one_mul, ← Algebra.algebraMap_eq_smul_one, ← ι_mul_ι_add_swap]
    simp [Units.smul_def]

/-- For orthogonal isotropic vectors `x` and `y` the element `1 + x y` is an even spinor. -/
theorem exists_isSpinor_transvection {x y : V} (hx : Q x = 0) (hy : Q y = 0)
    (hxy : polar Q x y = 0) :
    ∃ (ρ : V ≃ₗ[R] V) (c : (CliffordAlgebra Q)ˣ), IsSpinor Q ρ 1 1 c ∧
      (c : CliffordAlgebra Q) = 1 + ι Q x * ι Q y ∧
        ∀ w, ρ w = w + (polar Q y w • x - polar Q x w • y) := by
  let δ : V →ₗ[R] V := (polarBilin Q y).smulRight x - (polarBilin Q x).smulRight y
  have hδ (w : V) : δ w = polar Q y w • x - polar Q x w • y := rfl
  have hyx : polar Q y x = 0 := by rw [polar_comm, hxy]
  have hδδ : δ ∘ₗ δ = 0 := LinearMap.ext fun w => by
    simp [hδ, polar_sub_right, polar_smul_right, hxy, hyx, polar_self, hx, hy]
  let ρ : V ≃ₗ[R] V := LinearEquiv.ofLinearMap (LinearMap.id + δ) (LinearMap.id - δ)
    (by simp [LinearMap.add_comp, LinearMap.comp_sub, hδδ])
    (by simp [LinearMap.sub_comp, LinearMap.comp_add, hδδ])
  have h1 : ι Q y * ι Q x = -(ι Q x * ι Q y) := by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, hyx, map_zero]
  have h2 : ι Q x * ι Q y * (ι Q x * ι Q y) = 0 := by
    rw [mul_assoc, ← mul_assoc (ι Q y), h1, neg_mul, mul_assoc, ι_sq_scalar, hy, map_zero]
    simp
  let c : (CliffordAlgebra Q)ˣ :=
    { val := 1 + ι Q x * ι Q y
      inv := 1 - ι Q x * ι Q y
      val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, h2]; abel
      inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, h2]; abel }
  refine ⟨ρ, c, ⟨one_mul 1, ?_, ?_, fun w => ?_⟩, rfl, fun w => rfl⟩
  · change involute (1 + ι Q x * ι Q y) = (1 : Rˣ) • (1 + ι Q x * ι Q y)
    simp
  · change reverse (1 + ι Q x * ι Q y) = (1 : Rˣ) • (1 - ι Q x * ι Q y)
    simp [h1, sub_eq_add_neg]
  · change (1 + ι Q x * ι Q y) * ι Q w = (1 : Rˣ) • (ι Q (w + δ w) * (1 + ι Q x * ι Q y))
    have h3 : ι Q x * ι Q y * ι Q w = ι Q (δ w) + ι Q w * (ι Q x * ι Q y) := by
      rw [mul_assoc, eq_sub_of_add_eq (ι_mul_ι_add_swap y w), mul_sub, ← mul_assoc,
        eq_sub_of_add_eq (ι_mul_ι_add_swap x w), sub_mul, hδ, map_sub, map_smul, map_smul,
        ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, mul_assoc]
      abel
    have h4 : ι Q (δ w) * (ι Q x * ι Q y) = 0 := by
      rw [hδ, map_sub, map_smul, map_smul, sub_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc,
        ι_sq_scalar, hx, ← mul_assoc, h1, neg_mul, mul_assoc, ι_sq_scalar, hy]
      simp
    rw [one_smul, add_mul, one_mul, h3, map_add, mul_add, mul_one, add_mul, h4, add_zero, add_assoc]

variable (Q) in
/-- The vectors of the Fock module of `L₀` that the vectors of `L₁` kill, which are the maps from
the Fock module of `L₁`. -/
def vacuumLine (L₀ L₁ : Submodule R V) : Submodule R (FockModule Q L₀) where
  carrier := {s | ∀ l ∈ L₁, ι Q l • s = 0}
  add_mem' hs ht l hl := by rw [smul_add, hs l hl, ht l hl, add_zero]
  zero_mem' l _ := smul_zero _
  smul_mem' r s hs l hl := by rw [smul_comm, hs l hl, smul_zero]

namespace IsSpinor

variable {ρ : V ≃ₗ[R] V} {ν ε : Rˣ} {c : (CliffordAlgebra Q)ˣ} {L₀ L₁ : Submodule R V}
  (h : IsSpinor Q ρ ν ε c) (hL : L₀.map (ρ : V →ₗ[R] V) = L₁)

include h

/-- Moved vectors and a spinor on a module. -/
theorem ι_smul {F : Type*} [AddCommGroup F] [Module R F] [Module (CliffordAlgebra Q) F]
    [IsScalarTower R (CliffordAlgebra Q) F] (v : V) (t : F) :
    ι Q (ρ v) • (c : CliffordAlgebra Q) • t =
      (ε : R) • (c : CliffordAlgebra Q) • ι Q v • t := by
  rw [smul_smul, h.ι_mul, Units.smul_def, smul_assoc, mul_smul]

include hL

/-- A spinor that moves `L₀` to `L₁` gives a vector of the vacuum line. -/
theorem smul_vacuum_mem : (c : CliffordAlgebra Q) • vacuum Q L₀ ∈ vacuumLine Q L₀ L₁ := by
  subst hL
  rintro _ ⟨l, hl, rfl⟩
  exact (h.ι_smul l _).trans (by rw [ι_smul_vacuum hl, smul_zero, smul_zero])

/-- **The vacuum line is generated by a spinor.** -/
theorem exists_eq_smul (h₀ : IsLagrangian Q L₀) {s : FockModule Q L₀}
    (hs : s ∈ vacuumLine Q L₀ L₁) :
    ∃ r : R, s = r • (c : CliffordAlgebra Q) • vacuum Q L₀ := by
  obtain ⟨r, hr⟩ := h₀.exists_eq_smul_vacuum (s := (↑c⁻¹ : CliffordAlgebra Q) • s) fun l hl => by
    have := h.inv.ι_smul (ρ l) s
    rw [show ρ⁻¹ (ρ l) = l from ρ.symm_apply_apply l] at this
    rw [this, hs _ (hL ▸ Submodule.mem_map_of_mem hl), smul_zero, smul_zero]
  exact ⟨r, by rw [smul_comm, ← hr, smul_smul, Units.mul_inv, one_smul]⟩

end IsSpinor

/-- Scalars act faithfully on the images of the vacuum by units. -/
theorem IsLagrangian.eq_zero_of_smul_smul_vacuum [Invertible (2 : R)] {L : Submodule R V}
    (h : IsLagrangian Q L) {c : (CliffordAlgebra Q)ˣ} {r : R}
    (hr : r • (c : CliffordAlgebra Q) • vacuum Q L = 0) : r = 0 := by
  refine h.eq_zero_of_smul_vacuum ?_
  have := congrArg ((↑c⁻¹ : CliffordAlgebra Q) • ·) hr
  rwa [smul_comm, smul_smul, Units.inv_mul, one_smul, smul_zero] at this

end SatakeTheory
