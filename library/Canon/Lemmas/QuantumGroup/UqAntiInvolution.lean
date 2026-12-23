/-
The linear antiinvolution `ρ` of the quantum group: existence and uniqueness.
-/
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.UqBar

/-!
# The antiinvolution `ρ` of `U_q(𝔤)`

* `Uq.rhoLinear`: the linear map `ρ` of `U_q(𝔤)` that reverses products, with
  `ρ E_i = q_i K_i F_i`, `ρ F_i = q_i K_i⁻¹ E_i` and `ρ K_μ = K_μ`.  It is the composite of the
  rescaling `E_i ↦ -q_i E_i`, `F_i ↦ -q_i⁻¹ F_i`, the Chevalley involution and the antipode.
* `Uq.rhoLinear_rhoLinear`: it is an involution.
* `Uq.linearMap_ext_of_antihom`: a linear map that reverses products and fixes `1` is determined
  by its values on the generators.
* `Uq.existsUnique_rho`: `ρ` is the only linear map with the listed properties.
* `Uq.E_ne_smul_K_mul_F`, `Uq.K_mul_F_ne_zero`, `Uq.E_mul_F_ne_F_mul_E`,
  `Uq.F_mul_K_root_ne_K_root_mul_F`: when `q_i ≠ q_i⁻¹`, the generator `E_i` is no multiple of a
  product `K_μ F_i`, such products are nonzero, and `E_i`, `F_i`, as well as `F_i`, `K_i`, do not
  commute.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- `q_i² q^(-2 d_i) = 1`. -/
theorem sq_mul_zpow_neg (q : kˣ) (C : CartanDatum I) (i : I) :
    ((q ^ C.d i : kˣ) : k) ^ 2 * ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) = 1 := by
  have h : (q ^ C.d i) ^ 2 * q ^ (-(2 * (C.d i : ℤ))) = 1 := by
    have h0 : ((C.d i * 2 : ℕ) : ℤ) + -(2 * (C.d i : ℤ)) = 0 := by
      push_cast
      ring
    rw [← pow_mul, ← zpow_natCast, ← zpow_add, h0, zpow_zero]
  have h2 := congrArg (fun u : kˣ => (u : k)) h
  simpa using h2

/-- `(-q_i) (-q_i⁻¹) = 1`. -/
theorem neg_pow_mul_neg_inv (q : kˣ) (C : CartanDatum I) (j : I) :
    -((q ^ C.d j : kˣ) : k) * -(((q ^ C.d j)⁻¹ : kˣ) : k) = 1 := by
  rw [neg_mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- `E_i K_i⁻¹ = q_i² K_i⁻¹ E_i`. -/
theorem E_mul_K_neg_root (i : I) :
    E k q R i * K k q R (-R.root i) =
      ((q ^ C.d i : kˣ) : k) ^ 2 • (K k q R (-R.root i) * E k q R i) := by
  rw [K_mul_E, map_neg, pairing_root_self, smul_smul]
  rw [sq_mul_zpow_neg, one_smul]

/-- `K_i⁻¹ E_i K_i = q_i⁻² E_i`, in the form `q_i² K_i⁻¹ E_i K_i = E_i`. -/
theorem sq_smul_K_neg_root_mul_E_mul_K_root (i : I) :
    ((q ^ C.d i : kˣ) : k) ^ 2 • (K k q R (-R.root i) * E k q R i * K k q R (R.root i)) =
      E k q R i := by
  rw [← smul_mul_assoc, ← E_mul_K_neg_root, mul_assoc, K_neg_mul_K, mul_one]

/-- `K_i F_i K_i⁻¹ = q_i⁻² F_i`, in the form `q_i² K_i F_i K_i⁻¹ = F_i`. -/
theorem sq_smul_K_root_mul_F_mul_K_neg_root (i : I) :
    ((q ^ C.d i : kˣ) : k) ^ 2 • (K k q R (R.root i) * F k q R i * K k q R (-R.root i)) =
      F k q R i := by
  rw [K_mul_F, pairing_root_self, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one, smul_smul]
  rw [sq_mul_zpow_neg, one_smul]

/-- The rescaling `E_i ↦ -q_i E_i`, `F_i ↦ -q_i⁻¹ F_i`, `K_μ ↦ K_μ` of `U_q(𝔤)`. -/
noncomputable def rhoRescaling : Uq k q R →ₐ[k] Uq k q R :=
  (exists_algHom_smul (k := k) (q := q) (R := R) (fun j => -((q ^ C.d j : kˣ) : k))
    (fun j => -(((q ^ C.d j)⁻¹ : kˣ) : k)) (neg_pow_mul_neg_inv q C)).choose

/-- The values of the rescaling `Uq.rhoRescaling` on the generators. -/
theorem rhoRescaling_spec :
    (∀ j, rhoRescaling R (E k q R j) = -((q ^ C.d j : kˣ) : k) • E k q R j) ∧
      (∀ j, rhoRescaling R (F k q R j) = -(((q ^ C.d j)⁻¹ : kˣ) : k) • F k q R j) ∧
      ∀ μ, rhoRescaling R (K k q R μ) = K k q R μ :=
  (exists_algHom_smul (k := k) (q := q) (R := R) (fun j => -((q ^ C.d j : kˣ) : k))
    (fun j => -(((q ^ C.d j)⁻¹ : kˣ) : k)) (neg_pow_mul_neg_inv q C)).choose_spec

/-- The linear map `ρ` of `U_q(𝔤)` that reverses products, with `ρ E_i = q_i K_i F_i`,
`ρ F_i = q_i K_i⁻¹ E_i` and `ρ K_μ = K_μ`: the rescaling `Uq.rhoRescaling`, followed by the
Chevalley involution and by the antipode. -/
noncomputable def rhoLinear : Uq k q R →ₗ[k] Uq k q R :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipode k q R).toLinearMap ∘ₗ
    (chevalleyHom k q R).toLinearMap ∘ₗ (rhoRescaling R).toLinearMap

/-- The map `rhoLinear R` sends `x` to the antipode of the Chevalley involution of the rescaled
element `rhoRescaling R x`. -/
theorem rhoLinear_apply (x : Uq k q R) :
    rhoLinear R x = (antipode k q R (chevalleyHom k q R (rhoRescaling R x))).unop :=
  rfl

/-- `ρ 1 = 1`. -/
theorem rhoLinear_one : rhoLinear R (1 : Uq k q R) = 1 := by
  rw [rhoLinear_apply, map_one, map_one, map_one, MulOpposite.unop_one]

/-- `ρ` reverses products. -/
theorem rhoLinear_mul (x y : Uq k q R) : rhoLinear R (x * y) = rhoLinear R y * rhoLinear R x := by
  rw [rhoLinear_apply, map_mul, map_mul, map_mul, MulOpposite.unop_mul]
  rfl

/-- `ρ E_i = q_i K_i F_i`. -/
theorem rhoLinear_E (i : I) :
    rhoLinear R (E k q R i) =
      ((q ^ C.d i : kˣ) : k) • (K k q R (R.root i) * F k q R i) := by
  have h := (rhoRescaling_spec (k := k) (q := q) R).1 i
  rw [rhoLinear_apply, h, map_smul, map_smul, chevalleyHom_E, antipode_F,
    MulOpposite.unop_smul, MulOpposite.unop_op, neg_smul, smul_neg, neg_neg]

/-- `ρ F_i = q_i K_i⁻¹ E_i`. -/
theorem rhoLinear_F (i : I) :
    rhoLinear R (F k q R i) =
      ((q ^ C.d i : kˣ) : k) • (K k q R (-R.root i) * E k q R i) := by
  have h := (rhoRescaling_spec (k := k) (q := q) R).2.1 i
  rw [rhoLinear_apply, h, map_smul, map_smul, chevalleyHom_F, antipode_E,
    MulOpposite.unop_smul, MulOpposite.unop_op, neg_smul, smul_neg, neg_neg, E_mul_K_neg_root,
    smul_smul]
  congr 1
  rw [Units.val_inv_eq_inv_val, pow_two, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]

/-- `ρ K_μ = K_μ`. -/
theorem rhoLinear_K (μ : Λ) : rhoLinear R (K k q R μ) = K k q R μ := by
  have h := (rhoRescaling_spec (k := k) (q := q) R).2.2 μ
  rw [rhoLinear_apply, h, chevalleyHom_K, antipode_K, MulOpposite.unop_op, neg_neg]

/-- `ρ` is an involution. -/
theorem rhoLinear_rhoLinear (x : Uq k q R) : rhoLinear R (rhoLinear R x) = x := by
  refine induction_on (P := fun x => rhoLinear R (rhoLinear R x) = x) x (fun c => ?_)
    (fun i => ?_) (fun i => ?_) (fun μ => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, rhoLinear_one, rhoLinear_one]
  · rw [rhoLinear_E, map_smul, rhoLinear_mul, rhoLinear_F, rhoLinear_K, smul_mul_assoc, smul_smul,
      ← pow_two]
    exact sq_smul_K_neg_root_mul_E_mul_K_root R i
  · rw [rhoLinear_F, map_smul, rhoLinear_mul, rhoLinear_E, rhoLinear_K, smul_mul_assoc, smul_smul,
      ← pow_two]
    exact sq_smul_K_root_mul_F_mul_K_neg_root R i
  · rw [rhoLinear_K, rhoLinear_K]
  · rw [map_add, map_add, hx, hy]
  · rw [rhoLinear_mul, rhoLinear_mul, hx, hy]

variable {R}

/-- A linear map of `U_q(𝔤)` that reverses products and is an involution fixes `1`. -/
theorem map_one_of_antihom_of_involutive {f : Uq k q R →ₗ[k] Uq k q R}
    (hmul : ∀ x y, f (x * y) = f y * f x) (hinv : ∀ x, f (f x) = x) : f 1 = 1 := by
  have h := hmul (f 1) 1
  rw [mul_one, hinv, mul_one] at h
  exact h.symm

/-- Two linear maps of `U_q(𝔤)` that reverse products, fix `1` and agree on the generators
`E i`, `F i`, `K μ` are equal. -/
theorem linearMap_ext_of_antihom {f g : Uq k q R →ₗ[k] Uq k q R} (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : ∀ x y, f (x * y) = f y * f x) (hg : ∀ x y, g (x * y) = g y * g x)
    (hE : ∀ i, f (E k q R i) = g (E k q R i)) (hF : ∀ i, f (F k q R i) = g (F k q R i))
    (hK : ∀ μ, f (K k q R μ) = g (K k q R μ)) : f = g := by
  refine LinearMap.ext fun x => ?_
  refine induction_on (P := fun x => f x = g x) x (fun c => ?_) hE hF hK (fun x y hx hy => ?_)
    (fun x y hx hy => ?_)
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hf1, hg1]
  · rw [map_add, map_add, hx, hy]
  · rw [hf, hg, hx, hy]

variable (R)

/-- Exactly one linear map `ρ` of `U_q(𝔤)` fixes `1`, reverses products, is an involution, and
has `ρ E_i = q_i K_i F_i`, `ρ F_i = q_i K_i⁻¹ E_i`, `ρ K_μ = K_μ`. -/
theorem existsUnique_rho :
    ∃! ρ : Uq k q R →ₗ[k] Uq k q R, ρ 1 = 1 ∧ (∀ x y, ρ (x * y) = ρ y * ρ x) ∧
      (∀ x, ρ (ρ x) = x) ∧
      (∀ i, ρ (E k q R i) = ((q ^ C.d i : kˣ) : k) • (K k q R (R.root i) * F k q R i)) ∧
      (∀ i, ρ (F k q R i) = ((q ^ C.d i : kˣ) : k) • (K k q R (-R.root i) * E k q R i)) ∧
      ∀ μ, ρ (K k q R μ) = K k q R μ := by
  refine ⟨rhoLinear R, ⟨rhoLinear_one R, rhoLinear_mul R, rhoLinear_rhoLinear R, rhoLinear_E R,
    rhoLinear_F R, rhoLinear_K R⟩, fun ρ h => ?_⟩
  exact linearMap_ext_of_antihom h.1 (rhoLinear_one R) h.2.1 (rhoLinear_mul R)
    (fun i => (h.2.2.2.1 i).trans (rhoLinear_E R i).symm)
    (fun i => (h.2.2.2.2.1 i).trans (rhoLinear_F R i).symm)
    (fun μ => (h.2.2.2.2.2 μ).trans (rhoLinear_K R μ).symm)

/-- When `K_i ≠ K_i⁻¹` and `q_i ≠ q_i⁻¹`, the generator `E_i` is not a multiple of `K_μ F_i`:
the first is a nonzero element of degree `α_i`, the second has degree `-α_i`. -/
theorem E_ne_smul_K_mul_F (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) (c : k) (μ : Λ) :
    E k q R i ≠ c • (K k q R μ * F k q R i) := by
  have hKF := Submodule.smul_mem _ c
    (SetLike.mul_mem_graded (K_mem_gradedPart k q R μ) (F_mem_gradedPart k q R i))
  rw [zero_add] at hKF
  exact ne_of_mem_gradedPart hr (E_ne_zero_of_root_ne R i hr hq) (E_mem_gradedPart k q R i) hKF

/-- When `K_i ≠ K_i⁻¹` and `q_i ≠ q_i⁻¹`, the product `K_μ F_i` is not zero. -/
theorem K_mul_F_ne_zero (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) (μ : Λ) :
    K k q R μ * F k q R i ≠ 0 := by
  intro h
  have h1 : K k q R (-μ) * (K k q R μ * F k q R i) = F k q R i := by
    rw [← mul_assoc, K_neg_mul_K, one_mul]
  rw [h, mul_zero] at h1
  exact F_ne_zero_of_root_ne R i hr hq h1.symm

/-- When `q_i ≠ q_i⁻¹`, the generators `E_i` and `F_i` do not commute. -/
theorem E_mul_F_ne_F_mul_E (i : I) (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) :
    E k q R i * F k q R i ≠ F k q R i * E k q R i := by
  intro h
  have h1 := E_mul_F_sub (k := k) (q := q) (R := R) i
  rw [h, sub_self] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hq))
  exact K_root_ne_K_neg_root i (sub_eq_zero.mp h2)

/-- When `K_i ≠ K_i⁻¹` and `q_i ≠ q_i⁻¹`, the generators `F_i` and `K_i` do not commute. -/
theorem F_mul_K_root_ne_K_root_mul_F (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) :
    F k q R i * K k q R (R.root i) ≠ K k q R (R.root i) * F k q R i := by
  intro h
  have h1 := sq_smul_K_root_mul_F_mul_K_neg_root (k := k) (q := q) R i
  rw [← h, mul_assoc, K_mul_K_neg, mul_one] at h1
  have h2 : (((q ^ C.d i : kˣ) : k) ^ 2 - 1) • F k q R i = 0 := by
    rw [sub_smul, h1, one_smul, sub_self]
  have h3 := (smul_eq_zero.mp h2).resolve_right (F_ne_zero_of_root_ne R i hr hq)
  apply hq
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_two]; exact sub_eq_zero.mp h3)

end Uq

end QuantumGroup
