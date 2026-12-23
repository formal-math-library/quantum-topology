import Canon.Lemmas.QuantumTorus.FlipRelations

/-!
# Inverting the parameter of a quantum torus

The quantum torus of a form `ω` with parameter `q` is the quantum torus of the opposite form
`-ω` with parameter `q⁻¹`: the relations `e a * e b = q ^ ω a b • e (a + b)` are the same. This
is how the quantum torus of a cluster seed, with its exchange matrix counted clockwise, is
identified with a Chekhov–Fock algebra, whose adjacency matrix is counted counterclockwise.

The finite products `(1 + q x)(1 + q³ x) ⋯ (1 + q^(2n-1) x)` for `q` and for `q⁻¹` are exchanged
by the rescaling `x ↦ q^(-2n) x`; hence an element `g` with `g x = q^(-2n) x g` passes through
the product for `q` as the product for `q⁻¹`. This turns the left multiplications of the
Chekhov–Fock coordinate changes into the right multiplications of quantum cluster mutations.

## Main definitions and results

* `Skein.QuantumTorus.invParamEquiv`, `Skein.QuantumTorus.FractionField.invParamEquiv`: the
  identification of the quantum tori, and of their skew fields of fractions.
* `Skein.dilogPoly_smul_neg`: `F_n(q^(-2n) x)` for `q` is `F_n(x)` for `q⁻¹`.
* `Skein.mul_dilogPoly_of_comm_neg`, `Skein.dilogPoly_inv_mul_of_comm_neg`: moving `g` through
  the products and through their inverses.
* `Skein.QuantumTorus.FractionField.toFractionField_e_mul_dilogPoly`,
  `Skein.QuantumTorus.FractionField.dilogPoly_inv_mul_toFractionField_e`: the same for the
  generators of the skew field of fractions of a quantum torus.
-/

namespace Skein

section Dilog

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- The factors for the parameter `q⁻¹` are factors for the parameter `q`. -/
theorem dilogFactor_inv_param (q : Kˣ) (x : D) (a : ℤ) :
    dilogFactor q⁻¹ x a = dilogFactor q x (-a - 1) := by
  unfold dilogFactor
  rw [inv_zpow']
  congr 4
  ring

/-- The product of the first `n` factors at `q ^ (-2 n) • x` for the parameter `q` is the product
of the first `n` factors at `x` for the parameter `q⁻¹`. -/
theorem dilogPoly_smul_neg (q : Kˣ) (x : D) (n : ℕ) :
    dilogPoly q (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) n = dilogPoly q⁻¹ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : dilogPoly q (((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x) (n + 1) =
        dilogPoly q (((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x) (1 + n) := by
      rw [add_comm]
    have h2 : ((q ^ (2 * ((1 : ℕ) : ℤ)) : Kˣ) : K) •
        (((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x) =
        ((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x := by
      rw [smul_smul, ← Units.val_mul, ← zpow_add]
      congr 4
      push_cast
      ring
    have h3 : dilogPoly q (((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x) 1 =
        dilogFactor q⁻¹ x n := by
      rw [dilogPoly_succ, dilogPoly_zero, one_mul, dilogFactor_inv_param]
      have h4 := dilogFactor_smul q x (-((n + 1 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)
      rw [h4]
      congr 1
      push_cast
      ring
    rw [h1, dilogPoly_add, h2, ih, h3, dilogPoly_succ]
    exact ((DilogTwist.commute_poly (DilogTwist.commute_factor (Commute.refl x) _).symm
      n).symm).eq

/-- If `g x = q ^ (-2 n) x g`, then moving `g` from the left to the right of the product of the
first `n` factors for the parameter `q` turns it into the product for the parameter `q⁻¹`. -/
theorem mul_dilogPoly_of_comm_neg {q : Kˣ} {x g : D} {n : ℕ}
    (h : g * x = (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) * g) :
    g * dilogPoly q x n = dilogPoly q⁻¹ x n * g := by
  rw [mul_dilogPoly_of_comm h, dilogPoly_smul_neg]

/-- If `g x = q ^ (-2 n) x g` and `g` is not zero, then moving `g` from the right to the left of
the inverse of the product of the first `n` factors for the parameter `q⁻¹`, when that product
is not zero, turns it into the inverse of the product for the parameter `q`. -/
theorem dilogPoly_inv_mul_of_comm_neg {q : Kˣ} {x g : D} {n : ℕ}
    (h : g * x = (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) * g)
    (hP : dilogPoly q⁻¹ x n ≠ 0) (hg : g ≠ 0) :
    (dilogPoly q⁻¹ x n)⁻¹ * g = g * (dilogPoly q x n)⁻¹ := by
  have h1 := mul_dilogPoly_of_comm_neg h
  have hQ : dilogPoly q x n ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact mul_ne_zero hP hg h1.symm
  rw [inv_mul_eq_iff_eq_mul₀ hP, ← mul_assoc, ← h1, mul_assoc, mul_inv_cancel₀ hQ, mul_one]

end Dilog

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω ω' : Λ →+ Λ →+ ℤ}

/-- The quantum torus of a form `ω` with parameter `q` is the quantum torus of the opposite form
with parameter `q⁻¹`, the generator `e a` going to the generator `e a`. -/
noncomputable def invParamEquiv (h : ∀ a b, ω' a b = -ω a b) :
    QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q⁻¹ ω' :=
  AlgEquiv.ofAlgHom
    (lift (fun a => e q⁻¹ ω' a) (fun a b => by rw [e_mul_e, h, inv_zpow', neg_neg])
      e_zero)
    (lift (fun a => e q ω a) (fun a b => by rw [e_mul_e, h, inv_zpow', neg_neg])
      e_zero)
    (algHom_ext fun a => by
      rw [AlgHom.comp_apply, lift_e, lift_e, AlgHom.id_apply])
    (algHom_ext fun a => by
      rw [AlgHom.comp_apply, lift_e, lift_e, AlgHom.id_apply])

/-- The identification of the quantum tori of `(q, ω)` and `(q⁻¹, -ω)` sends `e a` to `e a`. -/
theorem invParamEquiv_e (h : ∀ a b, ω' a b = -ω a b) (a : Λ) :
    invParamEquiv (R := R) (q := q) h (e q ω a) = e q⁻¹ ω' a :=
  lift_e _ _ _ a

namespace FractionField

variable [IsDomain R] [UniqueSums Λ]

/-- The skew field of fractions of the quantum torus of a form `ω` with parameter `q` is that of
the quantum torus of the opposite form with parameter `q⁻¹`. -/
noncomputable def invParamEquiv (h : ∀ a b, ω' a b = -ω a b) :
    FractionField R q ω ≃ₐ[R] FractionField R q⁻¹ ω' :=
  congr (QuantumTorus.invParamEquiv h)

/-- The identification of the skew fields of fractions of `(q, ω)` and `(q⁻¹, -ω)` sends the
generator `e a` to the generator `e a`. -/
theorem invParamEquiv_toFractionField_e (h : ∀ a b, ω' a b = -ω a b) (a : Λ) :
    invParamEquiv (R := R) (q := q) h (toFractionField q ω (e q ω a)) =
      toFractionField q⁻¹ ω' (e q⁻¹ ω' a) := by
  rw [invParamEquiv, congr_toFractionField, invParamEquiv_e]

variable {ω : Λ →+ Λ →+ ℤ}

/-- In the skew field of fractions of the quantum torus of an alternating form, the generator
`e u` passes from the left to the right of the product of the first `n` factors at `e v` for the
parameter `q`, where `ω u v = -n`, and turns it into the product for the parameter `q⁻¹`. -/
theorem toFractionField_e_mul_dilogPoly (hω : ∀ x, ω x x = 0) (u v : Λ) (n : ℕ)
    (h : ω u v = -(n : ℤ)) :
    toFractionField (R := R) q ω (e q ω u) * dilogPoly q (toFractionField q ω (e q ω v)) n =
      dilogPoly q⁻¹ (toFractionField q ω (e q ω v)) n * toFractionField q ω (e q ω u) := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  refine mul_dilogPoly_of_comm_neg ?_
  have h1 := hX.mul_comm' u v
  have h2 : ω u v - ω v u = 2 * (-(n : ℤ)) := by
    rw [form_antisymm hω v u, h]
    ring
  rw [h2] at h1
  rw [smul_mul_assoc]
  exact h1

/-- In the skew field of fractions of the quantum torus of an alternating form, the generator
`e u` passes from the right to the left of the inverse of the product of the first `n` factors at
`(e v)⁻¹` for the parameter `q⁻¹`, where `ω u v = n`, and turns it into the inverse of the
product for the parameter `q`. -/
theorem dilogPoly_inv_mul_toFractionField_e (hω : ∀ x, ω x x = 0) (u : Λ) {v : Λ} (hv : v ≠ 0)
    (n : ℕ) (h : ω u v = n) :
    (dilogPoly q⁻¹ (toFractionField (R := R) q ω (e q ω v))⁻¹ n)⁻¹ *
        toFractionField q ω (e q ω u) =
      toFractionField q ω (e q ω u) * (dilogPoly q (toFractionField q ω (e q ω v))⁻¹ n)⁻¹ := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  have hinv : (toFractionField (R := R) q ω (e q ω v))⁻¹ = toFractionField q ω (e q ω (-v)) :=
    (hX.map_neg hω v).symm
  rw [hinv]
  refine dilogPoly_inv_mul_of_comm_neg ?_ ?_ (hX.ne_zero u)
  · have h1 := hX.mul_comm' u (-v)
    have h2 : ω u (-v) - ω (-v) u = 2 * (-(n : ℤ)) := by
      rw [form_antisymm hω (-v) u, map_neg, h]
      ring
    rw [h2] at h1
    rw [smul_mul_assoc]
    exact h1
  · refine dilogPoly_ne_zero (fun a => ?_) n
    rw [dilogFactor_inv_param]
    exact dilogFactor_toFractionField_e_ne_zero (neg_ne_zero.mpr hv) _

end FractionField

end QuantumTorus

end Skein
