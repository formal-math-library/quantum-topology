/-
The pentagon identity of five negative tetrahedra.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Orthogonality
import Canon.Lemmas.SpineCalculus.Dilogarithm.Pentagon

/-!
# The mirror pentagon identity

The pentagon identity is an equality of products of operators on three legs.  As the symmetrised
dilogarithms of opposite sign and charge are inverse to each other, inverting both sides gives the
identity of the mirror configuration, in which all five tetrahedra are negative.

## Main definitions

* `SpineCalculus.Dilogarithm.legs01`, `legs02`, `legs12`: a two-leg tensor acting on three legs.

## Main results

* `SpineCalculus.Dilogarithm.dilogEntry_pentagon_neg`: the mirror identity.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

/-- A tensor acting on the first two of three legs. -/
def legs01 (S : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) :
    Matrix (ZMod N × ZMod N × ZMod N) (ZMod N × ZMod N × ZMod N) ℂ :=
  of fun x y => if x.2.2 = y.2.2 then S x.1 x.2.1 y.1 y.2.1 else 0

/-- A tensor acting on the outer two of three legs. -/
def legs02 (S : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) :
    Matrix (ZMod N × ZMod N × ZMod N) (ZMod N × ZMod N × ZMod N) ℂ :=
  of fun x y => if x.2.1 = y.2.1 then S x.1 x.2.2 y.1 y.2.2 else 0

/-- A tensor acting on the last two of three legs. -/
def legs12 (S : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) :
    Matrix (ZMod N × ZMod N × ZMod N) (ZMod N × ZMod N × ZMod N) ℂ :=
  of fun x y => if x.1 = y.1 then S x.2.1 x.2.2 y.2.1 y.2.2 else 0

/-- Tensors inverse to each other are inverse on any two of three legs. -/
theorem legs_mul_transpose {S T : ZMod N → ZMod N → ZMod N → ZMod N → ℂ}
    (h : ∀ α β α' β', ∑ γ, ∑ δ, S α β γ δ * T α' β' γ δ = if α = α' ∧ β = β' then 1 else 0) :
    legs01 S * (legs01 T)ᵀ = 1 ∧ legs02 S * (legs02 T)ᵀ = 1 ∧ legs12 S * (legs12 T)ᵀ = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  · simp only [legs01, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    by_cases hc : c' = c
    · subst hc
      simp [h, one_apply]
    · simp [one_apply, Ne.symm hc]
  · simp only [legs02, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, mul_ite, mul_zero]
    by_cases hb : b = b'
    · subst hb
      rw [sum_congr rfl fun x _ => sum_eq_single b (fun y _ hy => by simp [Ne.symm hy])
        (fun hh => absurd (mem_univ b) hh)]
      simp [h, one_apply]
    · rw [sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => by
        split_ifs <;> simp_all]
      simp [hb, one_apply]
  · simp only [legs12, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, mul_ite, mul_zero]
    by_cases ha : a = a'
    · subst ha
      rw [sum_eq_single a (fun y _ hy => by simp [Ne.symm hy]) (fun hh => absurd (mem_univ a) hh)]
      simp [h, one_apply]
    · rw [sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => by
        split_ifs <;> simp_all]
      simp [ha, one_apply]

/-- The entries of a product on the legs `01`, `02`, `12`. -/
theorem legs_mul_three (A B C : ZMod N → ZMod N → ZMod N → ZMod N → ℂ)
    (α β γ ε φ δ : ZMod N) :
    (legs01 A * legs02 B * legs12 C : Matrix _ _ ℂ) (α, β, γ) (ε, φ, δ) =
      ∑ m, ∑ n, ∑ k, A α β m n * B m γ ε k * C n k φ δ := by
  have h2 : ∀ x y z, (legs01 A * legs02 B : Matrix _ _ ℂ) (α, β, γ) (x, y, z) =
      ∑ m, A α β m y * B m γ x z := fun x y z => by
    simp [legs01, legs02, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
  rw [mul_apply]
  simp only [Fintype.sum_prod_type, h2, legs12, of_apply, mul_ite, mul_zero, sum_mul]
  rw [sum_eq_single ε (fun x _ hx => by simp [hx]) (fun hh => absurd (mem_univ ε) hh)]
  simp only [if_true]
  rw [sum_comm_cycle]

/-- The entries of a product on the legs `12`, `01`. -/
theorem legs_mul_two (A B : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) (α β γ ε φ δ : ZMod N) :
    (legs12 A * legs01 B : Matrix _ _ ℂ) (α, β, γ) (ε, φ, δ) =
      ∑ g, A β γ g δ * B α g ε φ := by
  simp [legs12, legs01, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, sum_ite_eq,
    sum_ite_eq']

/-- The symmetrised dilogarithm depends on the sign only as a proposition. -/
theorem dilogEntry_congr {P P' : Prop} [Decidable P] [Decidable P'] (h : P ↔ P') (q : Fin 3 → ℂ)
    (c₀ c₁ : ℤ) (α β γ δ : ZMod N) :
    dilogEntry N P q c₀ c₁ α β γ δ = dilogEntry N P' q c₀ c₁ α β γ δ := by
  simp only [dilogEntry, chargeKernel, h]

/-- The charged pentagon identity for five negative tetrahedra. -/
theorem dilogEntry_pentagon_neg (hN : Odd N) {q : Fin 5 → Fin 3 → ℂ} {u v : Fin 5 → ℂ}
    (hqu : ∀ t, q t 1 / -(q t 2) = u t) (hqv : ∀ t, q t 0 / -(q t 2) = v t)
    (hc : ∀ t, u t ^ N + v t ^ N = 1) (hu : ∀ t, u t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) {a b : Fin 5 → ℤ}
    (ha1 : a 1 = a 2 + a 0) (ha3 : a 3 = a 4 + a 2) (hb1 : b 1 = b 0 + a 4)
    (hb3 : b 3 = b 4 + a 0) (hb2 : b 2 = b 1 + b 3) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, dilogEntry N False (q 4) (a 4) (b 4) α β m n *
          dilogEntry N False (q 2) (a 2) (b 2) m γ ε k *
            dilogEntry N False (q 0) (a 0) (b 0) n k φ δ =
        ξ * ∑ g, dilogEntry N False (q 1) (a 1) (b 1) β γ g δ *
          dilogEntry N False (q 3) (a 3) (b 3) α g ε φ := by
  obtain ⟨ξ, hξ, h⟩ := dilogEntry_pentagon hN hqu hqv hc hu hv hu1 hu3 hv0 hv4 hv2
    (a := -a) (b := -b)
    (by simp only [Pi.neg_apply, ha1]; ring) (by simp only [Pi.neg_apply, ha3]; ring)
    (by simp only [Pi.neg_apply, hb1]; ring) (by simp only [Pi.neg_apply, hb3]; ring)
    (by simp only [Pi.neg_apply, hb2]; ring)
  let S := fun t => dilogEntry N True (q t) (-(a t)) (-(b t))
  let T := fun t => dilogEntry N False (q t) (a t) (b t)
  have q2 : ∀ t, q t 2 ≠ 0 := fun t e => hu t (by rw [← hqu, e, neg_zero, div_zero])
  have hroot : ∀ t, q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0 := fun t => by
    have hh := hc t
    rw [← hqu, ← hqv, div_pow, div_pow, ← add_div, hN.neg_pow,
      div_eq_one_iff_eq (neg_ne_zero.2 (pow_ne_zero _ (q2 t)))] at hh
    linear_combination hh
  have orth : ∀ t, ∀ α β α' β', ∑ γ, ∑ δ, S t α β γ δ * T t α' β' γ δ =
      if α = α' ∧ β = β' then 1 else 0 := fun t α β α' β' => by
    simpa [S, T] using dilogEntry_orthogonal_upper (c₀ := -(a t)) (c₁ := -(b t)) hN (hroot t)
      (fun e => hv t (by rw [← hqv, e, zero_div])) (fun e => hu t (by rw [← hqu, e, zero_div]))
      (q2 t) trivial not_false α β α' β'
  set X := legs01 (S 4) * legs02 (S 2) * legs12 (S 0)
  set X' := legs12 (S 1) * legs01 (S 3)
  set Y := legs01 (T 4) * legs02 (T 2) * legs12 (T 0)
  set Y' := legs12 (T 1) * legs01 (T 3)
  have hX : X = ξ • X' := by
    ext ⟨α, β, γ⟩ ⟨ε, φ, δ⟩
    simp only [X, X', legs_mul_three, Matrix.smul_apply, legs_mul_two, smul_eq_mul]
    exact h α β γ ε φ δ
  have hXY : X * Yᵀ = 1 := by
    simp only [X, Y, transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (legs12 (S 0)),
      (legs_mul_transpose (orth 0)).2.2, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (legs02 (S 2)), (legs_mul_transpose (orth 2)).2.1, Matrix.one_mul,
      (legs_mul_transpose (orth 4)).1]
  have hXY' : X' * Y'ᵀ = 1 := by
    simp only [X', Y', transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (legs01 (S 3)),
      (legs_mul_transpose (orth 3)).1, Matrix.one_mul, (legs_mul_transpose (orth 1)).2.2]
  have hξ0 : ξ ≠ 0 := fun e => by simp [e, NeZero.ne N] at hξ
  have hY : Yᵀ = ξ⁻¹ • Y'ᵀ := by
    refine (left_inv_eq_right_inv (mul_eq_one_comm.1 hXY) ?_)
    rw [hX, Matrix.smul_mul, Matrix.mul_smul, hXY', smul_smul, mul_inv_cancel₀ hξ0, one_smul]
  refine ⟨ξ⁻¹, by rw [inv_pow, hξ, inv_one], fun α β γ ε φ δ => ?_⟩
  have e := congrFun (congrFun (congrArg Matrix.transpose hY) (α, β, γ)) (ε, φ, δ)
  simp only [transpose_smul, transpose_transpose, Y, Y', Matrix.smul_apply, legs_mul_three,
    legs_mul_two, smul_eq_mul] at e
  exact e

end SpineCalculus.Dilogarithm

end
