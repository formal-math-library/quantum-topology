/-
The skew derivations of the positive half of a quantum group satisfy the quantum Serre relations.
-/
import Canon.Lemmas.Links3.QuantumGroup.PositiveHalf
import Canon.Published3.QuantumGroup.PositiveHalfCounit
import Canon.Published3.QuantumGroup.PositiveHalfDerivation
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The skew derivations and the bilinear form of the positive half

The skew derivations `_i r` of the positive half of a quantum group satisfy the quantum Serre
relations, at every parameter.  So there is a bilinear form for which they are adjoint to the
multiplications by the generators.

The quantum Serre element of the operators `_i r` and `_j r` commutes up to a scalar with every
multiplication by a generator, and it kills `1`; so it is zero.

## Main statements

* `Published3.QuantumGroup.PositiveHalf.qSerre_der`
* `Published3.QuantumGroup.PositiveHalf.existsUnique_form`
-/

noncomputable section

open _root_.QuantumGroup Finset

namespace Published3.QuantumGroup.PositiveHalf

section Twisted

variable {k B : Type*} [CommRing k] [Ring B] [Algebra k B] {x z L : B} {p p' ρ ρ' : k}

private theorem twAd_mul_of_left (hp : p * p' = 1)
    (hx : x * L = 1 + p • (L * x)) (hz : z * L = ρ • (L * z)) (r : ℕ) :
    twAd x (serreTwists ρ' p' (r + 1)) z * L =
      (ρ * p ^ (r + 1)) • (L * twAd x (serreTwists ρ' p' (r + 1)) z) +
        (∑ s ∈ range (r + 1), (ρ * p ^ s - ρ' * p' ^ s)) • twAd x (serreTwists ρ' p' r) z := by
  induction r with
  | zero =>
    simp only [serreTwists_succ, serreTwists_zero, twAd_cons, twAd_nil, pow_zero, mul_one, zero_add,
      pow_one, sum_range_one]
    have h1 : x * z * L = ρ • ((1 + p • (L * x)) * z) := by
      rw [mul_assoc, hz, mul_smul_comm, ← mul_assoc, hx]
    have h2 : z * x * L = z + (p * ρ) • (L * z * x) := by
      rw [mul_assoc, hx, mul_add, mul_one, mul_smul_comm, ← mul_assoc, hz, smul_mul_assoc,
        smul_smul]
    rw [sub_mul, smul_mul_assoc, h1, h2]
    simp only [add_mul, one_mul, smul_mul_assoc, mul_sub, mul_smul_comm, smul_add, smul_sub,
      smul_smul, ← mul_assoc]
    match_scalars <;> ring
  | succ r ih =>
    rw [serreTwists_succ, twAd_cons, serreTwists_succ, twAd_cons] at *
    generalize twAd x (serreTwists ρ' p' r) z = V at *
    generalize hW : x * V - (ρ' * p' ^ r) • (V * x) = W at *
    have h1 : x * W * L = (ρ * p ^ (r + 1)) • ((1 + p • (L * x)) * W) +
        (∑ s ∈ range (r + 1), (ρ * p ^ s - ρ' * p' ^ s)) • (x * V) := by
      rw [mul_assoc, ih, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, hx]
    have h2 : W * x * L = W + p • ((ρ * p ^ (r + 1)) • (L * W * x) +
        (∑ s ∈ range (r + 1), (ρ * p ^ s - ρ' * p' ^ s)) • (V * x)) := by
      rw [mul_assoc, hx, mul_add, mul_one, mul_smul_comm, ← mul_assoc, ih, add_mul, smul_mul_assoc,
        smul_mul_assoc]
    have h3 : x * V = W + (ρ' * p' ^ r) • (V * x) := by rw [← hW, sub_add_cancel]
    rw [sub_mul, smul_mul_assoc, h1, h2, h3, sum_range_succ _ (r + 1)]
    generalize ∑ s ∈ range (r + 1), (ρ * p ^ s - ρ' * p' ^ s) = S
    simp only [add_mul, one_mul, smul_mul_assoc, mul_sub, mul_smul_comm, ← mul_assoc]
    match_scalars
    · ring
    · ring
    · linear_combination (-S * ρ' * p' ^ r) * hp
    · ring

private theorem twAd_mul_of_right (hρ : ρ * ρ' = 1) (hx : x * L = ρ • (L * x))
    (hz : z * L = 1 + p • (L * z)) (r : ℕ) :
    twAd x (serreTwists ρ' p' (r + 1)) z * L =
      (ρ ^ (r + 1) * p) • (L * twAd x (serreTwists ρ' p' (r + 1)) z) := by
  induction r with
  | zero =>
    simp only [serreTwists_succ, serreTwists_zero, twAd_cons, twAd_nil, pow_zero, mul_one, zero_add,
      pow_one]
    have h1 : x * z * L = x + (p * ρ) • (L * x * z) := by
      rw [mul_assoc, hz, mul_add, mul_one, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc,
        smul_smul]
    have h2 : z * x * L = ρ • ((1 + p • (L * z)) * x) := by
      rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, hz]
    rw [sub_mul, smul_mul_assoc, h1, h2]
    simp only [add_mul, one_mul, smul_mul_assoc, mul_sub, mul_smul_comm, ← mul_assoc]
    match_scalars
    · linear_combination -hρ
    · ring
    · ring
  | succ r ih =>
    rw [serreTwists_succ, twAd_cons]
    generalize twAd x (serreTwists ρ' p' (r + 1)) z = W at *
    have h1 : x * W * L = (ρ ^ (r + 1) * p) • (ρ • (L * x) * W) := by
      rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, hx]
    have h2 : W * x * L = ρ • ((ρ ^ (r + 1) * p) • (L * W) * x) := by
      rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, ih]
    rw [sub_mul, smul_mul_assoc, h1, h2]
    simp only [smul_mul_assoc, mul_sub, mul_smul_comm, ← mul_assoc]
    match_scalars <;> ring

private theorem twAd_mul_of_comm {a b : k} (hx : x * L = a • (L * x)) (hz : z * L = b • (L * z))
    (ts : List k) : twAd x ts z * L = (a ^ ts.length * b) • (L * twAd x ts z) := by
  induction ts with
  | nil => simpa using hz
  | cons t ts ih =>
    rw [twAd_cons]
    generalize twAd x ts z = W at *
    have h1 : x * W * L = (a ^ ts.length * b) • (a • (L * x) * W) := by
      rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, hx]
    have h2 : W * x * L = a • ((a ^ ts.length * b) • (L * W) * x) := by
      rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, ih]
    rw [sub_mul, smul_mul_assoc, h1, h2, List.length_cons]
    simp only [smul_mul_assoc, mul_sub, mul_smul_comm, ← mul_assoc]
    match_scalars <;> ring

end Twisted

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {C : CartanDatum I}

private theorem derHom_apply_one (i : I) (y : PositiveHalf k q C) : derHom k q C i y 1 1 = y := by
  induction y using induction_left with
  | one => simp
  | smul c y hy => rw [map_smul, Matrix.smul_apply, hy]
  | add x y hx hy => rw [map_add, Matrix.add_apply, hx, hy]
  | theta_mul j y hy =>
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hy, derHom, lift_theta]
    simp

open Classical in
/-- The skew derivation `_i r` and multiplication by a generator from the left. -/
theorem der_theta_mul (i j : I) (y : PositiveHalf k q C) :
    der k q C i (theta k q C j * y) = (if j = i then y else 0) +
      ((q ^ C.pairing i j : kˣ) : k) • (theta k q C j * der k q C i y) := by
  change derHom k q C i _ 0 1 = _ + _ • (_ * derHom k q C i y 0 1)
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, derHom_apply_one, add_comm]
  nth_rw 1 2 [derHom]
  rw [lift_theta]
  split_ifs <;> simp

private theorem der_one (i : I) : der k q C i 1 = 0 := by
  change derHom k q C i 1 0 1 = 0
  simp

private theorem twAd_apply {M : Type*} [AddCommGroup M] [Module k M] {x z : Module.End k M} {u : M}
    (hx : x u = 0) (hz : z u = 0) (ts : List k) : twAd x ts z u = 0 := by
  induction ts with
  | nil => exact hz
  | cons t ts ih => simp [ih, hx]

private theorem der_mul_mulLeft_self (i : I) :
    (der k q C i * LinearMap.mulLeft k (theta k q C i) : Module.End k _) =
      1 + ((q ^ C.pairing i i : kˣ) : k) • (LinearMap.mulLeft k (theta k q C i) * der k q C i) :=
  LinearMap.ext fun y => (der_theta_mul i i y).trans (by rw [if_pos rfl]; rfl)

private theorem der_mul_mulLeft_ne {i j : I} (h : j ≠ i) :
    (der k q C i * LinearMap.mulLeft k (theta k q C j) : Module.End k _) =
      ((q ^ C.pairing i j : kˣ) : k) • (LinearMap.mulLeft k (theta k q C j) * der k q C i) :=
  LinearMap.ext fun y => (der_theta_mul i j y).trans (by rw [if_neg h, zero_add]; rfl)

/-- The skew derivations `_i r` satisfy the quantum Serre relations. -/
theorem qSerre_der {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (der k q C i : Module.End k _) (der k q C j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := Uq.serreExp_eq (C := C) hij
  have hi : q ^ C.pairing i i = (q ^ C.d i) ^ (2 : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag, zpow_mul, zpow_natCast]
  have hj : q ^ C.pairing i j = (q ^ C.d i) ^ (-(m : ℤ)) := by
    rw [CartanDatum.pairing, zpow_mul, zpow_natCast, hm', neg_neg]
  set v := q ^ C.d i
  set x : Module.End k (PositiveHalf k q C) := der k q C i with hx
  set z : Module.End k (PositiveHalf k q C) := der k q C j with hz
  have hp : ((v ^ (2 : ℤ) : kˣ) : k) * ((v ^ (-2 : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hρ : ((v ^ (-(m : ℤ)) : kˣ) : k) * ((v ^ (m : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hT : qSerre k v (C.serreExp i j) x z =
      twAd x (serreTwists ((v ^ (m : ℤ) : kˣ) : k) ((v ^ (-2 : ℤ) : kˣ) : k) (m + 1)) z := by
    have h1 : ((v ^ (m : ℤ) : kˣ) : k) =
        ((v ^ (1 - ((m + 1 : ℕ) : ℤ)) : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ m := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [hm, qSerre_eq_twAd, h1]
    exact (twAd_perm _ _ (serreTwists_perm _ _ _ hp m)).symm
  rw [hT]
  set T := twAd x (serreTwists ((v ^ (m : ℤ) : kˣ) : k) ((v ^ (-2 : ℤ) : kˣ) : k) (m + 1)) z
  have hL : ∀ l, ∃ c : k, T * LinearMap.mulLeft k (theta k q C l) =
      c • (LinearMap.mulLeft k (theta k q C l) * T) := by
    intro l
    by_cases hli : l = i
    · subst hli
      have h1 := der_mul_mulLeft_self (k := k) (q := q) (C := C) l
      have h2 := der_mul_mulLeft_ne (k := k) (q := q) (C := C) hij
      rw [hi] at h1
      rw [CartanDatum.pairing, ← C.symm, ← CartanDatum.pairing, hj] at h2
      have h := twAd_mul_of_left (ρ' := ((v ^ (m : ℤ) : kˣ) : k)) hp h1 h2 m
      have h0 : ∑ s ∈ range (m + 1), (((v ^ (-(m : ℤ)) : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ s -
          ((v ^ (m : ℤ) : kˣ) : k) * ((v ^ (-2 : ℤ) : kˣ) : k) ^ s) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero, ← sum_range_reflect]
        refine sum_congr rfl fun s hs => ?_
        have hs' := mem_range_succ_iff.mp hs
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add,
          ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 2
        push_cast [Nat.add_sub_cancel, Nat.cast_sub hs']
        ring
      exact ⟨_, h.trans (by rw [h0, zero_smul, add_zero])⟩
    by_cases hlj : l = j
    · subst hlj
      have h1 := der_mul_mulLeft_ne (k := k) (q := q) (C := C) hij.symm
      rw [hj] at h1
      exact ⟨_, twAd_mul_of_right hρ h1 (der_mul_mulLeft_self l) m⟩
    · exact ⟨_, twAd_mul_of_comm (der_mul_mulLeft_ne hli) (der_mul_mulLeft_ne hlj) _⟩
  refine LinearMap.ext fun y => (?_ : T y = 0)
  induction y using induction_left with
  | one => exact twAd_apply (der_one i) (der_one j) _
  | smul c y hy => rw [map_smul, hy, smul_zero]
  | add y y' hy hy' => rw [map_add, hy, hy', add_zero]
  | theta_mul l y hy =>
    obtain ⟨c, hc⟩ := hL l
    refine (DFunLike.congr_fun hc y).trans ?_
    change c • (theta k q C l * T y) = 0
    rw [hy, mul_zero, smul_zero]

/-- The algebra map `θ_i ↦ _i r` to the opposite of the operators on the positive half. -/
private def derAction : PositiveHalf k q C →ₐ[k] (Module.End k (PositiveHalf k q C))ᵐᵒᵖ :=
  lift k q C (fun i => MulOpposite.op (der k q C i)) fun _ _ hij =>
    qSerre_op_eq_zero _ _ (qSerre_der hij)

private theorem derAction_theta_mul (i : I) (x y : PositiveHalf k q C) :
    (derAction (theta k q C i * x)).unop y = (derAction x).unop (der k q C i y) := by
  rw [map_mul, derAction, lift_theta]
  rfl

/-- There is exactly one symmetric bilinear form on the positive half with `(1, 1) = 1` for which
multiplication by `θ_i` from the left and the skew derivation `_i r` are adjoint. -/
theorem existsUnique_form :
    ∃! B : LinearMap.BilinForm k (PositiveHalf k q C), (∀ x y, B x y = B y x) ∧ B 1 1 = 1 ∧
      ∀ i x y, B (theta k q C i * x) y = B x (der k q C i y) := by
  have h0 : ∀ B : LinearMap.BilinForm k (PositiveHalf k q C), (∀ x y, B x y = B y x) ∧ B 1 1 = 1 ∧
      (∀ i x y, B (theta k q C i * x) y = B x (der k q C i y)) → ∀ y, B 1 y = counit k q C y := by
    rintro B ⟨hs, h1, h⟩ y
    induction y using induction_left with
    | one => rw [h1, map_one]
    | smul c y hy => rw [map_smul, hy, map_smul]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | theta_mul i y hy =>
      rw [hs, h, der_one, map_zero, map_mul, counit, lift_theta, zero_mul]
  let B : LinearMap.BilinForm k (PositiveHalf k q C) :=
    LinearMap.mk₂ k (fun x y => counit k q C ((derAction x).unop y)) (by simp) (by simp) (by simp)
      (by simp)
  have hB : ∀ i x y, B (theta k q C i * x) y = B x (der k q C i y) := fun i x y =>
    congrArg (counit k q C) (derAction_theta_mul i x y)
  have hB1 : ∀ y, B 1 y = counit k q C y := fun y => by
    change counit k q C ((derAction 1).unop y) = _
    rw [map_one]
    rfl
  have hBr : ∀ i x y, B x (theta k q C i * y) = B (der k q C i x) y := by
    classical
    intro i x
    induction x using induction_left with
    | one =>
      intro y
      rw [hB1, map_mul, counit, lift_theta, zero_mul, der_one, map_zero, LinearMap.zero_apply]
    | smul c x hx =>
      intro y
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]
    | add x x' hx hx' =>
      intro y
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
    | theta_mul j x hx =>
      intro y
      rw [hB, der_theta_mul, der_theta_mul, map_add, map_smul, hx, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, hB, CartanDatum.pairing, C.symm,
        CartanDatum.pairing]
      congr 1
      by_cases h : j = i
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), map_zero, map_zero, LinearMap.zero_apply]
  refine ⟨B, ⟨fun x => ?_, ?_, hB⟩, fun B' hB' => ?_⟩
  · induction x using induction_left with
    | one =>
      intro y
      induction y using induction_left with
      | one => rfl
      | smul c y hy => rw [map_smul, map_smul, hy, LinearMap.smul_apply]
      | add y y' hy hy' => rw [map_add, map_add, hy, hy', LinearMap.add_apply]
      | theta_mul i y hy => rw [hBr, hB]; simp [der_one]
    | smul c x hx => intro y; rw [map_smul, map_smul, LinearMap.smul_apply, hx]
    | add x x' hx hx' => intro y; rw [map_add, map_add, LinearMap.add_apply, hx, hx']
    | theta_mul i x hx => intro y; rw [hB, hBr, hx]
  · rw [hB1, map_one]
  · refine LinearMap.ext fun x => ?_
    induction x using induction_left with
    | one => exact LinearMap.ext fun y => (h0 B' hB' y).trans (hB1 y).symm
    | smul c x hx => rw [map_smul, hx, map_smul]
    | add x x' hx hx' => rw [map_add, hx, hx', map_add]
    | theta_mul i x hx =>
      exact LinearMap.ext fun y => by rw [hB, hB'.2.2, hx]

end Published3.QuantumGroup.PositiveHalf

end
