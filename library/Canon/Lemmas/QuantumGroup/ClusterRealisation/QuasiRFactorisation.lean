import Canon.Lemmas.PowerSeries.NoncommutativeDilog
import Canon.Lemmas.QuantumGroup.TypeAStraightening.RootVectors
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Factorisation of the product over root vectors into one dilogarithm per letter

Let `E`, `F` be two commuting families satisfying the quantum Serre relations of type `A` in the
algebra of power series over an algebra `A`, the `F i` without constant term. The product over
the intervals `[a, b]`, in lexicographic order, of the quantum dilogarithms of
`-(E_[a, b] * F_[a, b])` is `theta`. An element `y` that `q`-commutes with every `F j` as a new
first letter of the node `i` is absorbed by a pentagon for each shorter interval ending before
`i`: `dilog q (-(E i * y)) * theta F = theta (F + δ i y)`. Hence for the Feigin family
`F j = ∑ y` of a word of letters the product is the product of one dilogarithm for each letter,
in the order of the word.

## Main results

* `IsChainSerre.update_add`: the Serre relations after a new first letter.
* `dilog_mul_theta`: the absorption of one letter.
* `wordProd_eq_theta`: the factorisation for a word.
-/

open PowerSeries NoncommutativeDilog QuantumGroup.TypeAStraightening

namespace QuasiRFactorisation

variable {k : Type*} [Field k] (q : k) {A : Type*} [Ring A] [Algebra k A]

/-- The scalar by which an earlier letter of the node `i` commutes past a letter of the node
`j`: `q` to the power minus the Cartan entry. -/
def letterScalar (i j : ℕ) : k :=
  if i = j then (q ^ 2)⁻¹ else if i + 1 = j ∨ j + 1 = i then q else 1

/-- The root vectors of the lowering family, normalised so that the argument of the factor of an
interval is that of the `q`-brackets divided by `q - q⁻¹`: `(-q⁻¹ / (q - q⁻¹) ^ 2) ^ d` times the
iterated `q`-commutator. -/
noncomputable def lowerRootVector (F : ℕ → A⟦X⟧) (a d : ℕ) : A⟦X⟧ :=
  (-q⁻¹ * ((q - q⁻¹) ^ 2)⁻¹) ^ d • rootVec q F a d

/-- The factor of the interval `[a, a + d]`. -/
noncomputable def rootFactor (E F : ℕ → A⟦X⟧) (a d : ℕ) : A⟦X⟧ :=
  dilog q (-(rootVec q E a d * lowerRootVector q F a d))

/-- The product of the factors of the intervals `[a, a + d]`, `d < m`, in increasing order. -/
noncomputable def rowProd (E F : ℕ → A⟦X⟧) (a : ℕ) : ℕ → A⟦X⟧
  | 0 => 1
  | m + 1 => rowProd E F a m * rootFactor q E F a m

/-- The product of the rows `a < m` of the triangle of intervals inside `[0, n)`. -/
noncomputable def thetaUpTo (E F : ℕ → A⟦X⟧) (n : ℕ) : ℕ → A⟦X⟧
  | 0 => 1
  | m + 1 => thetaUpTo E F n m * rowProd q E F m (n - m)

/-- The product over all intervals inside `[0, n)`, in lexicographic order, of the dilogarithms
of the root vectors. -/
noncomputable def theta (E F : ℕ → A⟦X⟧) (n : ℕ) : A⟦X⟧ :=
  thetaUpTo q E F n n

variable {q}

/-- Products of commuting pairs `q`-commute by the product of the two scalars. -/
theorem neg_mul_neg_of_comm {R : Type*} [Ring R] [Algebra k R] {e e' f f' : R} {a b : k}
    (hef' : Commute e f') (he'f : Commute e' f) (he : e * e' = a • (e' * e))
    (hf : f * f' = b • (f' * f)) :
    -(e * f) * -(e' * f') = (a * b) • (-(e' * f') * -(e * f)) := by
  rw [neg_mul_neg, neg_mul_neg, mul_assoc, ← mul_assoc f, ← he'f.eq, mul_assoc, hf, mul_smul_comm,
    mul_smul_comm, ← mul_assoc, he, smul_mul_assoc, smul_smul, mul_comm b, mul_assoc, ← mul_assoc e,
    hef'.eq, mul_assoc, ← mul_assoc]

/-- An element that `q`-commutes with two elements `q`-commutes with their `q`-commutator. -/
theorem mul_qComm_of_comm {R : Type*} [Ring R] [Algebra k R] {y x z : R} {c d : k}
    (hx : y * x = c • (x * y)) (hz : y * z = d • (z * y)) :
    y * qComm q x z = (c * d) • (qComm q x z * y) := by
  have h : ∀ {x z : R} {c d : k}, y * x = c • (x * y) → y * z = d • (z * y) →
      y * (x * z) = (c * d) • (x * z * y) := fun {x z c d} hx hz => by
    rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hz, mul_smul_comm, smul_smul, ← mul_assoc]
  rw [qComm, mul_sub, mul_smul_comm, h hx hz, h hz hx, sub_mul, smul_sub, smul_mul_assoc,
    smul_smul, smul_smul]
  congr 2
  ring

/-- An element commuting with all members of a family commutes with its root vectors. -/
theorem commute_rootVector {R : Type*} [Ring R] [Algebra k R] {x : R} {G : ℕ → R}
    (h : ∀ i, Commute x (G i)) (a : ℕ) : ∀ d, Commute x (rootVec q G a d) := by
  intro d
  induction d with
  | zero => rw [rootVec.eq_1]; exact h a
  | succ d ih => rw [rootVec.eq_2]; exact commute_qComm q ih (h _)

/-- The root vectors of a family without constant terms have no constant term. -/
theorem constantCoeff_rootVector {G : ℕ → A⟦X⟧} (h : ∀ i, constantCoeff (G i) = 0) (a d : ℕ) :
    constantCoeff (rootVec q G a d) = 0 := by
  induction d with
  | zero => rw [rootVec.eq_1]; exact h a
  | succ d ih =>
    rw [rootVec.eq_2, qComm, ← coeff_zero_eq_constantCoeff_apply, map_sub,
      LinearMap.map_smul_of_tower,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, ih,
      h, zero_mul, smul_zero, sub_zero]

/-- Two families that agree on an interval have the same root vector there. -/
theorem rootVector_congr {R : Type*} [Ring R] [Algebra k R] {G G' : ℕ → R} {a : ℕ} :
    ∀ {d}, (∀ j, a ≤ j → j ≤ a + d → G j = G' j) →
      rootVec q G a d = rootVec q G' a d := by
  intro d
  induction d with
  | zero => intro h; rw [rootVec.eq_1, rootVec.eq_1]; exact h a le_rfl (by omega)
  | succ d ih =>
    intro h
    rw [rootVec.eq_2, rootVec.eq_2, ih fun j hj hj' => h j hj (by omega),
      h (a + d + 1) (by omega) (by omega)]

/-- The root vectors of the zero family vanish. -/
theorem rootVector_of_forall_eq_zero {R : Type*} [Ring R] [Algebra k R] {G : ℕ → R}
    (h : ∀ j, G j = 0) (a d : ℕ) : rootVec q G a d = 0 := by
  induction d with
  | zero => rw [rootVec.eq_1]; exact h a
  | succ d ih => rw [rootVec.eq_2, ih, qComm]; simp

/-- A letter of the node `i` in front of a family `F`: the relations that it satisfies. -/
structure IsLetter (q : k) (F : ℕ → A⟦X⟧) (i : ℕ) (y : A⟦X⟧) : Prop where
  constantCoeff_eq : constantCoeff y = 0
  mul_comm : ∀ j, y * F j = letterScalar q i j • (F j * y)

namespace IsLetter

variable {F : ℕ → A⟦X⟧} {i : ℕ} {y : A⟦X⟧} (hy : IsLetter q F i y)
include hy

/-- The relation of a letter with the family at its own node. -/
theorem mul_self (hq0 : q ≠ 0) : F i * y = q ^ 2 • (y * F i) := by
  rw [hy.mul_comm i, letterScalar, if_pos rfl, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq0),
    one_smul]

/-- The relation of a letter with the family at a neighbouring node. -/
theorem mul_adj {j : ℕ} (h : i + 1 = j ∨ j + 1 = i) : y * F j = q • (F j * y) := by
  rw [hy.mul_comm j, letterScalar, if_neg (by omega), if_pos h]

/-- A letter commutes with the family at distant nodes. -/
theorem commute_far {j : ℕ} (h : i + 1 < j ∨ j + 1 < i) : Commute y (F j) := by
  rw [Commute, SemiconjBy, hy.mul_comm j, letterScalar, if_neg (by omega), if_neg (by omega),
    one_smul]

/-- A letter commutes with the root vectors of distant intervals. -/
theorem commute_rootVector_far {a : ℕ} :
    ∀ {d}, (i + 1 < a ∨ a + d + 1 < i) → Commute y (rootVec q F a d) := by
  intro d
  induction d with
  | zero => intro h; rw [rootVec.eq_1]; exact hy.commute_far (by omega)
  | succ d ih =>
    intro h
    rw [rootVec.eq_2]
    exact commute_qComm q (ih (by omega)) (hy.commute_far (by omega))

/-- A letter passes the root vector of an interval ending just before its node by `q`. -/
theorem mul_rootVector_before {a d : ℕ} (h : a + d + 1 = i) :
    y * rootVec q F a d = q • (rootVec q F a d * y) := by
  cases d with
  | zero => rw [rootVec.eq_1]; exact hy.mul_adj (by omega)
  | succ d =>
    rw [rootVec.eq_2, mul_qComm_of_comm (q := q) (x := rootVec q F a d) (c := 1)
      (by rw [one_smul]; exact hy.commute_rootVector_far (by omega))
      (hy.mul_adj (by omega : i + 1 = a + d + 1 ∨ a + d + 1 + 1 = i)), one_mul]

/-- A letter passes the root vector of an interval ending at its node by `q⁻¹`. -/
theorem mul_rootVector_end (hq0 : q ≠ 0) {a d : ℕ} (h : a + d + 1 = i) :
    y * rootVec q F a (d + 1) = q⁻¹ • (rootVec q F a (d + 1) * y) := by
  have hi : y * F i = (q ^ 2)⁻¹ • (F i * y) := by
    rw [hy.mul_comm i, letterScalar, if_pos rfl]
  rw [rootVec.eq_2, h, mul_qComm_of_comm (q := q) (hy.mul_rootVector_before h) hi]
  congr 1
  field_simp

/-- A letter commutes with the root vector of an interval containing its node in the interior. -/
theorem commute_rootVector_interior (hq0 : q ≠ 0) {a : ℕ} (ha : a < i) :
    ∀ {d}, i ≤ a + d → Commute y (rootVec q F a (d + 1)) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro h
    rw [rootVec.eq_2 (d := d + 1)]
    rcases Nat.lt_or_ge i (a + d + 1) with h1 | h1
    · exact commute_qComm q (ih (by omega)) (hy.commute_far (by omega))
    · obtain rfl : i = a + d + 1 := by omega
      rw [Commute, SemiconjBy, mul_qComm_of_comm (q := q) (hy.mul_rootVector_end hq0 rfl)
        (hy.mul_adj (by omega : a + d + 1 + 1 = a + (d + 1) + 1 ∨ _)), inv_mul_cancel₀ hq0,
        one_smul]

/-- A letter passes the lowering root vector of an interval ending just before its node by
`q`. -/
theorem mul_lower_before {a d : ℕ} (h : a + d + 1 = i) :
    y * lowerRootVector q F a d = q • (lowerRootVector q F a d * y) := by
  rw [lowerRootVector, mul_smul_comm, hy.mul_rootVector_before h, smul_comm, smul_mul_assoc]

/-- A letter passes the lowering root vector of an interval ending at its node by `q⁻¹`. -/
theorem lower_end_mul (hq0 : q ≠ 0) {a d : ℕ} (h : a + d + 1 = i) :
    lowerRootVector q F a (d + 1) * y = q • (y * lowerRootVector q F a (d + 1)) := by
  rw [lowerRootVector, mul_smul_comm, hy.mul_rootVector_end hq0 h, smul_mul_assoc, smul_smul,
    smul_smul]
  congr 1
  field_simp

/-- The Serre relations hold for the family with the letter added at its node. -/
theorem serre_update (hq0 : q ≠ 0) (hF : IsChainSerre q F) :
    IsChainSerre q (Function.update F i (F i + y)) := by
  set G := Function.update F i (F i + y) with hG
  have hi : G i = F i + y := Function.update_self ..
  have hne : ∀ j, j ≠ i → G j = F j := fun j hj => Function.update_of_ne hj ..
  have main : ∀ j, (i + 1 = j ∨ j + 1 = i) →
      F i * F i * F j + F j * F i * F i = (q + q⁻¹) • (F i * F j * F i) →
      F j * F j * F i + F i * F j * F j = (q + q⁻¹) • (F j * F i * F j) →
      (F i + y) * (F i + y) * F j + F j * (F i + y) * (F i + y) =
          (q + q⁻¹) • ((F i + y) * F j * (F i + y)) ∧
        F j * F j * (F i + y) + (F i + y) * F j * F j =
          (q + q⁻¹) • (F j * (F i + y) * F j) := by
    intro j hj h1 h2
    have hs := hy.mul_self hq0
    have ha : F j * y = q⁻¹ • (y * F j) := by
      rw [hy.mul_adj hj, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    have t1 : ∀ X : A⟦X⟧, F i * (y * X) = q ^ 2 • (y * (F i * X)) := fun X => by
      rw [← mul_assoc, hs, smul_mul_assoc, mul_assoc]
    have t2 : ∀ X : A⟦X⟧, F j * (y * X) = q⁻¹ • (y * (F j * X)) := fun X => by
      rw [← mul_assoc, ha, smul_mul_assoc, mul_assoc]
    refine ⟨?_, ?_⟩
    · simp only [mul_assoc] at h1
      simp only [mul_add, add_mul, mul_assoc, t1, t2, hs, ha, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) h1
    · simp only [mul_assoc] at h2
      simp only [mul_add, add_mul, mul_assoc, t2, ha, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) h2
  refine ⟨fun a b hab => ?_, fun a => ?_, fun a => ?_⟩
  · rcases eq_or_ne a i with rfl | ha
    · rw [hi, hne b (by omega)]
      exact ((show Commute (F a) (F b) from hF.comm a b hab).add_left
        (hy.commute_far (by omega))).eq
    rcases eq_or_ne b i with rfl | hb
    · rw [hi, hne a ha]
      exact ((show Commute (F a) (F b) from hF.comm a b hab).add_right
        (hy.commute_far (by omega)).symm).eq
    rw [hne a ha, hne b hb]
    exact hF.comm a b hab
  · rcases eq_or_ne a i with rfl | ha
    · rw [hi, hne (a + 1) (by omega)]
      exact (main (a + 1) (by omega) (hF.left a) (hF.right a)).1
    rcases eq_or_ne (a + 1) i with rfl | hb
    · rw [hi, hne a ha]
      exact (main a (by omega) (hF.right a) (hF.left a)).2
    rw [hne a ha, hne (a + 1) hb]
    exact hF.left a
  · rcases eq_or_ne a i with rfl | ha
    · rw [hi, hne (a + 1) (by omega)]
      exact (main (a + 1) (by omega) (hF.left a) (hF.right a)).2
    rcases eq_or_ne (a + 1) i with rfl | hb
    · rw [hi, hne a ha]
      exact (main a (by omega) (hF.right a) (hF.left a)).1
    rw [hne a ha, hne (a + 1) hb]
    exact hF.right a

/-- A new letter changes the lowering root vector of an interval ending at its node by the
shorter root vector times the letter. -/
theorem lowerRootVector_update_end (hq0 : q ≠ 0) (hδ : q - q⁻¹ ≠ 0) {a d : ℕ}
    (h : a + d + 1 = i) :
    lowerRootVector q (Function.update F i (F i + y)) a (d + 1) =
      lowerRootVector q F a (d + 1) + lowerRootVector q F a d * ((q - q⁻¹)⁻¹ • y) := by
  have hX : rootVec q (Function.update F i (F i + y)) a d = rootVec q F a d :=
    rootVector_congr fun j _ hj => Function.update_of_ne (by omega) ..
  have hyX := hy.mul_rootVector_before h
  have key : qComm q (rootVec q F a d) (F i + y) =
      qComm q (rootVec q F a d) (F i) + (1 - q * q) • (rootVec q F a d * y) := by
    simp only [qComm, mul_add, add_mul, hyX, smul_add, smul_smul]
    module
  rw [lowerRootVector, lowerRootVector, lowerRootVector, rootVec.eq_2, rootVec.eq_2, hX, h,
    Function.update_self, key, smul_add, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  rw [pow_succ, mul_assoc]
  congr 1
  have hδq : 1 - q * q = -(q * (q - q⁻¹)) := by rw [mul_sub, mul_inv_cancel₀ hq0]; ring
  rw [hδq, pow_two, mul_inv]
  linear_combination ((q - q⁻¹)⁻¹ ^ 2 * (q - q⁻¹)) * inv_mul_cancel₀ hq0 +
    (q - q⁻¹)⁻¹ * inv_mul_cancel₀ hδ

/-- A new letter does not change the root vectors of the intervals that contain its node before
their right end. -/
theorem rootVector_update_of_lt (hF : IsChainSerre q F) {a : ℕ} (ha : a ≤ i) :
    ∀ {d}, i < a + d →
      rootVec q (Function.update F i (F i + y)) a d = rootVec q F a d := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro h
    rw [rootVec.eq_2, rootVec.eq_2,
      Function.update_of_ne (show a + d + 1 ≠ i by omega)]
    rcases Nat.lt_or_ge i (a + d) with h1 | h1
    · rw [ih h1]
    obtain rfl : i = a + d := by omega
    have hG := hy.mul_adj (j := a + d + 1) (by omega)
    cases d with
    | zero =>
      simp only [rootVec.eq_1, Nat.add_zero, Function.update_self, qComm, add_mul, mul_add]
      simp only [Nat.add_zero] at hG
      rw [hG]
      module
    | succ e =>
      have hX : rootVec q (Function.update F (a + (e + 1)) (F (a + (e + 1)) + y)) a e =
          rootVec q F a e := rootVector_congr fun j _ hj => Function.update_of_ne (by omega) ..
      rw [rootVec.eq_2 (d := e), rootVec.eq_2 (d := e), hX,
        show a + e + 1 = a + (e + 1) by omega, Function.update_self]
      have hc : Commute (F (a + (e + 1) + 1)) (rootVec q F a e) := hF.commute_rootVec_outside (Or.inr (by omega))
      rw [qComm_assoc q hc.symm, qComm_assoc q hc.symm]
      congr 1
      simp only [qComm, add_mul, mul_add, hG]
      module

end IsLetter

section Absorb

variable {E F : ℕ → A⟦X⟧} {i : ℕ} {y : A⟦X⟧}

/-- Conditions on the parameter: `q` is neither `0` nor a root of unity. -/
structure IsGeneric (q : k) : Prop where
  ne_zero : q ≠ 0
  pow_ne_one : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1

/-- A generic parameter differs from its inverse. -/
theorem IsGeneric.sub_inv_ne_zero (hq : IsGeneric q) : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq.pow_ne_one 1 one_pos
  rw [sub_eq_zero] at h
  rw [mul_one, pow_two]
  nth_rewrite 2 [h]
  exact mul_inv_cancel₀ hq.ne_zero

/-- A generic parameter is not minus its inverse. -/
theorem IsGeneric.add_inv_ne_zero (hq : IsGeneric q) : q + q⁻¹ ≠ 0 := by
  intro h
  apply hq.pow_ne_one 2 two_pos
  linear_combination (q ^ 3 - q) * h + (1 - q ^ 2) * mul_inv_cancel₀ hq.ne_zero

/-- The hypotheses of the absorption of a letter. -/
structure CanAbsorb (q : k) (E F : ℕ → A⟦X⟧) (i : ℕ) (y : A⟦X⟧) : Prop where
  generic : IsGeneric q
  serre_E : IsChainSerre q E
  serre_F : IsChainSerre q F
  commute_EF : ∀ a b, Commute (E a) (F b)
  commute_Ey : ∀ a, Commute (E a) y
  constantCoeff_F : ∀ b, constantCoeff (F b) = 0
  letter : IsLetter q F i y

namespace CanAbsorb

variable (h : CanAbsorb q E F i y)
include h

/-- The root vectors of the two families commute. -/
theorem commute_vectors (a d b e : ℕ) :
    Commute (rootVec q E a d) (lowerRootVector q F b e) :=
  (commute_rootVector (fun j => (commute_rootVector (fun l => (h.commute_EF l j).symm) a d).symm)
    b e).smul_right _

/-- The argument of a root factor has no constant term. -/
theorem constantCoeff_arg (a d : ℕ) :
    constantCoeff (-(rootVec q E a d * lowerRootVector q F a d)) = 0 := by
  rw [map_neg, map_mul, lowerRootVector, ← coeff_zero_eq_constantCoeff_apply (_ • _),
    LinearMap.map_smul_of_tower, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_rootVector h.constantCoeff_F, smul_zero, mul_zero, neg_zero]

/-- The argument of the absorbed factor has no constant term. -/
theorem constantCoeff_new : constantCoeff (-(E i * y)) = 0 := by
  rw [map_neg, map_mul, h.letter.constantCoeff_eq, mul_zero, neg_zero]

/-- The absorbed factor passes the factors of the intervals left of its node that do not end next
to or at it, and these factors are unchanged by the letter. -/
theorem pass {a d : ℕ} (ha : a < i) (hd : a + d + 1 < i ∨ i < a + d) :
    Commute (dilog q (-(E i * y))) (rootFactor q E F a d) ∧
      rootFactor q E (Function.update F i (F i + y)) a d = rootFactor q E F a d := by
  refine ⟨commute_dilog_dilog (h.constantCoeff_arg a d) h.constantCoeff_new ?_, ?_⟩
  · have hE : Commute (E i) (rootVec q E a d) := by
      rcases hd with hd | hd
      · exact h.serre_E.commute_rootVec_outside (Or.inr hd)
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        exact h.serre_E.commute_rootVec_inside h.generic.ne_zero h.generic.add_inv_ne_zero ha
          (by omega)
    have hy : Commute y (lowerRootVector q F a d) := by
      rcases hd with hd | hd
      · exact (h.letter.commute_rootVector_far (Or.inr hd)).smul_right _
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        exact (h.letter.commute_rootVector_interior h.generic.ne_zero ha (by omega)).smul_right _
    have he : Commute (E i) (lowerRootVector q F a d) :=
      (commute_rootVector (fun j => h.commute_EF i j) a d).smul_right _
    have hr : Commute y (rootVec q E a d) :=
      commute_rootVector (fun j => (h.commute_Ey j).symm) a d
    exact ((hE.mul_right he).mul_left (hr.mul_right hy)).neg_left.neg_right
  · have : rootVec q (Function.update F i (F i + y)) a d = rootVec q F a d := by
      rcases hd with hd | hd
      · exact rootVector_congr fun j _ hj => Function.update_of_ne (by omega) ..
      · exact h.letter.rootVector_update_of_lt h.serre_F ha.le hd
    rw [rootFactor, rootFactor, lowerRootVector, lowerRootVector, this]

/-- The pentagon step: the absorbed factor passes the two factors of the intervals ending next to
its node and at it, and adds the letter to the second. -/
theorem pentagon {a d : ℕ} (had : a + d + 1 = i) :
    dilog q (-(E i * y)) * (rootFactor q E F a d * rootFactor q E F a (d + 1)) =
      rootFactor q E (Function.update F i (F i + y)) a d *
        rootFactor q E (Function.update F i (F i + y)) a (d + 1) * dilog q (-(E i * y)) := by
  have hq0 := h.generic.ne_zero
  set Ea := rootVec q E a d with hEa
  set Eb := rootVec q E a (d + 1) with hEb
  set G := lowerRootVector q F a d with hG
  set H := lowerRootVector q F a (d + 1) with hH
  have hX : rootVec q (Function.update F i (F i + y)) a d = rootVec q F a d :=
    rootVector_congr fun j _ hj => Function.update_of_ne (by omega) ..
  have cEG : Commute Ea G := h.commute_vectors a d a d
  have cEH : Commute Ea H := h.commute_vectors a d a (d + 1)
  have cBG : Commute Eb G := h.commute_vectors a (d + 1) a d
  have cBH : Commute Eb H := h.commute_vectors a (d + 1) a (d + 1)
  have cAy : Commute Ea y := (commute_rootVector (fun j => (h.commute_Ey j).symm) a d).symm
  have cBy : Commute Eb y := (commute_rootVector (fun j => (h.commute_Ey j).symm) a (d + 1)).symm
  have cIG : Commute (E i) G := (commute_rootVector (fun j => h.commute_EF i j) a d).smul_right _
  have cIH : Commute (E i) H :=
    (commute_rootVector (fun j => h.commute_EF i j) a (d + 1)).smul_right _
  have hyG : y * G = q • (G * y) := h.letter.mul_lower_before had
  have hHy : H * y = q • (y * H) := h.letter.lower_end_mul hq0 had
  have hHG : H * G = q • (G * H) := by
    rw [hH, hG, lowerRootVector, lowerRootVector, smul_mul_smul_comm, smul_mul_smul_comm,
      h.serre_F.rootVec_mul_rootVec hq0 h.generic.add_inv_ne_zero a (Nat.lt_succ_self d), smul_smul,
      smul_smul]
    congr 1
    ring
  have hBA : Eb * Ea = q • (Ea * Eb) :=
    h.serre_E.rootVec_mul_rootVec hq0 h.generic.add_inv_ne_zero a (Nat.lt_succ_self d)
  have hIB : E i * Eb = q • (Eb * E i) := by
    rw [hEb, ← had]
    rw [h.serre_E.rootVec_mul_right hq0 a d, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  have eu : rootFactor q E F a d = dilog q (-(Ea * G)) := rfl
  have ez : rootFactor q E F a (d + 1) = dilog q (-(Eb * H)) := rfl
  have eu' : rootFactor q E (Function.update F i (F i + y)) a d = dilog q (-(Ea * G)) := by
    rw [rootFactor, lowerRootVector, hX]
    rfl
  have ez' : rootFactor q E (Function.update F i (F i + y)) a (d + 1) =
      dilog q (-(Eb * (G * ((q - q⁻¹)⁻¹ • y))) + -(Eb * H)) := by
    rw [rootFactor, h.letter.lowerRootVector_update_end hq0 h.generic.sub_inv_ne_zero had,
      ← hH, ← hG, ← hEb, mul_add, neg_add, add_comm]
  set y' : A⟦X⟧ := (q - q⁻¹)⁻¹ • y with hy'
  have cBy' : Commute Eb y' := cBy.smul_right _
  have cAy' : Commute Ea y' := cAy.smul_right _
  have hyG' : y' * G = q • (G * y') := by
    rw [hy', smul_mul_assoc, hyG, mul_smul_comm, smul_comm]
  have hHy' : H * y' = q • (y' * H) := by rw [hy', mul_smul_comm, hHy, smul_mul_assoc, smul_comm]
  have hu0 : constantCoeff (-(Ea * G)) = 0 := h.constantCoeff_arg a d
  have hz0 : constantCoeff (-(Eb * H)) = 0 := h.constantCoeff_arg a (d + 1)
  have hw0 : constantCoeff (-(Eb * (G * y'))) = 0 := by
    rw [map_neg, map_mul, map_mul, hy', ← coeff_zero_eq_constantCoeff_apply (_ • _),
      LinearMap.map_smul_of_tower, coeff_zero_eq_constantCoeff_apply, h.letter.constantCoeff_eq,
      smul_zero, mul_zero, mul_zero, neg_zero]
  have hw : -(E i * y) * -(Ea * G) - -(Ea * G) * -(E i * y) =
      (q - q⁻¹) • -(Eb * (G * y')) := by
    have hb : Eb = Ea * E i - q • (E i * Ea) := by rw [hEb, rootVec.eq_2, had, qComm]
    calc -(E i * y) * -(Ea * G) - -(Ea * G) * -(E i * y)
        = E i * Ea * (y * G) - Ea * E i * (G * y) := by
          rw [neg_mul_neg, neg_mul_neg, mul_assoc (E i) y, ← mul_assoc y Ea, ← cAy.eq,
            mul_assoc Ea G, ← mul_assoc G (E i), ← cIG.eq]
          simp only [mul_assoc]
      _ = -(Eb * (G * y)) := by
          rw [hb, hyG, mul_smul_comm, sub_mul, smul_mul_assoc, neg_sub]
      _ = (q - q⁻¹) • -(Eb * (G * y')) := by
          rw [hy', mul_smul_comm, mul_smul_comm, smul_neg,
            smul_inv_smul₀ h.generic.sub_inv_ne_zero]
  have hvw : -(E i * y) * -(Eb * (G * y')) = q ^ 2 • (-(Eb * (G * y')) * -(E i * y)) := by
    rw [neg_mul_neg_of_comm (cIG.mul_right ((h.commute_Ey i).smul_right _)) cBy hIB (b := q) (by
      rw [← mul_assoc, hyG, smul_mul_assoc]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]), pow_two]
  have hwu : -(Eb * (G * y')) * -(Ea * G) = q ^ 2 • (-(Ea * G) * -(Eb * (G * y'))) := by
    rw [neg_mul_neg_of_comm cBG (cEG.mul_right cAy') hBA (b := q) (by
      rw [mul_assoc, hyG', mul_smul_comm]), pow_two]
  have hzw : -(Eb * H) * -(Eb * (G * y')) = q ^ 2 • (-(Eb * (G * y')) * -(Eb * H)) := by
    rw [neg_mul_neg_of_comm (cBG.mul_right cBy') cBH (a := 1) (by rw [one_smul]) (b := q ^ 2) (by
      rw [← mul_assoc, hHG, smul_mul_assoc, mul_assoc, hHy', mul_smul_comm, smul_smul,
        ← mul_assoc, pow_two]), one_mul]
  have hzv : Commute (-(E i * y)) (-(Eb * H)) := by
    have := neg_mul_neg_of_comm (k := k) (e := Eb) (f := H) (e' := E i) (f' := y) (a := q⁻¹)
      (b := q) cBy cIH (by rw [hIB, smul_smul, inv_mul_cancel₀ hq0, one_smul]) hHy
    rw [inv_mul_cancel₀ hq0, one_smul] at this
    exact this.symm
  rw [eu, ez, eu', ez', ← mul_assoc, dilog_pentagon h.generic.pow_ne_one hq0 hu0
    h.constantCoeff_new hw0 hw hvw hwu, dilog_add h.generic.pow_ne_one hw0 hz0 hzw,
    mul_assoc (_ * dilog q (-(Eb * (G * y')))),
    (commute_dilog_dilog hz0 h.constantCoeff_new hzv).eq]
  simp only [mul_assoc]

/-- The absorbed factor merges with the factor of the interval of its node alone. -/
theorem merge : dilog q (-(E i * y)) * rootFactor q E F i 0 =
    rootFactor q E (Function.update F i (F i + y)) i 0 := by
  have hq0 := h.generic.ne_zero
  have hz0 : constantCoeff (-(E i * F i)) = 0 := by
    rw [map_neg, map_mul, h.constantCoeff_F, mul_zero, neg_zero]
  have hzv : -(E i * F i) * -(E i * y) = q ^ 2 • (-(E i * y) * -(E i * F i)) := by
    rw [neg_mul_neg_of_comm (h.commute_Ey i) (h.commute_EF i i) (a := 1) (by rw [one_smul])
      (h.letter.mul_self hq0), one_mul]
  simp only [rootFactor, lowerRootVector, rootVec.eq_1, pow_zero, one_smul, Function.update_self]
  rw [← dilog_add h.generic.pow_ne_one h.constantCoeff_new hz0 hzv]
  congr 1
  rw [mul_add, neg_add, add_comm]

/-- The absorbed factor passes a row that starts left of its node and reaches it. -/
theorem pass_row {a : ℕ} (ha : a < i) {m : ℕ} (hm : i < a + m) :
    dilog q (-(E i * y)) * rowProd q E F a m =
      rowProd q E (Function.update F i (F i + y)) a m * dilog q (-(E i * y)) := by
  obtain ⟨e, he⟩ : ∃ e, a + e + 1 = i := ⟨i - a - 1, by omega⟩
  have low : ∀ j ≤ e, dilog q (-(E i * y)) * rowProd q E F a j =
      rowProd q E (Function.update F i (F i + y)) a j * dilog q (-(E i * y)) := by
    intro j
    induction j with
    | zero => intro _; rw [rowProd, rowProd, one_mul, mul_one]
    | succ j ih =>
      intro hj
      obtain ⟨hc, heq⟩ := h.pass (a := a) (d := j) ha (Or.inl (by omega))
      rw [rowProd, rowProd, ← mul_assoc, ih (by omega), mul_assoc, hc.eq, heq, mul_assoc]
  have high : ∀ j, e + 2 ≤ j → dilog q (-(E i * y)) * rowProd q E F a j =
      rowProd q E (Function.update F i (F i + y)) a j * dilog q (-(E i * y)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      simp only [rowProd]
      rw [mul_assoc (rowProd q E F a e), ← mul_assoc, low e le_rfl, mul_assoc, h.pentagon he]
      simp only [mul_assoc]
    | succ j hj ih =>
      obtain ⟨hc, heq⟩ := h.pass (a := a) (d := j) ha (Or.inr (by omega))
      rw [rowProd, rowProd, ← mul_assoc, ih, mul_assoc, hc.eq, heq, mul_assoc]
  exact high m (by omega)

/-- The absorbed factor merges into the row of its node. -/
theorem merge_row : ∀ {m : ℕ}, 0 < m → dilog q (-(E i * y)) * rowProd q E F i m =
    rowProd q E (Function.update F i (F i + y)) i m := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _
    rw [rowProd, rowProd]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [rowProd, rowProd, one_mul, one_mul, h.merge]
    · rw [← mul_assoc, ih hm, rootFactor, rootFactor, lowerRootVector, lowerRootVector,
        h.letter.rootVector_update_of_lt h.serre_F le_rfl (d := m) (by omega)]

/-- **The absorption of a letter**: the new factor in front of the product over the intervals
adds the letter to the family. -/
theorem dilog_mul_theta {n : ℕ} (hi : i < n) :
    dilog q (-(E i * y)) * theta q E F n = theta q E (Function.update F i (F i + y)) n := by
  have low : ∀ m ≤ i, dilog q (-(E i * y)) * thetaUpTo q E F n m =
      thetaUpTo q E (Function.update F i (F i + y)) n m * dilog q (-(E i * y)) := by
    intro m
    induction m with
    | zero => intro _; rw [thetaUpTo, thetaUpTo, one_mul, mul_one]
    | succ m ih =>
      intro hm
      rw [thetaUpTo, thetaUpTo, ← mul_assoc, ih (by omega), mul_assoc,
        h.pass_row (by omega) (by omega), mul_assoc]
  have high : ∀ m, i + 1 ≤ m → dilog q (-(E i * y)) * thetaUpTo q E F n m =
      thetaUpTo q E (Function.update F i (F i + y)) n m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [thetaUpTo, thetaUpTo, ← mul_assoc, low i le_rfl, mul_assoc,
        h.merge_row (by omega)]
    | succ m hm ih =>
      have hrow : ∀ j, rowProd q E (Function.update F i (F i + y)) m j = rowProd q E F m j := by
        intro j
        induction j with
        | zero => rw [rowProd, rowProd]
        | succ j ihj =>
          rw [rowProd, rowProd, ihj, rootFactor, rootFactor, lowerRootVector, lowerRootVector,
            rootVector_congr fun l hl _ =>
              (Function.update_of_ne (by omega) _ _ : Function.update F i (F i + y) l = F l)]
      rw [thetaUpTo, thetaUpTo, ← mul_assoc, ih, hrow]
  exact high n hi

end CanAbsorb

end Absorb

section Word

/-- The family of a word of letters: at each node the sum of its letters. -/
noncomputable def wordFamily : List (ℕ × A⟦X⟧) → ℕ → A⟦X⟧
  | [] => 0
  | p :: l => Function.update (wordFamily l) p.1 (wordFamily l p.1 + p.2)

/-- The value of the family of a word is the sum of the letters at that node. -/
theorem wordFamily_apply (l : List (ℕ × A⟦X⟧)) (j : ℕ) :
    wordFamily l j = ((l.filter fun p => p.1 = j).map Prod.snd).sum := by
  induction l with
  | nil => rw [wordFamily]; simp
  | cons p l ih =>
    rw [wordFamily]
    rcases eq_or_ne p.1 j with rfl | hp
    · simp [ih, add_comm]
    · simp [Function.update_of_ne (Ne.symm hp), hp, ih]

/-- The product of one dilogarithm for each letter, in the order of the word. -/
noncomputable def wordProd (q : k) (E : ℕ → A⟦X⟧) (l : List (ℕ × A⟦X⟧)) : A⟦X⟧ :=
  (l.map fun p => dilog q (-(E p.1 * p.2))).prod

/-- An element with a `q`-commutation past every letter has one past the family of the word. -/
theorem mul_wordFamily {y : A⟦X⟧} {c : ℕ → k} :
    ∀ {l : List (ℕ × A⟦X⟧)}, (∀ p ∈ l, y * p.2 = c p.1 • (p.2 * y)) →
      ∀ j, y * wordFamily l j = c j • (wordFamily l j * y) := by
  intro l
  induction l with
  | nil => intro _ j; rw [wordFamily]; simp
  | cons p l ih =>
    intro h j
    have ih' := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [wordFamily]
    rcases eq_or_ne j p.1 with rfl | hj
    · rw [Function.update_self, mul_add, add_mul, smul_add, ih', h p List.mem_cons_self]
    · rw [Function.update_of_ne hj]
      exact ih' j

/-- The conditions on a word of letters. -/
structure IsWord (q : k) (E : ℕ → A⟦X⟧) (n : ℕ) (l : List (ℕ × A⟦X⟧)) : Prop where
  lt : ∀ p ∈ l, p.1 < n
  constantCoeff_eq : ∀ p ∈ l, constantCoeff p.2 = 0
  commute : ∀ p ∈ l, ∀ a, Commute (E a) p.2
  pairwise : l.Pairwise fun p r => p.2 * r.2 = letterScalar q p.1 r.1 • (r.2 * p.2)

/-- **The factorisation for a word**: the product over the intervals of the family of a word is
the product of one dilogarithm for each letter. The family satisfies the Serre relations. -/
theorem wordProd_eq_theta (hq : IsGeneric q) {E : ℕ → A⟦X⟧} (hE : IsChainSerre q E) {n : ℕ} :
    ∀ {l : List (ℕ × A⟦X⟧)}, IsWord q E n l →
      IsChainSerre q (wordFamily l) ∧ (∀ j, constantCoeff (wordFamily l j) = 0) ∧
        (∀ a j, Commute (E a) (wordFamily l j)) ∧
          wordProd q E l = theta q E (wordFamily l) n := by
  intro l
  induction l with
  | nil =>
    intro _
    have hz : ∀ j, wordFamily ([] : List (ℕ × A⟦X⟧)) j = 0 := fun j => by rw [wordFamily]; rfl
    refine ⟨⟨fun i j _ => by simp [hz], fun i => by simp [hz], fun i => by simp [hz]⟩,
      fun j => by simp [hz], fun a j => by simp [hz], ?_⟩
    have hrow : ∀ a m, rowProd q E (wordFamily []) a m = 1 := by
      intro a m
      induction m with
      | zero => rw [rowProd]
      | succ m ih =>
        rw [rowProd, ih, rootFactor, lowerRootVector, rootVector_of_forall_eq_zero hz]
        simp
    have hup : ∀ m, thetaUpTo q E (wordFamily []) n m = 1 := by
      intro m
      induction m with
      | zero => rw [thetaUpTo]
      | succ m ih => rw [thetaUpTo, ih, hrow, one_mul]
    rw [theta, hup, wordProd]
    simp
  | cons p l ih =>
    intro hw
    have hl : IsWord q E n l := ⟨fun r hr => hw.lt r (List.mem_cons_of_mem _ hr),
      fun r hr => hw.constantCoeff_eq r (List.mem_cons_of_mem _ hr),
      fun r hr => hw.commute r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 hw.pairwise).2⟩
    obtain ⟨hF, hF0, hEF, hprod⟩ := ih hl
    have hy : IsLetter q (wordFamily l) p.1 p.2 := ⟨hw.constantCoeff_eq p List.mem_cons_self,
      mul_wordFamily (List.pairwise_cons.1 hw.pairwise).1⟩
    have hEy : ∀ a, Commute (E a) p.2 := hw.commute p List.mem_cons_self
    refine ⟨by rw [wordFamily]; exact hy.serre_update hq.ne_zero hF, fun j => ?_, fun a j => ?_,
      ?_⟩
    · rw [wordFamily]
      rcases eq_or_ne j p.1 with rfl | hj
      · rw [Function.update_self, map_add, hF0, hy.constantCoeff_eq, add_zero]
      · rw [Function.update_of_ne hj, hF0]
    · rw [wordFamily]
      rcases eq_or_ne j p.1 with rfl | hj
      · rw [Function.update_self]; exact (hEF a _).add_right (hEy a)
      · rw [Function.update_of_ne hj]; exact hEF a j
    · rw [wordProd, List.map_cons, List.prod_cons, ← wordProd, hprod, wordFamily]
      exact CanAbsorb.dilog_mul_theta ⟨hq, hE, hF, hEF, hEy, hF0, hy⟩ (hw.lt p List.mem_cons_self)

end Word

end QuasiRFactorisation
