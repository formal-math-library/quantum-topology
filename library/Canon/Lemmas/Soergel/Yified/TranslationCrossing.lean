import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Canon.Lemmas.Soergel.BottSamelson
import Canon.Lemmas.Soergel.Yified.CoTranslation

/-!
# The translations of a crossing

For the two-term complexes of a crossing and a strand `s` the partial derivative in `x_s`, acting
on the bimodule `B` through its coordinates `μ` and `ν`, is a translation that is exact on the left
action. Its homotopies are multiples of `f ↦ f ⊗ 1` for a positive crossing and of `ν` for a
negative one.

## Main results

* `Soergel.TwistedAction.nonempty_coTranslation_letter`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace Crossing

open MvPolynomial BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The map `f ↦ f ⊗ 1` is linear over the left action. -/
theorem incl_mul (f h : MvPolynomial (Fin n) k) :
    incl k n i (f * h) = (f ⊗ₜ[invariants k n i] 1) * incl k n i h := by
  rw [incl_apply, incl_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The map `ν` is linear over the left action. -/
theorem nu_tmul_one_mul (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    nu k n i ((f ⊗ₜ[invariants k n i] 1) * t) = f * nu k n i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g h => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, nu_tmul, nu_tmul, mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]

/-- The divided difference of a variable is its coefficient at the crossing. -/
theorem demazure_X (j : Fin n) :
    demazure (lo n i) (hi n i) (X j : MvPolynomial (Fin n) k) =
      (crossingCoeff i j : MvPolynomial (Fin n) k) := by
  unfold crossingCoeff
  split_ifs with h1 h2
  · rw [h1, demazure_X_left (lo_ne_hi n i)]
    simp
  · rw [h2, demazure_X_right (lo_ne_hi n i)]
    simp
  · rw [demazure_X_of_ne (lo_ne_hi n i) h1 h2]
    simp

/-- A variable and the exchanged one differ by a multiple of `x_lo - x_hi`. -/
theorem X_sub_X_adjSwap (j : Fin n) :
    (X j - X (Braid.BraidGroup.adjSwap n i j) : MvPolynomial (Fin n) k) =
      (crossingCoeff i j : MvPolynomial (Fin n) k) * (X (lo n i) - X (hi n i)) := by
  change X j - X (Equiv.swap (lo n i) (hi n i) j) = _
  unfold crossingCoeff
  split_ifs with h1 h2
  · subst h1
    rw [Equiv.swap_apply_left]
    simp
  · subst h2
    rw [Equiv.swap_apply_right]
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp

/-- The map `ν` on a multiple of the right action of a variable. -/
theorem nu_one_tmul_X_mul (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    nu k n i ((1 ⊗ₜ[invariants k n i] X j) * t) =
      X (Braid.BraidGroup.adjSwap n i j) * nu k n i t +
        (crossingCoeff i j : MvPolynomial (Fin n) k) * mulMap k n i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g h =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, nu_tmul, nu_tmul, mulMap_tmul,
      demazure_mul (lo_ne_hi n i), demazure_X, rename_X]
    change g * (_ + X (Equiv.swap (lo n i) (hi n i) j) * _) =
      X (Equiv.swap (lo n i) (hi n i) j) * _ + _
    ring
  | add x y hx hy =>
    simp only [mul_add, map_add, hx, hy]
    ring

/-- The element `x_j ⊗ 1 - 1 ⊗ x_j` is a multiple of the one of the lower strand. -/
theorem xi_eq_crossingCoeff_smul (j : Fin n) :
    xi k n i j = crossingCoeff i j • xi k n i (lo n i) := by
  unfold crossingCoeff
  split_ifs with h1 h2
  · rw [h1, one_smul]
  · rw [h2, BottSamelson.xi_hi, neg_smul, one_smul]
  · rw [BottSamelson.xi_eq_zero k n i h1 h2, zero_smul]

/-- The map `f ↦ f ⊗ 1` and the right action of a variable. -/
theorem one_tmul_X_mul_incl (j : Fin n) (h : MvPolynomial (Fin n) k) :
    (1 ⊗ₜ[invariants k n i] X j) * incl k n i h =
      incl k n i (X j * h) - crossingCoeff i j • (xi k n i (lo n i) * incl k n i h) := by
  rw [← smul_mul_assoc, ← xi_eq_crossingCoeff_smul, xi, sub_mul, incl_mul, sub_sub_cancel]

/-- The map `c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)` in the coordinates `μ` and `ν`. -/
theorem unitMap_eq_incl_sub (c : MvPolynomial (Fin n) k) :
    unitMap k n i c = incl k n i ((X (lo n i) - X (hi n i)) * c) -
      xi k n i (lo n i) * incl k n i c := by
  conv_lhs => rw [eq_incl_mulMap_sub k n i (unitMap k n i c)]
  rw [BottSamelson.nu_unitMap, mulMap_unitMap, mul_comm c]

/-- The partial derivative of a variable. -/
theorem pderiv_X_mul (s j : Fin n) (f : MvPolynomial (Fin n) k) :
    pderiv s (X j * f) = X j * pderiv s f + (if s = j then 1 else 0) * f := by
  classical
  rw [pderiv_mul, pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- The partial derivatives lower the degree by two. -/
theorem pderiv_mem_polyPiece (s : Fin n) {a : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) : pderiv s f ∈ polyPiece k n (a - 2) := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule] at hf ⊢
  exact hf.pderiv (sub_add_cancel a 2)

/-- The difference of `δ (s, j)` and `δ (σ s, j)`, with `σ` the exchange of the two strands. -/
theorem ite_sub_ite_adjSwap {A : Type*} [Ring A] (s j : Fin n) :
    (if s = j then 1 else 0) - (if Braid.BraidGroup.adjSwap n i s = j then (1 : A) else 0) =
      (crossingCoeff i s : A) * (crossingCoeff i j : A) := by
  have hne := lo_ne_hi n i
  change _ - (if Equiv.swap (lo n i) (hi n i) s = j then (1 : A) else 0) = _
  unfold crossingCoeff
  rw [Equiv.swap_apply_def]
  by_cases hs : s = lo n i
  · subst hs
    rw [if_pos rfl, if_pos rfl]
    by_cases hl : j = lo n i
    · subst hl; simp [hne.symm]
    · by_cases hh : j = hi n i
      · subst hh; simp [hne, hne.symm]
      · simp [hl, hh, Ne.symm hl, Ne.symm hh]
  · by_cases hs' : s = hi n i
    · subst hs'
      rw [if_neg hs, if_pos rfl, if_neg hs, if_pos rfl]
      by_cases hl : j = lo n i
      · subst hl; simp [hne.symm]
      · by_cases hh : j = hi n i
        · subst hh; simp [hne, hne.symm]
        · simp [hl, hh, Ne.symm hl, Ne.symm hh]
    · simp [hs, hs']

/-- The derivative in `x_s` on `R ⊗ R` over the invariants, acting on the two coordinates `μ`
and `ν`. -/
def coordDeriv (s : Fin n) :
    Module.End k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  incl k n i ∘ₗ (pderiv s).toLinearMap ∘ₗ mulMap k n i -
    LinearMap.mulLeft k (xi k n i (lo n i)) ∘ₗ incl k n i ∘ₗ (pderiv s).toLinearMap ∘ₗ nu k n i

/-- The derivative in the coordinates on an element. -/
theorem coordDeriv_apply (s : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    coordDeriv k n i s t = incl k n i (pderiv s (mulMap k n i t)) -
      xi k n i (lo n i) * incl k n i (pderiv s (nu k n i t)) :=
  rfl

/-- Multiplication by `0` or `1` passes through `f ↦ f ⊗ 1`. -/
theorem incl_ite_mul (p : Prop) [Decidable p] (h : MvPolynomial (Fin n) k) :
    incl k n i ((if p then 1 else 0) * h) = (if p then 1 else 0) * incl k n i h := by
  split_ifs <;> simp

/-- The commutator of the derivative with the left action. -/
theorem coordDeriv_tmul_one_mul (s j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    coordDeriv k n i s ((X j ⊗ₜ[invariants k n i] 1) * t) -
      (X j ⊗ₜ[invariants k n i] 1) * coordDeriv k n i s t = (if s = j then (1 : ℤ) else 0) • t := by
  rw [zsmul_eq_mul, apply_ite ((↑) : ℤ → MvPolynomial (Fin n) k ⊗[invariants k n i]
    MvPolynomial (Fin n) k), Int.cast_one, Int.cast_zero]
  rw [coordDeriv_apply, coordDeriv_apply, mulMap_mul, mulMap_tmul, mul_one, nu_tmul_one_mul,
    pderiv_X_mul, pderiv_X_mul, map_add, map_add, incl_ite_mul, incl_ite_mul, incl_mul, incl_mul]
  conv_rhs => rw [eq_incl_mulMap_sub k n i t]
  ring

/-- The commutator of the derivative with the right action. -/
theorem coordDeriv_one_tmul_mul (s j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    coordDeriv k n i s ((1 ⊗ₜ[invariants k n i] X j) * t) -
      (1 ⊗ₜ[invariants k n i] X j) * coordDeriv k n i s t =
    (if Braid.BraidGroup.adjSwap n i s = j then (1 : ℤ) else 0) • t +
      (crossingCoeff i s * crossingCoeff i j) • incl k n i (mulMap k n i t) := by
  rw [zsmul_eq_mul _ (ite _ _ _), apply_ite ((↑) : ℤ → MvPolynomial (Fin n) k ⊗[invariants k n i]
    MvPolynomial (Fin n) k), Int.cast_one, Int.cast_zero]
  have hσ : s = Braid.BraidGroup.adjSwap n i j ↔ Braid.BraidGroup.adjSwap n i s = j := by
    change s = Equiv.swap _ _ j ↔ Equiv.swap _ _ s = j
    constructor <;> rintro rfl <;> simp
  have hd := ite_sub_ite_adjSwap (A := MvPolynomial (Fin n) k ⊗[invariants k n i]
    MvPolynomial (Fin n) k) n i s j
  have hx := X_sub_X_adjSwap k n i j
  have hcd : pderiv s ((crossingCoeff i j : MvPolynomial (Fin n) k) * mulMap k n i t) =
      (crossingCoeff i j : MvPolynomial (Fin n) k) * pderiv s (mulMap k n i t) := by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  rw [coordDeriv_apply, coordDeriv_apply, mulMap_mul, mulMap_tmul, one_mul, nu_one_tmul_X_mul,
    map_add (pderiv s), hcd, pderiv_X_mul, pderiv_X_mul, mul_sub,
    one_tmul_X_mul_incl, mul_left_comm _ (xi k n i (lo n i)), one_tmul_X_mul_incl]
  simp only [map_add, incl_ite_mul, hσ]
  have hc : ∀ h, incl k n i ((crossingCoeff i j : MvPolynomial (Fin n) k) * h) =
      crossingCoeff i j • incl k n i h := fun h => by rw [← zsmul_eq_mul, map_zsmul]
  have hr : incl k n i (X (Braid.BraidGroup.adjSwap n i j) * pderiv s (nu k n i t)) =
      incl k n i (X j * pderiv s (nu k n i t)) - crossingCoeff i j •
        incl k n i ((X (lo n i) - X (hi n i)) * pderiv s (nu k n i t)) := by
    rw [← map_zsmul, ← map_sub, zsmul_eq_mul, ← mul_assoc, ← hx]
    exact congrArg _ (by ring)
  have hq : xi k n i (lo n i) * (xi k n i (lo n i) * incl k n i (pderiv s (nu k n i t))) =
      xi k n i (lo n i) *
        incl k n i ((X (lo n i) - X (hi n i)) * pderiv s (nu k n i t)) := by
    have := congrArg (fun z => z * incl k n i (pderiv s (nu k n i t)))
      (xi_mul_unitElement k n i (lo n i))
    beta_reduce at this
    rw [zero_mul, mul_assoc] at this
    have hu : unitElement k n i * incl k n i (pderiv s (nu k n i t)) =
        unitMap k n i (pderiv s (nu k n i t)) := by
      rw [mul_comm, unitMap_apply, incl_apply]
    rw [hu, unitMap_eq_incl_sub, mul_sub, sub_eq_zero] at this
    exact this.symm
  rw [hc, hr]
  simp only [zsmul_eq_mul, Int.cast_mul]
  have ht := eq_incl_mulMap_sub k n i t
  linear_combination (exp := 1) (-(crossingCoeff i j : MvPolynomial (Fin n) k ⊗[invariants k n i]
    MvPolynomial (Fin n) k)) * hq + incl k n i (mulMap k n i t) * hd -
    (if Braid.BraidGroup.adjSwap n i s = j then 1 else 0) * ht

/-- The commutator of `f ↦ f ⊗ 1` with the right action is symmetric. -/
theorem one_tmul_X_mul_incl_sub (j : Fin n) (h : MvPolynomial (Fin n) k) :
    (1 ⊗ₜ[invariants k n i] X j) * incl k n i h - incl k n i (X j * h) =
      crossingCoeff i j • -(xi k n i (lo n i) * incl k n i h) := by
  rw [one_tmul_X_mul_incl, smul_neg]
  abel

/-- The derivative in the coordinates, corrected for a negative crossing, commutes up to `ν`
with the right action. -/
theorem coordDeriv_sub_one_tmul_mul (s j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (coordDeriv k n i s - crossingCoeff i s • (incl k n i ∘ₗ nu k n i))
        ((1 ⊗ₜ[invariants k n i] X j) * t) -
      (1 ⊗ₜ[invariants k n i] X j) *
        (coordDeriv k n i s - crossingCoeff i s • (incl k n i ∘ₗ nu k n i)) t =
    (if Braid.BraidGroup.adjSwap n i s = j then (1 : ℤ) else 0) • t +
      (crossingCoeff i s * crossingCoeff i j) • unitMap k n i (nu k n i t) := by
  have h1 := coordDeriv_one_tmul_mul k n i s j t
  have h2 : incl k n i (nu k n i ((1 ⊗ₜ[invariants k n i] X j) * t)) -
      (1 ⊗ₜ[invariants k n i] X j) * incl k n i (nu k n i t) =
      crossingCoeff i j • (incl k n i (mulMap k n i t) - unitMap k n i (nu k n i t)) := by
    have hx := X_sub_X_adjSwap k n i j
    rw [nu_one_tmul_X_mul, one_tmul_X_mul_incl, unitMap_eq_incl_sub, map_add,
      show X (Braid.BraidGroup.adjSwap n i j) * nu k n i t = X j * nu k n i t -
        crossingCoeff i j • ((X (lo n i) - X (hi n i)) * nu k n i t) by
      rw [zsmul_eq_mul, ← mul_assoc, ← hx]; ring]
    rw [map_sub, map_zsmul, ← zsmul_eq_mul, map_zsmul]
    simp only [smul_sub]
    abel
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, zsmul_eq_mul,
    Int.cast_mul] at h1 h2 ⊢
  linear_combination (exp := 1) h1 - (crossingCoeff i s : MvPolynomial (Fin n) k ⊗[invariants k n i]
    MvPolynomial (Fin n) k) * h2

/-- The commutator of the derivative, corrected for a negative crossing, with the left action. -/
theorem coordDeriv_sub_tmul_one_mul (s j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (coordDeriv k n i s - crossingCoeff i s • (incl k n i ∘ₗ nu k n i))
        ((X j ⊗ₜ[invariants k n i] 1) * t) -
      (X j ⊗ₜ[invariants k n i] 1) *
        (coordDeriv k n i s - crossingCoeff i s • (incl k n i ∘ₗ nu k n i)) t =
    (if s = j then (1 : ℤ) else 0) • t := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, nu_tmul_one_mul,
    incl_mul, mul_sub, mul_smul_comm, sub_sub_sub_cancel_right, coordDeriv_tmul_one_mul]

/-- The commutator of a partial derivative with a variable. -/
theorem pderiv_X_mul_sub (s j : Fin n) (f : MvPolynomial (Fin n) k) :
    pderiv s (X j * f) - X j * pderiv s f = (if s = j then (1 : ℤ) else 0) • f := by
  rw [pderiv_X_mul, add_sub_cancel_left]
  split_ifs <;> simp

/-- The same commutator in terms of the exchanged strand. -/
theorem pderiv_X_mul_sub_adjSwap (s j : Fin n) {f g : MvPolynomial (Fin n) k} (hg : g = f) :
    pderiv s (X j * f) - X j * pderiv s f =
      (if Braid.BraidGroup.adjSwap n i s = j then (1 : ℤ) else 0) • f +
        (crossingCoeff i s * crossingCoeff i j) • g := by
  have h := ite_sub_ite_adjSwap (A := ℤ) n i s j
  rw [Int.cast_id, Int.cast_id] at h
  rw [hg, ← add_smul, pderiv_X_mul_sub, ← h, add_sub_cancel]

/-- The commutator of `ν` with the right action is symmetric. -/
theorem X_mul_nu_sub (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    X j * nu k n i t - nu k n i ((1 ⊗ₜ[invariants k n i] X j) * t) =
      crossingCoeff i j • ((X (lo n i) - X (hi n i)) * nu k n i t - mulMap k n i t) := by
  rw [nu_one_tmul_X_mul, zsmul_eq_mul]
  linear_combination nu k n i t * X_sub_X_adjSwap k n i j

/-- The derivative in the coordinates lowers the degree by two. -/
theorem coordDeriv_mem (s : Fin n) {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) : coordDeriv k n i s t ∈ soergelPiece k n i (a - 2) := by
  have h1 := pderiv_mem_polyPiece k n s (mulMap_mem_polyPiece k n i ht)
  have h2 := pderiv_mem_polyPiece k n s (nu_mem k n i ht)
  have h3 : (X (lo n i) - X (hi n i)) * pderiv s (nu k n i t) ∈ polyPiece k n (a - 2) := by
    have := mul_mem_polyPiece k n _ _ _ _ (sub_mem (X_mem_polyPiece k n (lo n i))
      (X_mem_polyPiece k n (hi n i))) h2
    rwa [show 2 + (a - 2 - 2) = a - 2 by ring] at this
  have h4 := unitMap_mem_soergelPiece k n i h2
  rw [show a - 2 - 2 + 2 = a - 2 by ring] at h4
  rw [coordDeriv_apply,
    eq_sub_of_add_eq (eq_sub_iff_add_eq'.mp (unitMap_eq_incl_sub k n i
      (pderiv s (nu k n i t))))]
  exact sub_mem (incl_mem k n i h1) (sub_mem (incl_mem k n i h3) h4)

end Crossing

namespace TwistedAction

open MvPolynomial BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {i : Fin (n - 1)} {A B : BimoduleComplex k n}
  {φ : A.carrier →ₗ[k] B.carrier} {hφ : A.IsHom B 1 φ} {hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0}

/-- A translation exact on the left of a two-term complex, from derivations of its terms whose
failure to commute with the right action is a multiple of a map back composed with the
differential. -/
theorem nonempty_coTranslation_cone {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction (cone A B φ hφ hd) σ) (s : Fin n)
    (DA : Module.End k A.carrier) (DB : Module.End k B.carrier) (h : B.carrier →ₗ[k] A.carrier)
    (e c : Fin n → ℤ) (r : ℤ) (he : ∀ j, e j = r * c j)
    (hA0 : A.d = 0) (hB0 : B.d = 0)
    (hDA : ∀ a b m, m ∈ A.piece a b → DA m ∈ A.piece (a + -2) b)
    (hDB : ∀ a b m, m ∈ B.piece a b → DB m ∈ B.piece (a + -2) b)
    (hh : ∀ a b m, m ∈ B.piece a b → h m ∈ A.piece a (b + -1))
    (hξ : ∀ m, T.ξ m * coneBack A B φ hφ hd h = 0 ∧ coneBack A B φ hφ hd h * T.ξ m = 0)
    (hhl : ∀ j x, h (B.xl j x) = A.xl j (h x))
    (G : B.carrier → A.carrier)
    (hhr : ∀ j x, A.xr j (h x) - h (B.xr j x) = c j • G x)
    (hAl : ∀ j x, DA (A.xl j x) - A.xl j (DA x) = (if s = j then (1 : ℤ) else 0) • x)
    (hBl : ∀ j x, DB (B.xl j x) - B.xl j (DB x) = (if s = j then (1 : ℤ) else 0) • x)
    (hAr : ∀ j x, DA (A.xr j x) - A.xr j (DA x) =
      (if σ s = j then (1 : ℤ) else 0) • x + e j • h (φ x))
    (hBr : ∀ j x, DB (B.xr j x) - B.xr j (DB x) =
      (if σ s = j then (1 : ℤ) else 0) • x + e j • φ (h x)) :
    Nonempty (T.CoTranslation s) :=
  ⟨{  Δ := DA.prodMap DB
      Δξ := fun _ => 0
      η := fun l => e l • (coneBack A B φ hφ hd h : Module.End k (cone A B φ hφ hd).carrier)
      hasBidegree_Δ := fun a b m hm => by
        rw [add_zero]
        exact ⟨hDA a b m.1 hm.1, hDB a b m.2 hm.2⟩
      hasBidegree_Δξ := fun _ => hasBidegree_zero
      hasBidegree_η := fun l =>
        (show (cone A B φ hφ hd).HasBidegree (coneBack A B φ hφ hd h) 0 (-1) from
          fun a b m hm => ⟨by rw [add_zero]; exact hh a b m.2 hm.2, zero_mem _⟩).zsmul _
      commute_xl_η := fun j l => Commute.smul_right
        (show Commute ((cone A B φ hφ hd).xl j : Module.End k (cone A B φ hφ hd).carrier)
            (coneBack A B φ hφ hd h) from
          LinearMap.ext fun m => Prod.ext (hhl j m.2).symm (map_zero (B.xl j))) _
      xr_η_symm := fun m l => LinearMap.ext fun x => Prod.ext (by
        change A.xr m (e l • h x.2) - e l • h (B.xr m x.2) =
          A.xr l (e m • h x.2) - e m • h (B.xr l x.2)
        rw [map_zsmul, map_zsmul, ← smul_sub, ← smul_sub, hhr, hhr, smul_smul, smul_smul, he, he,
          mul_right_comm])
        (by
        change B.xr m (e l • 0) - e l • 0 = B.xr l (e m • 0) - e m • 0
        simp)
      Δ_xl := fun l => LinearMap.ext fun x => by
        refine Prod.ext ((hAl l x.1).trans ?_) ((hBl l x.2).trans ?_) <;> split_ifs <;>
          first | exact one_smul _ _ | exact zero_smul _ _
      Δ_xr := fun l => LinearMap.ext fun x => Prod.ext (by
        refine (hAr l x.1).trans ?_
        change _ = ((if σ s = l then 1 else 0 : Module.End k _) x).1 +
          (A.d (e l • h x.2) + e l • h (φ x.1 + B.d x.2))
        rw [hA0, hB0, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, add_zero]
        split_ifs <;> simp
        rfl) (by
        refine (hBr l x.2).trans ?_
        change _ = ((if σ s = l then 1 else 0 : Module.End k _) x).2 +
          (φ (e l • h x.2) + B.d (e l • 0) + e l • 0)
        rw [map_zsmul, smul_zero, map_zero, add_zero, add_zero]
        split_ifs <;> simp
        rfl)
      Δξ_xl := fun _ _ => Commute.zero_left _
      Δξ_xr := fun m l => by
        rw [zero_mul, mul_zero, sub_zero, mul_smul_comm, smul_mul_assoc, (hξ m).1, (hξ m).2,
          smul_zero, add_zero] }⟩

variable (k n)

/-- Each strand has a translation exact on the left on the complex of a positive crossing. -/
theorem nonempty_coTranslation_positive (i : Fin (n - 1)) (s : Fin n) :
    Nonempty ((positive k n i).CoTranslation s) := by
  refine nonempty_coTranslation_cone (positive k n i) s (Crossing.coordDeriv k n i s)
    (pderiv s).toLinearMap (Crossing.incl k n i)
    (fun j => crossingCoeff i s * crossingCoeff i j) (crossingCoeff i) (crossingCoeff i s)
    (fun _ => rfl) rfl (shift_d_eq_zero _ _ _ rfl) ?_ ?_ ?_ ?_ ?_
    (fun h => -(Crossing.xi k n i (lo n i) * Crossing.incl k n i h)) ?_ ?_ ?_ ?_ ?_
  · intro a b (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ht
    change t ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) at ht
    change Crossing.coordDeriv k n i s t ∈
      (if b = 0 then soergelPiece k n i (a + -2 + 1) else ⊥)
    split_ifs at ht ⊢
    · rw [show a + -2 + 1 = a + 1 - 2 by ring]
      exact Crossing.coordDeriv_mem k n i s ht
    · obtain rfl := (Submodule.mem_bot k).mp ht
      simp
  · intro a b (f : MvPolynomial (Fin n) k) hf
    change f ∈ (if b - 1 = 0 then polyPiece k n (a - -1) else ⊥) at hf
    change pderiv s f ∈ (if b - 1 = 0 then polyPiece k n (a + -2 - -1) else ⊥)
    split_ifs at hf ⊢
    · rw [show a + -2 - -1 = a - -1 - 2 by ring]
      exact Crossing.pderiv_mem_polyPiece k n s hf
    · obtain rfl := (Submodule.mem_bot k).mp hf
      simp
  · intro a b (f : MvPolynomial (Fin n) k) hf
    change f ∈ (if b - 1 = 0 then polyPiece k n (a - -1) else ⊥) at hf
    change Crossing.incl k n i f ∈ (if b + -1 = 0 then soergelPiece k n i (a + 1) else ⊥)
    rw [← sub_eq_add_neg]
    split_ifs at hf ⊢
    · rw [show a + 1 = a - -1 by ring]
      exact Crossing.incl_mem k n i hf
    · obtain rfl := (Submodule.mem_bot k).mp hf
      simp
  · intro m
    constructor <;> refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · change crossingCoeff i m • unitMap k n i 0 = 0
      rw [map_zero, smul_zero]
    · exact smul_zero _
    · change Crossing.incl k n i (crossingCoeff i m • 0) = 0
      rw [smul_zero, map_zero]
    · rfl
  · intro j (f : MvPolynomial (Fin n) k)
    exact Crossing.incl_mul k n i (X j) f
  · intro j (f : MvPolynomial (Fin n) k)
    exact Crossing.one_tmul_X_mul_incl_sub k n i j f
  · intro j (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    exact Crossing.coordDeriv_tmul_one_mul k n i s j t
  · intro j (f : MvPolynomial (Fin n) k)
    exact Crossing.pderiv_X_mul_sub k n s j f
  · intro j (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    exact Crossing.coordDeriv_one_tmul_mul k n i s j t
  · intro j (f : MvPolynomial (Fin n) k)
    exact Crossing.pderiv_X_mul_sub_adjSwap k n i s j (Crossing.mulMap_incl k n i f)

/-- Each strand has a translation exact on the left on the complex of a negative crossing. -/
theorem nonempty_coTranslation_negative (i : Fin (n - 1)) (s : Fin n) :
    Nonempty ((negative k n i).CoTranslation s) := by
  refine nonempty_coTranslation_cone (negative k n i) s (pderiv s).toLinearMap
    (Crossing.coordDeriv k n i s - crossingCoeff i s • (Crossing.incl k n i ∘ₗ Crossing.nu k n i))
    (Crossing.nu k n i) (fun j => crossingCoeff i s * crossingCoeff i j) (crossingCoeff i)
    (crossingCoeff i s) (fun _ => rfl) (shift_d_eq_zero _ _ _ rfl) rfl ?_ ?_ ?_ ?_ ?_
    (fun t => (X (lo n i) - X (hi n i)) * Crossing.nu k n i t - mulMap k n i t) ?_ ?_ ?_ ?_ ?_
  · intro a b (f : MvPolynomial (Fin n) k) hf
    change f ∈ (if b - -1 = 0 then polyPiece k n (a - 1) else ⊥) at hf
    change pderiv s f ∈ (if b - -1 = 0 then polyPiece k n (a + -2 - 1) else ⊥)
    split_ifs at hf ⊢
    · rw [show a + -2 - 1 = a - 1 - 2 by ring]
      exact Crossing.pderiv_mem_polyPiece k n s hf
    · obtain rfl := (Submodule.mem_bot k).mp hf
      simp
  · intro a b (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ht
    change t ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) at ht
    change Crossing.coordDeriv k n i s t - crossingCoeff i s •
      Crossing.incl k n i (Crossing.nu k n i t) ∈
      (if b = 0 then soergelPiece k n i (a + -2 + 1) else ⊥)
    split_ifs at ht ⊢
    · rw [show a + -2 + 1 = a + 1 - 2 by ring]
      exact sub_mem (Crossing.coordDeriv_mem k n i s ht)
        (zsmul_mem (Crossing.incl_mem k n i (Crossing.nu_mem k n i ht)) _)
    · obtain rfl := (Submodule.mem_bot k).mp ht
      simp
  · intro a b (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ht
    change t ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) at ht
    change Crossing.nu k n i t ∈ (if b + -1 - -1 = 0 then polyPiece k n (a - 1) else ⊥)
    rw [show b + -1 - -1 = b by ring]
    split_ifs at ht ⊢
    · rw [show a - 1 = a + 1 - 2 by ring]
      exact Crossing.nu_mem k n i ht
    · obtain rfl := (Submodule.mem_bot k).mp ht
      simp
  · intro m
    constructor <;> refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · change crossingCoeff i m • mulMap k n i 0 = 0
      rw [map_zero, smul_zero]
    · exact smul_zero _
    · change Crossing.nu k n i (crossingCoeff i m • 0) = 0
      rw [smul_zero, map_zero]
    · rfl
  · intro j (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    exact Crossing.nu_tmul_one_mul k n i (X j) t
  · intro j (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    exact Crossing.X_mul_nu_sub k n i j t
  · intro j (f : MvPolynomial (Fin n) k)
    exact Crossing.pderiv_X_mul_sub k n s j f
  · intro j (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    exact Crossing.coordDeriv_sub_tmul_one_mul k n i s j t
  · intro j (f : MvPolynomial (Fin n) k)
    exact Crossing.pderiv_X_mul_sub_adjSwap k n i s j (BottSamelson.nu_unitMap k n i f)
  · intro j (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    exact Crossing.coordDeriv_sub_one_tmul_mul k n i s j t

/-- Each strand has a translation exact on the left on the complex of every letter. -/
theorem nonempty_coTranslation_letter (a : Fin (n - 1) × Bool) (s : Fin n) :
    Nonempty ((letter k n a).CoTranslation s) := by
  obtain ⟨i, _ | _⟩ := a
  · exact nonempty_coTranslation_negative k n i s
  · exact nonempty_coTranslation_positive k n i s

end TwistedAction

end Soergel
