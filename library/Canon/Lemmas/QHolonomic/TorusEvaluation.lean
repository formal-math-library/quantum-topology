import Canon.QHolonomic.CharacteristicVariety
import Canon.Lemmas.QHolonomic.Relations
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Evaluation of the quantum torus at a point of the classical torus

The evaluation `ε` at `q = 1` of the `q`-Weyl algebra extends to the quantum torus, with Laurent
polynomials in place of polynomials, and every element of the quantum torus is a monomial times an
element of the `q`-Weyl algebra. So the characteristic variety of a left ideal is cut out, in the
torus `(ℂˣ)²`, by the values of all its elements.

## Main results

* `QHolonomic.torusEval`: the value of an element of the quantum torus at a point `(x, y)`.
* `QHolonomic.torusEval_weylToTorus`: on the `q`-Weyl algebra it is `ε` followed by the evaluation
  at `(x, y)`.
* `QHolonomic.exists_e_mul_mem_range_weylToTorus`: clearing the negative exponents of an element.
* `QHolonomic.characteristicVariety_eq`: the characteristic variety through `torusEval`.
-/

namespace QHolonomic

open Skein Skein.QuantumTorus

variable {R S : Type*} [CommRing R] [CommRing S]

section TorusEval

variable (φ : R →+* S) (t : Rˣ) (ht : φ t * φ t = 1)

/-- The extension of `ε` to the quantum torus, with values in the Laurent polynomials in two
commuting variables: the generator `e (a, b)` goes to the monomial of exponent `(a, b)` with
coefficient `φ t ^ (-(a * b))`. -/
noncomputable def torusSpecialization :
    QuantumTorus R t detForm →+* AddMonoidAlgebra S (ℤ × ℤ) :=
  letI := (AddMonoidAlgebra.singleZeroRingHom.comp φ :
    R →+* AddMonoidAlgebra S (ℤ × ℤ)).toAlgebra
  (QuantumTorus.lift (B := AddMonoidAlgebra S (ℤ × ℤ))
    (fun p => AddMonoidAlgebra.single p (φ ((t ^ (-(p.1 * p.2)) : Rˣ) : R)))
    (fun a b => by
      have hu : Units.map φ.toMonoidHom t ^ (2 : ℤ) = 1 := by
        apply Units.ext
        rw [zpow_ofNat, pow_two]
        exact ht
      have key : ∀ k : ℤ, φ ((t ^ k : Rˣ) : R) = ((Units.map φ.toMonoidHom t ^ k : Sˣ) : S) :=
        fun k => by rw [← map_zpow]; rfl
      have h : detForm a b + -((a + b).1 * (a + b).2) =
          -(a.1 * a.2) + -(b.1 * b.2) + 2 * (-(a.2 * b.1)) := by
        simp only [detForm, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add]
        ring
      rw [AddMonoidAlgebra.single_mul_single, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        RingHom.comp_apply]
      refine Eq.trans ?_ (AddMonoidAlgebra.single_mul_single ..).symm
      rw [zero_add]
      congr 1
      rw [key, key, key, key, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, h,
        zpow_add _ (_ + _) (2 * _), zpow_mul, hu, one_zpow, mul_one])
    (by simp [AddMonoidAlgebra.one_def])).toRingHom

/-- The value at the point `(L, M) = (x, y)` of the classical specialisation of an element of the
quantum torus. -/
noncomputable def torusEval (x y : Sˣ) : QuantumTorus R t detForm →+* S :=
  (AddMonoidAlgebra.liftNCRingHom (RingHom.id S)
      ((Units.coeHom S).comp
        ((zpowersHom Sˣ x).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)) *
          (zpowersHom Sˣ y).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ))))
      fun _ _ => Commute.all _ _).comp
    (torusSpecialization φ t ht)

/-- The value on a generator: `e (a, b)` goes to `φ t ^ (-(a * b)) * x ^ a * y ^ b`. -/
theorem torusEval_e (x y : Sˣ) (a b : ℤ) :
    torusEval φ t ht x y (e t detForm (a, b)) =
      φ ((t ^ (-(a * b)) : Rˣ) : R) * ((x ^ a * y ^ b : Sˣ) : S) := by
  have h : torusSpecialization φ t ht (e t detForm (a, b)) =
      AddMonoidAlgebra.single (a, b) (φ ((t ^ (-(a * b)) : Rˣ) : R)) := by
    let _ := (AddMonoidAlgebra.singleZeroRingHom.comp φ :
      R →+* AddMonoidAlgebra S (ℤ × ℤ)).toAlgebra
    exact lift_e _ _ _ (a, b)
  rw [torusEval, RingHom.comp_apply, h]
  refine (AddMonoidAlgebra.liftNC_single ..).trans ?_
  simp

/-- Scalars are evaluated by `φ`. -/
theorem torusEval_algebraMap (x y : Sˣ) (r : R) :
    torusEval φ t ht x y (algebraMap R (QuantumTorus R t detForm) r) = φ r := by
  have h : torusSpecialization φ t ht (algebraMap R (QuantumTorus R t detForm) r) =
      AddMonoidAlgebra.single 0 (φ r) := by
    let _ := (AddMonoidAlgebra.singleZeroRingHom.comp φ :
      R →+* AddMonoidAlgebra S (ℤ × ℤ)).toAlgebra
    exact AlgHom.commutes _ r
  rw [torusEval, RingHom.comp_apply, h]
  refine (AddMonoidAlgebra.liftNC_single ..).trans ?_
  simp

/-- The value on a scalar multiple. -/
theorem torusEval_smul (x y : Sˣ) (r : R) (P : QuantumTorus R t detForm) :
    torusEval φ t ht x y (r • P) = φ r * torusEval φ t ht x y P := by
  rw [Algebra.smul_def, map_mul, torusEval_algebraMap]

end TorusEval

section WeylAlgebra

variable (φ : R →+* S) (q : R) (hq : φ q = 1)

/-- `ε` sends `E` to the variable `X 0`. -/
theorem specialization_E :
    QWeylAlgebra.specialization φ q hq (QWeylAlgebra.E q ()) = MvPolynomial.X 0 := by
  let _ := φ.toAlgebra
  exact QWeylAlgebra.lift_E _ _ ()

/-- `ε` sends `Q` to the variable `X 1`. -/
theorem specialization_Q :
    QWeylAlgebra.specialization φ q hq (QWeylAlgebra.Q q ()) = MvPolynomial.X 1 := by
  let _ := φ.toAlgebra
  exact QWeylAlgebra.lift_Q _ _ ()

/-- `ε` is `φ` on the scalars. -/
theorem specialization_algebraMap (r : R) :
    QWeylAlgebra.specialization φ q hq (algebraMap R _ r) = MvPolynomial.C (φ r) := by
  let _ := φ.toAlgebra
  exact AlgHom.commutes _ r

end WeylAlgebra

/-- The map to the quantum torus sends `E` to `L = e (1, 0)`. -/
theorem weylToTorus_E (t : Rˣ) :
    weylToTorus t (QWeylAlgebra.E _ ()) = e t detForm (1, 0) :=
  QWeylAlgebra.lift_E _ _ ()

/-- The map to the quantum torus sends `Q` to `M = e (0, 1)`. -/
theorem weylToTorus_Q (t : Rˣ) :
    weylToTorus t (QWeylAlgebra.Q _ ()) = e t detForm (0, 1) :=
  QWeylAlgebra.lift_Q _ _ ()

/-- On the `q`-Weyl algebra the evaluation of the quantum torus is `ε` followed by the evaluation
of polynomials at the point `(x, y)`. -/
theorem torusEval_weylToTorus (φ : R →+* S) (t : Rˣ) (ht : φ t * φ t = 1) (x y : Sˣ)
    (hq : φ ((t ^ 2 : Rˣ) : R) = 1) (P : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit) :
    torusEval φ t ht x y (weylToTorus t P) =
      MvPolynomial.eval ![(x : S), (y : S)] (QWeylAlgebra.specialization φ _ hq P) := by
  induction P using QWeylAlgebra.induction with
  | h_alg r =>
    rw [AlgHom.commutes, torusEval_algebraMap, specialization_algebraMap, MvPolynomial.eval_C]
  | hQ i =>
    rw [weylToTorus_Q, torusEval_e, specialization_Q, MvPolynomial.eval_X]
    simp
  | hE i =>
    rw [weylToTorus_E, torusEval_e, specialization_E, MvPolynomial.eval_X]
    simp
  | h_add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | h_mul P Q hP hQ => rw [map_mul, map_mul, hP, hQ, map_mul, map_mul]

/-- A monomial with nonnegative exponents comes from the `q`-Weyl algebra. -/
theorem e_natCast_mem_range_weylToTorus (t : Rˣ) (i j : ℕ) :
    e t detForm ((i : ℤ), (j : ℤ)) ∈ (weylToTorus t).range := by
  have hM : e t detForm ((0 : ℤ), (j : ℤ)) ∈ (weylToTorus t).range := by
    induction j with
    | zero =>
      rw [show ((0 : ℤ), ((0 : ℕ) : ℤ)) = (0 : ℤ × ℤ) from rfl, QuantumTorus.e_zero]
      exact one_mem _
    | succ j ih =>
      have h : e t detForm ((0 : ℤ), (j : ℤ)) * e t detForm (0, 1) =
          e t detForm ((0 : ℤ), ((j + 1 : ℕ) : ℤ)) := by
        have h0 : detForm ((0 : ℤ), (j : ℤ)) (0, 1) = 0 := by simp [detForm]
        rw [e_mul_e, h0, zpow_zero, Units.val_one, one_smul, Prod.mk_add_mk, add_zero,
          Nat.cast_succ]
      rw [← h]
      exact mul_mem ih ⟨_, weylToTorus_Q t⟩
  induction i with
  | zero => exact hM
  | succ i ih =>
    have h : e t detForm (((i + 1 : ℕ) : ℤ), (j : ℤ)) =
        (((t ^ detForm ((i : ℤ), (j : ℤ)) (1, 0))⁻¹ : Rˣ) : R) •
          (e t detForm ((i : ℤ), (j : ℤ)) * e t detForm (1, 0)) := by
      rw [e_mul_e, smul_smul, Units.inv_mul, one_smul]
      simp
    rw [h]
    exact Subalgebra.smul_mem _ (mul_mem ih ⟨_, weylToTorus_E t⟩) _

/-- Clearing negative exponents: multiplied on the left by `e (k, k)` for `k` large, every element
of the quantum torus comes from the `q`-Weyl algebra. -/
theorem exists_e_mul_mem_range_weylToTorus (t : Rˣ) (P : QuantumTorus R t detForm) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      e t detForm ((k : ℤ), (k : ℤ)) * P ∈ (weylToTorus t).range := by
  have hP : P ∈ Submodule.span R (Set.range (e t detForm : ℤ × ℤ → QuantumTorus R t detForm)) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hP
    refine ⟨a.natAbs + b.natAbs, fun k hk => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (k : ℤ) + a = i := ⟨((k : ℤ) + a).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℤ) + b = j := ⟨((k : ℤ) + b).toNat, by omega⟩
    rw [e_mul_e, Prod.mk_add_mk, hi, hj]
    exact Subalgebra.smul_mem _ (e_natCast_mem_range_weylToTorus t i j) _
  | zero => exact ⟨0, fun k _ => by simp⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨k₁, h₁⟩ := hP
    obtain ⟨k₂, h₂⟩ := hQ
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    rw [mul_add]
    exact add_mem (h₁ k (le_trans (le_max_left _ _) hk)) (h₂ k (le_trans (le_max_right _ _) hk))
  | smul r P _ hP =>
    obtain ⟨k₀, h⟩ := hP
    refine ⟨k₀, fun k hk => ?_⟩
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (h k hk) _

/-- The characteristic variety of a left ideal of the quantum torus is the set of points of the
torus `(ℂˣ)²` at which every element of the ideal has the value `0`. -/
theorem characteristicVariety_eq (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1)
    (I : Ideal (QuantumTorus R t detForm)) :
    characteristicVariety φ t ht I =
      {p : Fin 2 → ℂ | ∃ x y : ℂˣ, p 0 = x ∧ p 1 = y ∧ ∀ P ∈ I, torusEval φ t ht x y P = 0} := by
  have hq : φ ((t ^ 2 : Rˣ) : R) = 1 := by simp [pow_two, ht]
  have hpair : ∀ {p : Fin 2 → ℂ} {x y : ℂˣ}, p 0 = x → p 1 = y → p = ![(x : ℂ), (y : ℂ)] := by
    intro p x y hx hy
    funext i
    fin_cases i <;> simp [hx, hy]
  ext p
  simp only [characteristicVariety, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨Units.mk0 _ h0, Units.mk0 _ h1, rfl, rfl, fun P hP => ?_⟩
    obtain ⟨k, hk⟩ := exists_e_mul_mem_range_weylToTorus t P
    obtain ⟨W, hW⟩ := hk k le_rfl
    replace hW : weylToTorus t W = e t detForm ((k : ℤ), (k : ℤ)) * P := hW
    have h2 := h W (by rw [hW]; exact Ideal.mul_mem_left _ _ hP)
    rw [hpair (x := Units.mk0 _ h0) (y := Units.mk0 _ h1) rfl rfl,
      ← torusEval_weylToTorus φ t ht (Units.mk0 _ h0) (Units.mk0 _ h1) hq W, hW,
      map_mul] at h2
    refine (mul_eq_zero.1 h2).resolve_left ?_
    rw [torusEval_e]
    refine mul_ne_zero ?_ (Units.ne_zero _)
    exact ((Units.isUnit _).map φ).ne_zero
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨hx ▸ x.ne_zero, hy ▸ y.ne_zero, fun P hP => ?_⟩
    rw [hpair hx hy, ← torusEval_weylToTorus φ t ht x y hq P]
    exact h _ hP

end QHolonomic
