/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RowSpace
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The roots of the first row on the row space

A root of the first row fixes the point of rank `n + 1` and translates the free entries, so on the
polynomials in the free entries it acts as a derivation along a constant vector, with coefficients
in the functions of rank `n + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.translationVector j`: the vector of the translation by the `j`-th root
  of the first row.

## Main results

* `OblomkovRozansky.Markov.entries_rootSubgroup_smul`: the translation.
* `OblomkovRozansky.Markov.lie_rowPolynomial_smul`: the derivation.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor)

variable {n : ℕ}

/-- The `j`-th root of the first row. -/
def rowRoot (j : Fin (n + 1)) : Root (n + 2) 1 :=
  ⟨0, 0, j.succ, Fin.succ_pos j⟩

theorem exists_rowRoot_eq {r : Root (n + 2) 1} (hr : r.row = 0) : ∃ j, rowRoot j = r := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
    (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _) r.row_lt_col))
  exact ⟨j, Root.ext (Subsingleton.elim _ _) hr.symm hj⟩

theorem matrixPart_rowRoot (j : Fin (n + 1)) (t : ℂ) :
    (matrixPart (rootSubgroup (G := Unit) (rowRoot j) t)).val =
      firstRowShear (Pi.single j t : Fin (n + 1) → ℂ) := by
  ext i k
  induction i using Fin.cases <;> induction k using Fin.cases <;>
    simp [rowRoot, rootSubgroup, matrixPart, transvection, firstRowShear, Pi.single_apply,
      Matrix.single_apply, Matrix.one_apply, eq_comm]

theorem drop_rootSubgroup_smul (j : Fin (n + 1)) (t : ℂ) (z : RowPoint n) :
    ((rootSubgroup (G := Unit) (rowRoot j) t) • z).drop = z.drop := by
  rw [RowPoint.drop_smul, dropHom_rootSubgroup_zero rfl, one_smul]

theorem translate_single (z : RestrictedPoint (n + 1)) (j : Fin (n + 1)) (t : ℂ)
    (f : FirstRow ℂ (Fin 2) (n + 1)) :
    translate z.triple.pair z.triple.v (cornerPair z) (Pi.single j t) f =
      f + t • translate z.triple.pair z.triple.v (cornerPair z) (Pi.single j 1) 0 := by
  refine Prod.ext ?_ (funext fun a => funext fun i => ?_) <;>
    simp [translate, Pi.single_apply, dotProduct]
  · split_ifs <;> ring

variable (n) in
/-- The value at a point of rank `n + 1`, on the functions. -/
def baseEval (z : RestrictedPoint (n + 1)) : restrictedRing (n + 1) →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (restrictedRing (n + 1)).val

variable (n) in
/-- The generic pair of rank `n + 1`. -/
def baseFamily (a : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) (restrictedRing (n + 1)) :=
  Matrix.of fun i k =>
    ⟨fun z => z.triple.pair a i k, triple_mem_restrictedRing (FreeTriple.entry a i k).2⟩

variable (n) in
/-- The generic vector of rank `n + 1`. -/
def baseVec (i : Fin (n + 1)) : restrictedRing (n + 1) :=
  ⟨fun z => z.triple.v i, triple_mem_restrictedRing (FreeTriple.vecEntry i).2⟩

variable (n) in
/-- The generic corner entries. -/
def baseCorner : Fin 2 → restrictedRing (n + 1) :=
  ![⟨fun z => z.triple.X 0 0, triple_mem_restrictedRing (FreeTriple.entry 0 0 0).2⟩, 0]

/-- The functions giving the translation by a root of the first row: `translate` of the generic
point at the `j`-th unit vector. -/
def translationVector (j : Fin (n + 1)) : RowIndex n → restrictedRing (n + 1) :=
  rowEquiv.symm (translate (baseFamily n) (baseVec n) (baseCorner n) (Pi.single j 1) 0)

theorem baseEval_translationVector (z : RestrictedPoint (n + 1)) (j : Fin (n + 1))
    (o : RowIndex n) :
    baseEval n z (translationVector j o) =
      rowEquiv.symm (translate z.triple.pair z.triple.v (cornerPair z) (Pi.single j 1) 0) o := by
  rcases o with _ | ⟨a, i⟩
  · simp [translationVector, translate, baseEval, baseVec]
  · fin_cases a
    · simp [translationVector, translate, baseEval, baseFamily, baseVec, baseCorner, cornerPair, Pi.single_apply, apply_ite,
        FreeTriple.pair, dotProduct]
      split_ifs <;> simp_all
    · simp [translationVector, translate, baseEval, baseFamily, baseVec, baseCorner, cornerPair, Pi.single_apply,
        FreeTriple.pair, dotProduct]

/-- **A root of the first row translates the free entries.** -/
theorem entries_rootSubgroup_smul (j : Fin (n + 1)) (t : ℂ) (z : RowPoint n) :
    ((rootSubgroup (G := Unit) (rowRoot j) t) • z).entries =
      fun o => z.entries o + t * baseEval n z.drop (translationVector j o) := by
  obtain ⟨⟨b, c⟩, rfl⟩ := (rowPointEquiv n).symm.surjective z
  set g : EquivGroup Unit (n + 2) 1 := rootSubgroup (rowRoot j) t
  set u : Fin (n + 1) → ℂ := Pi.single j t
  set Z := b.triple.pair
  set f : FirstRow ℂ (Fin 2) (n + 1) := rowEquiv c
  set f' := translate Z b.triple.v (cornerPair b) u f
  have hp : pairFactor g = fun _ => 1 := funext fun a => by
    fin_cases a <;> simp [pairFactor, g, rootSubgroup]
  have hpair : ∀ a, conj (matrixPart g) (extendFamily Z (cornerPair b) f) a =
      extendFamily Z (cornerPair b) f' a := fun a => by
    rw [conj, matrixPart_rowRoot, firstRowShear_mul_extendFamily (v := b.triple.v),
      Matrix.mul_assoc, ← matrixPart_rowRoot, Units.mul_inv, Matrix.mul_one]
  have hv : (matrixPart g).val *ᵥ extendVec b.triple.v f = extendVec b.triple.v f' := by
    rw [matrixPart_rowRoot, firstRowShear_mulVec_extendVec (Z := Z) (z := cornerPair b)]
  have key : (g • (rowPointEquiv n).symm (b, c)).entries = rowEquiv.symm f' := funext fun o => by
    rcases o with _ | ⟨a, i⟩
    · show ((g • rowTriple b c).v) 0 = f'.1
      rw [FreeTriple.v_smul, show ((g.2.2.1 : ℂˣ) : ℂ) = 1 from rfl, one_smul]
      exact congrFun hv 0
    · show (g • rowTriple b c).pair a 0 i.succ = f'.2 a i
      rw [FreeTriple.pair_smul, hp]
      simp only [one_smul]
      rw [show (rowTriple b c).pair = extendFamily Z (cornerPair b) f from
        funext fun a => by fin_cases a <;> rfl, hpair]
      rfl
  rw [key]
  funext o
  rw [show f' = _ from translate_single b j t f, map_add, LinearEquiv.map_smul,
    LinearEquiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    baseEval_translationVector]
  have hd : ((rowPointEquiv n).symm (b, c)).drop = b :=
    congrArg Prod.fst ((rowPointEquiv n).apply_symm_apply (b, c))
  have hc : ((rowPointEquiv n).symm (b, c)).entries = c :=
    congrArg Prod.snd ((rowPointEquiv n).apply_symm_apply (b, c))
  rw [hd, hc]

/-- The derivative of a polynomial along a line. -/
theorem hasDerivAt_eval₂_line {A σ : Type*} [CommRing A] (φ : A →+* ℂ) (x : σ → ℂ) (w : σ → A)
    (p : MvPolynomial σ A) :
    HasDerivAt (fun t : ℂ => eval₂ φ (fun o => x o + t * φ (w o)) p)
      (eval₂ φ x (mkDerivation A (fun o => C (w o)) p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) (φ a)
  | add p q hp hq =>
    simp only [eval₂_add, map_add]
    exact hp.add hq
  | mul_X p o hp =>
    have ho : HasDerivAt (fun t : ℂ => x o + t * φ (w o)) (φ (w o)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (φ (w o))).const_add (x o)
    have h := hp.mul ho
    simp only [zero_mul, add_zero] at h
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · rw [Derivation.leibniz, mkDerivation_X, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul,
        eval₂_mul, eval₂_C, eval₂_X]
      ring
    · simp

/-- **A root of the first row acts on polynomials as minus the derivation along its translation
vector**, on maps with values in a representation in which it is trivial. -/
theorem lie_rowPolynomial_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit (n + 2) 1) W} (hρ' : IsRationalRep unitFunctions ρ)
    (j : Fin (n + 1))
    (hρ : ∀ t, ρ (rootSubgroup (rowRoot j) t) = 1)
    (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) (w : W) :
    (rowSpace n).lie ρ (rowRoot j) (fun z => (rowPolynomial n p).1 z • w) =
      fun z => -(rowPolynomial n (mkDerivation _ (fun o => C (translationVector j o)) p)).1 z • w := by
  have hf : (fun z => (rowPolynomial n p).1 z • w) ∈ regularMaps (rowSpace n).ring W :=
    smul_vec_mem_regularMaps (rowPolynomial n p).2 w
  funext z
  refine (curveDeriv_linearMap (LinearMap.proj (R := ℂ) (φ := fun _ : RowPoint n => W) z) (curve_mem hρ' (rowRoot j) hf)).symm.trans ?_
  have hcurve : (fun t => (LinearMap.proj (R := ℂ) (φ := fun _ : RowPoint n => W) z) ((rowSpace n).mapRep ρ (rootSubgroup (rowRoot j) t)
      fun z => (rowPolynomial n p).1 z • w)) = fun t => eval₂ (baseEval n z.drop).toRingHom
        (fun o => z.entries o + -t * (baseEval n z.drop) (translationVector j o)) p • w := by
    funext t
    show ρ _ ((rowPolynomial n p).1 ((rootSubgroup (rowRoot j) t)⁻¹ • z) • w) = _
    rw [hρ, Module.End.one_apply, rootSubgroup_inv, rowPolynomial_apply, drop_rootSubgroup_smul,
      entries_rootSubgroup_smul]
    refine congrArg (· • w) (congrArg (eval₂ _ · p) (funext fun o => ?_))
    ring
  rw [hcurve]
  have h := hasDerivAt_eval₂_line (baseEval n z.drop).toRingHom z.entries (translationVector j) p
  rw [← neg_zero] at h
  refine (curveDeriv_smul_vec (h.comp 0 (hasDerivAt_neg 0)) w).trans (congrArg (· • w) ?_)
  rw [rowPolynomial_apply, mul_neg_one]
  rfl

end OblomkovRozansky.Markov
