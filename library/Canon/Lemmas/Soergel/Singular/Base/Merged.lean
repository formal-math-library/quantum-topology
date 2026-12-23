import Canon.Lemmas.Soergel.Singular.BalancedRing
import Canon.Lemmas.Soergel.Singular.Base.Maps
import Canon.Lemmas.Soergel.Singular.Base.SingleStrand
import Canon.Lemmas.Soergel.Singular.Base.Variables
import Canon.Lemmas.Soergel.Singular.Restriction
import Canon.Lemmas.Soergel.Singular.SignedCrossing

/-!
# A crossing of colours `c + 1` and one over the strands at the end cut

The complex of a crossing of colours `c + 1` and one, tensored with the polynomials in the two
single roots and the strand of colour `c` at the end: its two terms are the images of `Q[β]`,
which kills the products `lowTarget` and `highTarget` of roots, and the differential multiplies by
the difference of two roots or is the quotient map.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Base.merged_eq_top`: the two maps fill the complex.
* `Soergel.Singular.Base.d_mergedMap_zero`, `Soergel.Singular.Base.d_mergedMap_one`.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular.Base

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (c : ℕ) (e : Bool)

/-- The ring at the end, with the variables of the crossing of colours `c + 1` and one on the
left. -/
def endRegular : GradedBimoduleComplex k (pairWeight 1 (c + 1)) (endWeight c) :=
  (regularGraded k (endWeight c)).restrictLeft (endVar k c) (endVar_family k c)

/-- The crossing over the strands at the end. -/
def merged : GradedBimoduleComplex k (pairWeight (c + 1) 1) (endWeight c) :=
  (signedCrossing k (c + 1) 1 e).tensor (endRegular k c)

variable (i : Fin (min (c + 1) 1 + 1))

/-- A term. -/
abbrev MergedTerm : Type := Balanced k (rightValue k (c + 1) 1 i) (endVar k c)

/-- A term inside the complex. -/
def mergedIncl : MergedTerm k c i →ₗ[k] (merged k c e).carrier :=
  Balanced.toTensor _ _ (M := signedCrossing k (c + 1) 1 e) (N := endRegular k c)
    (crossingSingle k (c + 1) 1 e i) (ofPoly k (endWeight c)).toLinearMap
    (fun y z => xr_crossingSingle y i z) (fun y z => regular_leftAct (endVar k c y) z)

/-- The component in a term. -/
def mergedProj : (merged k c e).carrier →ₗ[k] MergedTerm k c i :=
  Balanced.fromTensor _ _ (M := signedCrossing k (c + 1) 1 e) (N := endRegular k c)
    (crossingProj k (c + 1) 1 e i) (ofPoly k (endWeight c)).symm.toLinearMap
    (fun _ _ => rfl) (fun y n => by
      obtain ⟨p, rfl⟩ := (ofPoly k (endWeight c)).surjective n
      exact congrArg (ofPoly k (endWeight c)).symm (regular_leftAct (endVar k c y) p))

/-- The polynomials in `β` and the variables at the end in a term. -/
def mergedEval : (EndRing k c)[X] →ₐ[k] MergedTerm k c i :=
  Polynomial.aevalTower (Balanced.right (k := k) (rightValue k (c + 1) 1 i) (endVar k c))
    (-Balanced.left _ _ (leftValue k (c + 1) 1 i (.inr 0)))

/-- The polynomials in a term of the complex. -/
def mergedMap : (EndRing k c)[X] →ₗ[k] (merged k c e).carrier :=
  mergedIncl k c e i ∘ₗ (mergedEval k c i).toLinearMap

variable {k c e i}

theorem mergedEval_C (q : EndRing k c) :
    mergedEval k c i (C q) = Balanced.right _ _ q :=
  Polynomial.aevalTower_C ..

theorem mergedEval_X :
    mergedEval k c i X = -Balanced.left _ _ (leftValue k (c + 1) 1 i (.inr 0)) :=
  Polynomial.aevalTower_X ..

theorem mergedIncl_mul (y : SquareRing k (c + 1) 1 i) (q : EndRing k c) :
    mergedIncl k c e i (Balanced.left _ _ y * Balanced.right _ _ q) =
      tmul (signedCrossing k (c + 1) 1 e) (endRegular k c) (crossingSingle k (c + 1) 1 e i y)
        (ofPoly k (endWeight c) q) :=
  Balanced.toTensor_left_mul_right ..

theorem mergedMap_apply (P : (EndRing k c)[X]) :
    mergedMap k c e i P = mergedIncl k c e i (mergedEval k c i P) := rfl

theorem left_rightValue_inl :
    Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)
        (rightValue k (c + 1) 1 i (.inl 0)) = -mergedEval k c i (C (firstRoot k c)) := by
  rw [Balanced.left_eq_right, mergedEval_C, firstRoot, map_neg, neg_neg]
  rfl

theorem map_rightBlock_merged :
    (rightBlock k (c + 1) i).map
        (Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)).toRingHom =
      (mergedPoly k c).map ((mergedEval k c i).toRingHom.comp C) := by
  rw [rightBlock, map_monicOf, ← monicOf_coeff (hasTop_mergedPoly k c), map_monicOf]
  refine congrArg monicOf (funext fun r => ?_)
  exact (Balanced.left_eq_right (rightValue k (c + 1) 1 i) (endVar k c) (.inr r)).trans
    (mergedEval_C (i := i) _).symm

variable (k c i) in
/-- The relation in a term. -/
theorem merged_relation :
    (leftBlock k (c + 1) i).map
          (Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)).toRingHom *
        (X - C (mergedEval k c i X)) =
      ((X - C (C (firstRoot k c))) * (mergedPoly k c).map C).map (mergedEval k c i).toRingHom := by
  have h := congrArg (Polynomial.map
      (Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)).toRingHom)
    (strand_relation (k := k) (n := c + 1) (i := (i : ℕ)) (by omega) (by omega))
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_add, map_X,
    map_C, map_C, map_rightBlock_merged] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, left_rightValue_inl, C_neg,
    ← sub_eq_add_neg] at h
  rw [mergedEval_X, C_neg, sub_neg_eq_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    Polynomial.map_map]
  exact h

variable (k c i) in
/-- The polynomials at the start take the values `outerValue` in a term. -/
theorem left_leftValue (y : Fin (c + 1) ⊕ Fin 1) :
    Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)
        (leftValue k (c + 1) 1 i y) = mergedEval k c i (outerValue k c y) := by
  cases y with
  | inr r =>
    obtain rfl := Subsingleton.elim r 0
    show _ = mergedEval k c i (-X)
    rw [map_neg (mergedEval k c i), mergedEval_X, neg_neg]
  | inl r =>
    have h : (outerPoly k c).map (mergedEval k c i).toRingHom =
        (leftBlock k (c + 1) i).map
          (Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)).toRingHom := by
      rw [outerPoly, map_divByMonic _ (monic_X_sub_C _), ← merged_relation, mul_comm,
        Polynomial.map_sub, map_X, map_C]
      exact mul_divByMonic_left (monic_X_sub_C _)
    have hr := congrArg (fun F => F.coeff r) h
    simp only [coeff_map] at hr
    rw [leftBlock, coeff_monicOf_fin] at hr
    exact hr.symm

/-- A variable at the start multiplies by its value. -/
theorem mergedMap_outerValue_mul (y : Fin (c + 1) ⊕ Fin 1) (P : (EndRing k c)[X]) :
    mergedMap k c e i (outerValue k c y * P) =
      (merged k c e).xl y (mergedMap k c e i P) := by
  rw [mergedMap_apply, mergedMap_apply, map_mul, ← left_leftValue]
  exact (Balanced.xl_toTensor _ _ _ _ _ _ (fun w => xl_crossingSingle (e := e) y i w) _).symm

/-- The root `β` acts as a variable at the start. -/
theorem mergedMap_X_mul (P : (EndRing k c)[X]) :
    mergedMap k c e i (X * P) = -(merged k c e).xl (.inr 0) (mergedMap k c e i P) := by
  rw [← mergedMap_outerValue_mul, ← map_neg (mergedMap k c e i)]
  congr 1
  show X * P = -(-X * P)
  ring

/-- A variable at the end acts as itself. -/
theorem mergedMap_C_X_mul (y : EndVar c) (P : (EndRing k c)[X]) :
    mergedMap k c e i (C (MvPolynomial.X y) * P) =
      (merged k c e).xr y (mergedMap k c e i P) := by
  rw [mergedMap_apply, mergedMap_apply, map_mul, mergedEval_C]
  exact (Balanced.xr_toTensor _ _ _ _ _ _ (fun _ => rfl) _).symm

/-- The polynomials fill a term. -/
theorem mergedEval_surjective : Function.Surjective (mergedEval k c i) := by
  intro z
  show z ∈ (mergedEval k c i).range
  induction z using Balanced.induction with
  | add x y hx hy => exact add_mem hx hy
  | mul y q =>
    refine mul_mem ?_ ⟨C q, mergedEval_C q⟩
    have hy : y ∈ Algebra.adjoin k
        (Set.range (leftValue k (c + 1) 1 i) ∪ Set.range (rightValue k (c + 1) 1 i)) := by
      rw [adjoin_strandValues (k := k) (n := c + 1) (i := (i : ℕ)) (by omega) (by omega)]
      trivial
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨_, (left_leftValue k c i x).symm⟩
      · exact ⟨C (endVar k c x), (mergedEval_C _).trans (Balanced.left_eq_right _ _ x).symm⟩
    | algebraMap r =>
      exact (Balanced.left (k := k) (rightValue k (c + 1) 1 i) (endVar k c)).commutes r ▸
        Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

variable (k c e) in
/-- **The two maps fill the complex.** -/
theorem merged_eq_top : ⨆ i, LinearMap.range (mergedMap k c e i) = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  induction m using tensor_induction with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul m q =>
    let T : (signedCrossing k (c + 1) 1 e).carrier →ₗ[k] (endRegular k c).carrier →ₗ[k]
        (merged k c e).carrier := tmulₗ (signedCrossing k (c + 1) 1 e) (endRegular k c)
    obtain ⟨p, rfl⟩ : ∃ p : EndRing k c, ofPoly k (endWeight c) p = q :=
      (ofPoly k (endWeight c)).surjective q
    rw [← sum_crossingSingle m]
    let o : EndRing k c →ₗ[k] (endRegular k c).carrier := (ofPoly k (endWeight c)).toLinearMap
    show T _ (o p) ∈ _
    rw [map_sum T, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem (p := fun i => LinearMap.range (mergedMap k c e i)) i ?_
    obtain ⟨P, hP⟩ := mergedEval_surjective (k := k) (c := c) (i := i)
      (Balanced.left _ _ (crossingProj k (c + 1) 1 e i m) * Balanced.right _ _ p)
    exact ⟨P, ((mergedMap_apply P).trans (congrArg _ hP)).trans (mergedIncl_mul _ _)⟩

/-- The product of all roots kills a term. -/
theorem mergedEval_lowTarget :
    mergedEval k c i (lowTarget (firstRoot k c) (secondRoot k c) (restPoly k c)) = 0 := by
  have h := congrArg (fun F => F.eval (mergedEval k c i X)) (merged_relation k c i)
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, mul_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [lowTarget, map_mul, map_sub (mergedEval k c i)]
  exact (congrArg (_ * ·) (eval_map_C k c (mergedEval k c i).toRingHom (mergedPoly k c)).symm).trans
    h.symm

/-- The product of the last roots kills the smaller term. -/
theorem mergedEval_highTarget (hi : (i : ℕ) = 1) :
    mergedEval k c i (highTarget (secondRoot k c) (restPoly k c)) = 0 := by
  obtain ⟨iv, hiv⟩ := i
  obtain rfl : iv = 1 := hi
  set φ := Balanced.left (k := k) (rightValue k (c + 1) 1 1) (endVar k c)
  have h := congrArg φ.toRingHom (eval_rightBlock_one (k := k) (n := c + 1))
  rw [map_zero, ← eval_map_apply, map_neg] at h
  show mergedEval k c ⟨1, hiv⟩ (mergedPoly k c) = 0
  refine (eval_map_C k c (mergedEval k c ⟨1, hiv⟩).toRingHom (mergedPoly k c)).symm.trans ?_
  refine Eq.trans ?_ h
  rw [show (mergedPoly k c).map ((mergedEval k c ⟨1, hiv⟩).toRingHom.comp C) =
    (rightBlock k (c + 1) 1).map φ.toRingHom from map_rightBlock_merged.symm]
  exact congrArg (fun x => eval x _) mergedEval_X

variable (k c) in
/-- The index of the smaller term. -/
abbrev mergedOne : Fin (min (c + 1) 1 + 1) := termOne (Nat.le_add_left 1 c)

variable (k c e) in
/-- The inclusion of the larger term. -/
def ofLowMerged : Low (firstRoot k c) (secondRoot k c) (restPoly k c) →ₗ[k]
    (merged k c e).carrier :=
  descend _ (mergedMap k c e (termZero (c + 1))) fun P => by
    rw [mergedMap_apply, map_mul, mergedEval_lowTarget, mul_zero, map_zero]

variable (k c e) in
/-- The inclusion of the smaller term. -/
def ofHighMerged : High (secondRoot k c) (restPoly k c) →ₗ[k] (merged k c e).carrier :=
  descend _ (mergedMap k c e (mergedOne c)) fun P => by
    rw [mergedMap_apply, map_mul, mergedEval_highTarget rfl, mul_zero, map_zero]

theorem ofLowMerged_mk (P : (EndRing k c)[X]) :
    ofLowMerged k c e (Ideal.Quotient.mk _ P) = mergedMap k c e (termZero (c + 1)) P := rfl

theorem ofHighMerged_mk (P : (EndRing k c)[X]) :
    ofHighMerged k c e (Ideal.Quotient.mk _ P) = mergedMap k c e (mergedOne c) P := rfl

/-! ### The differential -/

theorem mergedMap_one (i : Fin (min (c + 1) 1 + 1)) :
    mergedMap k c e i 1 = tmul (signedCrossing k (c + 1) 1 e) (endRegular k c)
      (crossingSingle k (c + 1) 1 e i 1) (ofPoly k (endWeight c) 1) := by
  refine Eq.trans ?_ (mergedIncl_mul 1 1)
  rw [mergedMap_apply, map_one]
  exact congrArg (mergedIncl k c e i) ((one_mul _).symm.trans (congrArg₂ (· * ·)
    (Balanced.left (k := k) _ _).toRingHom.map_one.symm
    (Balanced.right (k := k) _ _).toRingHom.map_one.symm))

/-- The differential at a polynomial is that at one, multiplied. -/
theorem d_mergedMap_ext {i' : Fin (min (c + 1) 1 + 1)} {s : (EndRing k c)[X]}
    (h : (merged k c e).d (mergedMap k c e i 1) = mergedMap k c e i' s) (P : (EndRing k c)[X]) :
    (merged k c e).d (mergedMap k c e i P) = mergedMap k c e i' (s * P) := by
  have hq : ∀ (q : EndRing k c) (P : (EndRing k c)[X]),
      (merged k c e).d (mergedMap k c e i P) = mergedMap k c e i' (s * P) →
      (merged k c e).d (mergedMap k c e i (C q * P)) = mergedMap k c e i' (s * (C q * P)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      intro P hP
      rw [show (C (MvPolynomial.C r) : (EndRing k c)[X]) = algebraMap k _ r from rfl,
        ← Algebra.smul_def, mul_smul_comm, map_smul, map_smul, map_smul, hP]
    | add p q hp hq =>
      intro P hP
      rw [map_add, add_mul, map_add, map_add, mul_add, map_add, hp P hP, hq P hP]
    | mul_X p y hp =>
      intro P hP
      rw [C_mul, mul_assoc]
      refine hp _ ?_
      rw [mergedMap_C_X_mul, d_xr_apply, hP, ← mergedMap_C_X_mul]
      exact congrArg (mergedMap k c e i') (mul_left_comm _ _ _)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, mul_add, map_add, hP, hQ]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    refine hq q _ ?_
    induction n with
    | zero => rwa [pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ', mergedMap_X_mul, map_neg, d_xl_apply, ih, ← mergedMap_X_mul]
      exact congrArg (mergedMap k c e i') (mul_left_comm _ _ _)

variable (k c) in
theorem d_mergedMap_zero (P : (EndRing k c)[X]) :
    (merged k c e).d (mergedMap k c e (termZero (c + 1)) P) =
      bif e then 0 else mergedMap k c e (mergedOne c) P := by
  have h : (merged k c e).d (mergedMap k c e (termZero (c + 1)) 1) =
      mergedMap k c e (mergedOne c) (bif e then 0 else 1) := by
    rw [mergedMap_one]
    refine (tensor_d_tmul _ _ _ _).trans ?_
    rw [show (endRegular k c).d (ofPoly k (endWeight c) 1) = 0 from rfl]
    refine (congrArg (_ + ·) (GradedBimoduleComplex.tmul_zero _ _ _)).trans ?_
    rw [add_zero]
    refine (congrArg (fun x => tmul _ (endRegular k c) x _)
      (d_crossingSingle_zero (e := e) (Nat.le_add_left 1 c) 1)).trans ?_
    cases e
    · refine Eq.trans ?_ (mergedMap_one (mergedOne c)).symm
      exact congrArg (fun y => tmul _ (endRegular k c)
        (crossingSingle k (c + 1) 1 false (mergedOne c) y) _)
        (squareUp_one (Nat.le_add_left 1 c))
    · exact (GradedBimoduleComplex.zero_tmul _ _ _).trans (map_zero _).symm
  rw [d_mergedMap_ext h]
  cases e <;> simp

variable (k c) in
theorem d_mergedMap_one (P : (EndRing k c)[X]) :
    (merged k c e).d (mergedMap k c e (mergedOne c) P) =
      bif e then mergedMap k c e (termZero (c + 1)) ((C (firstRoot k c) - X) * P) else 0 := by
  have h : (merged k c e).d (mergedMap k c e (mergedOne c) 1) =
      mergedMap k c e (termZero (c + 1)) (bif e then C (firstRoot k c) - X else 0) := by
    rw [mergedMap_one]
    refine (tensor_d_tmul _ _ _ _).trans ?_
    rw [show (endRegular k c).d (ofPoly k (endWeight c) 1) = 0 from rfl]
    refine (congrArg (_ + ·) (GradedBimoduleComplex.tmul_zero _ _ _)).trans ?_
    rw [add_zero]
    refine (congrArg (fun x => tmul _ (endRegular k c) x _)
      (d_crossingSingle_one (e := e) (Nat.le_add_left 1 c) 1)).trans ?_
    cases e
    · exact (GradedBimoduleComplex.zero_tmul _ _ _).trans (map_zero _).symm
    · refine (congrArg (fun y => tmul _ (endRegular k c)
        (crossingSingle k (c + 1) 1 true (termZero (c + 1)) y) _)
        (squareDown_one (Nat.le_add_left 1 c))).trans ?_
      refine (mergedIncl_mul (i := termZero (c + 1)) _ 1).symm.trans
        (congrArg (mergedIncl k c true (termZero (c + 1))) ?_)
      rw [show Balanced.right (k := k) (rightValue k (c + 1) 1 (termZero (c + 1))) (endVar k c) 1 =
          1
        from (Balanced.right (k := k) _ _).toRingHom.map_one, mul_one]
      have h0 : Balanced.left (k := k) (rightValue k (c + 1) 1 (termZero (c + 1))) (endVar k c)
          (leftValue k (c + 1) 1 (termZero (c + 1)) (.inr 0) -
            rightValue k (c + 1) 1 (termZero (c + 1)) (.inl 0)) =
          mergedEval k c (termZero (c + 1)) (C (firstRoot k c) - X) := by
        rw [map_sub, left_rightValue_inl, map_sub (mergedEval k c (termZero (c + 1))),
          mergedEval_X]
        ring
      exact h0
  rw [d_mergedMap_ext h]
  cases e <;> simp

end Soergel.Singular.Base
