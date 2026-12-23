import Canon.Lemmas.Soergel.Singular.BalancedRing
import Canon.Lemmas.Soergel.Singular.Base.SingleStrand
import Canon.Lemmas.Soergel.Singular.Base.Variables
import Canon.Lemmas.Soergel.Singular.Extended
import Canon.Lemmas.Soergel.Singular.SignedCrossing

/-!
# Two crossings with a strand of colour one in a row

A strand of colour one crosses a strand of colour `c` and then one of colour one.  The composite
complex has four terms, each the image of polynomials in the left root `α` of colour one, the
left root `β` of the crossing strand and the variables at the end
(`Soergel.Singular.Base.planeMap`), and the differential multiplies by the differences of roots.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Base.planeEval_middlePoly`, `planeEval_restPoly`: the relations in a term.
* `Soergel.Singular.Base.composite_eq_top`: the four maps fill the composite.
* `Soergel.Singular.Base.d_planeMap_zero_one` and its three companions: the differential.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular.Base

open GradedBimoduleComplex

section Extension

variable {k : Type} [CommRing k] {a b : ℕ} {σ τ : Type} (ws : σ → ℤ)

/-- The value of an enlarged variable in a term with extended scalars. -/
def extValue {R : Type} [CommRing R] [Algebra k R] (v : τ → R) :
    τ ⊕ σ → R ⊗[k] MvPolynomial σ k :=
  Sum.elim (fun y => v y ⊗ₜ 1) fun s => 1 ⊗ₜ MvPolynomial.X s

theorem extValue_inl {R : Type} [CommRing R] [Algebra k R] (v : τ → R) (y : τ) :
    extValue (k := k) (σ := σ) v (.inl y) = v y ⊗ₜ 1 := rfl

theorem extValue_inr {R : Type} [CommRing R] [Algebra k R] (v : τ → R) (s : σ) :
    extValue (k := k) v (.inr s) = (1 : R) ⊗ₜ MvPolynomial.X s := rfl

/-- An element of a term with extended scalars in the extended crossing. -/
def extSingle (e : Bool) (i : Fin (min a b + 1)) :
    SquareRing k a b i ⊗[k] MvPolynomial σ k →ₗ[k]
      ((signedCrossing k a b e).extendScalars ws).carrier :=
  TensorProduct.map (crossingSingle k a b e i) LinearMap.id

/-- The component of the extended crossing in a term. -/
def extProj (e : Bool) (i : Fin (min a b + 1)) :
    ((signedCrossing k a b e).extendScalars ws).carrier →ₗ[k]
      SquareRing k a b i ⊗[k] MvPolynomial σ k :=
  TensorProduct.map (crossingProj k a b e i) LinearMap.id

variable {ws} {e : Bool}

theorem extSingle_tmul (i : Fin (min a b + 1)) (y : SquareRing k a b i) (p : MvPolynomial σ k) :
    extSingle ws e i (y ⊗ₜ p) = extTmul ws _ (crossingSingle k a b e i y) p := rfl

theorem extProj_extSingle (i : Fin (min a b + 1)) (z : SquareRing k a b i ⊗[k] MvPolynomial σ k) :
    extProj ws e i (extSingle ws e i z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y p => exact congrArg (· ⊗ₜ[k] p) (crossingProj_crossingSingle i y)
  | add x y hx hy => simp [hx, hy]

theorem extProj_extSingle_of_ne {i j : Fin (min a b + 1)} (h : i ≠ j)
    (z : SquareRing k a b j ⊗[k] MvPolynomial σ k) :
    extProj ws e i (extSingle ws e j z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y p =>
    exact (congrArg (· ⊗ₜ[k] p) (crossingProj_crossingSingle_of_ne h y)).trans
      (TensorProduct.zero_tmul _ p)
  | add x y hx hy => simp [hx, hy]

theorem xl_extSingle (x : (Fin a ⊕ Fin b) ⊕ σ) (i : Fin (min a b + 1))
    (z : SquareRing k a b i ⊗[k] MvPolynomial σ k) :
    ((signedCrossing k a b e).extendScalars ws).xl x (extSingle ws e i z) =
      extSingle ws e i (extValue (k := k) (leftValue k a b i) x * z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y p =>
    cases x with
    | inl x =>
      simp only [extValue, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] p) (xl_crossingSingle x i y)
    | inr s =>
      simp only [extValue, Sum.elim_inr, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  | add x y hx hy => simp [hx, hy, mul_add]

theorem xr_extSingle (x : (Fin b ⊕ Fin a) ⊕ σ) (i : Fin (min a b + 1))
    (z : SquareRing k a b i ⊗[k] MvPolynomial σ k) :
    ((signedCrossing k a b e).extendScalars ws).xr x (extSingle ws e i z) =
      extSingle ws e i (extValue (k := k) (rightValue k a b i) x * z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y p =>
    cases x with
    | inl x =>
      simp only [extValue, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] p) (xr_crossingSingle x i y)
    | inr s =>
      simp only [extValue, Sum.elim_inr, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  | add x y hx hy => simp [hx, hy, mul_add]

theorem extProj_xl (x : (Fin a ⊕ Fin b) ⊕ σ) (i : Fin (min a b + 1))
    (m : ((signedCrossing k a b e).extendScalars ws).carrier) :
    extProj ws e i (((signedCrossing k a b e).extendScalars ws).xl x m) =
      extValue (k := k) (leftValue k a b i) x * extProj ws e i m := by
  induction m using extendScalars_induction with
  | zero => simp
  | tmul m p =>
    cases x with
    | inl x =>
      show (leftValue k a b i x * _) ⊗ₜ[k] p = (leftValue k a b i x ⊗ₜ[k] (1 : _)) * (_ ⊗ₜ p)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | inr s =>
      show _ ⊗ₜ[k] (MvPolynomial.X s * p) = ((1 : SquareRing k a b i) ⊗ₜ[k] MvPolynomial.X s) *
        (crossingProj k a b e i m ⊗ₜ p)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  | add x y hx hy => simp [hx, hy, mul_add]

theorem extProj_xr (x : (Fin b ⊕ Fin a) ⊕ σ) (i : Fin (min a b + 1))
    (m : ((signedCrossing k a b e).extendScalars ws).carrier) :
    extProj ws e i (((signedCrossing k a b e).extendScalars ws).xr x m) =
      extValue (k := k) (rightValue k a b i) x * extProj ws e i m := by
  induction m using extendScalars_induction with
  | zero => simp
  | tmul m p =>
    cases x with
    | inl x =>
      show (rightValue k a b i x * _) ⊗ₜ[k] p = (rightValue k a b i x ⊗ₜ[k] (1 : _)) * (_ ⊗ₜ p)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | inr s =>
      show _ ⊗ₜ[k] (MvPolynomial.X s * p) = ((1 : SquareRing k a b i) ⊗ₜ[k] MvPolynomial.X s) *
        (crossingProj k a b e i m ⊗ₜ p)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  | add x y hx hy => simp [hx, hy, mul_add]

theorem sum_extSingle (m : ((signedCrossing k a b e).extendScalars ws).carrier) :
    ∑ i, extSingle ws e i (extProj ws e i m) = m := by
  induction m using extendScalars_induction with
  | zero => simp
  | tmul m p =>
    show ∑ i, (crossingSingle k a b e i (crossingProj k a b e i m)) ⊗ₜ[k] p = m ⊗ₜ[k] p
    rw [← TensorProduct.sum_tmul, sum_crossingSingle]
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy]

theorem sign_extSingle (i : Fin (min a b + 1))
    (z : SquareRing k a b i ⊗[k] MvPolynomial σ k) :
    ((signedCrossing k a b e).extendScalars ws).sign (extSingle ws e i z) =
      ((((termDegree e i).negOnePow : ℤˣ) : ℤ) : k) • extSingle ws e i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y p => rw [extSingle_tmul, sign_extTmul, sign_crossingSingle, smul_extTmul]
  | add x y hx hy => simp [hx, hy]

end Extension

variable (k : Type) [CommRing k] (c : ℕ) (e : Bool)

/-- A variable between the crossings as a right variable of the first. -/
def betweenVar : EndVar c → (Fin 1 ⊕ Fin c) ⊕ Fin 1 :=
  Sum.elim (Sum.elim (fun r => .inr r) fun r => .inl (.inl r)) fun r => .inl (.inr r)

/-- The first crossing. -/
def firstCrossing : GradedBimoduleComplex k (startWeight c) (endWeight c) :=
  ((signedCrossing k c 1 e).extendScalars (restWeight 1)).comap id (betweenVar c) (fun _ => rfl)
    (by rintro ((r | r) | r) <;> rfl)

/-- The second crossing. -/
def secondCrossing : GradedBimoduleComplex k (endWeight c) (endWeight c) :=
  (signedCrossing k 1 1 e).extendScalars (restWeight c)

/-- The two crossings in a row. -/
def composite : GradedBimoduleComplex k (startWeight c) (endWeight c) :=
  (firstCrossing k c e).tensor (secondCrossing k c e)

variable (i : Fin (min c 1 + 1)) (j : Fin (min 1 1 + 1))

/-- A term of the first crossing as a ring. -/
abbrev FirstRing : Type := SquareRing k c 1 i ⊗[k] MvPolynomial (Fin 1) k

/-- A term of the second crossing as a ring. -/
abbrev SecondRing : Type := SquareRing k 1 1 j ⊗[k] MvPolynomial (Fin c) k

/-- The variables between the crossings in a term of the first. -/
abbrev betweenFirst (y : EndVar c) : FirstRing k c i :=
  extValue (k := k) (rightValue k c 1 i) (betweenVar c y)

/-- The variables between the crossings in a term of the second. -/
abbrev betweenSecond : EndVar c → SecondRing k c j := extValue (k := k) (leftValue k 1 1 j)

/-- A term of the composite. -/
abbrev Vertex : Type := Balanced k (betweenFirst k c i) (betweenSecond k c j)

/-- A term inside the composite. -/
def vertexIncl : Vertex k c i j →ₗ[k] (composite k c e).carrier :=
  Balanced.toTensor _ _ (M := firstCrossing k c e) (N := secondCrossing k c e)
    (extSingle (restWeight 1) e i) (extSingle (restWeight c) e j)
    (fun y z => xr_extSingle (betweenVar c y) i z) (fun y z => xl_extSingle y j z)

/-- The component in a term. -/
def vertexProj : (composite k c e).carrier →ₗ[k] Vertex k c i j :=
  Balanced.fromTensor _ _ (M := firstCrossing k c e) (N := secondCrossing k c e)
    (extProj (restWeight 1) e i) (extProj (restWeight c) e j)
    (fun y m => extProj_xr (betweenVar c y) i m) (fun y m => extProj_xl y j m)

/-- A value at the start in a term. -/
def startValue (x : StartVar c) : Vertex k c i j :=
  Balanced.left _ _ (extValue (k := k) (leftValue k c 1 i) x)

/-- The polynomials at the end in a term. -/
def endValue : EndRing k c →ₐ[k] Vertex k c i j :=
  MvPolynomial.aeval fun y => Balanced.right _ _ (extValue (k := k) (rightValue k 1 1 j) y)

/-- The polynomials in `α`, `β` and the variables at the end in a term. -/
def planeEval : Plane k c →ₐ[k] Vertex k c i j :=
  Polynomial.aevalTower
    (Polynomial.aevalTower (endValue k c i j) (-startValue k c i j (.inl (.inr 0))))
    (-startValue k c i j (.inr 0))

/-- The homomorphism into a term from a term of the first crossing. -/
abbrev firstHom : SquareRing k c 1 i →ₐ[k] Vertex k c i j :=
  (Balanced.left _ _).comp (Algebra.TensorProduct.includeLeft (R := k) (S := k))

/-- The homomorphism into a term from a term of the second crossing. -/
abbrev secondHom : SquareRing k 1 1 j →ₐ[k] Vertex k c i j :=
  (Balanced.right _ _).comp (Algebra.TensorProduct.includeLeft (R := k) (S := k))

/-- The polynomials in a term of the composite. -/
def planeMap : Plane k c →ₗ[k] (composite k c e).carrier :=
  vertexIncl k c e i j ∘ₗ (planeEval k c i j).toLinearMap

variable {k c e i j}

theorem planeEval_X : planeEval k c i j X = -startValue k c i j (.inr 0) :=
  Polynomial.aevalTower_X ..

theorem planeEval_C (P : (EndRing k c)[X]) :
    planeEval k c i j (C P) =
      Polynomial.aevalTower (endValue k c i j) (-startValue k c i j (.inl (.inr 0))) P :=
  Polynomial.aevalTower_C ..

theorem planeEval_C_X :
    planeEval k c i j (C X) = -startValue k c i j (.inl (.inr 0)) := by
  rw [planeEval_C, Polynomial.aevalTower_X]

theorem planeEval_C_C (q : EndRing k c) : planeEval k c i j (C (C q)) = endValue k c i j q := by
  rw [planeEval_C, Polynomial.aevalTower_C]

theorem endValue_X (y : EndVar c) :
    endValue k c i j (MvPolynomial.X y) = Balanced.right _ _ (extValue (k := k) (rightValue k 1 1 j)
        y) :=
  MvPolynomial.aeval_X _ y

theorem planeEval_C_C_X (y : EndVar c) :
    planeEval k c i j (C (C (MvPolynomial.X y))) =
      Balanced.right _ _ (extValue (k := k) (rightValue k 1 1 j) y) := by
  rw [planeEval_C_C, endValue_X]

theorem secondHom_leftValue_inl :
    secondHom k c i j (leftValue k 1 1 j (.inl 0)) = -planeEval k c i j X := by
  rw [planeEval_X, neg_neg]
  exact (Balanced.left_eq_right (betweenFirst k c i) (betweenSecond k c j) (.inl (.inl 0))).symm

theorem secondHom_rightValue_inl :
    secondHom k c i j (rightValue k 1 1 j (.inl 0)) =
      -planeEval k c i j (C (C (firstRoot k c))) := by
  rw [firstRoot, map_neg, map_neg, map_neg, neg_neg, planeEval_C_C_X]
  rfl

theorem secondHom_rightValue_inr :
    secondHom k c i j (rightValue k 1 1 j (.inr 0)) =
      -planeEval k c i j (C (C (secondRoot k c))) := by
  rw [secondRoot, map_neg, map_neg, map_neg, neg_neg, planeEval_C_C_X]
  rfl

theorem secondHom_leftValue_inr :
    secondHom k c i j (leftValue k 1 1 j (.inr 0)) =
      -planeEval k c i j (betweenRoot k c) := by
  have hj : (j : ℕ) ≤ 1 := by omega
  have h := congrArg (Polynomial.map (secondHom k c i j).toRingHom)
    (strand_relation (k := k) (n := 1) (i := (j : ℕ)) hj hj)
  rw [leftBlock, rightBlock, monicOf_one, monicOf_one] at h
  simp only [Polynomial.map_mul, Polynomial.map_add, map_X, map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, secondHom_leftValue_inl, secondHom_rightValue_inl,
    secondHom_rightValue_inr] at h
  have h0 := congrArg (fun F => F.eval 0) h
  have h1 := congrArg (fun F => F.eval 1) h
  simp only [eval_mul, eval_add, eval_X, eval_C] at h0 h1
  rw [betweenRoot, map_sub (planeEval k c i j), map_add, map_add, map_add]
  linear_combination h1 - h0

theorem firstHom_rightValue_inl :
    firstHom k c i j (rightValue k c 1 i (.inl 0)) = -planeEval k c i j (betweenRoot k c) :=
  (Balanced.left_eq_right (betweenFirst k c i) (betweenSecond k c j) (.inl (.inr 0))).trans
    secondHom_leftValue_inr

theorem firstHom_leftValue_inr :
    firstHom k c i j (leftValue k c 1 i (.inr 0)) = -planeEval k c i j (C X) := by
  rw [planeEval_C_X, neg_neg]
  rfl

/-- The root `α` is a root of the polynomial `(T - γ) (T - δ)`. -/
theorem planeEval_middlePoly :
    planeEval k c i j (middlePoly (firstRoot k c) (secondRoot k c)) = 0 := by
  have hj : (j : ℕ) ≤ 1 := by omega
  have h := congrArg (Polynomial.map (secondHom k c i j).toRingHom)
    (strand_relation (k := k) (n := 1) (i := (j : ℕ)) hj hj)
  rw [leftBlock, rightBlock, monicOf_one, monicOf_one] at h
  simp only [Polynomial.map_mul, Polynomial.map_add, map_X, map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, secondHom_leftValue_inl, secondHom_leftValue_inr, secondHom_rightValue_inl,
    secondHom_rightValue_inr] at h
  have h1 := congrArg (fun F => F.eval (planeEval k c i j X)) h
  simp only [eval_mul, eval_add, eval_X, eval_C] at h1
  rw [middlePoly, map_mul, map_sub (planeEval k c i j), map_sub (planeEval k c i j)]
  linear_combination -h1

theorem firstHom_rightValue_inr (r : Fin c) :
    firstHom k c i j (rightValue k c 1 i (.inr r)) =
      planeEval k c i j (C (C (MvPolynomial.X (.inr r)))) := by
  have h := Balanced.left_eq_right (k := k) (betweenFirst k c i) (betweenSecond k c j) (.inr r)
  rw [planeEval_C_C_X, extValue_inr]
  refine Eq.trans ?_ (h.trans (congrArg _ (extValue_inr _ r)))
  rfl

theorem map_rightBlock_first :
    (rightBlock k c i).map (firstHom k c i j).toRingHom =
      (restPoly k c).map ((planeEval k c i j).toRingHom.comp (C.comp C)) := by
  rw [rightBlock, restPoly, map_monicOf, map_monicOf]
  exact congrArg monicOf (funext fun r => firstHom_rightValue_inr r)

/-- Evaluation of a polynomial at the end at `β`, in a term. -/
theorem eval_planeEval (F : (EndRing k c)[X]) :
    (F.map ((planeEval k c i j).toRingHom.comp (C.comp C))).eval (planeEval k c i j (C X)) =
      planeEval k c i j (C F) := by
  rw [← RingHom.comp_assoc]
  exact eval_map_C k c ((planeEval k c i j).toRingHom.comp C) F

variable (k c i j) in
/-- The relation of the first crossing in a term. -/
theorem first_relation :
    (leftBlock k c i).map (firstHom k c i j).toRingHom *
        (X - C (planeEval k c i j (C X))) =
      (X - C (planeEval k c i j (betweenRoot k c))) *
        (restPoly k c).map ((planeEval k c i j).toRingHom.comp (C.comp C)) := by
  have h := congrArg (Polynomial.map (firstHom k c i j).toRingHom)
    (strand_relation (k := k) (n := c) (i := (i : ℕ)) (by omega) (by omega))
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_add, map_X,
    map_C, map_C, map_rightBlock_first] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, firstHom_rightValue_inl,
    firstHom_leftValue_inr] at h
  simp only [C_neg, ← sub_eq_add_neg] at h
  exact h

/-- The product of the roots at the end and the polynomials at the start. -/
theorem start_relation :
    (X - C (planeEval k c i j X)) * (leftBlock k c i).map (firstHom k c i j).toRingHom *
        (X - C (planeEval k c i j (C X))) =
      (((X - C (C (firstRoot k c))) * (mergedPoly k c).map C).map
        ((planeEval k c i j).toRingHom.comp C)) := by
  rw [mul_assoc, first_relation, mergedPoly, betweenRoot, map_sub (planeEval k c i j), map_add,
      map_add,
    map_add]
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map,
    RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingHom.comp_assoc]
  have hm := planeEval_middlePoly (k := k) (c := c) (i := i) (j := j)
  rw [middlePoly, map_mul, map_sub (planeEval k c i j), map_sub (planeEval k c i j)] at hm
  set D := (restPoly k c).map ((↑(planeEval k c i j) : Plane k c →+* Vertex k c i j).comp (C.comp
      C))
  set α := planeEval k c i j X
  set γ := planeEval k c i j (C (C (firstRoot k c)))
  set δ := planeEval k c i j (C (C (secondRoot k c)))
  have hm' := congrArg (C : Vertex k c i j → (Vertex k c i j)[X]) hm
  simp only [C_mul, C_sub, C_0, C_add] at hm' ⊢
  linear_combination -D * hm'

variable (k c i j) in
/-- The substitution at the start takes the values `outerValue` in a term. -/
theorem aeval_startVar (y : Fin (c + 1) ⊕ Fin 1) :
    MvPolynomial.aeval (startValue k c i j) (startVar k c y) =
      planeEval k c i j (C (outerValue k c y)) := by
  cases y with
  | inr r =>
    obtain rfl := Subsingleton.elim r 0
    show MvPolynomial.aeval (startValue k c i j) (MvPolynomial.X (.inl (.inr 0))) =
      planeEval k c i j (C (-X))
    rw [MvPolynomial.aeval_X, map_neg, map_neg, planeEval_C_X, neg_neg]
  | inl r =>
    have h2 : (outerPoly k c).map ((planeEval k c i j).toRingHom.comp C) =
        (X - C (planeEval k c i j X)) *
          (leftBlock k c i).map (firstHom k c i j).toRingHom := by
      rw [outerPoly, map_divByMonic _ (monic_X_sub_C _), ← start_relation, mul_comm,
        Polynomial.map_sub, map_X, map_C]
      exact mul_divByMonic_left (monic_X_sub_C _)
    have hs : ((X + C (MvPolynomial.X (.inr 0) : MvPolynomial (StartVar c) k)) *
        monicOf fun j : Fin c => (MvPolynomial.X (.inl (.inl j)) : MvPolynomial (StartVar c) k)).map
          (MvPolynomial.aeval (startValue k c i j)).toRingHom =
        (X - C (planeEval k c i j X)) *
          (leftBlock k c i).map (firstHom k c i j).toRingHom := by
      rw [Polynomial.map_mul, Polynomial.map_add, map_X, map_C, map_monicOf, leftBlock,
        map_monicOf, planeEval_X, C_neg, sub_neg_eq_add]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rfl
    have h := congrArg (fun F => F.coeff r) (hs.trans h2.symm)
    simp only [coeff_map] at h
    exact h

/-- In a term with the smaller term first `β` is a root of the polynomial of colour `c`. -/
theorem planeEval_restPoly (hi : (i : ℕ) = 1) : planeEval k c i j (C (restPoly k c)) = 0 := by
  obtain ⟨iv, hiv⟩ := i
  obtain rfl : iv = 1 := hi
  rw [← eval_planeEval]
  have h := congrArg (firstHom k c ⟨1, hiv⟩ j)
    (eval_rightBlock_one (k := k) (n := c))
  rw [map_zero] at h
  refine Eq.trans ?_ h
  change _ = (firstHom k c ⟨1, hiv⟩ j).toRingHom _
  rw [← eval_map_apply, map_rightBlock_first, map_neg]
  change _ = eval (-firstHom k c ⟨1, hiv⟩ j _) _
  rw [firstHom_leftValue_inr, neg_neg]

/-- In a term with the smaller term second the roots between the crossings are the last ones. -/
theorem planeEval_X_of_one (hj : (j : ℕ) = 1) :
    planeEval k c i j (betweenRoot k c) = planeEval k c i j (C (C (secondRoot k c))) := by
  obtain ⟨jv, hjv⟩ := j
  obtain rfl : jv = 1 := hj
  have h := congrArg (secondHom k c i ⟨1, hjv⟩)
    (eval_rightBlock_one (k := k) (n := 1))
  rw [rightBlock, monicOf_one, eval_add, eval_X, eval_C, map_add, map_neg, map_zero,
    secondHom_leftValue_inr (j := ⟨1, hjv⟩), secondHom_rightValue_inr (j := ⟨1, hjv⟩)] at h
  linear_combination h

/-- The product of the roots at the end kills a term at `β`. -/
theorem planeEval_lowTarget :
    planeEval k c i j (C (lowTarget (firstRoot k c) (secondRoot k c) (restPoly k c))) = 0 := by
  have h := congrArg (fun F => F.eval (planeEval k c i j (C X)))
    (start_relation (k := k) (c := c) (i := i) (j := j))
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at h
  rw [lowTarget, highTarget, ← eval_planeEval]
  rw [mergedPoly] at h
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map,
    RingHom.comp_apply, RingHom.comp_assoc, eval_mul, eval_sub, eval_X, eval_C] at h ⊢
  exact h.symm

/-- The product of the last two kills a term with a smaller term at `β`. -/
theorem planeEval_highTarget (h : (i : ℕ) = 1 ∨ (j : ℕ) = 1) :
    planeEval k c i j (C (highTarget (secondRoot k c) (restPoly k c))) = 0 := by
  rcases h with h | h
  · rw [highTarget, map_mul, map_mul, planeEval_restPoly h, mul_zero]
  · have h1 := congrArg (fun F => F.eval (planeEval k c i j (C X))) (first_relation k c i j)
    rw [planeEval_X_of_one h] at h1
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at h1
    rw [highTarget, map_mul, map_mul, map_sub, map_sub,
      ← eval_planeEval (restPoly k c)]
    exact h1.symm

/-! ### The maps into the composite -/

theorem vertexIncl_mul (y : FirstRing k c i) (z : SecondRing k c j) :
    vertexIncl k c e i j (Balanced.left _ _ y * Balanced.right _ _ z) =
      tmul (firstCrossing k c e) (secondCrossing k c e) (extSingle (restWeight 1) e i y)
        (extSingle (restWeight c) e j z) :=
  Balanced.toTensor_left_mul_right ..

theorem planeMap_apply (t : Plane k c) :
    planeMap k c e i j t = vertexIncl k c e i j (planeEval k c i j t) := rfl

theorem xl_vertexIncl (x : StartVar c) (z : Vertex k c i j) :
    (composite k c e).xl x (vertexIncl k c e i j z) =
      vertexIncl k c e i j (startValue k c i j x * z) :=
  Balanced.xl_toTensor _ _ _ _ _ _ (fun w => xl_extSingle x i w) z

/-- The root `α` acts as a variable at the start. -/
theorem planeMap_X_mul (t : Plane k c) :
    planeMap k c e i j (X * t) = -(composite k c e).xl (.inr 0) (planeMap k c e i j t) := by
  rw [planeMap_apply, planeMap_apply, map_mul, planeEval_X, neg_mul, map_neg, xl_vertexIncl]

/-- The root `β` acts as a variable at the start. -/
theorem planeMap_C_X_mul (t : Plane k c) :
    planeMap k c e i j (C X * t) =
      -(composite k c e).xl (.inl (.inr 0)) (planeMap k c e i j t) := by
  rw [planeMap_apply, planeMap_apply, map_mul, planeEval_C_X, neg_mul, map_neg, xl_vertexIncl]

/-- A variable at the end acts as itself. -/
theorem planeMap_C_C_X_mul (y : EndVar c) (t : Plane k c) :
    planeMap k c e i j (C (C (MvPolynomial.X y)) * t) =
      (composite k c e).xr y (planeMap k c e i j t) := by
  rw [planeMap_apply, planeMap_apply, map_mul, planeEval_C_C_X]
  exact (Balanced.xr_toTensor _ _ _ _ _ _ (fun w => xr_extSingle (k := k) (ws := restWeight c) (e :=
      e) y j w) _).symm

/-- The polynomials of the crossing at the start act through their values. -/
theorem leftAct_startVar (y : Fin (c + 1) ⊕ Fin 1) (t : Plane k c) :
    (composite k c e).leftAct (startVar k c y) (planeMap k c e i j t) =
      planeMap k c e i j (C (outerValue k c y) * t) := by
  rw [planeMap_apply, planeMap_apply, map_mul, ← aeval_startVar]
  generalize planeEval k c i j t = z
  induction startVar k c y using MvPolynomial.induction_on generalizing z with
  | C r =>
    rw [show (MvPolynomial.C r : MvPolynomial (StartVar c) k) = algebraMap k _ r from rfl,
      AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul, Module.algebraMap_end_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, hp, hq]
  | mul_X p x hp =>
    rw [map_mul ((composite k c e).leftAct), leftAct_X, Module.End.mul_apply, xl_vertexIncl, hp,
      map_mul (MvPolynomial.aeval (startValue k c i j)), MvPolynomial.aeval_X, mul_assoc]

theorem firstHom_mem_range (y : SquareRing k c 1 i) :
    firstHom k c i j y ∈ (planeEval k c i j).range := by
  have hy : y ∈ Algebra.adjoin k
      (Set.range (leftValue k c 1 i) ∪ Set.range (rightValue k c 1 i)) := by
    rw [adjoin_strandValues (k := k) (n := c) (i := (i : ℕ)) (by omega) (by omega)]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨r | r, rfl⟩ | ⟨r | r, rfl⟩
    · have hD : (restPoly k c).map ((planeEval k c i j).toRingHom.comp (C.comp C)) ∈
          coeffsIn k (planeEval k c i j).range :=
        (mem_coeffsIn k).2 fun m => ⟨C (C ((restPoly k c).coeff m)), by rw [coeff_map]; rfl⟩
      have h : (leftBlock k c i).map (firstHom k c i j).toRingHom ∈
          coeffsIn k (planeEval k c i j).range := by
        rw [← mul_divByMonic_left (G := (leftBlock k c i).map (firstHom k c i j).toRingHom)
          (monic_X_sub_C (planeEval k c i j (C X))), mul_comm, first_relation]
        exact divByMonic_mem_coeffsIn k (mul_mem (X_sub_C_mem_coeffsIn k ⟨_, rfl⟩) hD)
          (X_sub_C_mem_coeffsIn k ⟨_, rfl⟩) (monic_X_sub_C _)
      have hr := (mem_coeffsIn k).1 h r
      rw [coeff_map, leftBlock, coeff_monicOf_fin] at hr
      exact hr
    · obtain rfl := Subsingleton.elim r 0
      rw [firstHom_leftValue_inr]
      exact neg_mem ⟨_, rfl⟩
    · obtain rfl := Subsingleton.elim r 0
      rw [firstHom_rightValue_inl]
      exact neg_mem ⟨_, rfl⟩
    · rw [firstHom_rightValue_inr]
      exact ⟨_, rfl⟩
  | algebraMap r => exact (firstHom k c i j).commutes r ▸ Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem secondHom_mem_range (y : SquareRing k 1 1 j) :
    secondHom k c i j y ∈ (planeEval k c i j).range := by
  have hj : (j : ℕ) ≤ 1 := by omega
  have hy : y ∈ Algebra.adjoin k
      (Set.range (leftValue k 1 1 j) ∪ Set.range (rightValue k 1 1 j)) := by
    rw [adjoin_strandValues (k := k) hj hj]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨r | r, rfl⟩ | ⟨r | r, rfl⟩ <;> obtain rfl := Subsingleton.elim r 0
    · rw [secondHom_leftValue_inl]; exact neg_mem ⟨_, rfl⟩
    · rw [secondHom_leftValue_inr]; exact neg_mem ⟨_, rfl⟩
    · rw [secondHom_rightValue_inl]; exact neg_mem ⟨_, rfl⟩
    · rw [secondHom_rightValue_inr]; exact neg_mem ⟨_, rfl⟩
  | algebraMap r => exact (secondHom k c i j).commutes r ▸ Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The polynomials fill a term. -/
theorem planeEval_surjective : Function.Surjective (planeEval k c i j) := by
  intro z
  show z ∈ (planeEval k c i j).range
  have hpoly : ∀ {σ : Type} {R : Type} [CommRing R] [Algebra k R]
      (f : R ⊗[k] MvPolynomial σ k →ₐ[k] Vertex k c i j),
      (∀ y, f (y ⊗ₜ 1) ∈ (planeEval k c i j).range) →
      (∀ s, f (1 ⊗ₜ MvPolynomial.X s) ∈ (planeEval k c i j).range) →
      ∀ u, f u ∈ (planeEval k c i j).range := by
    intro σ R _ _ f h1 h2 u
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul y p =>
      induction p using MvPolynomial.induction_on generalizing y with
      | C r =>
        rw [show (MvPolynomial.C r : MvPolynomial σ k) = r • 1 by
          rw [MvPolynomial.smul_eq_C_mul, mul_one], ← TensorProduct.smul_tmul]
        exact h1 _
      | add p q hp hq => rw [TensorProduct.tmul_add, map_add]; exact add_mem (hp y) (hq y)
      | mul_X p s hp =>
        rw [show y ⊗ₜ[k] (p * MvPolynomial.X s) = (y ⊗ₜ p) * ((1 : R) ⊗ₜ MvPolynomial.X s) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], map_mul]
        exact mul_mem (hp y) (h2 s)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  induction z using Balanced.induction with
  | add x y hx hy => exact add_mem hx hy
  | mul x y =>
    refine mul_mem (hpoly _ firstHom_mem_range (fun s => ?_) x)
      (hpoly _ secondHom_mem_range (fun s => ?_) y)
    · refine ⟨-X, ?_⟩
      show planeEval k c i j (-X) = _
      rw [map_neg (planeEval k c i j), planeEval_X, neg_neg, Subsingleton.elim s 0]
      rfl
    · refine ⟨C (C (MvPolynomial.X (.inr s))), ?_⟩
      show planeEval k c i j _ = _
      rw [planeEval_C_C_X, extValue_inr]

variable (k c e) in
/-- **The four maps fill the composite.** -/
theorem composite_eq_top : ⨆ i, ⨆ j, LinearMap.range (planeMap k c e i j) = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  induction m using tensor_induction with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul m n =>
    let T : (firstCrossing k c e).carrier →ₗ[k] (secondCrossing k c e).carrier →ₗ[k]
        (composite k c e).carrier := tmulₗ (firstCrossing k c e) (secondCrossing k c e)
    let a : ∀ i, FirstRing k c i →ₗ[k] (firstCrossing k c e).carrier :=
      fun i => extSingle (restWeight 1) e i
    let b : ∀ j, SecondRing k c j →ₗ[k] (secondCrossing k c e).carrier :=
      fun j => extSingle (restWeight c) e j
    obtain ⟨y, rfl⟩ : ∃ y : ∀ i, FirstRing k c i, ∑ i, a i (y i) = m := ⟨_, sum_extSingle m⟩
    obtain ⟨z, rfl⟩ : ∃ z : ∀ j, SecondRing k c j, ∑ j, b j (z j) = n := ⟨_, sum_extSingle n⟩
    show T _ _ ∈ _
    simp only [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨t, ht⟩ := planeEval_surjective (k := k) (c := c) (i := i) (j := j)
      (Balanced.left _ _ (y i) * Balanced.right _ _ (z j))
    refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j ⟨t, ?_⟩)
    rw [planeMap_apply, ht]
    exact vertexIncl_mul _ _

variable (k c e i j) in
/-- A linear map on polynomials is determined by its value at one when it commutes with the
variables. -/
theorem planeMap_ext {V : Type} [AddCommGroup V] [Module k V] {F G : Plane k c →ₗ[k] V}
    (φ ψ : V →ₗ[k] V) (χ : EndVar c → V →ₗ[k] V)
    (hF : ∀ t, F (X * t) = φ (F t) ∧ F (C X * t) = ψ (F t) ∧
      ∀ y, F (C (C (MvPolynomial.X y)) * t) = χ y (F t))
    (hG : ∀ t, G (X * t) = φ (G t) ∧ G (C X * t) = ψ (G t) ∧
      ∀ y, G (C (C (MvPolynomial.X y)) * t) = χ y (G t))
    (h : F 1 = G 1) : F = G := by
  have h0 : ∀ (q : EndRing k c) (t : Plane k c), F t = G t →
      F (C (C q) * t) = G (C (C q) * t) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      intro t ht
      rw [show (C (C (MvPolynomial.C r)) : Plane k c) = algebraMap k _ r from rfl,
        ← Algebra.smul_def, map_smul, map_smul, ht]
    | add p q hp hq =>
      intro t ht
      rw [map_add, map_add, add_mul, map_add, map_add, hp t ht, hq t ht]
    | mul_X p y hp =>
      intro t ht
      rw [C_mul, C_mul, mul_assoc]
      exact hp _ (by rw [(hF t).2.2 y, (hG t).2.2 y, ht])
  have h1 : ∀ (P : (EndRing k c)[X]) (t : Plane k c), F t = G t →
      F (C P * t) = G (C P * t) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      intro t ht
      rw [map_add, add_mul, map_add, map_add, hP t ht, hQ t ht]
    | monomial n q =>
      induction n with
      | zero => exact h0 q
      | succ n ih =>
        intro t ht
        rw [show monomial (n + 1) q = monomial n q * X by rw [← monomial_mul_X], C_mul,
          mul_assoc]
        exact ih _ (by rw [(hF t).2.1, (hG t).2.1, ht])
  refine LinearMap.ext fun t => ?_
  induction t using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | monomial n P =>
    rw [← C_mul_X_pow_eq_monomial]
    refine h1 P _ ?_
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ', (hF _).1, (hG _).1, ih]

/-! ### The differential -/

theorem d_planeMap_ext {i' : Fin (min c 1 + 1)} {j' : Fin (min 1 1 + 1)}
    {i'' : Fin (min c 1 + 1)} {j'' : Fin (min 1 1 + 1)} {s s' : Plane k c}
    (h : (composite k c e).d (planeMap k c e i j 1) =
      planeMap k c e i' j' s + planeMap k c e i'' j'' s') (t : Plane k c) :
    (composite k c e).d (planeMap k c e i j t) =
      planeMap k c e i' j' (s * t) + planeMap k c e i'' j'' (s' * t) := by
  have h' := planeMap_ext k c (F := (composite k c e).d ∘ₗ planeMap k c e i j)
    (G := planeMap k c e i' j' ∘ₗ LinearMap.mulLeft k s +
      planeMap k c e i'' j'' ∘ₗ LinearMap.mulLeft k s')
    (-(composite k c e).xl (.inr 0)) (-(composite k c e).xl (.inl (.inr 0)))
    (composite k c e).xr (fun t => ?_) (fun t => ?_) ?_
  · exact LinearMap.congr_fun h' t
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    refine ⟨?_, ?_, fun y => ?_⟩
    · rw [planeMap_X_mul, map_neg, d_xl_apply]
    · rw [planeMap_C_X_mul, map_neg, d_xl_apply]
    · rw [planeMap_C_C_X_mul, d_xr_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.neg_apply]
    refine ⟨?_, ?_, fun y => ?_⟩
    · rw [show s * (X * t) = X * (s * t) by ring,
        show s' * (X * t) = X * (s' * t) by ring, planeMap_X_mul, planeMap_X_mul, map_add, neg_add]
    · rw [show s * (C X * t) = C X * (s * t) by ring,
        show s' * (C X * t) = C X * (s' * t) by ring, planeMap_C_X_mul, planeMap_C_X_mul, map_add,
            neg_add]
    · rw [show s * (C (C (MvPolynomial.X y)) * t) = C (C (MvPolynomial.X y)) * (s * t) by ring,
        show s' * (C (C (MvPolynomial.X y)) * t) = C (C (MvPolynomial.X y)) * (s' * t) by ring,
            planeMap_C_C_X_mul, planeMap_C_C_X_mul, map_add]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one]
    exact h

variable (e i j) in
theorem planeMap_one :
    planeMap k c e i j 1 = tmul (firstCrossing k c e) (secondCrossing k c e)
      (extSingle (restWeight 1) e i 1) (extSingle (restWeight c) e j 1) := by
  rw [planeMap_apply, map_one,
    show (1 : Vertex k c i j) = Balanced.left _ _ 1 * Balanced.right _ _ 1 by
      exact (one_mul _).symm.trans (congrArg₂ (· * ·)
        (Balanced.left (k := k) _ _).toRingHom.map_one.symm
        (Balanced.right (k := k) _ _).toRingHom.map_one.symm)]
  exact vertexIncl_mul 1 1

theorem d_extSingle_one {a b : ℕ} {σ : Type} (ws : σ → ℤ) (i : Fin (min a b + 1)) :
    ((signedCrossing k a b e).extendScalars ws).d (extSingle ws e i 1) =
      extTmul ws _ ((signedCrossing k a b e).d (crossingSingle k a b e i 1))
        (1 : MvPolynomial σ k) := rfl

theorem sign_first (i : Fin (min c 1 + 1)) (z : FirstRing k c i) :
    (firstCrossing k c e).sign (extSingle (restWeight 1) e i z) =
      ((((termDegree e i).negOnePow : ℤˣ) : ℤ) : k) • extSingle (restWeight 1) e i z :=
  sign_extSingle i z

/-- The differential at a generator, from those of the two crossings. -/
theorem d_planeMap_one {u v : (composite k c e).carrier}
    (hu : tmul (firstCrossing k c e) (secondCrossing k c e)
      ((firstCrossing k c e).d (extSingle (restWeight 1) e i 1))
      (extSingle (restWeight c) e j 1) = u)
    (hv : tmul (firstCrossing k c e) (secondCrossing k c e) (extSingle (restWeight 1) e i 1)
      ((secondCrossing k c e).d (extSingle (restWeight c) e j 1)) = v) :
    (composite k c e).d (planeMap k c e i j 1) =
      u + ((((termDegree e i).negOnePow : ℤˣ) : ℤ) : k) • v := by
  rw [planeMap_one, ← hu, ← hv]
  refine (tensor_d_tmul _ _ _ _).trans ?_
  refine congrArg₂ (· + ·) rfl ?_
  exact (congrArg (fun x => tmul (firstCrossing k c e) (secondCrossing k c e) x _)
    (sign_first i 1)).trans (GradedBimoduleComplex.smul_tmul _ _ _ _ _)

theorem tmul_extTmul_first (y : SquareRing k c 1 i) :
    tmul (firstCrossing k c e) (secondCrossing k c e)
        (extTmul (restWeight 1) _ (crossingSingle k c 1 e i y) (1 : MvPolynomial _ k))
        (extSingle (restWeight c) e j 1) =
      vertexIncl k c e i j (firstHom k c i j y) :=
  (vertexIncl_mul (y ⊗ₜ 1) 1).symm.trans (congrArg (vertexIncl k c e i j)
    ((congrArg (_ * ·) (Balanced.right (k := k) (betweenFirst k c i)
      (betweenSecond k c j)).toRingHom.map_one).trans (mul_one _)))

theorem tmul_extTmul_second (y : SquareRing k 1 1 j) :
    tmul (firstCrossing k c e) (secondCrossing k c e) (extSingle (restWeight 1) e i 1)
        (extTmul (restWeight c) _ (crossingSingle k 1 1 e j y) (1 : MvPolynomial _ k)) =
      vertexIncl k c e i j (secondHom k c i j y) :=
  (vertexIncl_mul 1 (y ⊗ₜ 1)).symm.trans (congrArg (vertexIncl k c e i j)
    ((congrArg (· * _) (Balanced.left (k := k) (betweenFirst k c i)
      (betweenSecond k c j)).toRingHom.map_one).trans (one_mul _)))

theorem firstHom_root_sub :
    firstHom k c i j (leftValue k c 1 i (.inr 0) - rightValue k c 1 i (.inl 0)) =
      planeEval k c i j (betweenRoot k c - C X) := by
  rw [map_sub (firstHom k c i j), map_sub (planeEval k c i j), firstHom_leftValue_inr,
    firstHom_rightValue_inl]
  ring

theorem secondHom_root_sub :
    secondHom k c i j (leftValue k 1 1 j (.inr 0) - rightValue k 1 1 j (.inl 0)) =
      planeEval k c i j (X - C (C (secondRoot k c))) := by
  rw [map_sub (secondHom k c i j), secondHom_leftValue_inr, secondHom_rightValue_inl, betweenRoot,
    map_sub (planeEval k c i j), map_sub (planeEval k c i j)]
  simp only [map_add]
  ring

theorem d_first_zero (hc : 1 ≤ c) :
    tmul (firstCrossing k c e) (secondCrossing k c e)
        ((firstCrossing k c e).d (extSingle (restWeight 1) e (termZero c) 1))
        (extSingle (restWeight c) e j 1) =
      bif e then 0 else planeMap k c e (termOne hc) j 1 := by
  refine (congrArg (fun x => tmul (firstCrossing k c e) (secondCrossing k c e) x _)
    ((d_extSingle_one _ _).trans (congrArg (extTmul _ _ · (1 : MvPolynomial _ k))
        (d_crossingSingle_zero hc 1)))).trans ?_
  cases e
  · refine (congrArg (fun y => tmul (firstCrossing k c false) (secondCrossing k c false)
      (extTmul (restWeight 1) _ (crossingSingle k c 1 false (termOne hc) y) (1 : MvPolynomial _ k))
          _)
      (squareUp_one hc)).trans ?_
    exact (planeMap_one false (termOne hc) j).symm
  · exact (congrArg (fun x => tmul (firstCrossing k c true) (secondCrossing k c true) x _)
      (zero_extTmul _ _ _)).trans (GradedBimoduleComplex.zero_tmul _ _ _)

theorem d_first_one (hc : 1 ≤ c) :
    tmul (firstCrossing k c e) (secondCrossing k c e)
        ((firstCrossing k c e).d (extSingle (restWeight 1) e (termOne hc) 1))
        (extSingle (restWeight c) e j 1) =
      bif e then planeMap k c e (termZero c) j (betweenRoot k c - C X) else 0 := by
  refine (congrArg (fun x => tmul (firstCrossing k c e) (secondCrossing k c e) x _)
    ((d_extSingle_one _ _).trans (congrArg (extTmul _ _ · (1 : MvPolynomial _ k))
        (d_crossingSingle_one hc 1)))).trans ?_
  cases e
  · exact (congrArg (fun x => tmul (firstCrossing k c false) (secondCrossing k c false) x _)
      (zero_extTmul _ _ _)).trans (GradedBimoduleComplex.zero_tmul _ _ _)
  · refine (congrArg (fun y => tmul (firstCrossing k c true) (secondCrossing k c true)
      (extTmul (restWeight 1) _ (crossingSingle k c 1 true (termZero c) y) (1 : MvPolynomial _ k))
          _)
      (squareDown_one hc)).trans ?_
    exact (tmul_extTmul_first (i := termZero c) _).trans
      (congrArg (vertexIncl k c true (termZero c) j) firstHom_root_sub)

theorem d_second_zero :
    tmul (firstCrossing k c e) (secondCrossing k c e) (extSingle (restWeight 1) e i 1)
        ((secondCrossing k c e).d (extSingle (restWeight c) e (termZero 1) 1)) =
      bif e then 0 else planeMap k c e i (termOne le_rfl) 1 := by
  refine (congrArg (fun x => tmul (firstCrossing k c e) (secondCrossing k c e) _ x)
    ((d_extSingle_one _ _).trans
      (congrArg (extTmul _ _ · (1 : MvPolynomial _ k)) (d_crossingSingle_zero le_rfl 1)))).trans ?_
  cases e
  · refine (congrArg (fun y => tmul (firstCrossing k c false) (secondCrossing k c false) _
      (extTmul (restWeight c) _ (crossingSingle k 1 1 false (termOne le_rfl) y)
          (1 : MvPolynomial _ k)))
      (squareUp_one le_rfl)).trans ?_
    exact (planeMap_one false i (termOne le_rfl)).symm
  · exact (congrArg (fun x => tmul (firstCrossing k c true) (secondCrossing k c true) _ x)
      (zero_extTmul _ _ _)).trans (GradedBimoduleComplex.tmul_zero _ _ _)

theorem d_second_one :
    tmul (firstCrossing k c e) (secondCrossing k c e) (extSingle (restWeight 1) e i 1)
        ((secondCrossing k c e).d (extSingle (restWeight c) e (termOne le_rfl) 1)) =
      bif e then planeMap k c e i (termZero 1) (X - C (C (secondRoot k c))) else 0 := by
  refine (congrArg (fun x => tmul (firstCrossing k c e) (secondCrossing k c e) _ x)
    ((d_extSingle_one _ _).trans
      (congrArg (extTmul _ _ · (1 : MvPolynomial _ k)) (d_crossingSingle_one le_rfl 1)))).trans ?_
  cases e
  · exact (congrArg (fun x => tmul (firstCrossing k c false) (secondCrossing k c false) _ x)
      (zero_extTmul _ _ _)).trans (GradedBimoduleComplex.tmul_zero _ _ _)
  · refine (congrArg (fun y => tmul (firstCrossing k c true) (secondCrossing k c true) _
      (extTmul (restWeight c) _ (crossingSingle k 1 1 true (termZero 1) y) (1 : MvPolynomial _ k)))
      (squareDown_one le_rfl)).trans ?_
    exact (tmul_extTmul_second (j := termZero 1) _).trans
      (congrArg (vertexIncl k c true i (termZero 1)) secondHom_root_sub)

theorem negOnePow_termDegree_zero :
    ((((termDegree e 0).negOnePow : ℤˣ) : ℤ) : k) = 1 := by
  cases e <;> simp [termDegree]

theorem negOnePow_termDegree_one :
    ((((termDegree e 1).negOnePow : ℤˣ) : ℤ) : k) = -1 := by
  cases e <;> simp [termDegree]

variable (k c) in
/-- The differential at the term with both larger terms. -/
theorem d_planeMap_zero_zero (hc : 1 ≤ c) (t : Plane k c) :
    (composite k c e).d (planeMap k c e (termZero c) (termZero 1) t) =
      bif e then 0 else planeMap k c e (termOne hc) (termZero 1) t +
        planeMap k c e (termZero c) (termOne le_rfl) t := by
  have h := d_planeMap_one (d_first_zero (k := k) (c := c) (e := e) (j := termZero 1) hc)
    (d_second_zero (k := k) (c := c) (e := e) (i := termZero c))
  rw [show ((termZero c : Fin (min c 1 + 1)) : ℕ) = 0 from rfl, negOnePow_termDegree_zero,
    one_smul] at h
  cases e
  · simpa using d_planeMap_ext (s := 1) (s' := 1) h t
  · simpa using d_planeMap_ext (s := 0) (s' := 0) (i' := termZero c) (i'' := termZero c)
      (j' := termZero 1) (j'' := termZero 1) (h.trans (by simp)) t

variable (k c) in
/-- The differential at the term with the smaller term second. -/
theorem d_planeMap_zero_one (hc : 1 ≤ c) (t : Plane k c) :
    (composite k c e).d (planeMap k c e (termZero c) (termOne le_rfl) t) =
      bif e then planeMap k c e (termZero c) (termZero 1) ((X - C (C (secondRoot k c))) * t)
      else planeMap k c e (termOne hc) (termOne le_rfl) t := by
  have h := d_planeMap_one (d_first_zero (k := k) (c := c) (e := e) (j := termOne le_rfl) hc)
    (d_second_one (k := k) (c := c) (e := e) (i := termZero c))
  rw [show ((termZero c : Fin (min c 1 + 1)) : ℕ) = 0 from rfl, negOnePow_termDegree_zero,
    one_smul] at h
  cases e
  · simpa using d_planeMap_ext (s := 1) (s' := 0) (i' := termOne hc) (i'' := termZero c)
      (j' := termOne le_rfl) (j'' := termZero 1) (h.trans (by simp)) t
  · simpa using d_planeMap_ext (s := 0) (s' := X - C (C (secondRoot k c))) (i' := termZero c)
      (i'' := termZero c) (j' := termZero 1) (j'' := termZero 1) (h.trans (by simp)) t

variable (k c) in
/-- The differential at the term with the smaller term first. -/
theorem d_planeMap_one_zero (hc : 1 ≤ c) (t : Plane k c) :
    (composite k c e).d (planeMap k c e (termOne hc) (termZero 1) t) =
      bif e then planeMap k c e (termZero c) (termZero 1) ((betweenRoot k c - C X) * t)
      else -planeMap k c e (termOne hc) (termOne le_rfl) t := by
  have h := d_planeMap_one (d_first_one (k := k) (c := c) (e := e) (j := termZero 1) hc)
    (d_second_zero (k := k) (c := c) (e := e) (i := termOne hc))
  rw [show ((termOne hc : Fin (min c 1 + 1)) : ℕ) = 1 from rfl, negOnePow_termDegree_one] at h
  cases e
  · have := d_planeMap_ext (s := -1) (s' := 0) (i' := termOne hc) (i'' := termZero c)
      (j' := termOne le_rfl) (j'' := termZero 1)
      (h.trans (by simp [map_neg (planeMap k c false (termOne hc) (termOne le_rfl))])) t
    rw [show (-1 : Plane k c) * t = -t by ring,
      map_neg (planeMap k c false (termOne hc) (termOne le_rfl))] at this
    simpa using this
  · simpa using d_planeMap_ext (s := betweenRoot k c - C X) (s' := 0) (i' := termZero c)
      (i'' := termZero c) (j' := termZero 1) (j'' := termZero 1) (h.trans (by simp)) t

variable (k c) in
/-- The differential at the term with both smaller terms. -/
theorem d_planeMap_one_one (hc : 1 ≤ c) (t : Plane k c) :
    (composite k c e).d (planeMap k c e (termOne hc) (termOne le_rfl) t) =
      bif e then planeMap k c e (termZero c) (termOne le_rfl) ((betweenRoot k c - C X) * t) -
        planeMap k c e (termOne hc) (termZero 1) ((X - C (C (secondRoot k c))) * t)
      else 0 := by
  have h := d_planeMap_one (d_first_one (k := k) (c := c) (e := e) (j := termOne le_rfl) hc)
    (d_second_one (k := k) (c := c) (e := e) (i := termOne hc))
  rw [show ((termOne hc : Fin (min c 1 + 1)) : ℕ) = 1 from rfl, negOnePow_termDegree_one] at h
  cases e
  · simpa using d_planeMap_ext (s := 0) (s' := 0) (i' := termOne hc) (i'' := termZero c)
      (j' := termOne le_rfl) (j'' := termZero 1) (h.trans (by simp)) t
  · have := d_planeMap_ext (s := betweenRoot k c - C X) (s' := -(X - C (C (secondRoot k c))))
      (i' := termZero c) (i'' := termOne hc) (j' := termOne le_rfl) (j'' := termZero 1)
      (h.trans (by simp [map_neg (planeMap k c true (termOne hc) (termZero 1))])) t
    rw [show -(X - C (C (secondRoot k c))) * t = -((X - C (C (secondRoot k c))) * t) by ring,
      map_neg (planeMap k c true (termOne hc) (termZero 1)), ← sub_eq_add_neg] at this
    simpa using this

end Soergel.Singular.Base
