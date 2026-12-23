import Canon.Lemmas.Soergel.Singular.Restriction
import Canon.Lemmas.Soergel.Singular.Step.SourceRing

/-!
# Two crossings in a row of one strand and a strand cut in two

The complex `Soergel.Singular.Split.sourceHi k e a c 1` is made of one ring `StepZero` and one
ring `StepOne` for each term of the crossing of colours `a` and `c`; the variables at both ends
multiply by their values.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.sourceHi_eq`: the complex with the signs in one argument.
* `Soergel.Singular.sum_sourceSingle`: the terms fill the complex.
* `Soergel.Singular.xl_sourceSingleZero`, `Soergel.Singular.xr_sourceSingleZero` and their
  companions at `j = 1`: the actions.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (e : Bool) (a c : ℕ)

/-- The degrees of the coefficients of the polynomial of a strand. -/
abbrev strandWeight (n : ℕ) : Fin n → ℤ := fun r => 2 * ((n : ℤ) - r)

/-- The first crossing, extended by the single strand. -/
def rowFirst : GradedBimoduleComplex k (Split.tripleWeight a c 1) (Split.tripleWeight c a 1) :=
  (signedCrossing k a c e).extendScalars (strandWeight 1)

/-- The second crossing, extended by the strand of colour `c`. -/
def rowSecond : GradedBimoduleComplex k (Split.tripleWeight c a 1) (Split.tripleWeight c 1 a) :=
  ((signedCrossing k a 1 e).extendScalars (strandWeight c)).comap Split.rotate Split.rotate
    (Split.weight_rotate c a 1) (Split.weight_rotate c 1 a)

/-- The two crossings in a row. -/
def row : GradedBimoduleComplex k (Split.tripleWeight a c 1) (Split.tripleWeight c 1 a) :=
  (rowFirst k e a c).tensor (rowSecond k e a c)

/-- The two crossings in a row, with the strands of colours `c` and one joined on the left. -/
def sourceComplex : GradedBimoduleComplex k (pairWeight a (c + 1)) (Split.tripleWeight c 1 a) :=
  (row k e a c).restrictLeft (Split.mergeSnd k a c 1) (Split.mergeSnd_family a c 1)

theorem sourceHi_eq : Split.sourceHi k e a c 1 = sourceComplex k e a c := by
  cases e <;> rfl

variable (i : Fin (min a c + 1)) (j : Fin (min a 1 + 1))

/-- A term inside the complex. -/
def sourceIncl : SourceTerm k a c i j →ₗ[k] (row k e a c).carrier :=
  Balanced.toTensor _ _ (M := rowFirst k e a c) (N := rowSecond k e a c)
    (Base.extSingle (strandWeight 1) e i) (Base.extSingle (strandWeight c) e j)
    (fun y z => Base.xr_extSingle y i z) (fun y z => Base.xl_extSingle (Split.rotate y) j z)

/-- The component of the complex in a term. -/
def sourceProj : (row k e a c).carrier →ₗ[k] SourceTerm k a c i j :=
  Balanced.fromTensor _ _ (M := rowFirst k e a c) (N := rowSecond k e a c)
    (Base.extProj (strandWeight 1) e i) (Base.extProj (strandWeight c) e j)
    (fun y m => Base.extProj_xr y i m) (fun y m => Base.extProj_xl (Split.rotate y) j m)

/-- A term of the composite at `j = 0` inside it. -/
def sourceInclZero : SourceTerm k a c i 0 →ₗ[k] (row k e a c).carrier :=
  sourceIncl k e a c i (termZero a)

/-- A term of the composite at `j = 1` inside it. -/
def sourceInclOne (ha : 0 < a) : SourceTerm k a c i 1 →ₗ[k] (row k e a c).carrier :=
  sourceIncl k e a c i (termOne ha)

/-- The component of the composite at `j = 0`. -/
def sourceTermZero : (row k e a c).carrier →ₗ[k] SourceTerm k a c i 0 :=
  sourceProj k e a c i (termZero a)

/-- The component of the composite at `j = 1`. -/
def sourceTermOne (ha : 0 < a) : (row k e a c).carrier →ₗ[k] SourceTerm k a c i 1 :=
  sourceProj k e a c i (termOne ha)

/-- A term at `j = 0` in the complex. -/
def sourceSingleZero : StepZero k a c i →ₗ[k] (sourceComplex k e a c).carrier :=
  sourceInclZero k e a c i ∘ₗ (zeroSourceEquiv k a c i).symm.toLinearMap

/-- A term at `j = 1` in the complex. -/
def sourceSingleOne (ha : 0 < a) : StepOne k a c i →ₗ[k] (sourceComplex k e a c).carrier :=
  sourceInclOne k e a c i ha ∘ₗ (oneSourceEquiv k a c i ha).symm.toLinearMap

/-- The component at `j = 0`. -/
def sourceProjZero : (sourceComplex k e a c).carrier →ₗ[k] StepZero k a c i :=
  (zeroSourceEquiv k a c i).toLinearMap ∘ₗ sourceTermZero k e a c i

/-- The component at `j = 1`. -/
def sourceProjOne (ha : 0 < a) : (sourceComplex k e a c).carrier →ₗ[k] StepOne k a c i :=
  (oneSourceEquiv k a c i ha).toLinearMap ∘ₗ sourceTermOne k e a c i ha

variable {k e a c}

theorem sourceIncl_mul (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k) :
    sourceIncl k e a c i j (Balanced.left _ _ x * Balanced.right _ _ y) =
      tmul (rowFirst k e a c) (rowSecond k e a c) (Base.extSingle (strandWeight 1) e i x)
        (Base.extSingle (strandWeight c) e j y) :=
  Balanced.toTensor_left_mul_right ..

theorem sourceProj_sourceIncl (z : SourceTerm k a c i j) :
    sourceProj k e a c i j (sourceIncl k e a c i j z) = z := by
  induction z using Balanced.induction with
  | mul x y =>
    rw [sourceIncl_mul]
    exact (Balanced.fromTensor_tmul ..).trans (congrArg₂ (· * ·)
      (congrArg _ (Base.extProj_extSingle i x)) (congrArg _ (Base.extProj_extSingle j y)))
  | add x y hx hy => simp only [map_add, hx, hy]

variable {i j}

theorem sourceProj_sourceIncl_of_ne {i' : Fin (min a c + 1)} {j' : Fin (min a 1 + 1)}
    (h : i ≠ i' ∨ j ≠ j') (z : SourceTerm k a c i' j') :
    sourceProj k e a c i j (sourceIncl k e a c i' j' z) = 0 := by
  induction z using Balanced.induction with
  | mul x y =>
    rw [sourceIncl_mul]
    refine (Balanced.fromTensor_tmul ..).trans ?_
    rcases h with h | h
    · exact (congrArg (Balanced.left (middleFirst k a c i) (middleSecond k a c j) · * _)
        (Base.extProj_extSingle_of_ne h x)).trans (by rw [map_zero, zero_mul])
    · exact (congrArg (_ * Balanced.right (middleFirst k a c i) (middleSecond k a c j) ·)
        (Base.extProj_extSingle_of_ne h y)).trans (by rw [map_zero, mul_zero])
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem termZero_ne_termOne (ha : 0 < a) : termZero a ≠ termOne ha := fun h =>
  absurd (congrArg Fin.val h) (by simp [termZero, termOne])

variable {i' : Fin (min a c + 1)}

theorem sourceTermZero_sourceInclZero (i : Fin (min a c + 1)) (z : SourceTerm k a c i 0) :
    sourceTermZero k e a c i (sourceInclZero k e a c i z) = z :=
  sourceProj_sourceIncl i (termZero a) z

theorem sourceTermOne_sourceInclOne (i : Fin (min a c + 1)) (ha : 0 < a)
    (z : SourceTerm k a c i 1) :
    sourceTermOne k e a c i ha (sourceInclOne k e a c i ha z) = z :=
  sourceProj_sourceIncl i (termOne ha) z

theorem sourceTermZero_sourceInclZero_of_ne (h : i ≠ i') (z : SourceTerm k a c i' 0) :
    sourceTermZero k e a c i (sourceInclZero k e a c i' z) = 0 :=
  sourceProj_sourceIncl_of_ne (j := termZero a) (j' := termZero a) (.inl h) z

theorem sourceTermOne_sourceInclOne_of_ne (ha : 0 < a) (h : i ≠ i')
    (z : SourceTerm k a c i' 1) :
    sourceTermOne k e a c i ha (sourceInclOne k e a c i' ha z) = 0 :=
  sourceProj_sourceIncl_of_ne (j := termOne ha) (j' := termOne ha) (.inl h) z

theorem sourceTermZero_sourceInclOne (ha : 0 < a) (z : SourceTerm k a c i' 1) :
    sourceTermZero k e a c i (sourceInclOne k e a c i' ha z) = 0 :=
  sourceProj_sourceIncl_of_ne (j := termZero a) (j' := termOne ha)
    (.inr (termZero_ne_termOne ha)) z

theorem sourceTermOne_sourceInclZero (ha : 0 < a) (z : SourceTerm k a c i' 0) :
    sourceTermOne k e a c i ha (sourceInclZero k e a c i' z) = 0 :=
  sourceProj_sourceIncl_of_ne (j := termOne ha) (j' := termZero a)
    (.inr (termZero_ne_termOne ha).symm) z

variable (i)

theorem sourceProjZero_sourceSingleZero (t : StepZero k a c i) :
    sourceProjZero k e a c i (sourceSingleZero k e a c i t) = t := by
  show zeroSourceEquiv k a c i
    (sourceTermZero k e a c i (sourceInclZero k e a c i ((zeroSourceEquiv k a c i).symm t))) = t
  rw [sourceTermZero_sourceInclZero, AlgEquiv.apply_symm_apply]

theorem sourceProjOne_sourceSingleOne (ha : 0 < a) (t : StepOne k a c i) :
    sourceProjOne k e a c i ha (sourceSingleOne k e a c i ha t) = t := by
  show oneSourceEquiv k a c i ha
    (sourceTermOne k e a c i ha (sourceInclOne k e a c i ha ((oneSourceEquiv k a c i ha).symm t))) =
        t
  rw [sourceTermOne_sourceInclOne, AlgEquiv.apply_symm_apply]

theorem sourceProjZero_sourceSingleOne (ha : 0 < a) (t : StepOne k a c i') :
    sourceProjZero k e a c i (sourceSingleOne k e a c i' ha t) = 0 := by
  show zeroSourceEquiv k a c i
    (sourceTermZero k e a c i (sourceInclOne k e a c i' ha _)) = 0
  rw [sourceTermZero_sourceInclOne, map_zero]

theorem sourceProjOne_sourceSingleZero (ha : 0 < a) (t : StepZero k a c i') :
    sourceProjOne k e a c i ha (sourceSingleZero k e a c i' t) = 0 := by
  show oneSourceEquiv k a c i ha
    (sourceTermOne k e a c i ha (sourceInclZero k e a c i' _)) = 0
  rw [sourceTermOne_sourceInclZero, map_zero]

variable {i}

theorem sourceProjZero_sourceSingleZero_of_ne (h : i ≠ i') (t : StepZero k a c i') :
    sourceProjZero k e a c i (sourceSingleZero k e a c i' t) = 0 := by
  show zeroSourceEquiv k a c i (sourceTermZero k e a c i (sourceInclZero k e a c i' _)) = 0
  rw [sourceTermZero_sourceInclZero_of_ne h, map_zero]

theorem sourceProjOne_sourceSingleOne_of_ne (ha : 0 < a) (h : i ≠ i') (t : StepOne k a c i') :
    sourceProjOne k e a c i ha (sourceSingleOne k e a c i' ha t) = 0 := by
  show oneSourceEquiv k a c i ha (sourceTermOne k e a c i ha (sourceInclOne k e a c i' ha _)) = 0
  rw [sourceTermOne_sourceInclOne_of_ne ha h, map_zero]

/-- **The terms fill the complex.** -/
theorem sum_sourceSingle (ha : 0 < a) (m : (sourceComplex k e a c).carrier) :
    ∑ i, (sourceSingleZero k e a c i (sourceProjZero k e a c i m) +
      sourceSingleOne k e a c i ha (sourceProjOne k e a c i ha m)) = m := by
  have h : ∀ i (m : (row k e a c).carrier),
      sourceSingleZero k e a c i (sourceProjZero k e a c i m) +
        sourceSingleOne k e a c i ha (sourceProjOne k e a c i ha m) =
      ∑ j, sourceIncl k e a c i j (sourceProj k e a c i j m) := fun i m => by
    rw [Fintype.sum_eq_add (termZero a) (termOne ha) (termZero_ne_termOne ha) fun x hx =>
      ((eq_termZero_or_termOne ha x).elim hx.1 hx.2).elim]
    exact congrArg₂ (· + ·) (congrArg _ (AlgEquiv.symm_apply_apply _ _))
      (congrArg _ (AlgEquiv.symm_apply_apply _ _))
  refine (Finset.sum_congr rfl fun i _ => h i m).trans ?_
  induction m using tensor_induction with
  | tmul x y =>
    let T : (rowFirst k e a c).carrier →ₗ[k] (rowSecond k e a c).carrier →ₗ[k]
        (row k e a c).carrier := tmulₗ (rowFirst k e a c) (rowSecond k e a c)
    let f : ∀ i : Fin (min a c + 1), (rowFirst k e a c).carrier →ₗ[k] (rowFirst k e a c).carrier :=
      fun i => Base.extSingle (strandWeight 1) e i ∘ₗ Base.extProj (strandWeight 1) e i
    let g : ∀ j : Fin (min a 1 + 1), (rowSecond k e a c).carrier →ₗ[k]
        (rowSecond k e a c).carrier :=
      fun j => Base.extSingle (strandWeight c) e j ∘ₗ Base.extProj (strandWeight c) e j
    have hf : ∑ i, f i x = x := Base.sum_extSingle x
    have hg : ∑ j, g j y = y := Base.sum_extSingle y
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (congrArg (sourceIncl k e a c i j) (Balanced.fromTensor_tmul ..)).trans
        (sourceIncl_mul i j _ _)).trans ?_
    show ∑ i, ∑ j, T (f i x) (g j y) = T x y
    exact (Finset.sum_congr rfl fun i _ =>
        (map_sum (T (f i x)) (fun j => g j y) _).symm.trans (congrArg (T (f i x)) hg)).trans
      ((map_sum (T.flip y) (fun i => f i x) _).symm.trans (congrArg (T.flip y) hf))
  | add x y hx hy =>
    let F : (row k e a c).carrier →ₗ[k] (row k e a c).carrier :=
      ∑ i, ∑ j, sourceIncl k e a c i j ∘ₗ sourceProj k e a c i j
    have hF : ∀ u : (row k e a c).carrier,
        F u = ∑ i, ∑ j, sourceIncl k e a c i j (sourceProj k e a c i j u) := fun u => by
      simp only [F, LinearMap.sum_apply, LinearMap.comp_apply]
    exact (hF _).symm.trans ((F.map_add x y).trans
      (congrArg₂ (· + ·) ((hF x).trans hx) ((hF y).trans hy)))

/-! ### The variables at the two ends -/

variable (i j)

theorem xl_sourceIncl (x : (Fin a ⊕ Fin c) ⊕ Fin 1) (z : SourceTerm k a c i j) :
    (row k e a c).xl x (sourceIncl k e a c i j z) = sourceIncl k e a c i j
      (Balanced.left _ _ (Base.extValue (k := k) (leftValue k a c i) x) * z) :=
  Balanced.xl_toTensor _ _ _ _ _ _ (fun w => Base.xl_extSingle x i w) z

theorem xr_sourceIncl (y : (Fin c ⊕ Fin 1) ⊕ Fin a) (z : SourceTerm k a c i j) :
    (row k e a c).xr y (sourceIncl k e a c i j z) = sourceIncl k e a c i j
      (Balanced.right _ _ (Base.extValue (k := k) (rightValue k a 1 j) (Split.rotate y)) * z) :=
  Balanced.xr_toTensor _ _ _ _ _ _ (fun w => Base.xr_extSingle (Split.rotate y) j w) z

theorem leftAct_sourceIncl (p : MvPolynomial ((Fin a ⊕ Fin c) ⊕ Fin 1) k)
    (z : SourceTerm k a c i j) :
    (row k e a c).leftAct p (sourceIncl k e a c i j z) = sourceIncl k e a c i j
      (MvPolynomial.aeval (fun x => Balanced.left (middleFirst k a c i) (middleSecond k a c j)
        (Base.extValue (k := k) (leftValue k a c i) x)) p * z) := by
  induction p using MvPolynomial.induction_on generalizing z with
  | C r =>
    rw [show (MvPolynomial.C r : MvPolynomial ((Fin a ⊕ Fin c) ⊕ Fin 1) k) = algebraMap k _ r
      from rfl, AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul,
      Module.algebraMap_end_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, hp, hq]
  | mul_X p x hp =>
    rw [map_mul ((row k e a c).leftAct), leftAct_X, Module.End.mul_apply, xl_sourceIncl, hp,
      map_mul (MvPolynomial.aeval (R := k) _), MvPolynomial.aeval_X, mul_assoc]

/-- Multiplication on one side of an isomorphism is that by the image on the other. -/
theorem mul_algEquiv_symm {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (E : A ≃ₐ[k] B) {v : A} {s : B} (h : E v = s) (t : B) :
    v * E.symm t = E.symm (s * t) := by
  rw [map_mul, ← h, AlgEquiv.symm_apply_apply]

/-- The left variables multiply by their values at `j = 0`. -/
theorem xl_sourceSingleZero (x : Fin a ⊕ Fin (c + 1)) (t : StepZero k a c i) :
    (sourceComplex k e a c).xl x (sourceSingleZero k e a c i t) =
      sourceSingleZero k e a c i (zeroScalar (.inl x) * t) :=
  (leftAct_sourceIncl i (termZero a) _ _).trans (congrArg (sourceInclZero k e a c i)
    (mul_algEquiv_symm (zeroSourceEquiv k a c i)
      ((MvPolynomial.comp_aeval_apply _ (zeroSourceEquiv k a c i).toAlgHom _).trans
        ((congrArg (fun f => MvPolynomial.aeval f (Split.mergeSnd k a c 1 x))
          (funext fun y => toStep_left_extValue (isSquare_secondZero k a c i) (one_mul _) y)).trans
            (aeval_leftEnd (zeroD k a c i) x))) t))

/-- The left variables multiply by their values at `j = 1`. -/
theorem xl_sourceSingleOne (ha : 0 < a) (x : Fin a ⊕ Fin (c + 1)) (t : StepOne k a c i) :
    (sourceComplex k e a c).xl x (sourceSingleOne k e a c i ha t) =
      sourceSingleOne k e a c i ha (oneScalar (.inl x) * t) :=
  (leftAct_sourceIncl i (termOne ha) _ _).trans (congrArg (sourceInclOne k e a c i ha)
    (mul_algEquiv_symm (oneSourceEquiv k a c i ha)
      ((MvPolynomial.comp_aeval_apply _ (oneSourceEquiv k a c i ha).toAlgHom _).trans
        ((congrArg (fun f => MvPolynomial.aeval f (Split.mergeSnd k a c 1 x))
          (funext fun y => toStep_left_extValue (isSquare_secondOne k a c i ha)
            (X_sub_C_mul_oneE k a c i) y)).trans
            (aeval_leftEnd (oneD k a c i) x))) t))

/-- The right variables multiply by their values at `j = 0`. -/
theorem xr_sourceSingleZero (y : (Fin c ⊕ Fin 1) ⊕ Fin a) (t : StepZero k a c i) :
    (sourceComplex k e a c).xr y (sourceSingleZero k e a c i t) =
      sourceSingleZero k e a c i (tripleValue zeroScalar y * t) :=
  (xr_sourceIncl i (termZero a) _ _).trans (congrArg (sourceInclZero k e a c i)
    (mul_algEquiv_symm (zeroSourceEquiv k a c i)
      (toStep_rightEnd (isSquare_secondZero k a c i) (one_mul _) (one_mul _) y) t))

/-- The right variables multiply by their values at `j = 1`. -/
theorem xr_sourceSingleOne (ha : 0 < a) (y : (Fin c ⊕ Fin 1) ⊕ Fin a) (t : StepOne k a c i) :
    (sourceComplex k e a c).xr y (sourceSingleOne k e a c i ha t) =
      sourceSingleOne k e a c i ha (tripleValue oneScalar y * t) :=
  (xr_sourceIncl i (termOne ha) _ _).trans (congrArg (sourceInclOne k e a c i ha)
    (mul_algEquiv_symm (oneSourceEquiv k a c i ha)
      (toStep_rightEnd (isSquare_secondOne k a c i ha) (X_sub_C_mul_oneE k a c i) (mul_one _) y)
      t))

end Soergel.Singular
