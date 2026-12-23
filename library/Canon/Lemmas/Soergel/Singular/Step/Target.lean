import Canon.Lemmas.Soergel.Singular.BalancedRing
import Canon.Lemmas.Soergel.Singular.GeneratedPieces
import Canon.Lemmas.Soergel.Singular.Restriction
import Canon.Lemmas.Soergel.Singular.Step.EndValue
import Canon.Lemmas.Soergel.Singular.Step.SquareResidue

/-!
# The single crossing over three blocks at the end

The crossing of colours `a` and `c + 1`, tensored with the polynomials of blocks of sizes `c`, one
and `a` at the end, is the product of the rings `M_i` with a root `γ` of the right polynomial of
size `c + 1` (`Soergel.Singular.StepTarget`), with the variables acting by multiplication.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.targetEquiv`: a term of the tensor product is `M_i` with the root.
* `Soergel.Singular.targetSplit`: the carrier is the product of these rings.
* `Soergel.Singular.xl_targetSingle`, `xr_targetSingle`: the variables.
* `Soergel.Singular.d_targetSingle_succ`, `d_targetSingle_zero`, `d_targetSingle_castSucc`,
  `d_targetSingle_last`: the differential.
* `Soergel.Singular.targetSingle_mem`, `target_spanning`: the degrees and homogeneous
  generators.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (e : Bool) (a c : ℕ)

/-- The three blocks at the end, the first two of them one on the left. -/
abbrev endTriple :
    GradedBimoduleComplex k (pairWeight (c + 1) a) (Split.tripleWeight c 1 a) :=
  (regularGraded k (Split.tripleWeight c 1 a)).restrictLeft (Split.mergeFst k c 1 a)
    (Split.mergeFst_family c 1 a)

/-- The crossing of colours `a` and `c + 1` over the three blocks at the end. -/
abbrev targetComplex :
    GradedBimoduleComplex k (pairWeight a (c + 1)) (Split.tripleWeight c 1 a) :=
  (signedCrossing k a (c + 1) e).tensor (endTriple k a c)

theorem targetHi_eq : Split.targetHi k e a c 1 = targetComplex k e a c := by
  cases e <;> rfl

variable {k e a c}

variable (k a c) in
/-- A polynomial in the variables at the end as an element of the three blocks. -/
def endPoly : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k ≃ₗ[k] (endTriple k a c).carrier :=
  ofPoly k (Split.tripleWeight c 1 a)

/-- A merged variable multiplies by the merged polynomial. -/
theorem endTriple_xl (y : Fin (c + 1) ⊕ Fin a) (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) :
    (endTriple k a c).xl y (endPoly k a c p) = endPoly k a c (Split.mergeFst k c 1 a y * p) :=
  regular_leftAct (Split.mergeFst k c 1 a y) p

/-- A variable at the end multiplies. -/
theorem endTriple_xr (y : (Fin c ⊕ Fin 1) ⊕ Fin a)
    (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) :
    (endTriple k a c).xr y (endPoly k a c p) = endPoly k a c (MvPolynomial.X y * p) := rfl

/-- A homomorphism out of `M_i` with the root extends that out of `M_i`. -/
theorem targetHom_algebraMap {U : Type*} [CommRing U] [Algebra k U] {j : ℕ}
    (H : SquareRing k a (c + 1) j →ₐ[k] U) (γ : U) (h) (x : SquareRing k a (c + 1) j) :
    targetHom H γ h (algebraMap _ (StepTarget k a c j) x) = H x := by
  rw [AdjoinRoot.algebraMap_eq]
  simp [targetHom]

variable (k e) (i : Fin (min a (c + 1) + 1))

/-! ### A term as a ring -/

/-- A term of the crossing over the three blocks. -/
abbrev TargetBalanced : Type :=
  Balanced k (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a)

theorem map_rightBlock_target :
    (squarePoly k a (c + 1) i .common * squarePoly k a (c + 1) i .rightFirst).map
        (Balanced.left (k := k) (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a)).toRingHom =
      (Split.genericPoly k (fun s : Fin c => (.inl (.inl s) : (Fin c ⊕ Fin 1) ⊕ Fin a)) *
        Split.genericPoly k fun s : Fin 1 => (.inl (.inr s) : (Fin c ⊕ Fin 1) ⊕ Fin a)).map
          (Balanced.right (k := k) (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a)).toRingHom := by
  have h1 : HasTop (c + 1)
      (squarePoly k a (c + 1) i .common * squarePoly k a (c + 1) i .rightFirst) := by
    have h := (hasTop_squarePoly k (SquareGen.common : Fin (i : ℕ) → SquareGen a (c + 1) i)).mul
      (hasTop_squarePoly k SquareGen.rightFirst)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  have h2 : HasTop (c + 1)
      (Split.genericPoly k (fun s : Fin c => (.inl (.inl s) : (Fin c ⊕ Fin 1) ⊕ Fin a)) *
        Split.genericPoly k fun s : Fin 1 => (.inl (.inr s) : (Fin c ⊕ Fin 1) ⊕ Fin a)) :=
    (hasTop_monicOf _).mul (hasTop_monicOf _)
  rw [← monicOf_coeff (h1.map _), ← monicOf_coeff (h2.map _)]
  refine congrArg monicOf (funext fun r => ?_)
  rw [coeff_map, coeff_map]
  exact Balanced.left_eq_right (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a) (.inl r)

/-- The root in a term. -/
def balancedGamma : TargetBalanced k i :=
  -Balanced.right _ _ (MvPolynomial.X (.inl (.inr 0)))

theorem map_genericPoly_one_right :
    (Split.genericPoly k fun s : Fin 1 => (.inl (.inr s) : (Fin c ⊕ Fin 1) ⊕ Fin a)).map
        (Balanced.right (k := k) (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a)).toRingHom =
      X - Polynomial.C (balancedGamma k i) := by
  rw [Split.genericPoly, map_monicOf, monicOf_single, balancedGamma, map_neg, sub_neg_eq_add]
  rfl

/-- `M_i` with the root maps to a term. -/
def ofTarget : StepTarget k a c i →ₐ[k] TargetBalanced k i :=
  targetHom (Balanced.left _ _) (balancedGamma k i) (by
    rw [map_rightBlock_target, Polynomial.map_mul, eval_mul, map_genericPoly_one_right, eval_sub,
      eval_X, eval_C, sub_self, mul_zero])

theorem monicOf_targetC :
    monicOf (fun s : Fin c => targetScalar k a c i (.inr (.inl s))) = targetC k a c i :=
  monicOf_coeff (hasTop_targetC k a c i (by omega))

theorem targetValue_mergeFst (y : Fin (c + 1) ⊕ Fin a) :
    algebraMap (SquareRing k a (c + 1) i) (StepTarget k a c i) (rightValue k a (c + 1) i y) =
      MvPolynomial.aeval (tripleValue (targetScalar k a c i)) (Split.mergeFst k c 1 a y) := by
  rcases y with r | r
  · rw [aeval_mergeFst_inl, monicOf_targetC, mul_comm,
      show targetScalar k a c i (.inr (.inr (.inr ()))) = targetGamma k a c i from rfl,
      X_sub_C_mul_targetC, rightValue, leftImage, Sum.elim_inl, ← coeff_map, Polynomial.map_mul]
    rfl
  · rw [aeval_mergeFst_inr, rightValue, leftImage, Sum.elim_inr, ← coeff_map]
    rfl

/-- A term maps to `M_i` with the root. -/
def toTarget : TargetBalanced k i →ₐ[k] StepTarget k a c i :=
  Balanced.lift _ _ (IsScalarTower.toAlgHom k (SquareRing k a (c + 1) i) (StepTarget k a c i))
    (MvPolynomial.aeval (tripleValue (targetScalar k a c i))) (targetValue_mergeFst k i)

theorem toTarget_left (x : SquareRing k a (c + 1) i) :
    toTarget k i (Balanced.left _ _ x) = algebraMap _ _ x :=
  Balanced.lift_left _ _ _ _ _ x

theorem toTarget_right (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) :
    toTarget k i (Balanced.right _ _ p) =
      MvPolynomial.aeval (tripleValue (targetScalar k a c i)) p :=
  Balanced.lift_right _ _ _ _ _ p

theorem ofTarget_gamma : ofTarget k i (targetGamma k a c i) = balancedGamma k i :=
  targetHom_gamma _ _ _

theorem ofTarget_algebraMap (x : SquareRing k a (c + 1) i) :
    ofTarget k i (algebraMap _ _ x) = Balanced.left _ _ x := by
  exact targetHom_algebraMap _ _ _ x

theorem map_targetC_ofTarget :
    (targetC k a c i).map (ofTarget k i).toRingHom =
      (Split.genericPoly k fun s : Fin c => (.inl (.inl s) : (Fin c ⊕ Fin 1) ⊕ Fin a)).map
        (Balanced.right (k := k) (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a)).toRingHom := by
  refine X_sub_C_mul_cancel (z := balancedGamma k i) ?_
  have hγ : X - Polynomial.C (balancedGamma k i) =
      (X - Polynomial.C (targetGamma k a c i)).map (ofTarget k i).toRingHom := by
    rw [Polynomial.map_sub, map_X, map_C]
    exact congrArg (fun z => X - Polynomial.C z) (ofTarget_gamma k i).symm
  have hleft : (ofTarget k i).toRingHom.comp (algebraMap (SquareRing k a (c + 1) i) _) =
      (Balanced.left (k := k) (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a)).toRingHom :=
    RingHom.ext (ofTarget_algebraMap k i)
  conv_lhs => rw [hγ, ← Polynomial.map_mul, X_sub_C_mul_targetC, targetPoly, targetPoly,
    ← Polynomial.map_mul, Polynomial.map_map, hleft, map_rightBlock_target, Polynomial.map_mul,
    map_genericPoly_one_right, mul_comm]

/-- **A term of the tensor product is `M_i` with the root.** -/
def targetEquiv : TargetBalanced k i ≃ₐ[k] StepTarget k a c i :=
  AlgEquiv.ofAlgHom (toTarget k i) (ofTarget k i)
    (by
      refine AdjoinRoot.algHom_ext' (AlgHom.ext fun x => ?_) ?_
      · show toTarget k i (ofTarget k i (algebraMap _ _ x)) = algebraMap _ _ x
        rw [ofTarget_algebraMap, toTarget_left]
      · show toTarget k i (ofTarget k i (targetGamma k a c i)) = targetGamma k a c i
        rw [ofTarget_gamma, balancedGamma, map_neg, toTarget_right, MvPolynomial.aeval_X,
          tripleValue_single, neg_neg]
        rfl)
    (by
      refine AlgHom.ext fun z => ?_
      induction z using Balanced.induction with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | mul x p =>
        show ofTarget k i (toTarget k i _) = _
        rw [map_mul, map_mul, toTarget_left, ofTarget_algebraMap, toTarget_right]
        refine congrArg (_ * ·) (AlgHom.congr_fun (φ₁ := (ofTarget k i).comp
          (MvPolynomial.aeval (tripleValue (targetScalar k a c i))))
          (MvPolynomial.algHom_ext fun y => ?_) p)
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
        rcases y with (r | r) | r
        · rw [tripleValue_first]
          refine Eq.trans ?_ ((congrArg (fun F => F.coeff (r : ℕ)) (map_targetC_ofTarget k i)).trans
            ?_)
          · rw [coeff_map]
            rfl
          · rw [Split.genericPoly, map_monicOf, coeff_monicOf_fin]
            rfl
        · obtain rfl := Subsingleton.elim r 0
          rw [tripleValue_single, map_neg,
            show targetScalar k a c i (.inr (.inr (.inr ()))) = targetGamma k a c i from rfl,
            ofTarget_gamma, balancedGamma, neg_neg]
        · rw [tripleValue_last]
          show ofTarget k i ((targetPoly k SquareGen.rightSecond).coeff (r : ℕ)) = _
          rw [targetPoly, coeff_map, ofTarget_algebraMap]
          exact Balanced.left_eq_right (rightValue k a (c + 1) i) (Split.mergeFst k c 1 a) (.inr r))

theorem targetEquiv_apply (z : TargetBalanced k i) : targetEquiv k i z = toTarget k i z := rfl

/-! ### The terms in the complex -/

/-- A term inside the complex. -/
def targetIncl : TargetBalanced k i →ₗ[k] (targetComplex k e a c).carrier :=
  Balanced.toTensor _ _ (M := signedCrossing k a (c + 1) e) (N := endTriple k a c)
    (crossingSingle k a (c + 1) e i) (endPoly k a c).toLinearMap
    (fun y x => xr_crossingSingle y i x) endTriple_xl

/-- An element of `M_i` with the root in the complex. -/
def targetSingle : StepTarget k a c i →ₗ[k] (targetComplex k e a c).carrier :=
  targetIncl k e i ∘ₗ (targetEquiv k i).symm.toLinearMap

/-- The component in `M_i` with the root. -/
def targetProj : (targetComplex k e a c).carrier →ₗ[k] StepTarget k a c i :=
  (targetEquiv k i).toLinearMap ∘ₗ
    Balanced.fromTensor _ _ (M := signedCrossing k a (c + 1) e) (N := endTriple k a c)
      (crossingProj k a (c + 1) e i) (endPoly k a c).symm.toLinearMap
      (fun _ _ => rfl) fun y n => by
        obtain ⟨p, rfl⟩ := (endPoly k a c).surjective n
        simp [endTriple_xl]

variable {k e} {i}

theorem targetSingle_mul (x : SquareRing k a (c + 1) i)
    (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) :
    targetSingle k e i
        (algebraMap _ _ x * MvPolynomial.aeval (tripleValue (targetScalar k a c i)) p) =
      tmul (signedCrossing k a (c + 1) e) (endTriple k a c)
        (crossingSingle k a (c + 1) e i x) (endPoly k a c p) := by
  rw [← toTarget_left, ← toTarget_right, ← map_mul]
  rw [← targetEquiv_apply, targetSingle, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply]
  exact Balanced.toTensor_left_mul_right _ _ _ _ _ _ x p

theorem targetProj_tmul (m : (signedCrossing k a (c + 1) e).carrier)
    (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) :
    targetProj k e i (tmul (signedCrossing k a (c + 1) e) (endTriple k a c) m (endPoly k a c p)) =
      algebraMap _ _ (crossingProj k a (c + 1) e i m) *
        MvPolynomial.aeval (tripleValue (targetScalar k a c i)) p := by
  show toTarget k i (Balanced.left _ _ _ * Balanced.right _ _ _) = _
  rw [map_mul, toTarget_left, toTarget_right]
  rfl

/-- Products of values of `M_i` and of the variables at the end span. -/
theorem stepTarget_induction {motive : StepTarget k a c i → Prop}
    (mul : ∀ (x : SquareRing k a (c + 1) (i : ℕ)) (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k),
      motive (algebraMap _ (StepTarget k a c i) x *
      MvPolynomial.aeval (tripleValue (targetScalar k a c i)) p))
    (add : ∀ t u, motive t → motive u → motive (t + u)) (t : StepTarget k a c i) : motive t := by
  obtain ⟨z, rfl⟩ := (targetEquiv k i).surjective t
  induction z using Balanced.induction with
  | mul x p =>
    rw [targetEquiv_apply, map_mul, toTarget_left, toTarget_right]
    exact mul x p
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem targetProj_targetSingle (t : StepTarget k a c i) :
    targetProj k e i (targetSingle k e i t) = t := by
  induction t using stepTarget_induction with
  | mul x p => rw [targetSingle_mul, targetProj_tmul, crossingProj_crossingSingle]
  | add t u ht hu => rw [map_add, map_add, ht, hu]

theorem targetProj_targetSingle_of_ne {j : Fin (min a (c + 1) + 1)} (h : i ≠ j)
    (t : StepTarget k a c j) : targetProj k e i (targetSingle k e j t) = 0 := by
  induction t using stepTarget_induction with
  | mul x p =>
    rw [targetSingle_mul, targetProj_tmul, crossingProj_crossingSingle_of_ne h, map_zero, zero_mul]
  | add t u ht hu => rw [map_add, map_add, ht, hu, add_zero]

theorem sum_targetSingle (m : (targetComplex k e a c).carrier) :
    ∑ i, targetSingle k e i (targetProj k e i m) = m := by
  induction m using tensor_induction with
  | tmul x n =>
    obtain ⟨p, rfl⟩ := (endPoly k a c).surjective n
    simp only [targetProj_tmul, targetSingle_mul]
    refine (map_sum ((tmulₗ (signedCrossing k a (c + 1) e) (endTriple k a c)).flip
      (endPoly k a c p)) _ _).symm.trans ?_
    exact congrArg (fun u => tmul (signedCrossing k a (c + 1) e) (endTriple k a c) u (endPoly k a c p))
      (sum_crossingSingle x)
  | add x y hx hy =>
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy

variable (k e a c) in
/-- **The carrier is the product of the rings `M_i` with the root.** -/
def targetSplit :
    (targetComplex k e a c).carrier ≃ₗ[k] ∀ i : Fin (min a (c + 1) + 1), StepTarget k a c i :=
  LinearEquiv.ofLinearMap (LinearMap.pi fun i => targetProj k e i)
    (∑ i, targetSingle k e i ∘ₗ LinearMap.proj i)
    (LinearMap.ext fun v => funext fun i => by
      show targetProj k e i ((∑ j, targetSingle k e j ∘ₗ LinearMap.proj j) v) = v i
      rw [LinearMap.sum_apply, map_sum]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single i
        (fun j _ hj => targetProj_targetSingle_of_ne hj.symm _)
        fun h => absurd (Finset.mem_univ i) h]
      exact targetProj_targetSingle _)
    (LinearMap.ext fun m => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
        LinearMap.proj_apply, LinearMap.id_apply]
      exact sum_targetSingle m)

theorem targetScalar_inl (x : Fin a ⊕ Fin (c + 1)) :
    targetScalar k a c i (.inl x) =
      algebraMap _ _ (leftValue k a (c + 1) i x) := by
  rcases x with r | r
  · rw [leftValue, leftImage, Sum.elim_inl, ← coeff_map, Polynomial.map_mul]
    rfl
  · rw [leftValue, leftImage, Sum.elim_inr, ← coeff_map]
    rfl

/-- A left variable multiplies by its value. -/
theorem xl_targetSingle (x : Fin a ⊕ Fin (c + 1)) (t : StepTarget k a c i) :
    (targetComplex k e a c).xl x (targetSingle k e i t) =
      targetSingle k e i (targetScalar k a c i (.inl x) * t) := by
  induction t using stepTarget_induction with
  | mul y p =>
    rw [targetScalar_inl, ← mul_assoc, ← map_mul, targetSingle_mul, targetSingle_mul]
    exact (tensor_xl_tmul _ _ _ _ _).trans
      (congrArg (fun m => tmul _ (endTriple k a c) m (endPoly k a c p)) (xl_crossingSingle x i y))
  | add t u ht hu => rw [map_add, map_add, mul_add, map_add, ht, hu]

/-- A right variable multiplies by its value. -/
theorem xr_targetSingle (y : (Fin c ⊕ Fin 1) ⊕ Fin a) (t : StepTarget k a c i) :
    (targetComplex k e a c).xr y (targetSingle k e i t) =
      targetSingle k e i (tripleValue (targetScalar k a c i) y * t) := by
  induction t using stepTarget_induction with
  | mul x p =>
    rw [mul_left_comm, ← MvPolynomial.aeval_X (R := k) (tripleValue (targetScalar k a c i)) y,
      ← map_mul, targetSingle_mul, targetSingle_mul]
    exact (tensor_xr_tmul _ _ _ _ _).trans (congrArg _ (endTriple_xr y p))
  | add t u ht hu => rw [map_add, map_add, mul_add, map_add, ht, hu]

section Maps

variable {j : ℕ}

/-- **The differential of a positive crossing extends to the terms with the root.** -/
theorem targetDown_algebraMap (ha : j < a) (hc : j ≤ c) (x : SquareRing k a (c + 1) (j + 1)) :
    targetDown ha hc (algebraMap _ (StepTarget k a c (j + 1)) x) =
      algebraMap _ (StepTarget k a c j) (squareDown k ha (show j < c + 1 by omega) x) := by
  refine residueMap_downHom
    (IsScalarTower.toAlgHom k (SquareRing k a (c + 1) j) (StepTarget k a c j)) ha (show j < c + 1 by omega) _
    (IsScalarTower.toAlgHom k _ _) ?_ x
  refine AlgHom.ext fun y => ?_
  exact (AlgHom.comp_apply _ _ y).trans (targetHom_algebraMap (U := classRing (targetPoly k SquareGen.leftFirst)
    (targetPoly k (SquareGen.rightSecond : Fin a → SquareGen a (c + 1) j))) _ _ _ y)

/-- **The differential of a negative crossing extends to the terms with the root.** -/
theorem targetUp_algebraMap (ha : j < a) (hc : j ≤ c) (x : SquareRing k a (c + 1) j) :
    targetUp ha hc (algebraMap _ (StepTarget k a c j) x) =
      algebraMap _ (StepTarget k a c (j + 1)) (squareUp k ha (show j < c + 1 by omega) x) := by
  refine residueMap_upHom
    (IsScalarTower.toAlgHom k (SquareRing k a (c + 1) (j + 1)) (StepTarget k a c (j + 1))) ha (show j < c + 1 by omega) _
    (IsScalarTower.toAlgHom k _ _) ?_ x
  refine AlgHom.ext fun y => ?_
  exact (AlgHom.comp_apply _ _ y).trans (targetHom_algebraMap
    (U := classRing (targetPoly k (SquareGen.common : Fin (j + 1) → SquareGen a (c + 1) (j + 1))) 1)
    _ _ _ y)

/-- The differential on a value times a polynomial in the variables at the end. -/
theorem targetDown_aeval_mul (ha : j < a) (hc : j ≤ c)
    (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) (t : StepTarget k a c (j + 1)) :
    targetDown ha hc (MvPolynomial.aeval (tripleValue (targetScalar k a c (j + 1))) p * t) =
      MvPolynomial.aeval (tripleValue (targetScalar k a c j)) p * targetDown ha hc t := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C r => simp only [MvPolynomial.aeval_C, ← Algebra.smul_def, map_smul]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p y hp =>
    simp only [map_mul, MvPolynomial.aeval_X, mul_assoc, hp]
    rcases y with (r | r) | r <;>
      simp only [tripleValue_first, tripleValue_single, tripleValue_last, neg_mul, map_neg,
        targetDown_scalar]

/-- The differential of a negative crossing on a value times a polynomial in the variables at the
end. -/
theorem targetUp_aeval_mul (ha : j < a) (hc : j ≤ c)
    (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) (t : StepTarget k a c j) :
    targetUp ha hc (MvPolynomial.aeval (tripleValue (targetScalar k a c j)) p * t) =
      MvPolynomial.aeval (tripleValue (targetScalar k a c (j + 1))) p * targetUp ha hc t := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C r => simp only [MvPolynomial.aeval_C, ← Algebra.smul_def, map_smul]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p y hp =>
    simp only [map_mul, MvPolynomial.aeval_X, mul_assoc, hp]
    rcases y with (r | r) | r <;>
      simp only [tripleValue_first, tripleValue_single, tripleValue_last, neg_mul, map_neg,
        targetUp_scalar]

end Maps

/-! ### The differential -/

theorem d_targetSingle_mul (x : SquareRing k a (c + 1) i)
    (p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) :
    (targetComplex k e a c).d (targetSingle k e i
        (algebraMap _ _ x * MvPolynomial.aeval (tripleValue (targetScalar k a c i)) p)) =
      tmul (signedCrossing k a (c + 1) e) (endTriple k a c)
        ((signedCrossing k a (c + 1) e).d (crossingSingle k a (c + 1) e i x))
        (endPoly k a c p) := by
  rw [targetSingle_mul, tensor_d_tmul,
    show (endTriple k a c).d (endPoly k a c p) = 0 from
      regular_d (wl := Split.tripleWeight c 1 a) _,
    GradedBimoduleComplex.tmul_zero, add_zero]

/-- **The differential of a positive crossing on the terms.** -/
theorem d_targetSingle_succ (j : Fin (min a (c + 1))) (t : StepTarget k a c ((j : ℕ) + 1)) :
    (targetComplex k true a c).d (targetSingle k true j.succ t) =
      targetSingle k true j.castSucc (targetDown (i := (j : ℕ)) (by omega) (by omega) t) := by
  induction t using stepTarget_induction (i := j.succ) with
  | mul x p =>
    rw [d_targetSingle_mul]
    refine (congrArg (fun m => tmul _ _ m (endPoly k a c p)) (d_crossingSingle_succ_true j x)).trans
      ((targetSingle_mul _ p).symm.trans (congrArg (targetSingle k true j.castSucc) ?_))
    refine Eq.symm ?_
    rw [mul_comm]
    refine (targetDown_aeval_mul _ _ p _).trans ?_
    rw [mul_comm]
    exact congrArg (· * _) (targetDown_algebraMap _ _ x)
  | add t u ht hu =>
    exact (congrArg _ (map_add _ t u)).trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) ht hu).trans
      ((map_add _ _ _).symm.trans (congrArg _ (map_add _ t u).symm))))

/-- The differential of a positive crossing kills the term `0`. -/
theorem d_targetSingle_zero (t : StepTarget k a c 0) :
    (targetComplex k true a c).d (targetSingle k true 0 t) = 0 := by
  induction t using stepTarget_induction (i := 0) with
  | mul x p =>
    rw [d_targetSingle_mul]
    exact (congrArg (fun m => tmul _ _ m (endPoly k a c p)) (d_crossingSingle_zero_true x)).trans
      (GradedBimoduleComplex.zero_tmul _ _ _)
  | add t u ht hu =>
    exact (congrArg _ (map_add _ t u)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) ht hu).trans (add_zero 0)))

/-- **The differential of a negative crossing on the terms.** -/
theorem d_targetSingle_castSucc (j : Fin (min a (c + 1))) (t : StepTarget k a c (j : ℕ)) :
    (targetComplex k false a c).d (targetSingle k false j.castSucc t) =
      targetSingle k false j.succ (targetUp (i := (j : ℕ)) (by omega) (by omega) t) := by
  induction t using stepTarget_induction (i := j.castSucc) with
  | mul x p =>
    rw [d_targetSingle_mul]
    refine (congrArg (fun m => tmul _ _ m (endPoly k a c p))
      (d_crossingSingle_castSucc_false j x)).trans
      ((targetSingle_mul _ p).symm.trans (congrArg (targetSingle k false j.succ) ?_))
    refine Eq.symm ?_
    rw [mul_comm]
    refine (targetUp_aeval_mul _ _ p _).trans ?_
    rw [mul_comm]
    exact congrArg (· * _) (targetUp_algebraMap _ _ x)
  | add t u ht hu =>
    exact (congrArg _ (map_add _ t u)).trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) ht hu).trans
      ((map_add _ _ _).symm.trans (congrArg _ (map_add _ t u).symm))))

/-- The differential of a negative crossing kills the last term. -/
theorem d_targetSingle_last (t : StepTarget k a c (Fin.last (min a (c + 1)))) :
    (targetComplex k false a c).d (targetSingle k false (Fin.last _) t) = 0 := by
  induction t using stepTarget_induction (i := Fin.last _) with
  | mul x p =>
    rw [d_targetSingle_mul]
    exact (congrArg (fun m => tmul _ _ m (endPoly k a c p)) (d_crossingSingle_last_false x)).trans
      (GradedBimoduleComplex.zero_tmul _ _ _)
  | add t u ht hu =>
    exact (congrArg _ (map_add _ t u)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) ht hu).trans (add_zero 0)))

/-! ### Pieces and generators -/

variable (k a c) in
/-- The part of internal degree `d` of `M_j` with the root, which has degree two. -/
abbrev targetPiece (j : ℕ) (d : ℤ) : Submodule k (StepTarget k a c j) :=
  rootPiece (squarePiece k a (c + 1) j) (targetRel k a c j) d

theorem endPoly_mem {p : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k} {d : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous (Split.tripleWeight c 1 a) p d) :
    endPoly k a c p ∈ (endTriple k a c).piece d 0 := by
  show p ∈ if (0 : ℤ) = 0 then
    MvPolynomial.weightedHomogeneousSubmodule k (Split.tripleWeight c 1 a) d else ⊥
  rw [if_pos rfl]
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).2 hp

/-- **The terms keep the degrees.** -/
theorem targetSingle_mem {d : ℤ} {t : StepTarget k a c i} (ht : t ∈ targetPiece k a c i d) :
    targetSingle k e i t ∈ (targetComplex k e a c).piece (d - termShift a (c + 1) e i)
      (termDegree e i) := by
  suffices h : targetPiece k a c i d ≤ ((targetComplex k e a c).piece
      (d - termShift a (c + 1) e i) (termDegree e i)).comap (targetSingle k e i) from h ht
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, r, hr, rfl⟩
  have hroot : AdjoinRoot.root (targetRel k a c i) ^ n =
      MvPolynomial.aeval (tripleValue (targetScalar k a c i))
        ((-MvPolynomial.X (.inl (.inr 0)) : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) ^ n) := by
    rw [map_pow, map_neg, MvPolynomial.aeval_X, tripleValue_single, neg_neg]
    rfl
  rw [SetLike.mem_coe, Submodule.mem_comap, hroot, targetSingle_mul]
  have hn : MvPolynomial.IsWeightedHomogeneous (Split.tripleWeight c 1 a)
      ((-MvPolynomial.X (.inl (.inr 0)) : MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k) ^ n)
      (n • (2 : ℤ)) :=
    ((MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).1 (neg_mem
      ((MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_X k (Split.tripleWeight c 1 a) (.inl (.inr 0)))))).pow n
  have h := tmul_mem_piece _ _ (single_mem_signedCrossing (e := e) i hr) (endPoly_mem hn)
  rwa [add_zero, show d - 2 * (n : ℤ) - termShift a (c + 1) e i + n • (2 : ℤ) =
    d - termShift a (c + 1) e i by rw [nsmul_eq_mul]; ring] at h

/-- A polynomial in the coefficients of the common alphabet is in its degree. -/
theorem commonValue_mem_targetPiece {j : ℕ} {ξ : MvPolynomial (Fin j) k} {d : ℤ}
    (hξ : MvPolynomial.IsWeightedHomogeneous (fun r : Fin j => 2 * ((j : ℤ) - r)) ξ d) :
    commonValue k (targetPoly k (SquareGen.common : Fin j → SquareGen a (c + 1) j)) ξ ∈
      targetPiece k a c j d :=
  aeval_mem (fun r => by
    have h := (isHomogeneousPoly_squarePoly_common k (a := a) (b := c + 1) (i := j)) r
    rw [targetPoly, coeff_map]
    exact algebraMap_mem_rootPiece _ (mem_of_eq h (by ring))) hξ

/-- The indices of the generators: a term and a monomial in the coefficients of its common
alphabet. -/
abbrev TargetIndex (a c : ℕ) : Type := Σ i : Fin (min a (c + 1) + 1), Fin i →₀ ℕ

variable (k e) in
/-- The generators over both rings. -/
def targetGen (v : TargetIndex a c) : (targetComplex k e a c).carrier :=
  targetSingle k e v.1
    (commonValue k (targetPoly k SquareGen.common) (MvPolynomial.monomial v.2 (1 : k)))

/-- The internal degree of a generator. -/
def targetGenDegree (e : Bool) (v : TargetIndex a c) : ℤ :=
  Finsupp.weight (fun r : Fin v.1 => 2 * ((v.1 : ℤ) - r)) v.2 - termShift a (c + 1) e v.1

theorem targetGen_mem (v : TargetIndex a c) :
    targetGen k e v ∈ (targetComplex k e a c).piece (targetGenDegree e v) (termDegree e v.1) :=
  targetSingle_mem (commonValue_mem_targetPiece
    (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl))

/-- **The two rings applied to the generators span.** -/
theorem target_spanning (m : (targetComplex k e a c).carrier) :
    m ∈ Submodule.span k (Set.range fun x : TargetIndex a c ×
        MvPolynomial (Fin a ⊕ Fin (c + 1)) k × MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k =>
      (targetComplex k e a c).leftAct x.2.1
        ((targetComplex k e a c).rightAct x.2.2 (targetGen k e x.1))) := by
  set S := Submodule.span k (Set.range fun x : TargetIndex a c ×
      MvPolynomial (Fin a ⊕ Fin (c + 1)) k × MvPolynomial ((Fin c ⊕ Fin 1) ⊕ Fin a) k =>
    (targetComplex k e a c).leftAct x.2.1
      ((targetComplex k e a c).rightAct x.2.2 (targetGen k e x.1))) with hS
  have hl : ∀ x : Fin a ⊕ Fin (c + 1), S ≤ S.comap ((targetComplex k e a c).xl x) := fun x => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨v, P, R⟩, rfl⟩
    refine Submodule.subset_span ⟨(v, MvPolynomial.X x * P, R), ?_⟩
    show (targetComplex k e a c).leftAct (MvPolynomial.X x * P) _ = _
    rw [map_mul, leftAct_X]
    rfl
  have hr : ∀ y : (Fin c ⊕ Fin 1) ⊕ Fin a, S ≤ S.comap ((targetComplex k e a c).xr y) :=
    fun y => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨v, P, R⟩, rfl⟩
    refine Submodule.subset_span ⟨(v, P, MvPolynomial.X y * R), ?_⟩
    show (targetComplex k e a c).leftAct P
      ((targetComplex k e a c).rightAct (MvPolynomial.X y * R) _) = _
    rw [map_mul, rightAct_X]
    exact leftAct_xr _ P y _
  rw [← sum_targetSingle m]
  refine Submodule.sum_mem _ fun i _ => ?_
  suffices h : S.comap (targetSingle k e i) = ⊤ from
    (h.symm ▸ Submodule.mem_top : targetProj k e i m ∈ S.comap (targetSingle k e i))
  refine submodule_eq_top_of_mul_mem _
    (adjoin_targetScalar_sup_targetFree k (by omega) (by omega)) (fun u hu => ?_) ?_
  · rw [targetFree, Algebra.adjoin_range_eq_range_aeval] at hu
    obtain ⟨ξ, rfl⟩ := hu
    rw [Submodule.mem_comap, ξ.as_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_sum]
    refine Submodule.sum_mem _ fun ν _ => ?_
    rw [← mul_one (ξ.coeff ν), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i, ν⟩, 1, 1), ?_⟩)
    simp [targetGen, commonValue]
  · rintro _ ⟨x, rfl⟩ t ht
    rw [Submodule.mem_comap] at ht ⊢
    rcases x with x | r | r | u
    · rw [← xl_targetSingle]
      exact hl x ht
    · rw [← tripleValue_first (targetScalar k a c i) r, ← xr_targetSingle]
      exact hr _ ht
    · rw [← tripleValue_last (targetScalar k a c i) r, ← xr_targetSingle]
      exact hr _ ht
    · cases u
      rw [show targetScalar k a c i (.inr (.inr (.inr ()))) =
          -tripleValue (targetScalar k a c i) (.inl (.inr 0)) by rw [tripleValue_single, neg_neg],
        neg_mul, map_neg, ← xr_targetSingle]
      exact neg_mem (hr _ ht)

end Soergel.Singular
