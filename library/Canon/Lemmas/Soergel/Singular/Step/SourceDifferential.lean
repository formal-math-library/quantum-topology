import Canon.Lemmas.Soergel.Singular.Step.Source
import Canon.Lemmas.Soergel.Singular.Step.SourceMaps

/-!
# The differential of the source of the step in `b`

On the terms of two crossings in a row the differential is `zeroDown`, `oneDown` or `zeroUp`,
`oneUp` for the first crossing and, with the sign of the homological degree of that term,
`stepVertical` or `stepQuot` for the second.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.d_sourceSingleZero_succ`, `d_sourceSingleZero_zero`,
  `d_sourceSingleOne_succ`, `d_sourceSingleOne_zero`: positive crossings.
* `Soergel.Singular.d_sourceSingleZero_castSucc`, `d_sourceSingleZero_last`,
  `d_sourceSingleOne_castSucc`, `d_sourceSingleOne_last`: negative crossings.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable {k : Type} [CommRing k] {e : Bool} {a b c : ℕ} {σ : Type}

/-- The sign of a term of the first crossing. -/
abbrev termSign (k : Type) [CommRing k] (e : Bool) (i : ℕ) : k :=
  ((((termDegree e i).negOnePow : ℤˣ) : ℤ) : k)

theorem termSign_zero : termSign k true 0 = 1 := by
  simp [termSign, termDegree]

section Ext

variable (ws : σ → ℤ)

/-- The differential of an extended crossing on a term that it keeps off the others. -/
theorem d_extSingle_of_map {i i' : Fin (min a b + 1)}
    (f : SquareRing k a b i →ₗ[k] SquareRing k a b i')
    (h : ∀ u, (signedCrossing k a b e).d (crossingSingle k a b e i u) =
      crossingSingle k a b e i' (f u))
    (z : SquareRing k a b i ⊗[k] MvPolynomial σ k) :
    ((signedCrossing k a b e).extendScalars ws).d (Base.extSingle ws e i z) =
      Base.extSingle ws e i' (TensorProduct.map f LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u p => exact congrArg (· ⊗ₜ[k] p) (h u)
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The differential of an extended crossing on a term that it kills. -/
theorem d_extSingle_of_zero {i : Fin (min a b + 1)}
    (h : ∀ u, (signedCrossing k a b e).d (crossingSingle k a b e i u) = 0)
    (z : SquareRing k a b i ⊗[k] MvPolynomial σ k) :
    ((signedCrossing k a b e).extendScalars ws).d (Base.extSingle ws e i z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u p => exact (congrArg (· ⊗ₜ[k] p) (h u)).trans (TensorProduct.zero_tmul _ p)
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]

end Ext

/-- Two linear maps out of a balanced ring that agree on products of the factors are equal. -/
theorem balanced_ext {κ R S W : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {l : κ → R} {r : κ → S} [AddCommGroup W] [Module k W] {F G : Balanced k l r →ₗ[k] W}
    (h : ∀ x y, F (Balanced.left l r x * Balanced.right l r y) =
      G (Balanced.left l r x * Balanced.right l r y)) : F = G := by
  refine LinearMap.ext fun z => ?_
  induction z using Balanced.induction with
  | mul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The Leibniz rule on a product of the two factors. -/
theorem d_sourceIncl_mul (i : Fin (min a c + 1)) (j : Fin (min a 1 + 1))
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k)
    {u v : (row k e a c).carrier}
    (hu : tmul (rowFirst k e a c) (rowSecond k e a c)
      ((rowFirst k e a c).d (Base.extSingle (strandWeight 1) e i x))
      (Base.extSingle (strandWeight c) e j y) = u)
    (hv : tmul (rowFirst k e a c) (rowSecond k e a c) (Base.extSingle (strandWeight 1) e i x)
      ((rowSecond k e a c).d (Base.extSingle (strandWeight c) e j y)) = v) :
    (row k e a c).d (sourceIncl k e a c i j (Balanced.left _ _ x * Balanced.right _ _ y)) =
      u + termSign k e i • v := by
  rw [sourceIncl_mul, ← hu, ← hv]
  refine (tensor_d_tmul _ _ _ _).trans (congrArg₂ (· + ·) rfl ?_)
  exact (congrArg (fun z => tmul (rowFirst k e a c) (rowSecond k e a c) z _)
    (Base.sign_extSingle (ws := strandWeight 1) i x)).trans
      (GradedBimoduleComplex.smul_tmul _ _ _ _ _)

/-- The Leibniz rule when the second crossing vanishes. -/
theorem d_sourceIncl_mul_fst (i : Fin (min a c + 1)) (j : Fin (min a 1 + 1))
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k)
    {u : (row k e a c).carrier}
    (hu : tmul (rowFirst k e a c) (rowSecond k e a c)
      ((rowFirst k e a c).d (Base.extSingle (strandWeight 1) e i x))
      (Base.extSingle (strandWeight c) e j y) = u)
    (hv : tmul (rowFirst k e a c) (rowSecond k e a c) (Base.extSingle (strandWeight 1) e i x)
      ((rowSecond k e a c).d (Base.extSingle (strandWeight c) e j y)) = 0) :
    (row k e a c).d (sourceIncl k e a c i j (Balanced.left _ _ x * Balanced.right _ _ y)) = u := by
  rw [d_sourceIncl_mul i j x y (v := 0) hu hv, smul_zero, add_zero]

/-- The Leibniz rule when the first crossing vanishes. -/
theorem d_sourceIncl_mul_snd (i : Fin (min a c + 1)) (j : Fin (min a 1 + 1))
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k)
    {v : (row k e a c).carrier}
    (hu : tmul (rowFirst k e a c) (rowSecond k e a c)
      ((rowFirst k e a c).d (Base.extSingle (strandWeight 1) e i x))
      (Base.extSingle (strandWeight c) e j y) = 0)
    (hv : tmul (rowFirst k e a c) (rowSecond k e a c) (Base.extSingle (strandWeight 1) e i x)
      ((rowSecond k e a c).d (Base.extSingle (strandWeight c) e j y)) = v) :
    (row k e a c).d (sourceIncl k e a c i j (Balanced.left _ _ x * Balanced.right _ _ y)) =
      termSign k e i • v := by
  rw [d_sourceIncl_mul i j x y (u := 0) hu hv, zero_add]

section Parts

variable (i : Fin (min a c + 1)) (j : Fin (min a 1 + 1))
  (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
  (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k)

theorem first_part_of_map {i' : Fin (min a c + 1)}
    (f : SquareRing k a c i →ₗ[k] SquareRing k a c i')
    (h : ∀ u, (signedCrossing k a c e).d (crossingSingle k a c e i u) =
      crossingSingle k a c e i' (f u)) :
    tmul (rowFirst k e a c) (rowSecond k e a c)
        ((rowFirst k e a c).d (Base.extSingle (strandWeight 1) e i x))
        (Base.extSingle (strandWeight c) e j y) =
      sourceIncl k e a c i' j (Balanced.left _ _ (TensorProduct.map f LinearMap.id x) *
        Balanced.right _ _ y) :=
  (congrArg (fun z => tmul (rowFirst k e a c) (rowSecond k e a c) z _)
    (d_extSingle_of_map (strandWeight 1) f h x)).trans (sourceIncl_mul i' j _ y).symm

theorem first_part_of_zero
    (h : ∀ u, (signedCrossing k a c e).d (crossingSingle k a c e i u) = 0) :
    tmul (rowFirst k e a c) (rowSecond k e a c)
        ((rowFirst k e a c).d (Base.extSingle (strandWeight 1) e i x))
        (Base.extSingle (strandWeight c) e j y) = 0 :=
  (congrArg (fun z => tmul (rowFirst k e a c) (rowSecond k e a c) z _)
    (d_extSingle_of_zero (strandWeight 1) h x)).trans (GradedBimoduleComplex.zero_tmul _ _ _)

theorem second_part_of_map {j' : Fin (min a 1 + 1)}
    (f : SquareRing k a 1 j →ₗ[k] SquareRing k a 1 j')
    (h : ∀ u, (signedCrossing k a 1 e).d (crossingSingle k a 1 e j u) =
      crossingSingle k a 1 e j' (f u)) :
    tmul (rowFirst k e a c) (rowSecond k e a c) (Base.extSingle (strandWeight 1) e i x)
        ((rowSecond k e a c).d (Base.extSingle (strandWeight c) e j y)) =
      sourceIncl k e a c i j' (Balanced.left _ _ x *
        Balanced.right _ _ (TensorProduct.map f LinearMap.id y)) :=
  (congrArg (fun z => tmul (rowFirst k e a c) (rowSecond k e a c) _ z)
    (d_extSingle_of_map (strandWeight c) f h y)).trans (sourceIncl_mul i j' x _).symm

theorem second_part_of_zero
    (h : ∀ u, (signedCrossing k a 1 e).d (crossingSingle k a 1 e j u) = 0) :
    tmul (rowFirst k e a c) (rowSecond k e a c) (Base.extSingle (strandWeight 1) e i x)
        ((rowSecond k e a c).d (Base.extSingle (strandWeight c) e j y)) = 0 :=
  (congrArg (fun z => tmul (rowFirst k e a c) (rowSecond k e a c) _ z)
    (d_extSingle_of_zero (strandWeight c) h y)).trans (GradedBimoduleComplex.tmul_zero _ _ _)

end Parts

theorem d_second_termZero_true (u : SquareRing k a 1 0) :
    (signedCrossing k a 1 true).d (crossingSingle k a 1 true (termZero a) u) = 0 :=
  d_crossingSingle_zero_true u

theorem d_second_termOne_true (ha : 0 < a) (u : SquareRing k a 1 1) :
    (signedCrossing k a 1 true).d (crossingSingle k a 1 true (termOne ha) u) =
      crossingSingle k a 1 true (termZero a) (squareDown k (i := 0) ha one_pos u) :=
  d_crossingSingle_one ha u

theorem d_second_termZero_false (ha : 0 < a) (u : SquareRing k a 1 0) :
    (signedCrossing k a 1 false).d (crossingSingle k a 1 false (termZero a) u) =
      crossingSingle k a 1 false (termOne ha) (squareUp k (i := 0) ha one_pos u) :=
  d_crossingSingle_zero ha u

theorem d_second_termOne_false (ha : 0 < a) (u : SquareRing k a 1 1) :
    (signedCrossing k a 1 false).d (crossingSingle k a 1 false (termOne ha) u) = 0 :=
  d_crossingSingle_one ha u

theorem sourceSingleZero_apply (i : Fin (min a c + 1)) (z : SourceTerm k a c i 0) :
    sourceSingleZero k e a c i (zeroSourceEquiv k a c i z) = sourceInclZero k e a c i z :=
  congrArg (sourceInclZero k e a c i) (AlgEquiv.symm_apply_apply _ z)

theorem sourceSingleOne_apply (i : Fin (min a c + 1)) (ha : 0 < a) (z : SourceTerm k a c i 1) :
    sourceSingleOne k e a c i ha (oneSourceEquiv k a c i ha z) = sourceInclOne k e a c i ha z :=
  congrArg (sourceInclOne k e a c i ha) (AlgEquiv.symm_apply_apply _ z)

/-- To know the differential on a term at `j = 0` it is enough to know it on products. -/
theorem d_sourceSingleZero_of_mul (i : Fin (min a c + 1))
    (G : StepZero k a c i →ₗ[k] (sourceComplex k e a c).carrier)
    (h : ∀ (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
      (y : SquareRing k a 1 0 ⊗[k] MvPolynomial (Fin c) k), (row k e a c).d
        (sourceIncl k e a c i (termZero a) (Balanced.left (k := k) (middleFirst k a c i)
            (middleSecond k a c 0) x *
          Balanced.right (k := k) (middleFirst k a c i) (middleSecond k a c 0) y)) =
      G (zeroSourceEquiv k a c i
        (Balanced.left (k := k) (middleFirst k a c i) (middleSecond k a c 0) x *
          Balanced.right (k := k) (middleFirst k a c i) (middleSecond k a c 0) y)))
    (t : StepZero k a c i) :
    (sourceComplex k e a c).d (sourceSingleZero k e a c i t) = G t := by
  have := LinearMap.congr_fun (balanced_ext
    (F := (row k e a c).d ∘ₗ sourceInclZero k e a c i)
    (G := G ∘ₗ (zeroSourceEquiv k a c i).toLinearMap) h) ((zeroSourceEquiv k a c i).symm t)
  exact this.trans (congrArg G (AlgEquiv.apply_symm_apply _ t))

/-- To know the differential on a term at `j = 1` it is enough to know it on products. -/
theorem d_sourceSingleOne_of_mul (i : Fin (min a c + 1)) (ha : 0 < a)
    (G : StepOne k a c i →ₗ[k] (sourceComplex k e a c).carrier)
    (h : ∀ (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
      (y : SquareRing k a 1 1 ⊗[k] MvPolynomial (Fin c) k), (row k e a c).d
        (sourceIncl k e a c i (termOne ha) (Balanced.left (k := k) (middleFirst k a c i)
            (middleSecond k a c 1) x *
          Balanced.right (k := k) (middleFirst k a c i) (middleSecond k a c 1) y)) =
      G (oneSourceEquiv k a c i ha
        (Balanced.left (k := k) (middleFirst k a c i) (middleSecond k a c 1) x *
          Balanced.right (k := k) (middleFirst k a c i) (middleSecond k a c 1) y)))
    (t : StepOne k a c i) :
    (sourceComplex k e a c).d (sourceSingleOne k e a c i ha t) = G t := by
  have := LinearMap.congr_fun (balanced_ext
    (F := (row k e a c).d ∘ₗ sourceInclOne k e a c i ha)
    (G := G ∘ₗ (oneSourceEquiv k a c i ha).toLinearMap) h) ((oneSourceEquiv k a c i ha).symm t)
  exact this.trans (congrArg G (AlgEquiv.apply_symm_apply _ t))

/-! ### Positive crossings -/

/-- The differential at `j = 0` above the last term. -/
theorem d_sourceSingleZero_succ (j : Fin (min a c)) (t : StepZero k a c ((j : ℕ) + 1)) :
    (sourceComplex k true a c).d (sourceSingleZero k true a c j.succ t) =
      sourceSingleZero k true a c j.castSucc
        (zeroDown (i := (j : ℕ)) (by omega) (by omega) t) :=
  d_sourceSingleZero_of_mul j.succ (sourceSingleZero k true a c j.castSucc ∘ₗ
      zeroDown (i := (j : ℕ)) (by omega) (by omega))
    (fun x y => (d_sourceIncl_mul_fst j.succ (termZero a) x y
        (first_part_of_map j.succ (termZero a) x y (i' := j.castSucc) _
          (d_crossingSingle_succ_true j))
        (second_part_of_zero j.succ (termZero a) x y d_second_termZero_true)).trans
      ((congrArg (sourceSingleZero k true a c j.castSucc)
        (zeroDown_toStep _ _ x y)).trans (sourceSingleZero_apply j.castSucc _)).symm) t

/-- The differential at `j = 0` on the term `0`. -/
theorem d_sourceSingleZero_zero (t : StepZero k a c 0) :
    (sourceComplex k true a c).d (sourceSingleZero k true a c 0 t) = 0 :=
  d_sourceSingleZero_of_mul 0 0
    (fun x y => (d_sourceIncl_mul_fst 0 (termZero a) x y
        (first_part_of_zero 0 (termZero a) x y d_crossingSingle_zero_true)
        (second_part_of_zero 0 (termZero a) x y d_second_termZero_true))) t

/-- The differential at `j = 1` above the last term. -/
theorem d_sourceSingleOne_succ (ha : 0 < a) (j : Fin (min a c))
    (t : StepOne k a c ((j : ℕ) + 1)) :
    (sourceComplex k true a c).d (sourceSingleOne k true a c j.succ ha t) =
      sourceSingleOne k true a c j.castSucc ha
          (oneDown (i := (j : ℕ)) (by omega) (by omega) t) +
        termSign k true ((j : ℕ) + 1) • sourceSingleZero k true a c j.succ (stepVertical t) :=
  d_sourceSingleOne_of_mul j.succ ha
    (sourceSingleOne k true a c j.castSucc ha ∘ₗ oneDown (i := (j : ℕ)) (by omega) (by omega) +
      termSign k true ((j : ℕ) + 1) •
        (show StepOne k a c ((j : ℕ) + 1) →ₗ[k] (sourceComplex k true a c).carrier from
          sourceSingleZero k true a c j.succ ∘ₗ stepVertical))
    (fun x y => (d_sourceIncl_mul j.succ (termOne ha) x y
        (first_part_of_map j.succ (termOne ha) x y (i' := j.castSucc) _
          (d_crossingSingle_succ_true j))
        (second_part_of_map j.succ (termOne ha) x y (j' := termZero a) _
          (d_second_termOne_true ha))).trans
      (congrArg₂ (· + ·)
        ((congrArg (sourceSingleOne k true a c j.castSucc ha) (oneDown_toStep _ _ ha x y)).trans
          (sourceSingleOne_apply j.castSucc ha _)).symm
        (congrArg (termSign k true ((j : ℕ) + 1) • ·)
          ((congrArg (sourceSingleZero k true a c j.succ) (stepVertical_toStep ha x y)).trans
            (sourceSingleZero_apply j.succ _)).symm))) t

/-- The differential at `j = 1` on the term `0`. -/
theorem d_sourceSingleOne_zero (ha : 0 < a) (t : StepOne k a c 0) :
    (sourceComplex k true a c).d (sourceSingleOne k true a c 0 ha t) =
      sourceSingleZero k true a c 0 (stepVertical t) :=
  d_sourceSingleOne_of_mul 0 ha (sourceSingleZero k true a c 0 ∘ₗ stepVertical)
    (fun x y => (d_sourceIncl_mul_snd 0 (termOne ha) x y
        (first_part_of_zero 0 (termOne ha) x y d_crossingSingle_zero_true)
        (second_part_of_map 0 (termOne ha) x y (j' := termZero a) _
          (d_second_termOne_true ha))).trans
      (((congrArg (· • _) termSign_zero).trans (one_smul k _)).trans
        ((congrArg (sourceSingleZero k true a c 0) (stepVertical_toStep ha x y)).trans
          (sourceSingleZero_apply 0 _)).symm)) t

/-! ### Negative crossings -/

/-- The differential at `j = 1` below the last term. -/
theorem d_sourceSingleOne_castSucc (ha : 0 < a) (j : Fin (min a c)) (t : StepOne k a c (j : ℕ)) :
    (sourceComplex k false a c).d (sourceSingleOne k false a c j.castSucc ha t) =
      sourceSingleOne k false a c j.succ ha
        (oneUp (i := (j : ℕ)) (by omega) (by omega) t) :=
  d_sourceSingleOne_of_mul j.castSucc ha (sourceSingleOne k false a c j.succ ha ∘ₗ
      oneUp (i := (j : ℕ)) (by omega) (by omega))
    (fun x y => (d_sourceIncl_mul_fst j.castSucc (termOne ha) x y
        (first_part_of_map j.castSucc (termOne ha) x y (i' := j.succ) _
          (d_crossingSingle_castSucc_false j))
        (second_part_of_zero j.castSucc (termOne ha) x y (d_second_termOne_false ha))).trans
      ((congrArg (sourceSingleOne k false a c j.succ ha)
        (oneUp_toStep _ _ ha x y)).trans (sourceSingleOne_apply j.succ ha _)).symm) t

/-- The differential at `j = 1` on the last term. -/
theorem d_sourceSingleOne_last (ha : 0 < a) (t : StepOne k a c (Fin.last (min a c))) :
    (sourceComplex k false a c).d (sourceSingleOne k false a c (Fin.last _) ha t) = 0 :=
  d_sourceSingleOne_of_mul (Fin.last _) ha 0
    (fun x y => (d_sourceIncl_mul_fst (Fin.last _) (termOne ha) x y
        (first_part_of_zero (Fin.last _) (termOne ha) x y d_crossingSingle_last_false)
        (second_part_of_zero (Fin.last _) (termOne ha) x y (d_second_termOne_false ha)))) t

/-- The differential at `j = 0` below the last term. -/
theorem d_sourceSingleZero_castSucc (ha : 0 < a) (j : Fin (min a c))
    (t : StepZero k a c (j : ℕ)) :
    (sourceComplex k false a c).d (sourceSingleZero k false a c j.castSucc t) =
      sourceSingleZero k false a c j.succ (zeroUp (i := (j : ℕ)) (by omega) (by omega) t) +
        termSign k false (j : ℕ) • sourceSingleOne k false a c j.castSucc ha (stepQuot t) :=
  d_sourceSingleZero_of_mul j.castSucc
    (sourceSingleZero k false a c j.succ ∘ₗ zeroUp (i := (j : ℕ)) (by omega) (by omega) +
      termSign k false (j : ℕ) •
        (show StepZero k a c (j : ℕ) →ₗ[k] (sourceComplex k false a c).carrier from
          sourceSingleOne k false a c j.castSucc ha ∘ₗ stepQuot.toLinearMap))
    (fun x y => (d_sourceIncl_mul j.castSucc (termZero a) x y
        (first_part_of_map j.castSucc (termZero a) x y (i' := j.succ) _
          (d_crossingSingle_castSucc_false j))
        (second_part_of_map j.castSucc (termZero a) x y (j' := termOne ha) _
          (d_second_termZero_false ha))).trans
      (congrArg₂ (· + ·)
        ((congrArg (sourceSingleZero k false a c j.succ) (zeroUp_toStep _ _ x y)).trans
          (sourceSingleZero_apply j.succ _)).symm
        (congrArg (termSign k false (j : ℕ) • ·)
          ((congrArg (sourceSingleOne k false a c j.castSucc ha) (stepQuot_toStep ha x y)).trans
            (sourceSingleOne_apply j.castSucc ha _)).symm))) t

/-- The differential at `j = 0` on the last term. -/
theorem d_sourceSingleZero_last (ha : 0 < a) (t : StepZero k a c (Fin.last (min a c))) :
    (sourceComplex k false a c).d (sourceSingleZero k false a c (Fin.last _) t) =
      termSign k false (Fin.last (min a c) : ℕ) •
        sourceSingleOne k false a c (Fin.last _) ha (stepQuot t) :=
  d_sourceSingleZero_of_mul (Fin.last _)
    (termSign k false (Fin.last (min a c) : ℕ) •
      (sourceSingleOne k false a c (Fin.last _) ha ∘ₗ stepQuot.toLinearMap))
    (fun x y => (d_sourceIncl_mul_snd (Fin.last _) (termZero a) x y
        (first_part_of_zero (Fin.last _) (termZero a) x y d_crossingSingle_last_false)
        (second_part_of_map (Fin.last _) (termZero a) x y (j' := termOne ha) _
          (d_second_termZero_false ha))).trans
      (congrArg (termSign k false (Fin.last (min a c) : ℕ) • ·)
        ((congrArg (sourceSingleOne k false a c (Fin.last _) ha)
          (stepQuot_toStep ha x y)).trans (sourceSingleOne_apply (Fin.last _) ha _)).symm)) t

end Soergel.Singular
