/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.DiagonalRestriction

/-!
# The torus on the slice complex of a diagonal

The contraction of a diagonal lowers the weight of `t` and the projection to the slice commutes
with the torus. A form with values in a representation that the projection and the torus of the
middle copy fix is determined by its restriction to `b = 1`: its coefficients have no generator of
that copy and depend only on the image under `π₁₃` and the diagonal of `b`, which the torus of
that copy moves to `1`.

## Main results

* `OblomkovRozansky.diagonalContraction_invariantTorusAction`,
  `OblomkovRozansky.diagonalProjection_invariantAction`.
* `OblomkovRozansky.eq_zero_of_outerCoeff_eq_zero`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The differential of invariant forms has the weight of `t`. -/
theorem invariantCe_invariantTorusAction (s : ScaledTorus n ℓ) (x : S.InvariantForms) :
    S.invariantCe (S.invariantTorusAction s x) =
      (s.2.2 : ℂ) • S.invariantTorusAction s (S.invariantCe x) := by
  refine ScalarForms.ext ?_
  rw [map_smul, coeff_invariantCe, coeff_invariantTorusAction, coeff_invariantTorusAction,
    coeff_invariantCe]
  exact ceOn_formRep (s := ((1 : G), s)) isRationalRep_trivial Finset.univ
    (mem_cochains_of_mem_invariantCochains x.coeff_mem)

/-- The forms of a translate of an element of a free module. -/
theorem tensorToForms_tensorAction_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W) (s : ScaledTorus n ℓ)
    (x : S.InvariantForms ⊗[ℂ] W) (T : Finset (Root n ℓ)) (z : S.Point) :
    tensorToForms (Root n ℓ) S.leftInvariants W
        (OblomkovRozansky.tensorAction S.invariantAction b (s, 1) x) T z =
      (monomialWeight G T ((1 : G), s) : ℂ) • b (s, 1)
        (tensorToForms (Root n ℓ) S.leftInvariants W x T ((torusIncl G n ℓ s)⁻¹ • z)) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul ω w =>
    simp [OblomkovRozansky.tensorAction_tmul, invariantAction_one_right,
      coeff_invariantTorusAction, formsAction_apply, smul_smul]

/-- The forms of the sign of an element of a free module. -/
theorem tensorToForms_tensorAction_sign {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W) (x : S.InvariantForms ⊗[ℂ] W)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    tensorToForms (Root n ℓ) S.leftInvariants W
        (OblomkovRozansky.tensorAction S.invariantAction b (1, -1) x) T z =
      (-1 : ℂ) ^ T.card • b (1, -1) (tensorToForms (Root n ℓ) S.leftInvariants W x T z) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul ω w =>
    simp [OblomkovRozansky.tensorAction_tmul, invariantAction_neg_one, Forms.totalSign, smul_smul]

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n : ℕ} {o : Fin 2}

theorem diagonalPoint_torus (s : ScaledTorus n 3) (z : (diagonalSpace n o).Point) (k : Fin 3) :
    (diagonalPoint ((torusIncl (GL (Fin n) ℂ) n 3 s)⁻¹ • z)).g k =
      (diagonalPoint z).g k * (borelDiag (s.1 k) : GL (Fin n) ℂ) := by
  show ((torusIncl (GL (Fin n) ℂ) n 3 s)⁻¹ • diagonalPoint z).g k = _
  rw [smul_g]
  simp [torusIncl, strongIncl]

theorem diagonalTransition_torus (s : ScaledTorus n 3) (z : (diagonalSpace n o).Point)
    (i j : Fin n) :
    (diagonalTransition n o i j : (diagonalSpace n o).Point → ℂ)
        ((torusIncl (GL (Fin n) ℂ) n 3 s)⁻¹ • z) =
      (((s.1 (gluedCopy o) i)⁻¹ : ℂˣ) : ℂ) *
        (diagonalTransition n o i j : (diagonalSpace n o).Point → ℂ) z * (s.1 1 j : ℂ) := by
  show (((diagonalPoint _).g (gluedCopy o))⁻¹ * (diagonalPoint _).g 1).val i j = _
  rw [diagonalPoint_torus, diagonalPoint_torus, _root_.mul_inv_rev,
    show (borelDiag (s.1 (gluedCopy o)) : GL (Fin n) ℂ)⁻¹ *
        ((diagonalPoint z).g (gluedCopy o))⁻¹ *
        ((diagonalPoint z).g 1 * (borelDiag (s.1 1) : GL (Fin n) ℂ)) =
      (borelDiag (s.1 (gluedCopy o))⁻¹ : GL (Fin n) ℂ) *
        (((diagonalPoint z).g (gluedCopy o))⁻¹ * (diagonalPoint z).g 1) *
        (borelDiag (s.1 1) : GL (Fin n) ℂ) by simp [mul_assoc],
    Units.val_mul, Units.val_mul, coe_borelDiag, coe_borelDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl

theorem diagonalTransitionInv_torus (s : ScaledTorus n 3) (z : (diagonalSpace n o).Point)
    (i j : Fin n) :
    (diagonalTransitionInv n o i j : (diagonalSpace n o).Point → ℂ)
        ((torusIncl (GL (Fin n) ℂ) n 3 s)⁻¹ • z) =
      (((s.1 1 i)⁻¹ : ℂˣ) : ℂ) *
        (diagonalTransitionInv n o i j : (diagonalSpace n o).Point → ℂ) z *
          (s.1 (gluedCopy o) j : ℂ) := by
  show ((((diagonalPoint _).g (gluedCopy o))⁻¹ * (diagonalPoint _).g 1)⁻¹).val i j = _
  rw [diagonalPoint_torus, diagonalPoint_torus,
    show (((diagonalPoint z).g (gluedCopy o) * (borelDiag (s.1 (gluedCopy o)) : GL (Fin n) ℂ))⁻¹ *
        ((diagonalPoint z).g 1 * (borelDiag (s.1 1) : GL (Fin n) ℂ)))⁻¹ =
      (borelDiag (s.1 1)⁻¹ : GL (Fin n) ℂ) *
        (((diagonalPoint z).g (gluedCopy o))⁻¹ * (diagonalPoint z).g 1)⁻¹ *
        (borelDiag (s.1 (gluedCopy o)) : GL (Fin n) ℂ) by simp [mul_assoc],
    Units.val_mul, Units.val_mul, coe_borelDiag, coe_borelDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl

theorem eulerField_apply (i j : Fin n) (z : (diagonalSpace n o).Point) :
    (eulerField n o i j : (diagonalSpace n o).Point → ℂ) z =
      (∑ l : Fin n, (diagonalTransitionInv n o i l : (diagonalSpace n o).Point → ℂ) z *
        ((n - (l : ℕ) : ℕ) : ℂ) * (diagonalTransition n o l j : (diagonalSpace n o).Point → ℂ) z) -
        if i = j then ((n - (i : ℕ) : ℕ) : ℂ) else 0 := by
  rw [eulerField, Matrix.sub_apply, AddSubgroupClass.coe_sub, Pi.sub_apply, coe_matrixMul]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal]
    rfl
  · by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- The torus conjugates the field of the contraction. -/
theorem eulerField_torus (s : ScaledTorus n 3) (z : (diagonalSpace n o).Point) (i j : Fin n) :
    (eulerField n o i j : (diagonalSpace n o).Point → ℂ)
        ((torusIncl (GL (Fin n) ℂ) n 3 s)⁻¹ • z) =
      (((s.1 1 i)⁻¹ : ℂˣ) : ℂ) * (eulerField n o i j : (diagonalSpace n o).Point → ℂ) z *
        (s.1 1 j : ℂ) := by
  simp only [eulerField_apply, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    refine (congrArg₂ (fun p q => p * ((n - (l : ℕ) : ℕ) : ℂ) * q)
      (diagonalTransitionInv_torus s z i l) (diagonalTransition_torus s z l j)).trans ?_
    simp only [Units.val_inv_eq_inv_val]
    field_simp [(s.1 (gluedCopy o) l).ne_zero]
  · by_cases h : i = j
    · subst h
      simp only [if_pos, Units.val_inv_eq_inv_val]
      field_simp [(s.1 1 i).ne_zero]
    · simp [h]

/-- The contraction lowers the weight of `t`. -/
theorem diagonalContraction_invariantTorusAction (s : ScaledTorus n 3)
    (x : (diagonalSpace n o).InvariantForms) :
    diagonalContraction n o ((diagonalSpace n o).invariantTorusAction s x) =
      ((s.2.2⁻¹ : ℂˣ) : ℂ) •
        (diagonalSpace n o).invariantTorusAction s (diagonalContraction n o x) := by
  have hx : x ∈ Algebra.adjoin ℂ _ :=
    (ScalarForms.adjoin_eq_top (I := Root n 3) (R := (diagonalSpace n o).leftInvariants)).ge
      Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [BorelSpace.invariantTorusAction_ofFunction, diagonalContraction_ofFunction,
        diagonalContraction_ofFunction, map_zero, smul_zero]
    · rw [BorelSpace.invariantTorusAction_generator, map_smul, diagonalContraction_generator]
      obtain ⟨k, i, j, h⟩ := a
      by_cases hk : k = 1
      · subst hk
        rw [if_pos (show (⟨1, i, j, h⟩ : Root n 3).copy = 1 from rfl),
          BorelSpace.invariantTorusAction_ofFunction, ← map_smul, ← map_smul]
        refine congrArg _ (Subtype.ext (funext fun z => ?_))
        refine Eq.trans ?_ (congrArg (fun w => ((s.2.2⁻¹ : ℂˣ) : ℂ) • w)
          (eulerField_torus s z i j)).symm
        simp [rootWeight]
        ring
      · simp [hk]
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, BorelSpace.invariantTorusAction_one,
      twistedDerivation_one diagonalContraction_mul]
  | add a b _ _ ha hb => simp only [map_add, ha, hb, smul_add]
  | mul a b _ _ ha hb =>
    have hpar : ScalarForms.parity ((diagonalSpace n o).invariantTorusAction s a) =
        (diagonalSpace n o).invariantTorusAction s (ScalarForms.parity a) :=
      LinearMap.congr_fun (BorelSpace.commute_parity_invariantTorusAction s).eq a
    rw [BorelSpace.invariantTorusAction_mul, diagonalContraction_mul, diagonalContraction_mul,
      ha, hb, hpar, map_add, BorelSpace.invariantTorusAction_mul,
      BorelSpace.invariantTorusAction_mul, smul_mul_assoc, mul_smul_comm, smul_add]

/-- The contraction intertwines the actions up to the inverse of the weight of `t`. -/
theorem intertwinesUpTo_diagonalContraction :
    IntertwinesUpTo (diagonalSpace n o).invariantAction (diagonalSpace n o).invariantAction
      (degreeCharacter n 3 1)⁻¹ (diagonalContraction n o) := by
  rintro ⟨s, u⟩ x
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [BorelSpace.invariantAction_one_right, BorelSpace.invariantAction_one_right,
      diagonalContraction_invariantTorusAction, smul_smul]
    simp [degreeCharacter]
  · rw [BorelSpace.invariantAction_neg_one, BorelSpace.invariantAction_neg_one,
      diagonalContraction_invariantTorusAction, parity_diagonalContraction, map_neg, smul_smul]
    simp [degreeCharacter]

theorem invariantAction_sign (x : (diagonalSpace n o).InvariantForms) :
    (diagonalSpace n o).invariantAction (1, -1) x = ScalarForms.parity x := by
  rw [BorelSpace.invariantAction_neg_one, map_one, Module.End.one_apply]

/-- The projection to the slice commutes with the actions. -/
theorem diagonalProjection_invariantAction (p : ScaledTorus n 3 × ℤˣ)
    (x : (diagonalSpace n o).InvariantForms) :
    diagonalProjection n o ((diagonalSpace n o).invariantAction p x) =
      (diagonalSpace n o).invariantAction p (diagonalProjection n o x) := by
  obtain ⟨J, -, -, -, -, -, -, -, -, -, hall⟩ := exists_eulerInverse (n := n) (o := o)
  have hL : Commute ((diagonalSpace n o).invariantAction p)
      ((diagonalSpace n o).invariantCe * diagonalContraction n o +
        diagonalContraction n o * (diagonalSpace n o).invariantCe) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨s, u⟩ := p
    have hμ : (s.2.2 : ℂ) ≠ 0 := s.2.2.ne_zero
    have hpar : ∀ w, ScalarForms.parity
        ((diagonalSpace n o).invariantCe (diagonalContraction n o w)) =
          (diagonalSpace n o).invariantCe (diagonalContraction n o (ScalarForms.parity w)) ∧
        ScalarForms.parity (diagonalContraction n o ((diagonalSpace n o).invariantCe w)) =
          diagonalContraction n o ((diagonalSpace n o).invariantCe (ScalarForms.parity w)) :=
      fun w => by
        rw [BorelSpace.parity_invariantCe, parity_diagonalContraction,
          parity_diagonalContraction, BorelSpace.parity_invariantCe, map_neg, map_neg, neg_neg,
          neg_neg]
        exact ⟨rfl, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    all_goals
      simp only [Module.End.mul_apply, LinearMap.add_apply, map_add,
        BorelSpace.invariantAction_one_right, BorelSpace.invariantAction_neg_one, hpar,
        diagonalContraction_invariantTorusAction, BorelSpace.invariantCe_invariantTorusAction,
        map_smul, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ,
        one_smul]
  exact (LinearMap.congr_fun (hall _ hL).1.eq x).symm

/-- The projection kills the values of the contraction. -/
theorem diagonalProjection_diagonalContraction (x : (diagonalSpace n o).InvariantForms) :
    diagonalProjection n o (diagonalContraction n o x) = 0 := by
  obtain ⟨J, -, -, -, -, -, hmem, -, -, hι, -⟩ := exists_eulerInverse (n := n) (o := o)
  exact (LinearMap.congr_fun hι.eq x).symm.trans (twistedDerivation_eq_zero_of_mem_adjoin
    diagonalContraction_mul isSliceComplex_diagonal.ι_S₀ (hmem x))

/-- A fixed form has no generator of the middle copy. -/
theorem coeff_eq_zero_of_mem_adjoin {x : (diagonalSpace n o).InvariantForms}
    (hx : x ∈ Algebra.adjoin ℂ (diagonalFixed n o)) {T : Finset (Root n 3)}
    (hT : ∀ U : Finset (Root n 2), T ≠ U.map (Root.mapCopy (diagonalOuter n o).copies))
    (z : (diagonalSpace n o).Point) : x.coeff T z = 0 := by
  induction hx using Algebra.adjoin_induction generalizing T with
  | mem g hg =>
    have h0 : T ≠ ∅ := fun h => hT ∅ (by simp [h])
    rcases hg with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [BorelSpace.Morphism.coeff_invariantComap, BorelSpace.Morphism.comap,
        Forms.comap_apply_of_forall_ne _ _ hT]
      rfl
    · show (ScalarForms.ofFunction _ _ (diagonalTransition n o i i)).coeff T z = 0
      rw [ScalarForms.coeff_ofFunction, Forms.single_apply_ne h0, Pi.zero_apply]
    · show (ScalarForms.ofFunction _ _ (diagonalTransitionInv n o i i)).coeff T z = 0
      rw [ScalarForms.coeff_ofFunction, Forms.single_apply_ne h0, Pi.zero_apply]
  | algebraMap r =>
    have h0 : T ≠ ∅ := fun h => hT ∅ (by simp [h])
    simp [Algebra.algebraMap_eq_smul_one, ScalarForms.coeff_one, Forms.single_apply_ne h0]
  | add a b _ _ ha hb => simp [ha hT, hb hT]
  | mul a b _ _ ha hb =>
    rw [ScalarForms.coeff_mul, Forms.mul]
    refine Finset.sum_eq_zero fun V hV => ?_
    by_cases h1 : ∀ U : Finset (Root n 2), V ≠ U.map (Root.mapCopy (diagonalOuter n o).copies)
    · simp [ha h1]
    · by_cases h2 : ∀ U : Finset (Root n 2),
          T \ V ≠ U.map (Root.mapCopy (diagonalOuter n o).copies)
      · simp [hb h2]
      · push Not at h1 h2
        obtain ⟨U, rfl⟩ := h1
        obtain ⟨U', hU'⟩ := h2
        exact absurd (by rw [Finset.map_union, ← hU',
          Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hV)]) (hT (U ∪ U'))

/-- The coefficients of a fixed form depend on the image by `π₁₃` and on the diagonal of `b`. -/
theorem coeff_eq_of_mem_adjoin {x : (diagonalSpace n o).InvariantForms}
    (hx : x ∈ Algebra.adjoin ℂ (diagonalFixed n o)) {z z' : (diagonalSpace n o).Point}
    (ho : (diagonalOuter n o).toFun z = (diagonalOuter n o).toFun z')
    (hd : ∀ i, (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) z =
      (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) z')
    (T : Finset (Root n 3)) : x.coeff T z = x.coeff T z' := by
  induction hx using Algebra.adjoin_induction generalizing T with
  | mem g hg =>
    rcases hg with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [BorelSpace.Morphism.coeff_invariantComap, BorelSpace.Morphism.comap]
      by_cases hT : ∃ U : Finset (Root n 2), T = U.map (Root.mapCopy (diagonalOuter n o).copies)
      · obtain ⟨U, rfl⟩ := hT
        simp only [Forms.comap_apply_map, ho]
      · push Not at hT
        simp [Forms.comap_apply_of_forall_ne _ _ hT]
    · show (ScalarForms.ofFunction _ _ (diagonalTransition n o i i)).coeff T z = _
      by_cases hT : T = ∅
      · subst hT
        simpa [ScalarForms.coeff_ofFunction, Forms.single_apply_self,
          diagonalTransitionForm_apply] using hd i
      · simp [ScalarForms.coeff_ofFunction, Forms.single_apply_ne hT, diagonalTransitionForm_apply]
    · show (ScalarForms.ofFunction _ _ (diagonalTransitionInv n o i i)).coeff T z = _
      by_cases hT : T = ∅
      · subst hT
        have h : (diagonalTransitionInv n o i i : (diagonalSpace n o).Point → ℂ) z =
            (diagonalTransitionInv n o i i : (diagonalSpace n o).Point → ℂ) z' := by
          have h1 := diagonalTransition_diag_mul z i
          rw [hd i] at h1
          rw [← inv_eq_of_mul_eq_one_right h1,
            ← inv_eq_of_mul_eq_one_right (diagonalTransition_diag_mul z' i)]
        simpa [ScalarForms.coeff_ofFunction, Forms.single_apply_self,
          diagonalTransitionInvForm_apply] using h
      · simp [ScalarForms.coeff_ofFunction, Forms.single_apply_ne hT,
          diagonalTransitionInvForm_apply]
  | algebraMap r =>
    by_cases hT : T = ∅ <;>
      simp [Algebra.algebraMap_eq_smul_one, ScalarForms.coeff_one, Forms.single_apply_self,
        Forms.single_apply_ne, hT]
  | add a b _ _ ha hb => simp [ha T, hb T]
  | mul a b _ _ ha hb =>
    rw [ScalarForms.coeff_mul, Forms.mul]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [ha V, hb]

/-- The forms of the coefficients along the outer copies. -/
theorem tensorToForms_outerCoeff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (x : (diagonalSpace n o).InvariantForms ⊗[ℂ] W) (U : Finset (Root n 2))
    (w : (configurationSpace n 2).Point) :
    tensorToForms (Root n 2) (configurationSpace n 2).leftInvariants W
        ((outerCoeff n o).toLinearMap.rTensor W x) U w =
      tensorToForms (Root n 3) (diagonalSpace n o).leftInvariants W x
        (U.map (Root.mapCopy (diagonalOuter n o).copies)) (unitPoint o w) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul r v => simp [coeff_outerCoeff]

theorem restrictHom_torusIncl_copyTorusHom (c : Fin n → ℂˣ) :
    restrictHom (GL (Fin n) ℂ) n (diagonalOuter n o).copies
      (torusIncl (GL (Fin n) ℂ) n 3 (copyTorusHom n (1 : Fin 3) c))⁻¹ = 1 := by
  refine Prod.ext (by simp [torusIncl, strongIncl]) (Prod.ext (funext fun k => ?_)
    (by simp [torusIncl, strongIncl, copyTorusHom]))
  show (borelDiag (((copyTorusHom n (1 : Fin 3) c).1) ((1 : Fin 3).succAbove k)))⁻¹ = 1
  simp [copyTorusHom, Fin.succAbove_ne]

/-- **Injectivity on the invariants.** An element of the free module fixed by the projection and
by the torus of the middle copy is zero when its restriction to `b = 1` is. -/
theorem eq_zero_of_outerCoeff_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : ScaledTorus n 3 × ℤˣ →* Module.End ℂ W)
    {x : (diagonalSpace n o).InvariantForms ⊗[ℂ] W}
    (hπ : (diagonalProjection n o).toLinearMap.rTensor W x = x)
    (hfix : ∀ c, tensorAction (diagonalSpace n o).invariantAction b
      (copyTorusHom n (1 : Fin 3) c, 1) x = x)
    (h0 : (outerCoeff n o).toLinearMap.rTensor W x = 0) : x = 0 := by
  obtain ⟨J, -, -, -, -, -, hmem, -⟩ := exists_eulerInverse (n := n) (o := o)
  have hzero : ∀ T, (∀ U : Finset (Root n 2),
      T ≠ U.map (Root.mapCopy (diagonalOuter n o).copies)) → ∀ z,
      tensorToForms (Root n 3) (diagonalSpace n o).leftInvariants W x T z = 0 := fun T hT z => by
    rw [← hπ]
    generalize x = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r v =>
      rw [LinearMap.rTensor_tmul, tensorToForms_tmul, coeff_eq_zero_of_mem_adjoin (hmem r) hT,
        zero_smul]
    | add u v hu hv => simp [hu, hv]
  refine tensorToForms_injective (funext fun T => funext fun z => ?_)
  rw [map_zero, Pi.zero_apply, Pi.zero_apply]
  by_cases hT : ∀ U : Finset (Root n 2), T ≠ U.map (Root.mapCopy (diagonalOuter n o).copies)
  · exact hzero T hT z
  push Not at hT
  obtain ⟨U, rfl⟩ := hT
  let c : Fin n → ℂˣ := fun i =>
    ⟨(diagonalTransitionInv n o i i : (diagonalSpace n o).Point → ℂ) z,
      (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) z,
      by rw [mul_comm]; exact diagonalTransition_diag_mul z i, diagonalTransition_diag_mul z i⟩
  set z' := (torusIncl (GL (Fin n) ℂ) n 3 (copyTorusHom n (1 : Fin 3) c))⁻¹ • z with hz'
  have hd : ∀ i, (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) z' = 1 := fun i => by
    rw [hz', diagonalTransition_torus]
    simpa [copyTorusHom, gluedCopy_ne, c] using diagonalTransition_diag_mul z i
  have ho : (diagonalOuter n o).toFun z' = (diagonalOuter n o).toFun z := by
    rw [hz', (diagonalOuter n o).map_smul, restrictHom_torusIncl_copyTorusHom, one_smul]
  have hval : tensorToForms (Root n 3) (diagonalSpace n o).leftInvariants W x
      (U.map (Root.mapCopy (diagonalOuter n o).copies)) z' = 0 := by
    have h := congrFun (congrFun (congrArg (tensorToForms (Root n 2)
      (configurationSpace n 2).leftInvariants W) h0) U) ((diagonalOuter n o).toFun z)
    rw [tensorToForms_outerCoeff, map_zero, Pi.zero_apply, Pi.zero_apply] at h
    refine Eq.trans ?_ h
    have hd' : ∀ i, (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) z' =
        (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ)
          (unitPoint o ((diagonalOuter n o).toFun z)) := fun i => by
      rw [hd]
      show (1 : ℂ) = ((diagonalTransitionElement (unitPoint o ((diagonalOuter n o).toFun z)) :
        borelSubgroup n) : GL (Fin n) ℂ).val i i
      simp [diagonalTransitionElement_unitPoint]
    rw [← hπ]
    generalize x = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r v =>
      rw [LinearMap.rTensor_tmul, tensorToForms_tmul, tensorToForms_tmul]
      exact congrArg (· • v) (coeff_eq_of_mem_adjoin (hmem r)
        (z' := unitPoint o ((diagonalOuter n o).toFun z))
        (by rw [ho, diagonalOuter_unitPoint]) hd' _)
    | add u v hu hv => simp [hu, hv]
  rw [← hfix c, BorelSpace.tensorToForms_tensorAction_one, hval, map_zero, smul_zero]

end OblomkovRozansky
