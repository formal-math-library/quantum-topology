import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Traces
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Mathlib.RingTheory.AdjoinRoot

/-!
# The character ring of the pretzel knot groups `(-2, 3, 2n + 1)`

For every integer `n` the universal character ring of `⟨a, w | wⁿE = Fwⁿ⟩` is
`ℂ[x, y, z] ⧸ relationIdeal n`, nilpotents included, the variables going to the traces at `a`,
`w` and `aw`.

The free group on `a` and `w` has a representation over `ℂ[x, y, z][c] ⧸ (c² - zc + 1)` with
these three traces, so every trace of a word is a polynomial in `x`, `y`, `z`. The image of a word
is a combination of `1`, `a`, `w`, `aw`, and against these four the difference of the two sides of
the relation has its traces in the ideal; so modulo the ideal the trace of a word depends only on
its class in the group, and obeys the relations of the skein algebra, which is the character ring.

## Main results

* `Canon.PretzelTwoThree.quotientEquivCharacterRing`
-/

noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace Canon.PretzelTwoThree

open CharacterVariety

/-- The monic quadratic `c² - zc + 1` over `ℂ[x, y, z]`. -/
private def eigenvalueEquation : Polynomial (MvPolynomial (Fin 3) ℂ) :=
  Polynomial.X ^ 2 + Polynomial.C (-X 2) * Polynomial.X + Polynomial.C 1

/-- The extension of `ℂ[x, y, z]` by an eigenvalue of `aw`. -/
private abbrev EigenvalueRing : Type := AdjoinRoot eigenvalueEquation

private theorem injective_of : Function.Injective (AdjoinRoot.of eigenvalueEquation) :=
  AdjoinRoot.of.injective_of_degree_ne_zero fun h => by
    have := congrArg (Polynomial.coeff · 2) (Polynomial.eq_C_of_degree_eq_zero h)
    simp [eigenvalueEquation, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at this

private theorem root_mul_sub :
    AdjoinRoot.root eigenvalueEquation *
      (AdjoinRoot.of eigenvalueEquation (X 2) - AdjoinRoot.root eigenvalueEquation) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of eigenvalueEquation)
      (AdjoinRoot.root eigenvalueEquation)
      (Polynomial.X ^ 2 + Polynomial.C (-X 2) * Polynomial.X + Polynomial.C 1) = 0 :=
    AdjoinRoot.eval₂_root eigenvalueEquation
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_neg, Polynomial.eval₂_one, map_neg, map_one] at h
  linear_combination -h

/-- The matrix at `a` of the free representation. -/
private def freeA : SL(2, EigenvalueRing) :=
  ⟨!![AdjoinRoot.of eigenvalueEquation (X 0), -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The matrix at `w` of the free representation. -/
private def freeW : SL(2, EigenvalueRing) :=
  ⟨!![0, AdjoinRoot.root eigenvalueEquation;
      AdjoinRoot.root eigenvalueEquation - AdjoinRoot.of eigenvalueEquation (X 2),
      AdjoinRoot.of eigenvalueEquation (X 1)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination root_mul_sub⟩

/-- The free representation with traces `x`, `y`, `z` at `a`, `w`, `aw`. -/
private def freeRep : FreeGroup (Fin 2) →* SL(2, EigenvalueRing) :=
  FreeGroup.lift ![freeA, freeW]

private theorem trace_freeA : freeA.1.trace = AdjoinRoot.of eigenvalueEquation (X 0) := by
  simp [freeA, Matrix.trace_fin_two]

private theorem trace_freeW : freeW.1.trace = AdjoinRoot.of eigenvalueEquation (X 1) := by
  simp [freeW, Matrix.trace_fin_two]

private theorem trace_freeAW :
    (freeA * freeW).1.trace = AdjoinRoot.of eigenvalueEquation (X 2) := by
  rw [SpecialLinearGroup.coe_mul]
  simp [freeA, freeW, Matrix.trace_fin_two]

private theorem closure_generators :
    Subgroup.closure ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) = ⊤ := by
  rw [← FreeGroup.closure_range_of]
  congr 1
  ext u
  simp [Fin.exists_fin_two, eq_comm]

private theorem exists_trace_eq (u : FreeGroup (Fin 2)) :
    ∃ p, AdjoinRoot.of eigenvalueEquation p = (freeRep u).1.trace := by
  have := trace_mem_of_two_generators closure_generators freeRep
    (T := (AdjoinRoot.of eigenvalueEquation).range) ⟨X 0, by simp [freeRep, trace_freeA]⟩
    ⟨X 1, by simp [freeRep, trace_freeW]⟩ ⟨X 2, by
      rw [map_mul]; simp only [freeRep, FreeGroup.lift_apply_of]
      exact trace_freeAW.symm⟩ u
  exact this

/-- The trace of a word modulo the two equations. -/
private def wordTrace (n : ℤ) (u : FreeGroup (Fin 2)) :
    MvPolynomial (Fin 3) ℂ ⧸ relationIdeal n :=
  Ideal.Quotient.mk _ (exists_trace_eq u).choose

private theorem wordTrace_eq {n : ℤ} {u : FreeGroup (Fin 2)} {p : MvPolynomial (Fin 3) ℂ}
    (h : AdjoinRoot.of eigenvalueEquation p = (freeRep u).1.trace) :
    wordTrace n u = Ideal.Quotient.mk _ p := by
  rw [wordTrace, injective_of ((exists_trace_eq u).choose_spec.trans h.symm)]

private theorem surfacePoly_mem (n : ℤ) :
    surfacePoly (X 0) (X 1) (X 2) ∈ relationIdeal n :=
  Ideal.subset_span (Set.mem_insert _ _)

private theorem relationPoly_mem (n : ℤ) :
    relationPoly n (X 0) (X 1) (X 2) ∈ relationIdeal n :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- Against every word the two sides of the relation have the same trace modulo the equations. -/
private theorem exists_mem_trace_relation_eq (n : ℤ) (u : FreeGroup (Fin 2)) :
    ∃ p ∈ relationIdeal n, AdjoinRoot.of eigenvalueEquation p =
      (freeW ^ n * wordE freeA freeW * freeRep u).1.trace -
        (wordF freeA freeW * freeW ^ n * freeRep u).1.trace := by
  set ι := AdjoinRoot.of eigenvalueEquation
  set U := (freeW ^ n * wordE freeA freeW).1
  set V := (wordF freeA freeW * freeW ^ n).1
  suffices ∀ M ∈ Submodule.span ι.range (Set.range fun s : Finset (Fin 2) =>
      (freeRep ((s.sort (· ≤ ·)).map FreeGroup.of).prod).1),
      ∃ p ∈ relationIdeal n, ι p = (U * M).trace - (V * M).trace by
    exact this _ (coe_mem_span_sortedProd (FreeGroup.closure_range_of _) freeRep (fun s _ =>
      exists_trace_eq _) u)
  intro M hM
  have hS : ∀ k : ℤ, (Polynomial.Chebyshev.S EigenvalueRing k).eval (ι (X 1)) =
      ι ((Polynomial.Chebyshev.S _ k).eval (X 1)) := fun k => (map_eval_S ι k _).symm
  have hP : surfacePoly (ι (X 0)) (ι (X 1)) (ι (X 2)) = ι (surfacePoly (X 0) (X 1) (X 2)) :=
    (map_surfacePoly ι _ _ _).symm
  have hQ : relationPoly n (ι (X 0)) (ι (X 1)) (ι (X 2)) = ι (relationPoly n (X 0) (X 1) (X 2)) :=
    (map_relationPoly ι n _ _ _).symm
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨s, rfl⟩ := hM
    have hcases : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = insert 1 {0} := by decide
    simp only [U, V, ← SpecialLinearGroup.coe_mul]
    rcases hcases s with rfl | rfl | rfl | rfl
    · simp only [Finset.sort_empty, List.map_nil, List.prod_nil, map_one, mul_one]
      rw [trace_relation, trace_freeA, trace_freeW, trace_freeAW, hP, hS, hS, ← map_add,
        ← map_neg, ← map_mul]
      exact ⟨_, Ideal.mul_mem_right _ _ (neg_mem (surfacePoly_mem n)), rfl⟩
    · simp only [Finset.sort_singleton, List.map_cons, List.map_nil, List.prod_singleton, freeRep,
        FreeGroup.lift_apply_of, Matrix.cons_val_zero]
      rw [trace_relation_mul_a, trace_freeA, trace_freeW, trace_freeAW, hQ]
      exact ⟨_, relationPoly_mem n, rfl⟩
    · simp only [Finset.sort_singleton, List.map_cons, List.map_nil, List.prod_singleton, freeRep,
        FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [trace_relation_mul_w, trace_freeA, trace_freeW, trace_freeAW, hP, hS, hS, ← map_add,
        ← map_neg, ← map_mul]
      exact ⟨_, Ideal.mul_mem_right _ _ (neg_mem (surfacePoly_mem n)), rfl⟩
    · rw [sort_insert_of_forall_lt (by simp)]
      simp only [Finset.sort_singleton, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.cons_append, List.nil_append, map_mul, freeRep,
        FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [trace_relation_mul_aw, trace_freeA, trace_freeW, trace_freeAW, hP, hQ, hS, hS]
      refine ⟨(X 1 - 1) * relationPoly n (X 0) (X 1) (X 2) + surfacePoly (X 0) (X 1) (X 2) *
          ((X 0 * X 1 - X 2) * (Polynomial.Chebyshev.S _ (n - 2)).eval (X 1) -
            X 0 * (Polynomial.Chebyshev.S _ (n - 1)).eval (X 1)),
        add_mem (Ideal.mul_mem_left _ _ (relationPoly_mem n))
          (Ideal.mul_mem_right _ _ (surfacePoly_mem n)), ?_⟩
      simp only [map_add, map_sub, map_mul, map_one, ι]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add M M' _ _ hM hM' =>
    obtain ⟨p, hp, hpe⟩ := hM
    obtain ⟨q, hq, hqe⟩ := hM'
    exact ⟨p + q, add_mem hp hq, by simp [mul_add, hpe, hqe]; ring⟩
  | smul c M _ hM =>
    obtain ⟨p, hp, hpe⟩ := hM
    obtain ⟨c, b, rfl⟩ := c
    refine ⟨b * p, Ideal.mul_mem_left _ _ hp, ?_⟩
    simp [Subring.smul_def, hpe]
    ring

/-- A word of the normal closure of the relator does not change a trace modulo the equations. -/
private theorem wordTrace_mul {n : ℤ} {r : FreeGroup (Fin 2)}
    (hr : r ∈ Subgroup.normalClosure {relator n}) (h : FreeGroup (Fin 2)) :
    wordTrace n (r * h) = wordTrace n h := by
  have hcomm : ∀ u v, wordTrace n (u * v) = wordTrace n (v * u) := fun u v =>
    wordTrace_eq ((exists_trace_eq (v * u)).choose_spec.trans (by
      rw [map_mul, map_mul, trace_mul_comm']))
  let N : Subgroup (FreeGroup (Fin 2)) :=
    { carrier := {r | ∀ h, wordTrace n (r * h) = wordTrace n h}
      one_mem' := fun h => by rw [one_mul]
      mul_mem' := fun {r s} hr hs h => by rw [mul_assoc, hr, hs]
      inv_mem' := fun {r} hr h => by rw [← hr (r⁻¹ * h), mul_inv_cancel_left] }
  have : N.Normal := ⟨fun r hr k h => by
    rw [mul_assoc, mul_assoc, hcomm, mul_assoc, mul_assoc, hr, hcomm]
    simp only [mul_assoc, mul_inv_cancel, mul_one]⟩
  refine (Subgroup.normalClosure_le_normal (N := N) (Set.singleton_subset_iff.2 fun h => ?_)) hr h
  obtain ⟨p, hp, hpe⟩ := exists_mem_trace_relation_eq n
    ((FreeGroup.of 1 ^ n) ⁻¹ * (wordF (FreeGroup.of 0) (FreeGroup.of 1))⁻¹ * h)
  have he : wordTrace n (relator n * h) = Ideal.Quotient.mk _ (p + (exists_trace_eq h).choose) := by
    refine wordTrace_eq ?_
    rw [map_add, hpe, (exists_trace_eq h).choose_spec, relator]
    simp only [map_mul, map_inv, map_zpow, map_wordE, map_wordF, freeRep, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    group
  rw [he, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_add, wordTrace]

/-- The class of a word in the group. -/
private def wordClass (n : ℤ) : FreeGroup (Fin 2) →* Group n :=
  PresentedGroup.mk {relator n}

private theorem wordClass_surjective (n : ℤ) : Function.Surjective (wordClass n) :=
  PresentedGroup.mk_surjective _

/-- The trace function of the group modulo the equations. -/
private def groupTrace (n : ℤ) (g : Group n) : MvPolynomial (Fin 3) ℂ ⧸ relationIdeal n :=
  wordTrace n (Function.surjInv (wordClass_surjective n) g)

private theorem groupTrace_wordClass (n : ℤ) (u : FreeGroup (Fin 2)) :
    groupTrace n (wordClass n u) = wordTrace n u := by
  set v := Function.surjInv (wordClass_surjective n) (wordClass n u)
  have hv : wordClass n v = wordClass n u := Function.surjInv_eq _ _
  have hmem : v * u⁻¹ ∈ Subgroup.normalClosure {relator n} :=
    PresentedGroup.mk_eq_one_iff.1 (show wordClass n (v * u⁻¹) = 1 by
      rw [map_mul, hv, map_inv, mul_inv_cancel])
  show wordTrace n v = _
  rw [← wordTrace_mul hmem u, inv_mul_cancel_right]

private theorem groupTrace_one (n : ℤ) : groupTrace n 1 = 2 := by
  rw [← map_one (wordClass n), groupTrace_wordClass, wordTrace_eq (p := 2) (by simp [map_ofNat])]
  exact map_ofNat _ 2

private theorem groupTrace_mul (n : ℤ) (g h : Group n) :
    groupTrace n g * groupTrace n h = groupTrace n (g * h) + groupTrace n (g * h⁻¹) := by
  obtain ⟨u, rfl⟩ := wordClass_surjective n g
  obtain ⟨v, rfl⟩ := wordClass_surjective n h
  rw [← map_inv, ← map_mul, ← map_mul]
  simp only [groupTrace_wordClass]
  rw [wordTrace_eq (exists_trace_eq u).choose_spec, wordTrace_eq (exists_trace_eq v).choose_spec,
    wordTrace_eq (exists_trace_eq (u * v)).choose_spec, ← map_mul, eq_comm, ← eq_sub_iff_add_eq',
    ← map_sub]
  refine wordTrace_eq ?_
  rw [map_sub, map_mul]
  rw [(exists_trace_eq u).choose_spec, (exists_trace_eq v).choose_spec,
    (exists_trace_eq (u * v)).choose_spec, map_mul freeRep, map_mul freeRep, map_inv, trace_mul_inv]

/-- The trace function of the group as a homomorphism on its skein algebra. -/
private def skeinTrace (n : ℤ) :
    GroupSkeinAlgebra ℂ (Group n) →ₐ[ℂ] MvPolynomial (Fin 3) ℂ ⧸ relationIdeal n :=
  Ideal.Quotient.liftₐ _ (aeval (groupTrace n)) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (aeval (groupTrace n)))).2 ?_ ha
    rintro _ (rfl | ⟨⟨g, h⟩, rfl⟩)
    · simp [RingHom.mem_ker, groupTrace_one]
    · simp [RingHom.mem_ker, groupTrace_mul]

private theorem skeinTrace_gen (n : ℤ) (g : Group n) :
    skeinTrace n (GroupSkeinAlgebra.gen ℂ g) = groupTrace n g :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ g)

/-- The traces of the universal representation at `a`, `w` and `aw`. -/
private def coordinates (n : ℤ) : Fin 3 → characterRing (Group n) :=
  ![traceElement _ (Group.a n), traceElement _ (Group.w n),
    traceElement _ (Group.a n * Group.w n)]

private theorem coe_coordinates (n : ℤ) :
    let ρ := universalRepresentation (Group n)
    (coordinates n 0).1 = (ρ (Group.a n)).1.trace ∧ (coordinates n 1).1 = (ρ (Group.w n)).1.trace ∧
      (coordinates n 2).1 = (ρ (Group.a n) * ρ (Group.w n)).1.trace := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← map_mul]
  rfl

private theorem relationIdeal_le_ker (n : ℤ) :
    relationIdeal n ≤ RingHom.ker (aeval (coordinates n)) := by
  obtain ⟨ha, hw, haw⟩ := coe_coordinates n
  set ρ := universalRepresentation (Group n)
  have hrel : ρ (Group.w n) ^ n * wordE (ρ (Group.a n)) (ρ (Group.w n)) =
      wordF (ρ (Group.a n)) (ρ (Group.w n)) * ρ (Group.w n) ^ n := (Group.relation n).map ρ
  let f : MvPolynomial (Fin 3) ℂ →+* representationRing (Group n) :=
    ((characterRing (Group n)).val.comp (aeval (coordinates n))).toRingHom
  have hf : ∀ i, f (X i) = (coordinates n i).1 := fun i =>
    congrArg Subtype.val (aeval_X (coordinates n) i)
  suffices ∀ p ∈ ({surfacePoly (X 0) (X 1) (X 2), relationPoly n (X 0) (X 1) (X 2)} :
      Set (MvPolynomial (Fin 3) ℂ)), f p = 0 from
    Ideal.span_le.2 fun p hp => RingHom.mem_ker.2 (Subtype.ext (this p hp))
  rintro _ (rfl | rfl)
  · rw [map_surfacePoly, hf, hf, hf, ha, hw, haw, ← trace_wordE_sub, sub_eq_zero,
      eq_inv_mul_of_mul_eq hrel, ← mul_assoc, trace_inv_mul_mul]
  · rw [map_relationPoly, hf, hf, hf, ha, hw, haw, ← trace_relation_mul_a, hrel, sub_self]

private theorem skeinTrace_coordinates (n : ℤ) (i : Fin 3) :
    skeinTrace n ((GroupSkein.equivCharacterRing (Group n)).symm (coordinates n i)) =
      Ideal.Quotient.mk _ (X i) := by
  have hgen : ∀ u p, AdjoinRoot.of eigenvalueEquation p = (freeRep u).1.trace →
      skeinTrace n ((GroupSkein.equivCharacterRing (Group n)).symm
        (traceElement _ (wordClass n u))) = Ideal.Quotient.mk _ p := fun u p hp => by
    rw [← GroupSkein.equivCharacterRing_gen, AlgEquiv.symm_apply_apply, skeinTrace_gen,
      groupTrace_wordClass, wordTrace_eq hp]
  have ha : coordinates n 0 = traceElement _ (wordClass n (.of 0)) := rfl
  have hw : coordinates n 1 = traceElement _ (wordClass n (.of 1)) := rfl
  have haw : coordinates n 2 = traceElement _ (wordClass n (.of 0 * .of 1)) := by
    rw [map_mul]; rfl
  fin_cases i
  · simp only [Fin.zero_eta, ha]
    exact hgen _ _ (by simp [freeRep, trace_freeA])
  · simp only [Fin.mk_one, hw]
    exact hgen _ _ (by simp [freeRep, trace_freeW])
  · simp only [Fin.reduceFinMk, haw]
    exact hgen _ _ (by
      rw [map_mul]; simp only [freeRep, FreeGroup.lift_apply_of]; exact trace_freeAW.symm)

/-- The homomorphism from the quotient to the character ring. -/
private def toCharacters (n : ℤ) :
    (MvPolynomial (Fin 3) ℂ ⧸ relationIdeal n) →ₐ[ℂ] characterRing (Group n) :=
  Ideal.Quotient.liftₐ _ (aeval (coordinates n)) fun _ ha => relationIdeal_le_ker n ha

private theorem toCharacters_X (n : ℤ) (i : Fin 3) :
    toCharacters n (Ideal.Quotient.mk _ (X i)) = coordinates n i :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ i)

private theorem toCharacters_bijective (n : ℤ) : Function.Bijective (toCharacters n) := by
  let back := (skeinTrace n).comp
    (GroupSkein.equivCharacterRing (Group n)).symm.toAlgHom
  have hleft : back.comp (toCharacters n) = AlgHom.id ℂ _ :=
    Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => by
      show skeinTrace n ((GroupSkein.equivCharacterRing (Group n)).symm
        (toCharacters n (Ideal.Quotient.mk _ (X i)))) = Ideal.Quotient.mk _ (X i)
      rw [toCharacters_X, skeinTrace_coordinates])
  refine ⟨(fun p q h => ?_), AlgHom.range_eq_top _ |>.1 (top_le_iff.1 ?_)⟩
  · have := congrArg back h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hleft] at this
  · rw [← adjoin_range_traceElement, Algebra.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    have hclosure : Subgroup.closure ({Group.a n, Group.w n} : Set (Group n)) = ⊤ := by
      refine eq_top_iff.2 ((PresentedGroup.closure_range_of {relator n}).ge.trans
        (Subgroup.closure_mono ?_))
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    obtain ⟨ha, hw, haw⟩ := coe_coordinates n
    let T := ((characterRing (Group n)).val.comp (toCharacters n)).toRingHom.range
    have hT : ∀ i, (coordinates n i).1 ∈ T := fun i =>
      ⟨Ideal.Quotient.mk _ (X i), congrArg Subtype.val (toCharacters_X n i)⟩
    obtain ⟨p, hp⟩ := trace_mem_of_two_generators hclosure (universalRepresentation (Group n))
      (T := T) (ha ▸ hT 0) (hw ▸ hT 1) (by rw [map_mul, ← haw]; exact hT 2) g
    exact ⟨p, Subtype.ext hp⟩

/-- The character ring of `⟨a, w | wⁿE = Fwⁿ⟩` is `ℂ[x, y, z]` modulo the two trace equations,
the variables going to the traces at `a`, `w` and `aw`. -/
def quotientEquivCharacterRing (n : ℤ) :
    (MvPolynomial (Fin 3) ℂ ⧸ relationIdeal n) ≃ₐ[ℂ] characterRing (Group n) :=
  AlgEquiv.ofBijective (toCharacters n) (toCharacters_bijective n)

theorem quotientEquivCharacterRing_X (n : ℤ) (i : Fin 3) :
    quotientEquivCharacterRing n (Ideal.Quotient.mk _ (X i)) =
      ![traceElement _ (Group.a n), traceElement _ (Group.w n),
        traceElement _ (Group.a n * Group.w n)] i :=
  toCharacters_X n i

end Canon.PretzelTwoThree

end
