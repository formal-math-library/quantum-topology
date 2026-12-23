/-
The operators of the bracket on labellings of positions and the official operators on tensor powers.
-/
import Canon.Lemmas.Links3.TemperleyLieb.BracketRepresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Bridge

/-!
# The cup-cap operators of the bracket

The proofs about the bracket of a closed braid use matrices whose rows and columns are numbered by
labellings of `n` positions with the labels `true` and `false`. They are the matrices of official
operators on the `n`-th tensor power of a free module with the basis `v₀`, `v₁`, where `true` stands
for `v₀`. Only the matrix of a braid word in the vertex model has the labels the other way round.

## Main definitions

* `CupCap.labelMatrix`: the matrix of an operator in terms of labellings.

## Main results

* `CupCap.cupVector_eq`: the cup is a multiple of the official dual tensor, and of the form.
* `CupCap.cupCap_eq`: the operator of the first two positions is minus the matrix of a diagram.
* `CupCap.cupCapAlgebra_eq`: the algebra of these operators is the image of the Temperley–Lieb
  algebra.
* `CupCap.crossing_eq`, `CupCap.levelProd_eq`, `CupCap.bracketMatrix_eq`: crossings and words.
-/

noncomputable section

open Canon.LoopOperator Export Published3.TemperleyLieb

namespace Published3.Links.CupCap

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}

/-- The label `true` stands for the basis vector `v₀`, and `false` for `v₁`. -/
def vectorLabel : Fin 2 ≃ Bool := Fin.revPerm.trans finTwoEquiv

/-- The labels of the basis vectors. -/
theorem vectorLabel_values : vectorLabel 0 = true ∧ vectorLabel 1 = false ∧
    vectorLabel.symm true = 0 ∧ vectorLabel.symm false = 1 := by
  decide

/-- The matrix of an operator on the `n`-th tensor power. Its rows and columns are numbered by
labellings, where the label `e i` stands for the basis vector `v_i`. -/
def labelMatrix (R : Type*) [CommRing R] (e : Fin 2 ≃ Bool) (n : ℕ) :
    Module.End R ((Fin n → Fin 2) → R) ≃ₐ[R] Matrix (Fin n → Bool) (Fin n → Bool) R :=
  LinearMap.toMatrixAlgEquiv'.trans
    (Matrix.reindexAlgEquiv R R (Equiv.arrowCongr (Equiv.refl (Fin n)) e))

/-- The entries of the matrix of an operator. -/
theorem labelMatrix_apply (e : Fin 2 ≃ Bool) (T : Module.End R ((Fin n → Fin 2) → R))
    (s t : Fin n → Bool) :
    labelMatrix R e n T s t = T (Pi.single (e.symm ∘ t) 1) (e.symm ∘ s) :=
  LinearMap.toMatrix'_apply ..

/-- The entries of the cup after the cap. -/
theorem labelMatrix_cupCapOp (e : Fin 2 ≃ Bool) (ζ : Rˣ) {a b : Fin n} (h : a ≠ b)
    (s t : Fin n → Bool) : labelMatrix R e n (cupCapOp ζ a b) s t =
      if ∀ r, r ≠ a → r ≠ b → s r = t r then
        cupWeight ζ (e.symm (s a)) (e.symm (s b)) *
          (if t a = e 0 ∧ t b = e 1 then 1 else if t a = e 1 ∧ t b = e 0 then -((ζ⁻¹ : Rˣ) : R)
            else 0)
      else 0 := by
  have key (x y : Fin 2) : (Pi.single (e.symm ∘ t) 1 : (Fin n → Fin 2) → R)
      (setLetters (e.symm ∘ s) a b x y) =
      if (t a = e x ∧ t b = e y) ∧ ∀ r, r ≠ a → r ≠ b → s r = t r then 1 else 0 := by
    rw [Pi.single_apply]
    refine if_congr ⟨fun q => ⟨⟨?_, ?_⟩, fun r ha hb => ?_⟩, fun q => funext fun r => ?_⟩ rfl rfl
    · have := congrFun q a
      rw [setLetters_left h] at this
      exact e.symm_apply_eq.1 this.symm
    · have := congrFun q b
      rw [setLetters_right] at this
      exact e.symm_apply_eq.1 this.symm
    · have := congrFun q r
      rw [setLetters_of_ne ha hb] at this
      exact e.symm.injective this
    · by_cases ha : r = a
      · rw [ha, setLetters_left h, Function.comp_apply, q.1.1, e.symm_apply_apply]
      · by_cases hb : r = b
        · rw [hb, setLetters_right, Function.comp_apply, q.1.2, e.symm_apply_apply]
        · rw [setLetters_of_ne ha hb, Function.comp_apply, Function.comp_apply, q.2 r ha hb]
  rw [labelMatrix_apply, cupCapOp_apply, key, key]
  by_cases hr : ∀ r, r ≠ a → r ≠ b → s r = t r
  · have : ¬ (t a = e 0 ∧ t b = e 1 ∧ t a = e 1 ∧ t b = e 0) := fun q =>
      absurd (e.injective (q.1.symm.trans q.2.2.1)) (by decide)
    simp only [Function.comp_apply]
    split_ifs <;> simp_all
  · simp [hr]

/-- The value of the bracket representation on a letter of a word. -/
theorem bracketRep_letter (i : Fin (n - 1)) (o : Bool) :
    bracketRep A n (cond o (BraidGroup.sigma i) (BraidGroup.sigma i)⁻¹) =
      ((if o then A else A⁻¹ : Rˣ) : R) • 1 +
        ((if o then A⁻¹ else A : Rˣ) : R) • cupCapOp (A ^ 2) (leftPos i) (rightPos i) := by
  cases o
  exacts [bracketRep_sigma_inv A i, bracketRep_sigma A i]

/-- The entries of the value of a letter. -/
theorem labelMatrix_letter (e : Fin 2 ≃ Bool) (i : Fin (n - 1)) (o : Bool) (s t : Fin n → Bool) :
    labelMatrix R e n (bracketRep A n (cond o (BraidGroup.sigma i) (BraidGroup.sigma i)⁻¹)) s t =
      if ∀ r, r ≠ leftPos i → r ≠ rightPos i → s r = t r then
        (if s (leftPos i) = t (leftPos i) ∧ s (rightPos i) = t (rightPos i) then
          ((if o then A else A⁻¹ : Rˣ) : R) else 0) + ((if o then A⁻¹ else A : Rˣ) : R) *
        (cupWeight (A ^ 2) (e.symm (s (leftPos i))) (e.symm (s (rightPos i))) *
          (if t (leftPos i) = e 0 ∧ t (rightPos i) = e 1 then 1
            else if t (leftPos i) = e 1 ∧ t (rightPos i) = e 0 then -(((A ^ 2)⁻¹ : Rˣ) : R) else 0))
      else 0 := by
  have h : leftPos i ≠ rightPos i := by simp [leftPos, rightPos]
  have hst : s = t ↔ (∀ r, r ≠ leftPos i → r ≠ rightPos i → s r = t r) ∧
      s (leftPos i) = t (leftPos i) ∧ s (rightPos i) = t (rightPos i) :=
    ⟨fun q => by simp [q], fun q => funext fun r => by
      by_cases ha : r = leftPos i
      · exact ha ▸ q.2.1
      · by_cases hb : r = rightPos i
        · exact hb ▸ q.2.2
        · exact q.1 r ha hb⟩
  rw [bracketRep_letter, map_add, map_smul, map_smul, map_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, labelMatrix_cupCapOp e _ h, Matrix.one_apply]
  simp only [hst]
  by_cases hr : ∀ r, r ≠ leftPos i → r ≠ rightPos i → s r = t r
  · simp only [eq_true hr, true_and, if_true, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · simp [eq_false hr]

/-- The crossing of two neighbouring positions is the official value of a generator. -/
theorem crossingAt_eq (i : Fin (n - 1)) (o : Bool) : crossingAt A n i o =
    labelMatrix R vectorLabel n
      (bracketRep A n (cond o (BraidGroup.sigma i) (BraidGroup.sigma i)⁻¹)) := by
  obtain ⟨e0, e1, e2, e3⟩ := vectorLabel_values
  obtain ⟨h00, h01, h10, h11⟩ := cupWeight_values (A ^ 2)
  have h : crossingAt A n i o = twoSlot R (leftPos i) (rightPos i) (crossingLetters A o) :=
    dif_pos (by omega)
  ext s t
  rw [h, twoSlot_apply (by simp [leftPos, rightPos]), labelMatrix_letter, e0, e1]
  by_cases hr : ∀ r, r ≠ leftPos i → r ≠ rightPos i → s r = t r
  swap
  · rw [if_neg hr, if_neg hr]
  rw [if_pos hr, if_pos hr]
  have h1 := A.mul_inv
  cases o <;> cases s (leftPos i) <;> cases s (rightPos i) <;> cases t (leftPos i) <;>
    cases t (rightPos i) <;>
    simp [crossingLetters, cupVector, e2, e3, h00, h01, h10, h11] <;> grind

/-- The matrix of a letter in the vertex model is the official value of the letter, where `true`
stands for `v₁`. -/
theorem letterMatrix_eq (i : Fin (n - 1)) (o : Bool) :
    Canon.MelvinMorton.letterMatrix (n := n) (Canon.QHolonomicity.crossingWeight A) (i, o) =
      labelMatrix R finTwoEquiv n
        (bracketRep A n (cond o (BraidGroup.sigma i) (BraidGroup.sigma i)⁻¹)) := by
  obtain ⟨h00, h01, h10, h11⟩ := cupWeight_values (A ^ 2)
  ext s t
  rw [labelMatrix_letter, Canon.MelvinMorton.letterMatrix, Matrix.of_apply]
  refine if_congr ⟨fun h r ha hb => (h r ha hb).symm, fun h r ha hb => (h r ha hb).symm⟩ ?_ rfl
  have h1 := A.mul_inv
  have e2 : finTwoEquiv.symm true = 1 := rfl
  have e3 : finTwoEquiv.symm false = 0 := rfl
  change (if o then Canon.QHolonomicity.crossingWeight A o (s (rightPos i)) (s (leftPos i))
    (t (leftPos i)) (t (rightPos i)) else Canon.QHolonomicity.crossingWeight A o (s (leftPos i))
      (s (rightPos i)) (t (rightPos i)) (t (leftPos i))) = _
  cases o <;> cases s (leftPos i) <;> cases s (rightPos i) <;> cases t (leftPos i) <;>
    cases t (rightPos i) <;>
    simp [Canon.QHolonomicity.crossingWeight, e2, e3, h00, h01, h10, h11] <;> grind

/-- **The cup.** On two labels the cup is `-A⁻¹` times the official form at `-A ^ 2`, and `A` times
the official dual tensor. -/
theorem cupVector_eq (a b : Bool) :
    cupVector A a b = -((A⁻¹ : Rˣ) : R) *
        quantumForm (-A ^ 2) (vectorLabel.symm a) (vectorLabel.symm b) ∧
      cupVector A a b = (A : R) *
        (quantumForm (-A ^ 2))⁻¹ (vectorLabel.symm a) (vectorLabel.symm b) := by
  obtain ⟨-, -, e2, e3⟩ := vectorLabel_values
  have h := A.mul_inv
  constructor <;> cases a <;> cases b <;> simp [cupVector, quantumForm, e2, e3] <;> grind

/-- The operator of the first two positions is minus the official cup after the cap. -/
theorem cupCap_eq_neg_labelMatrix (n : ℕ) : cupCap A n =
    -labelMatrix R vectorLabel (n + 2) (cupCapOp (A ^ 2) 0 1) := by
  have h := (crossingAt_zero A n true).symm.trans
    ((crossingAt_eq A (n := n + 2) ⟨0, by omega⟩ true).trans (congrArg _ (bracketRep_letter A _ _)))
  rw [map_add, map_smul, map_smul, map_one, sub_eq_add_neg, add_right_inj, ← smul_neg] at h
  have h' := congrArg (fun M => (A : R) • M) h
  simp only [if_true, smul_smul, Units.mul_inv, one_smul] at h'
  exact neg_eq_iff_eq_neg.1 h'

/-- **The operator of two neighbouring positions.** It is minus the matrix of the diagram with a cup
over a cap at the first two points, for the official form at `-A ^ 2`. -/
theorem cupCap_eq (n : ℕ) : cupCap A n =
    -Matrix.reindex (Equiv.arrowCongr (Equiv.refl _) vectorLabel)
      (Equiv.arrowCongr (Equiv.refl _) vectorLabel) (tensorMatrix (quantumForm (-A ^ 2))
        (TemperleyLiebB.Diagram.cupCap (n := n + 2) 0 (by omega))) := by
  have h : cupCapOp (A ^ 2) (0 : Fin (n + 2)) 1 = _ :=
    (_root_.TemperleyLieb.Model.lift_e ..).symm.trans
      (tlTensorAction_e (A ^ 2) (n + 2) ⟨0, by omega⟩)
  rw [cupCap_eq_neg_labelMatrix, h]
  exact congrArg (fun M => -Matrix.reindex _ _ M) (LinearMap.toMatrix'_toLin' _)

/-- A generator of the Temperley–Lieb algebra acts by a combination of one and a crossing. -/
theorem labelMatrix_tlTensorAction_e (i : Fin (n - 1)) :
    labelMatrix R vectorLabel n (tlTensorAction (A ^ 2) n (_root_.TemperleyLieb.e R _ n i)) =
      (A : R) • (crossingAt A n i true - (A : R) • 1) := by
  have h : tlTensorAction (A ^ 2) n (_root_.TemperleyLieb.e R _ n i) =
      cupCapOp (A ^ 2) (leftPos i) (rightPos i) := _root_.TemperleyLieb.Model.lift_e ..
  rw [h, crossingAt_eq, bracketRep_letter, map_add, map_smul, map_smul, map_one]
  simp [smul_smul]

/-- The algebra of the operators of neighbouring positions is generated by the official values of
the generators. -/
theorem range_map_eq_adjoin (n : ℕ) :
    (tlTensorAction (A ^ 2) n).range.map (labelMatrix R vectorLabel n).toAlgHom =
      Algebra.adjoin R (Set.range fun i : Fin (n - 1) =>
        (A : R) • (crossingAt A n i true - (A : R) • 1)) := by
  have h := congrArg (Subalgebra.map (RingQuot.mkAlgHom R (_root_.TemperleyLieb.Rel R
    (-((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) n))) (FreeAlgebra.adjoin_range_ι R (Fin (n - 1)))
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
    (AlgHom.range_eq_top _).2 (RingQuot.mkAlgHom_surjective _ _)] at h
  rw [← Algebra.map_top, ← h, AlgHom.map_adjoin, AlgHom.map_adjoin, ← Set.range_comp,
    ← Set.range_comp]
  exact congrArg (fun f => Algebra.adjoin R (Set.range f))
    (funext fun i => labelMatrix_tlTensorAction_e A i)

/-- **The algebra of the operators of neighbouring positions** is the image of the Temperley–Lieb
algebra in the operators on the tensor power. -/
theorem cupCapAlgebra_eq : ∀ n : ℕ, cupCapAlgebra A n =
    (tlTensorAction (A ^ 2) n).range.map (labelMatrix R vectorLabel n).toAlgHom := by
  refine fun n => le_antisymm ?_ ?_
  · induction n using Nat.twoStepInduction with
    | zero => exact bot_le
    | one => exact bot_le
    | more n _ ih =>
      refine Algebra.adjoin_le (Set.union_subset ?_ (Set.singleton_subset_iff.2 ?_))
      · rintro _ ⟨M, hM, rfl⟩
        refine (?_ : _ ≤ ((tlTensorAction (A ^ 2) (n + 2)).range.map
          (labelMatrix R vectorLabel (n + 2)).toAlgHom).comap shiftRight) (ih hM)
        rw [range_map_eq_adjoin, range_map_eq_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        refine Algebra.subset_adjoin ⟨⟨i + 1, by omega⟩, .trans ?_ ((map_smul (shiftRight (R := R)
          (n := n + 1)) _ _).trans (congrArg _ (map_sub _ _ _))).symm⟩
        rw [map_smul, map_one, shiftRight_crossingAt A (by omega)]
      · rw [cupCap_eq_neg_labelMatrix]
        exact neg_mem ⟨_, ⟨_, _root_.TemperleyLieb.Model.lift_e (i := ⟨0, by omega⟩) ..⟩, rfl⟩
  · rw [range_map_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.smul_mem _ (sub_mem (crossingAt_mem A n i true)
      (Subalgebra.smul_mem _ (one_mem _) _)) _

/-- **Crossings.** With `u = A` the crossing of the first two positions is the official value of the
generator of the first two strands, and with `u = A⁻¹` that of its inverse. -/
theorem crossing_eq (n : ℕ) :
    crossing A A n = labelMatrix R vectorLabel (n + 2)
        (bracketRep A (n + 2) (BraidGroup.sigma ⟨0, by omega⟩)) ∧
      crossing A A⁻¹ n = labelMatrix R vectorLabel (n + 2)
        (bracketRep A (n + 2) (BraidGroup.sigma ⟨0, by omega⟩)⁻¹) := by
  refine ⟨.trans ?_ (crossingAt_eq A (n := n + 2) ⟨0, by omega⟩ true),
    .trans ?_ (crossingAt_eq A (n := n + 2) ⟨0, by omega⟩ false)⟩
  · exact (crossingAt_zero A n true).symm
  · refine .trans ?_ (crossingAt_zero A n false).symm
    simp [crossing]

/-- No other unit gives the official value of the generator. -/
theorem crossing_eq_iff (u : Rˣ) (n : ℕ) :
    crossing A u n = labelMatrix R vectorLabel (n + 2)
      (bracketRep A (n + 2) (BraidGroup.sigma ⟨0, by omega⟩)) ↔ u = A := by
  refine ⟨fun h => Units.ext ?_, fun h => h ▸ (crossing_eq A n).1⟩
  have h' := congrFun (congrFun (h.trans (crossing_eq A n).1.symm) fun _ => true) fun _ => true
  simpa [crossing, cupCap, cupVector] using h'

/-- The braid of a word in signed levels; levels outside the strands are left out. -/
def levelBraid (n : ℕ) (w : List (ℕ × Bool)) : BraidGroup n :=
  (w.map fun l => if h : l.1 < n - 1 then
    cond l.2 (BraidGroup.sigma ⟨l.1, h⟩) (BraidGroup.sigma ⟨l.1, h⟩)⁻¹ else 1).prod

/-- **Words of crossings.** The product of the crossings of a word is the official value of its
braid. -/
theorem levelProd_eq (n : ℕ) (w : List (ℕ × Bool)) :
    levelProd A n w = labelMatrix R vectorLabel n (bracketRep A n (levelBraid n w)) := by
  rw [levelProd, levelBraid, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  by_cases h : l.1 < n - 1
  · simp only [Function.comp_apply, dif_pos h]
    exact crossingAt_eq A ⟨l.1, h⟩ l.2
  · simp only [Function.comp_apply, dif_neg h, map_one]
    rw [crossingAt, dif_neg (by omega)]

/-- **The matrix of a word in the vertex model.** It is the official value of the braid of the word,
where `true` stands for `v₁`. -/
theorem bracketMatrix_eq (w : List (Fin (n - 1) × Bool)) :
    Canon.ClosureTrace.bracketMatrix A w = labelMatrix R finTwoEquiv n (bracketRep A n
      (w.map fun l => cond l.2 (BraidGroup.sigma l.1) (BraidGroup.sigma l.1)⁻¹).prod) := by
  rw [Canon.ClosureTrace.bracketMatrix, Canon.MelvinMorton.wordMatrix, map_list_prod, map_list_prod,
    List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun l _ => letterMatrix_eq A l.1 l.2)

end Published3.Links.CupCap
