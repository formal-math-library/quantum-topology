import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Models
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkSplitting

/-!
# The generators in the models of the resolutions of an antiparallel bigon

In the three models with a smoothed crossing the loop times a power of `v`, carried over by the
maps at the crossings, is, up to a sign, that power of the root at each set of rows. Where both
crossings are wide the values form a triangular table.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

/-- A polynomial in the ends alone as an external polynomial. -/
def endValue : EndRing ≃ₐ[MvPolynomial (Fin 4) ℚ] MvPolynomial (Fin 4) ℚ :=
  isEmptyAlgEquiv (MvPolynomial (Fin 4) ℚ) PEmpty.{1}

variable {ρ : Bool} {k : ℕ}

namespace Elimination

variable {n : ℕ} {s : Finset (Fin 2)} (E : Elimination ρ n s)

lemma evaluation_inEnds (v : EndRing) :
    E.evaluation (inEnds v) = algebraMap _ (AdjoinRoot E.modulus) (endValue v) :=
  AlgHom.congr_fun (φ₁ := E.evaluation.comp inEnds)
    (φ₂ := (Algebra.ofId _ (AdjoinRoot E.modulus)).comp endValue.toAlgHom)
    (MvPolynomial.algHom_ext fun i => i.elim) v

/-- The projection evaluates factors. -/
lemma hom_smul (c : Ring) (f : Finset (Fin (2 * 2 + 0)) → Ring) (T : Finset (Fin 2)) :
    (E.hom.1 (c • f) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
      E.evaluation c * (E.hom.1 f : Finset (Fin 2) → AdjoinRoot E.modulus) T := by
  refine (E.hom_apply (c • f) T).trans (Eq.trans ?_ (congrArg _ (E.hom_apply f T).symm))
  show _ * E.evaluation (c * f (E.readSet T)) = _
  rw [map_mul, mul_left_comm]

/-- The projection of a linear image of the loop times powers of `v`, from the loop itself. -/
lemma hom_powerLoop {d : ℕ}
    (F : (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring))
    (u : Fin d → Finset (Fin 2) → EndRing) (T : Finset (Fin 2)) :
    (E.hom.1 (F (powerLoop ρ d u)) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
      ∑ j : Fin d, AdjoinRoot.root E.modulus ^ (j : ℕ) *
        (E.hom.1 (F (withLoop ρ (u j))) : Finset (Fin 2) → AdjoinRoot E.modulus) T := by
  have h : F (powerLoop ρ d u) = ∑ j : Fin d, side 1 ^ (j : ℕ) • F (withLoop ρ (u j)) := by
    simp only [powerLoop_apply, map_sum, map_smul]
  rw [h]
  refine (congrFun (map_sum E.hom.1 _ _) T).trans ((Finset.sum_apply T _ _).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← E.evaluation_side_one, ← map_pow]
  exact E.hom_smul _ _ T

/-- A table of values of the loop gives the one with powers of `v`. -/
lemma hom_powerLoop_of_value {d : ℕ}
    (F : (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring))
    {T T' : Finset (Fin 2)} {e : AdjoinRoot E.modulus}
    (h : ∀ v, (E.hom.1 (F (withLoop ρ v)) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
      e * algebraMap _ _ (endValue (v T')))
    (u : Fin d → Finset (Fin 2) → EndRing) :
    (E.hom.1 (F (powerLoop ρ d u)) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
      e * rootMap PUnit E.modulus (Divisor.ofCoeffs (Fin 4) d fun j => endValue (u j T')) := by
  refine (E.hom_powerLoop F u T).trans ?_
  simp only [Divisor.ofCoeffs, Fintype.linearCombination_apply, map_sum,
    map_smul, map_pow, rootMap, aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => (congrArg _ (h (u j))).trans ?_
  rw [Algebra.smul_def]
  ring

/-- The value of `u` where it is `v + z`. -/
lemma evaluation_side_zero_of_eq {z : MvPolynomial (Fin 4) ℚ}
    (h : E.value = X PUnit.unit + C z) :
    E.evaluation (side 0) = AdjoinRoot.root E.modulus + algebraMap _ _ z := by
  rw [E.evaluation_side_zero, h, rootMap, map_add, aeval_X, aeval_C]

/-- A sign times a sign is a sign. -/
lemma sign_leadingSign_mul (T : Finset (Fin 2)) {e : AdjoinRoot E.modulus} (he : e = 1 ∨ e = -1) :
    leadingSign (withRow E.lastRow T) E.lastRow * e = 1 ∨
      leadingSign (withRow E.lastRow T) E.lastRow * e = -1 := by
  rcases neg_one_pow_eq_or (AdjoinRoot E.modulus)
    ((withRow E.lastRow T).filter fun t => t < E.lastRow).card with h | h <;>
    rcases he with rfl | rfl <;> simp [leadingSign, h]

end Elimination

lemma finset_two : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = Finset.univ := by
  decide

/-- The rows read in the four models. -/
lemma readSet_eq : ∀ (ρ : Bool) (T : Finset (Fin 2)),
    withRow (loopRow ρ 1) (insert (loopRest ρ) (withRow (loopRest ρ) T)) =
        rowSet (if 0 ∈ T then Finset.univ else {loopSlot ρ})
          (if 1 ∈ T then {outerSlot ρ} else ∅) ∧
      withRow (loopRow ρ 1) (insert 1 (withRow (1 : Fin (2 + 1)) T)) =
        rowSet (if 0 ∈ T then Finset.univ else {1}) (if 1 ∈ T then {outerSlot ρ} else ∅) ∧
      withRow (loopRow ρ 0) (insert 2 (withRow (2 : Fin (2 + 1)) T)) =
        rowSet (if 0 ∈ T then {outerSlot ρ} else ∅) (if 1 ∈ T then Finset.univ else {1}) ∧
      withRow ((PairMap.row (K := 0) (0 : Fin 2) 0 :) : Fin (3 + 1))
          (insert 2 (withRow (2 : Fin (2 + 1)) T)) =
        rowSet (if 0 ∈ T then {1} else ∅) (if 1 ∈ T then Finset.univ else {1}) := by
  decide +kernel

lemma leadingSign_both {R : Type*} [CommRing R] (T : Finset (Fin 2)) :
    (leadingSign (withRow (2 : Fin (2 + 1)) T) 2 : R) = (-1) ^ T.card := by
  rw [leadingSign]
  congr 1
  revert T
  decide +kernel

/-- The loop in the model of two pairs of arcs. -/
lemma exists_loop_arcs (T : Finset (Fin 2)) : ∃ e : AdjoinRoot (elimArcs (ρ := ρ) k).modulus,
    (e = 1 ∨ e = -1) ∧ ∀ v, ((elimArcs (ρ := ρ) k).hom.1 (withLoop ρ v) :
      Finset (Fin 2) → AdjoinRoot (elimArcs (ρ := ρ) k).modulus) T =
        e * algebraMap _ _ (endValue (v T)) := by
  set E := elimArcs (ρ := ρ) k
  suffices h : ∃ e : AdjoinRoot E.modulus, (e = 1 ∨ e = -1) ∧ ∀ v,
      E.evaluation (withLoop ρ v (E.readSet T)) = e * algebraMap _ _ (endValue (v T)) by
    obtain ⟨e, he, hv⟩ := h
    exact ⟨_, E.sign_leadingSign_mul T he, fun v => by erw [E.hom_apply, hv, mul_assoc]⟩
  have hr : E.readSet T = _ := (readSet_eq ρ T).1
  simp only [hr, withLoop_rowSet, spread_rowSet]
  cases ρ <;> rcases finset_two T with rfl | rfl | rfl | rfl <;>
    solve
    | (refine ⟨1, Or.inl rfl, fun v => ?_⟩
       simp (decide := true) [pairSet, loopSlot, outerSlot, E.evaluation_inEnds])
    | (refine ⟨-1, Or.inr rfl, fun v => ?_⟩
       simp (decide := true) [pairSet, loopSlot, outerSlot, E.evaluation_inEnds])

/-- The loop in the model with the first crossing wide. -/
lemma exists_loop_left (T : Finset (Fin 2)) : ∃ e : AdjoinRoot (elimLeft (ρ := ρ) k).modulus,
    (e = 1 ∨ e = -1) ∧ ∀ v,
      ((elimLeft (ρ := ρ) k).hom.1 (edge ρ (k + 1) {0} 0 (withLoop ρ v)) :
        Finset (Fin 2) → AdjoinRoot (elimLeft (ρ := ρ) k).modulus) T =
          e * algebraMap _ _ (endValue (v T)) := by
  set E := elimLeft (ρ := ρ) k
  suffices h : ∃ e : AdjoinRoot E.modulus, (e = 1 ∨ e = -1) ∧ ∀ v,
      E.evaluation (edge ρ (k + 1) {0} 0 (withLoop ρ v) (E.readSet T)) =
        e * algebraMap _ _ (endValue (v T)) by
    obtain ⟨e, he, hv⟩ := h
    exact ⟨_, E.sign_leadingSign_mul T he, fun v => by erw [E.hom_apply, hv, mul_assoc]⟩
  have hr : E.readSet T = _ := (readSet_eq ρ T).2.1
  simp only [hr, edge_zero_rowSet, Finset.mem_singleton, if_true]
  cases ρ <;> rcases finset_two T with rfl | rfl | rfl | rfl <;>
    solve
    | (refine ⟨1, Or.inl rfl, fun v => ?_⟩
       simp (decide := true) [(localMap_eq _ _).2.1, (localMap_eq _ _).2.2.2, chiZero,
          withLoop_rowSet, spread_rowSet, pairSet, loopSlot, outerSlot, E.evaluation_inEnds])
    | (refine ⟨-1, Or.inr rfl, fun v => ?_⟩
       simp (decide := true) [(localMap_eq _ _).2.1, (localMap_eq _ _).2.2.2, chiZero,
          withLoop_rowSet, spread_rowSet, pairSet, loopSlot, outerSlot, E.evaluation_inEnds])

/-- The loop in the model with the second crossing wide. -/
lemma exists_loop_right (T : Finset (Fin 2)) : ∃ e : AdjoinRoot (elimRight (ρ := ρ) k).modulus,
    (e = 1 ∨ e = -1) ∧ ∀ v,
      ((elimRight (ρ := ρ) k).hom.1 (edge ρ (k + 1) {1} 1 (withLoop ρ v)) :
        Finset (Fin 2) → AdjoinRoot (elimRight (ρ := ρ) k).modulus) T =
          e * algebraMap _ _ (endValue (v T)) := by
  set E := elimRight (ρ := ρ) k
  suffices h : ∃ e : AdjoinRoot E.modulus, (e = 1 ∨ e = -1) ∧ ∀ v,
      E.evaluation (edge ρ (k + 1) {1} 1 (withLoop ρ v) (E.readSet T)) =
        e * algebraMap _ _ (endValue (v T)) by
    obtain ⟨e, he, hv⟩ := h
    exact ⟨_, E.sign_leadingSign_mul T he, fun v => by erw [E.hom_apply, hv, mul_assoc]⟩
  have hr : E.readSet T = _ := (readSet_eq ρ T).2.2.1
  simp only [hr, edge_one_rowSet, Finset.mem_singleton, if_true]
  cases ρ <;> rcases finset_two T with rfl | rfl | rfl | rfl <;>
    solve
    | (refine ⟨1, Or.inl rfl, fun v => ?_⟩
       simp (decide := true) [(localMap_eq _ _).2.1, (localMap_eq _ _).2.2.2, chiZero,
          withLoop_rowSet, spread_rowSet, pairSet, loopSlot, outerSlot, E.evaluation_inEnds])
    | (refine ⟨-1, Or.inr rfl, fun v => ?_⟩
       simp (decide := true) [(localMap_eq _ _).2.1, (localMap_eq _ _).2.2.2, chiZero,
          withLoop_rowSet, spread_rowSet, pairSet, loopSlot, outerSlot, E.evaluation_inEnds])

variable (ρ k) in
/-- The entry of `χ₀` below the diagonal at the second crossing, signed by the orientation. -/
def crossValue : AdjoinRoot (elimBoth (ρ := ρ) k).modulus :=
  (elimBoth (ρ := ρ) k).evaluation ((if ρ then -1 else 1) *
    crossCoeff (corners ρ 1 0) (corners ρ 1 1) (corners ρ 1 2) (corners ρ 1 3) (k + 2))

/-- The loop in the model with both crossings wide. -/
lemma loop_both (v : Finset (Fin 2) → EndRing) :
    let h : Finset (Fin 2) → AdjoinRoot (elimBoth (ρ := ρ) k).modulus :=
      (elimBoth (ρ := ρ) k).hom.1 (edge ρ (k + 1) Finset.univ 1 (edge ρ (k + 1) {0} 0
        (withLoop ρ v)))
    let val : Finset (Fin 2) → AdjoinRoot (elimBoth (ρ := ρ) k).modulus :=
      fun T => algebraMap _ _ (endValue (v T))
    let c : AdjoinRoot (elimBoth (ρ := ρ) k).modulus :=
      algebraMap _ _ (endCoeff ρ 0) - AdjoinRoot.root _
    h ∅ = c * val ∅ ∧ h {0} = val {0} - val {1} ∧ h {1} = -(c * val {1}) ∧
      h Finset.univ = crossValue ρ k * val ∅ - val Finset.univ := by
  intro h val c
  let E := elimBoth (ρ := ρ) k
  have hh : ∀ T, h T = (-1) ^ T.card * E.evaluation (edge ρ (k + 1) Finset.univ 1
      (edge ρ (k + 1) {0} 0 (withLoop ρ v))
        (rowSet (if 0 ∈ T then {1} else ∅) (if 1 ∈ T then Finset.univ else {1}))) := by
    intro T
    refine (E.hom_apply _ T).trans ?_
    rw [show E.readSet T = _ from (readSet_eq ρ T).2.2.2,
      show E.lastRow = 2 from rfl, leadingSign_both]
  have h0 : E.evaluation (side 0) = AdjoinRoot.root _ + algebraMap _ _ (endCoeff ρ 1) -
      algebraMap _ _ (endCoeff ρ 0) := by
    rw [E.evaluation_side_zero_of_eq (z := endCoeff ρ 1 - endCoeff ρ 0) rfl, map_sub]
    ring
  simp only [hh, edge_one_rowSet, edge_zero_rowSet, Finset.mem_univ, Finset.mem_singleton,
    if_true, c, val, crossValue]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases ρ <;>
    simp (decide := true) [(localMap_eq _ _).1, (localMap_eq _ _).2.1,
      (localMap_eq _ _).2.2.2, chiZero, withLoop_rowSet, spread_rowSet, pairSet, loopSlot,
      outerSlot, corners, E.evaluation_inEnds, E.evaluation_side_one, h0,
      Elimination.evaluation_endVariable, endCoeff] <;>
    ring

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
