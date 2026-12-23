import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Replacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.TotalDots

/-!
# The unit and the trace of all circles of a crossingless code

Let a crossingless code, each circle with one mark, differ from one without circles only by its
circles. The chains of the latter times the rows of all circles, and the coefficient of the
product of all `xⁿ⁻¹` at these rows, are maps of factorizations in both directions. Followed or
preceded by a polynomial in the marks with a coefficient below `tⁿ` on the diagonal they are not
null.

## Main definitions

* `Marking.AddsCircles.circlesUnit`, `Marking.AddsCircles.circlesCounit`.

## Main results

* `TotalClasses.unit_comp_dot_ne_zero`, `TotalClasses.dot_comp_counit_ne_zero`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace Marking

variable {b : ℕ} (T₀ T : VirtualTangleDiagram b) [IsEmpty (Fin T₀.numCrossings)]
  [IsEmpty (Fin T.numCrossings)]

/-- The head and tail of each arc of a crossingless code, in the order of its rows. -/
def arcEnds : List (Fin b × Fin b) :=
  ((List.finRange b).filter fun i => T.isInward i).map fun i => (boundaryPartner T i, i)

lemma map_edgeStart_edgeList :
    (edgeList T).map (edgeStart T) = (List.finRange b).filter fun i => T.isInward i := by
  have h0 : ((List.finRange T.numCrossings).flatMap fun c =>
      (List.finRange 4).map fun k =>
        (Sum.inl (c, k) : (Fin T.numCrossings × Fin 4) ⊕ Fin b)) = [] :=
    List.flatMap_eq_nil_iff.2 fun c => isEmptyElim c
  rw [edgeList, h0, List.nil_append]
  induction List.finRange b with
  | nil => rfl
  | cons i l ih =>
    by_cases h : T.isInward i
    · rw [List.map_cons, List.filterMap_cons_some (b := ⟨Sum.inr i, h⟩)
        (dif_pos (show isSource T (.inr i) = true from h)), List.map_cons, ih,
        List.filter_cons_of_pos h]
      rfl
    · rw [List.map_cons, List.filterMap_cons_none
        (dif_neg (show ¬ isSource T (.inr i) = true from h)), ih, List.filter_cons_of_neg h]

lemma arcs_minimal : (minimal T).arcs =
    (arcEnds T).map (fun q => (C (X q.1), C (X q.2))) ++
      (List.finRange T.numFreeCircles).map fun f =>
        (X (.inr ⟨f, (0 : Fin 1)⟩), X (.inr ⟨f, (0 : Fin 1)⟩)) := by
  have he : ∀ x, (minimal T).edgeArcs x =
      [(C (X (boundaryPartner T (edgeStart T x))), C (X (edgeStart T x)))] := by
    intro x
    have hx := inr_edgeStart T x
    generalize edgeStart T x = i at hx
    have h0 : (minimal T).edgeMarks x = 0 := by simp [minimal, onInnerEdges, ← hx]
    have hp : (minimal T).edgePoints x = [C (X i), C (X (boundaryPartner T i))] := by
      have hl : List.ofFn (fun k : Fin ((minimal T).edgeMarks x) =>
          (X (.inl ⟨x, k⟩) : (minimal T).Ring)) = [] := List.ofFn_eq_nil_iff.2 h0
      rw [edgePoints, hl, ← hx, edge_inr]
      rfl
    rw [edgeArcs, hp]
    rfl
  have hc : ∀ f, (minimal T).circleArcs f =
      [(X (.inr ⟨f, (0 : Fin 1)⟩), X (.inr ⟨f, (0 : Fin 1)⟩))] := fun f => by
    have hp : (minimal T).circlePoints f = [X (.inr ⟨f, (0 : Fin 1)⟩)] :=
      (List.ofFn_succ (f := fun k : Fin 1 => (X (.inr ⟨f, k⟩) : (minimal T).Ring))).trans
        (congrArg _ List.ofFn_zero)
    rw [circleArcs, hp, List.rotate_singleton]
    rfl
  rw [arcs, funext he, funext hc, arcEnds, ← map_edgeStart_edgeList, List.map_map, List.map_map,
    ← List.map_eq_flatMap, ← List.map_eq_flatMap]
  rfl

lemma numRows_minimal : (minimal T).numRows = (arcEnds T).length + T.numFreeCircles := by
  have h : T.numCrossings = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  simp [numRows, arcs_minimal, h]

variable (n : ℕ)

lemma rows_minimal (s : Finset (Fin T.numCrossings)) (r : Fin (minimal T).numRows) :
    (minimal T).rowDegree n s r = 1 - n ∧
    ((∃ h : r.val < (arcEnds T).length,
      (minimal T).first n s r = C (arcPolynomial n (X ((arcEnds T)[r.val]).1)
        (X ((arcEnds T)[r.val]).2)) ∧
      (minimal T).second s r = C (X ((arcEnds T)[r.val]).1 - X ((arcEnds T)[r.val]).2)) ∨
    ((arcEnds T).length ≤ r.val ∧ ∃ m : (minimal T).InternalMark,
      (minimal T).first n s r = ((n : (minimal T).Ring) + 1) * (X m : (minimal T).Ring) ^ n ∧ (minimal T).second s r = 0)) := by
  induction r using Fin.addCases with
  | left q => exact (IsEmpty.false (finProdFinEquiv.symm q).1).elim
  | right q =>
    have h : T.numCrossings = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
    have hv : ((Fin.natAdd _ q : Fin (minimal T).numRows) : ℕ) = q.val := by simp [h]
    refine ⟨Fin.append_right _ _ q, ?_⟩
    have hq := q.isLt
    have hl : (minimal T).arcs.length = (arcEnds T).length + T.numFreeCircles := by
      simp [arcs_minimal]
    simp only [first, second, Fin.append_right, hv]
    rcases lt_or_ge q.val (arcEnds T).length with hlt | hge
    · refine .inl ⟨hlt, ?_⟩
      have e : (minimal T).arcs.get q =
          (C (X ((arcEnds T)[q.val]).1), C (X ((arcEnds T)[q.val]).2)) := by
        simp [List.getElem_of_eq (arcs_minimal T), List.getElem_append_left, hlt]
      rw [e, map_arcPolynomial, map_sub]
      exact ⟨rfl, rfl⟩
    · refine .inr ⟨hge, .inr ⟨(List.finRange T.numFreeCircles)[q.val - (arcEnds T).length]'(by simp; omega), (0 : Fin 1)⟩, ?_⟩
      have e : (minimal T).arcs.get q =
          (X (.inr ⟨(List.finRange T.numFreeCircles)[q.val - (arcEnds T).length]'(by simp; omega), (0 : Fin 1)⟩),
            X (.inr ⟨(List.finRange T.numFreeCircles)[q.val - (arcEnds T).length]'(by simp; omega), (0 : Fin 1)⟩)) := by
        simp [List.getElem_of_eq (arcs_minimal T), List.getElem_append_right, hge]
      rw [e]
      exact ⟨arcPolynomial_self n _, sub_self _⟩

/-- The rows of the circles. -/
def circleRows : Finset (Fin (minimal T).numRows) :=
  Finset.univ.filter fun r => (arcEnds T).length ≤ r.val

/-- The code `T` is `T₀`, which has no circle, with circles added. -/
structure AddsCircles : Prop where
  isInward_eq : T₀.isInward = T.isInward
  boundaryPartner_eq : boundaryPartner T₀ = boundaryPartner T
  numFreeCircles_eq : T₀.numFreeCircles = 0

namespace AddsCircles

variable {T₀ T n} (h : AddsCircles T₀ T)

include h

lemma arcEnds_eq : arcEnds T₀ = arcEnds T := by
  rw [arcEnds, arcEnds, h.isInward_eq, h.boundaryPartner_eq]

lemma numRows_eq : (minimal T₀).numRows = (arcEnds T).length := by
  rw [numRows_minimal, h.arcEnds_eq, h.numFreeCircles_eq, add_zero]

/-- The rows of the arcs among all. -/
def arcRow : Fin (minimal T₀).numRows ↪ Fin (minimal T).numRows :=
  Fin.castLEEmb (by rw [h.numRows_eq, numRows_minimal]; omega)

lemma val_arcRow (i : Fin (minimal T₀).numRows) : (h.arcRow i).val = i.val :=
  rfl

lemma val_lt (i : Fin (minimal T₀).numRows) : i.val < (arcEnds T).length :=
  i.isLt.trans_eq h.numRows_eq

lemma forall_arcRow_ne {r : Fin (minimal T).numRows} :
    (∀ i, h.arcRow i ≠ r) ↔ r ∈ circleRows T := by
  simp only [circleRows, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hr
    by_contra hlt
    exact hr ⟨r.val, by rw [h.numRows_eq]; omega⟩ (Fin.ext rfl)
  · intro hr i e
    have := h.val_lt i
    have := congrArg Fin.val e
    rw [h.val_arcRow] at this
    omega

lemma arcRow_notMem (i : Fin (minimal T₀).numRows) : h.arcRow i ∉ circleRows T := fun hi =>
  h.forall_arcRow_ne.2 hi i rfl

lemma exists_rows_arcRow (s₀ : Finset (Fin T₀.numCrossings)) (s : Finset (Fin T.numCrossings))
    (i : Fin (minimal T₀).numRows) :
    ∃ a c : MvPolynomial (Fin b) ℚ,
      (minimal T₀).first n s₀ i = C a ∧ (minimal T₀).second s₀ i = C c ∧
      (minimal T).first n s (h.arcRow i) = C a ∧ (minimal T).second s (h.arcRow i) = C c ∧
        Polynomial.X ^ n ∣ boundaryDiagonal a ∧ Polynomial.X ^ n ∣ boundaryDiagonal c := by
  obtain ⟨-, ⟨hi, e₁, e₂⟩ | ⟨hi, -⟩⟩ := rows_minimal T₀ n s₀ i
  swap
  · exact absurd (h.val_lt i) (by rw [← h.arcEnds_eq]; omega)
  obtain ⟨-, ⟨hi', e₁', e₂'⟩ | ⟨hi', -⟩⟩ := rows_minimal T n s (h.arcRow i)
  swap
  · exact absurd (h.val_lt i) (by have := h.val_arcRow i; omega)
  refine ⟨_, _, e₁, e₂, ?_, ?_, ?_, by simp⟩
  · simp only [h.val_arcRow, e₁', h.arcEnds_eq]
  · simp only [h.val_arcRow, e₂', h.arcEnds_eq]
  · rw [map_arcPolynomial, boundaryDiagonal_X, boundaryDiagonal_X, arcPolynomial_self]
    exact dvd_mul_left _ _

omit h in
lemma exists_rows_circle (s : Finset (Fin T.numCrossings)) {r : Fin (minimal T).numRows}
    (hr : r ∈ circleRows T) : ∃ m : (minimal T).InternalMark,
      (minimal T).first n s r = ((n : (minimal T).Ring) + 1) * (X m : (minimal T).Ring) ^ n ∧
        (minimal T).second s r = 0 := by
  obtain ⟨-, ⟨hi, -⟩ | ⟨-, hm⟩⟩ := rows_minimal T n s r
  · have := (Finset.mem_filter.1 hr).2
    omega
  · exact hm

lemma card_circleRows : (circleRows T).card = T.numFreeCircles := by
  have e : circleRows T = (Finset.univ.map h.arcRow)ᶜ := by
    ext r
    simp [← h.forall_arcRow_ne]
  rw [e, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    h.numRows_eq, numRows_minimal]
  omega

/-- A set of rows of the arcs with all rows of the circles. -/
def withCircles (S₀ : Finset (Fin (minimal T₀).numRows)) : Finset (Fin (minimal T).numRows) :=
  S₀.map h.arcRow ∪ circleRows T

lemma arcRow_mem_withCircles {i : Fin (minimal T₀).numRows}
    {S₀ : Finset (Fin (minimal T₀).numRows)} : h.arcRow i ∈ h.withCircles S₀ ↔ i ∈ S₀ := by
  simp [withCircles, h.arcRow_notMem]

lemma withCircles_filter {S : Finset (Fin (minimal T).numRows)} (hS : circleRows T ⊆ S) :
    h.withCircles (Finset.univ.filter fun i => h.arcRow i ∈ S) = S := by
  ext r
  by_cases hr : ∀ i, h.arcRow i ≠ r
  · simp [withCircles, h.forall_arcRow_ne.1 hr, hS (h.forall_arcRow_ne.1 hr)]
  · push Not at hr
    obtain ⟨i, rfl⟩ := hr
    simp [h.arcRow_mem_withCircles]

lemma symmDiff_withCircles (S₀ : Finset (Fin (minimal T₀).numRows))
    (i : Fin (minimal T₀).numRows) :
    symmDiff (h.withCircles S₀) {h.arcRow i} = h.withCircles (symmDiff S₀ {i}) := by
  ext r
  by_cases hr : ∀ j, h.arcRow j ≠ r
  · have hc := h.forall_arcRow_ne.1 hr
    simp [withCircles, Finset.mem_symmDiff, hc, (hr i).symm]
  · push Not at hr
    obtain ⟨j, rfl⟩ := hr
    simp [Finset.mem_symmDiff, h.arcRow_mem_withCircles]

lemma koszulSign_withCircles {R : Type*} [CommRing R] (S₀ : Finset (Fin (minimal T₀).numRows))
    (i : Fin (minimal T₀).numRows) :
    (koszulSign (h.withCircles S₀) (h.arcRow i) : R) =
      (-1) ^ T.numFreeCircles * koszulSign S₀ i := by
  have e : (h.withCircles S₀).filter (fun r => h.arcRow i < r) =
      (S₀.filter fun j => i < j).map h.arcRow ∪ circleRows T := by
    ext r
    by_cases hr : ∀ j, h.arcRow j ≠ r
    · have hc := h.forall_arcRow_ne.1 hr
      have hlt : h.arcRow i < r := by
        have := h.val_lt i
        have := (Finset.mem_filter.1 hc).2
        rw [Fin.lt_def, h.val_arcRow]
        omega
      simp [withCircles, hc, hlt]
    · push Not at hr
      obtain ⟨j, rfl⟩ := hr
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map', h.arcRow_mem_withCircles,
        h.arcRow_notMem, or_false, Fin.lt_def, h.val_arcRow]
  rw [koszulSign, e, Finset.card_union_of_disjoint, Finset.card_map, h.card_circleRows, pow_add,
    koszulSign, mul_comm]
  exact Finset.disjoint_left.2 fun r hr hc => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hr
    exact h.arcRow_notMem j hc

lemma card_withCircles (S₀ : Finset (Fin (minimal T₀).numRows)) :
    (h.withCircles S₀).card = S₀.card + T.numFreeCircles := by
  rw [withCircles, Finset.card_union_of_disjoint, Finset.card_map, h.card_circleRows]
  exact Finset.disjoint_left.2 fun r hr hc => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hr
    exact h.arcRow_notMem j hc

/-- The monomial of all `xⁿ⁻¹`. -/
def topExponent (n : ℕ) : (minimal T).InternalMark →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => n - 1

/-- The chains without circles times the rows of all circles. -/
def circlesUnit :
    (minimal T₀).StateChain →ₗ[MvPolynomial (Fin b) ℚ] (minimal T).StateChain where
  toFun v _ S := if circleRows T ⊆ S then
    C ((v ∅ (Finset.univ.filter fun i => h.arcRow i ∈ S)).coeff 0) else 0
  map_add' v w := by
    funext s S
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c v := by
    funext s S
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp [smul_eq_C_mul]

/-- The coefficients of the product of all `xⁿ⁻¹` at the rows of all circles. -/
def circlesCounit (n : ℕ) :
    (minimal T).StateChain →ₗ[MvPolynomial (Fin b) ℚ] (minimal T₀).StateChain where
  toFun v _ S₀ := C ((v ∅ (h.withCircles S₀)).coeff (topExponent n))
  map_add' v w := by
    funext s S
    simp only [Pi.add_apply, coeff_add, map_add]
  map_smul' c v := by
    funext s S
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, coeff_C_mul, map_mul]

lemma circlesUnit_apply_withCircles (v : (minimal T₀).StateChain)
    (s : Finset (Fin T.numCrossings)) (S₀ : Finset (Fin (minimal T₀).numRows)) :
    h.circlesUnit v s (h.withCircles S₀) = C ((v ∅ S₀).coeff 0) := by
  show (if _ then _ else _) = _
  rw [if_pos (show circleRows T ⊆ h.withCircles S₀ from Finset.subset_union_right), show (Finset.univ.filter fun i =>
    h.arcRow i ∈ h.withCircles S₀) = S₀ by ext i; simp [h.arcRow_mem_withCircles]]

omit h in
lemma quantumShift_eq_zero {U : VirtualTangleDiagram b} [IsEmpty (Fin U.numCrossings)]
    (n : ℕ) (s : Finset (Fin U.numCrossings)) :
    quantumShift U n s = 0 ∧ height U s = 0 ∧ s.card = 0 ∧
      ∀ S : Finset (Fin (minimal U).numRows),
        ∑ r ∈ S, (minimal U).rowDegree n s r = S.card * (1 - (n : ℤ)) :=
  ⟨Fintype.sum_empty _, Finset.sum_eq_zero fun c _ => isEmptyElim c,
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty s), fun S => by
      rw [Finset.sum_congr rfl fun r _ => (rows_minimal U n s r).1, Finset.sum_const, nsmul_eq_mul]⟩

/-- The unit of the circles is a morphism of the parity and degree of that many births. -/
theorem isTotalMorphism_circlesUnit : (minimal T₀).IsTotalMorphism (minimal T) n
    (T.numFreeCircles : ZMod 2) ((1 - n) * T.numFreeCircles) h.circlesUnit := by
  classical
  refine ⟨fun p₀ i j v hv => (minimal T).isStateHomogeneous_iff.2 fun s S => ?_, ?_⟩
  · obtain ⟨hq, hh, hc, hr⟩ := quantumShift_eq_zero (U := T) n s
    obtain ⟨hq₀, hh₀, hc₀, hr₀⟩ := quantumShift_eq_zero (U := T₀) n ∅
    by_cases hS : circleRows T ⊆ S
    swap
    · have e : h.circlesUnit v s S = 0 := if_neg hS
      exact ⟨fun hne => absurd e hne, e ▸ hasTotalDegree_zero _⟩
    obtain ⟨S₀, rfl⟩ : ∃ S₀, h.withCircles S₀ = S := ⟨_, h.withCircles_filter hS⟩
    rw [h.circlesUnit_apply_withCircles, hr, hq, hc, hh, h.card_withCircles]
    have hv' := (minimal T₀).isStateHomogeneous_iff.1 hv ∅ S₀
    rw [hr₀, hq₀, hc₀, hh₀] at hv'
    refine ⟨fun hne => ?_, fun a e he => ?_⟩
    · obtain ⟨hp, hi⟩ := hv'.1 fun h0 => hne (by simp [h0])
      exact ⟨by rw [Nat.cast_add, hp], by rw [← hi, add_zero]⟩
    · rw [coeff_C] at he
      split at he
      · next ha =>
        subst ha
        have := hv'.2 0 e he
        simp only [map_zero, Nat.cast_zero, Nat.cast_add] at this ⊢
        linarith
      · simp at he
  · refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply,
      Pi.smul_apply, stateTotal_apply, koszulDifferential_eq_sum, LinearMap.sum_apply,
      Finset.sum_apply, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk]
    have hzero : ∀ r ∈ circleRows T,
        (if r ∈ S then (minimal T).first n s r else (minimal T).second s r) *
          h.circlesUnit v s (symmDiff S {r}) = 0 := fun r hr => by
      obtain ⟨m, -, hb⟩ := exists_rows_circle (n := n) s hr
      by_cases hS : r ∈ S
      · rw [show h.circlesUnit v s (symmDiff S {r}) = 0 from if_neg fun hsub => by
          simpa [Finset.mem_symmDiff, hS] using hsub hr, mul_zero]
      · rw [if_neg hS, hb, zero_mul]
    by_cases hS : circleRows T ⊆ S
    swap
    · rw [show h.circlesUnit ((minimal T₀).stateTotal n v) s S = 0 from if_neg hS, smul_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r ∈ circleRows T
      · rw [mul_assoc, hzero r hr, mul_zero]
      · have e : h.circlesUnit v s (symmDiff S {r}) = 0 := if_neg fun hsub => hS fun c hc => by
          have := hsub hc
          simpa [Finset.mem_symmDiff, show c ≠ r from fun e => hr (e ▸ hc)] using this
        rw [e, mul_zero]
    obtain ⟨S₀, rfl⟩ : ∃ S₀, h.withCircles S₀ = S := ⟨_, h.withCircles_filter hS⟩
    rw [h.circlesUnit_apply_withCircles, stateTotal_apply, koszulDifferential_eq_sum,
      LinearMap.sum_apply, Finset.sum_apply, coeff_sum, map_sum, Finset.smul_sum]
    refine (Fintype.sum_of_injective h.arcRow h.arcRow.injective _ _ (fun r hr => ?_)
      fun i => ?_).symm
    · rw [mul_assoc, hzero r (h.forall_arcRow_ne.1 fun i e => hr ⟨i, e⟩), mul_zero]
    · obtain ⟨a, c, e₁, e₂, e₁', e₂', -⟩ := h.exists_rows_arcRow (n := n) ∅ s i
      simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, h.symmDiff_withCircles,
        h.circlesUnit_apply_withCircles, h.arcRow_mem_withCircles, h.koszulSign_withCircles,
        e₁, e₂, e₁', e₂', zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← map_koszulSign (C : MvPolynomial (Fin b) ℚ →+* (minimal T₀).Ring),
        ← map_koszulSign (C : MvPolynomial (Fin b) ℚ →+* (minimal T).Ring)]
      split_ifs <;> rw [← map_mul, coeff_C_mul, map_mul, map_mul] <;> ring

/-- The trace of the circles is a morphism of the parity and degree of that many deaths. -/
theorem isTotalMorphism_circlesCounit (hn : 1 ≤ n) : (minimal T).IsTotalMorphism (minimal T₀) n
    (T.numFreeCircles : ZMod 2) ((1 - n) * T.numFreeCircles) (h.circlesCounit n) := by
  classical
  refine ⟨fun p₀ i j v hv => (minimal T₀).isStateHomogeneous_iff.2 fun s S₀ => ?_, ?_⟩
  · obtain ⟨hq₀, hh₀, hc₀, hr₀⟩ := quantumShift_eq_zero (U := T₀) n s
    obtain ⟨hq, hh, hc, hr⟩ := quantumShift_eq_zero (U := T) n ∅
    have hv' := (minimal T).isStateHomogeneous_iff.1 hv ∅ (h.withCircles S₀)
    rw [hr, hq, hc, hh, h.card_withCircles] at hv'
    rw [hr₀, hq₀, hc₀, hh₀]
    refine ⟨fun hne => ?_, fun a e he => ?_⟩
    · obtain ⟨hp, hi⟩ := hv'.1 fun h0 => hne (by simp [circlesCounit, h0])
      refine ⟨?_, by rw [← hi, add_zero]⟩
      rw [← hp, Nat.cast_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [circlesCounit, LinearMap.coe_mk, AddHom.coe_mk, coeff_C] at he
      split at he
      · next ha =>
        subst ha
        have := hv'.2 (topExponent n) e he
        have hdeg : (topExponent (T := T) n).degree = T.numFreeCircles * (n - 1) := by
          rw [Finsupp.degree_eq_sum]
          simp only [topExponent, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const,
            Finset.card_univ, smul_eq_mul]
          simp [minimal, onInnerEdges, ← inr_edgeStart T]
        rw [hdeg] at this
        simp only [map_zero, Nat.cast_zero]
        push_cast [Nat.cast_sub hn] at this ⊢
        linarith
      · simp at he
  · refine LinearMap.ext fun v => funext fun s => funext fun S₀ => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply,
      Pi.smul_apply, stateTotal_apply, koszulDifferential_eq_sum, LinearMap.sum_apply,
      Finset.sum_apply, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
    simp only [circlesCounit, LinearMap.coe_mk, AddHom.coe_mk, stateTotal_apply,
      koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply, coeff_sum, map_sum,
      Finset.smul_sum, koszulTerm]
    refine Fintype.sum_of_injective h.arcRow h.arcRow.injective _ _ (fun r hr => ?_) fun i => ?_
    · have hc := h.forall_arcRow_ne.1 fun i e => hr ⟨i, e⟩
      obtain ⟨m, ha, -⟩ := exists_rows_circle (n := n) ∅ hc
      rw [if_pos (show r ∈ h.withCircles S₀ from Finset.mem_union_right _ hc), ha]
      have hlt : ¬ Finsupp.single m n ≤ topExponent (T := T) n := fun hle => by
        have := hle m
        simp [topExponent] at this
        omega
      rw [show ∀ x y z : (minimal T).Ring, x * (y * X m ^ n) * z = X m ^ n * (x * y * z) from
        fun x y z => by ring, X_pow_eq_monomial, coeff_monomial_mul', if_neg hlt, map_zero,
        smul_zero]
    · obtain ⟨a, c, e₁, e₂, e₁', e₂', -⟩ := h.exists_rows_arcRow (n := n) s ∅ i
      simp only [h.symmDiff_withCircles, h.arcRow_mem_withCircles, h.koszulSign_withCircles,
        e₁, e₂, e₁', e₂', zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← map_koszulSign (C : MvPolynomial (Fin b) ℚ →+* (minimal T₀).Ring),
        ← map_koszulSign (C : MvPolynomial (Fin b) ℚ →+* (minimal T).Ring),
        show ((-1) ^ T.numFreeCircles : (minimal T).Ring) = C ((-1) ^ T.numFreeCircles) by simp,
        show ((-1) ^ T.numFreeCircles : (minimal T₀).Ring) = C ((-1) ^ T.numFreeCircles) by simp]
      have hk : ((-1) ^ T.numFreeCircles * (-1) ^ T.numFreeCircles : MvPolynomial (Fin b) ℚ) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      split_ifs <;> simp only [← map_mul, coeff_C_mul] <;> refine congrArg C ?_
      · linear_combination -(koszulSign S₀ i * a *
          (v ∅ (h.withCircles (symmDiff S₀ {i}))).coeff (topExponent n)) * hk
      · linear_combination -(koszulSign S₀ i * c *
          (v ∅ (h.withCircles (symmDiff S₀ {i}))).coeff (topExponent n)) * hk

end AddsCircles

/-- The differential of one monomial chain with boundary polynomials as coefficients. -/
lemma stateTotal_single {μ : Marking T} (n : ℕ) (s : Finset (Fin T.numCrossings))
    (S : Finset (Fin μ.numRows)) (R : μ.Ring) (c : Fin μ.numRows → MvPolynomial (Fin b) ℚ)
    (hc : ∀ r, (if r ∈ S then μ.second s r else μ.first n s r) = C (c r)) :
    μ.stateTotal n (Pi.single s (Pi.single S R)) = ∑ r, c r •
      (Pi.single s (Pi.single (symmDiff S {r}) (koszulSign (symmDiff S {r}) r * R)) :
        μ.StateChain) := by
  classical
  funext t
  obtain rfl : t = s := Subsingleton.elim _ _
  funext U
  simp only [stateTotal_apply, Pi.single_eq_same, koszulDifferential_eq_sum, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  by_cases hU : U = symmDiff S {r}
  · subst hU
    rw [if_pos rfl, if_pos (symmDiff_symmDiff_cancel_right _ _), smul_eq_C_mul, ← hc]
    have : r ∈ symmDiff S {r} ↔ r ∉ S := by simp [Finset.mem_symmDiff]
    by_cases hr : r ∈ S <;> simp [this, hr] <;> ring
  · rw [if_neg hU, smul_zero, if_neg (show ¬ symmDiff U {r} = S from fun e => hU (by
      rw [← e, symmDiff_symmDiff_cancel_right])), mul_zero]

lemma dvd_diagonal_rows_minimal (n : ℕ) (s : Finset (Fin T.numCrossings))
    (r : Fin (minimal T).numRows) :
    Polynomial.X ^ n ∣ (minimal T).diagonal ((minimal T).first n s r) ∧
      Polynomial.X ^ n ∣ (minimal T).diagonal ((minimal T).second s r) := by
  obtain ⟨-, ⟨_, e₁, e₂⟩ | ⟨-, m, e₁, e₂⟩⟩ := rows_minimal T n s r
  · rw [e₁, e₂, diagonal_C, diagonal_C, map_arcPolynomial, map_sub, boundaryDiagonal_X,
      boundaryDiagonal_X, arcPolynomial_self, sub_self]
    exact ⟨dvd_mul_left _ _, dvd_zero _⟩
  · simp [e₁, e₂]

end Marking

namespace TotalClasses

open Marking

variable {b n : ℕ} {T₀ T : VirtualTangleDiagram b} [IsEmpty (Fin T₀.numCrossings)]
  [IsEmpty (Fin T.numCrossings)]

/-- A code with its minimal marking. -/
abbrev ofCode (n : ℕ) (T : VirtualTangleDiagram b) : TotalClasses b n := ⟨T, minimal T⟩

/-- The class of the unit of the circles. -/
def unit (h : AddsCircles T₀ T) : ofCode n T₀ ⟶ ofCode n T :=
  ofMap h.circlesUnit h.isTotalMorphism_circlesUnit.mem

/-- The class of the trace of the circles. -/
def counit (h : AddsCircles T₀ T) (hn : 1 ≤ n) : ofCode n T ⟶ ofCode n T₀ :=
  ofMap (h.circlesCounit n) (h.isTotalMorphism_circlesCounit hn).mem

/-- The unit followed by a polynomial that has a coefficient below `tⁿ` on the diagonal is not
null. -/
theorem unit_comp_dot_ne_zero (h : AddsCircles T₀ T) (P : (minimal T).Ring) {e : ℕ} (he : e < n)
    (hP : ((minimal T).diagonal P).coeff e ≠ 0) :
    (unit h : ofCode n T₀ ⟶ _) ≫ dot (ofCode n T) P ≠ 0 := by
  classical
  have hrows := fun i => h.exists_rows_arcRow (n := n) ∅ ∅ i
  choose a c ha₁ hc₁ ha' hc' ha₂ hc₂ using hrows
  show ofMap _ (comp_mem_totalMorphisms ((minimal T).scaleBy_mem P)
    h.isTotalMorphism_circlesUnit.mem) ≠ 0
  refine ofMap_ne_zero_of_coeff _ (v := Pi.single ∅ (Pi.single ∅ 1)) ⟨_, Finset.univ, a, _,
    fun i _ => ha₂ i, stateTotal_single T₀ n ∅ ∅ 1 a fun r => ?_⟩
    (fun t r => dvd_diagonal_rows_minimal T n t r) (t := ∅) (S := h.withCircles ∅) he ?_
  · rw [if_neg (Finset.notMem_empty r), ha₁]
  · simp only [LinearMap.comp_apply, scaleBy_apply, Pi.smul_apply, smul_eq_mul,
      h.circlesUnit_apply_withCircles, Pi.single_eq_same]
    simpa using hP

/-- A polynomial that has a coefficient below `tⁿ` on the diagonal followed by the trace is not
null. -/
theorem dot_comp_counit_ne_zero (h : AddsCircles T₀ T) (hn : 1 ≤ n) (P : (minimal T).Ring) {e : ℕ}
    (he : e < n) (hP : ((minimal T).diagonal P).coeff e ≠ 0) :
    dot (ofCode n T) P ≫ counit h hn ≠ 0 := by
  classical
  obtain ⟨β, hβ, d, hd, hne⟩ : ∃ β, β ≤ AddsCircles.topExponent (T := T) n ∧
      ∃ d < n, (boundaryDiagonal (P.coeff β)).coeff d ≠ 0 := by
    have hsum : (minimal T).diagonal P =
        ∑ β ∈ P.support, boundaryDiagonal (P.coeff β) * Polynomial.X ^ β.degree := by
      conv_lhs => rw [P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp [diagonal, eval₂Hom_monomial, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
        Finsupp.degree_apply]
    rw [hsum, Polynomial.finsetSum_coeff] at hP
    obtain ⟨β, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    rw [Polynomial.coeff_mul_X_pow'] at hne
    split at hne
    · next hle =>
      refine ⟨β, fun m => ?_, _, lt_of_le_of_lt (Nat.sub_le _ _) he, hne⟩
      have := Finsupp.le_degree m β
      simp [AddsCircles.topExponent]
      omega
    · exact absurd rfl hne
  have hrow : ∀ r, ∃ c : MvPolynomial (Fin b) ℚ, (if r ∈ h.withCircles ∅
      then (minimal T).second ∅ r else (minimal T).first n ∅ r) = C c ∧
        Polynomial.X ^ n ∣ boundaryDiagonal c := by
    intro r
    by_cases hr : ∀ i, h.arcRow i ≠ r
    · obtain ⟨m, -, hb⟩ := AddsCircles.exists_rows_circle (n := n) ∅ (h.forall_arcRow_ne.1 hr)
      exact ⟨0, by simp [AddsCircles.withCircles, h.forall_arcRow_ne.1 hr, hb], by simp⟩
    · push Not at hr
      obtain ⟨i, rfl⟩ := hr
      obtain ⟨a, c, -, -, e₁, -, ha, -⟩ := h.exists_rows_arcRow (n := n) ∅ ∅ i
      exact ⟨a, by simp [h.arcRow_mem_withCircles, e₁], ha⟩
  choose c hc hc' using hrow
  show ofMap _ (comp_mem_totalMorphisms (h.isTotalMorphism_circlesCounit hn).mem
    ((minimal T).scaleBy_mem P)) ≠ 0
  refine ofMap_ne_zero_of_coeff _ (v := Pi.single ∅ (Pi.single (h.withCircles ∅)
      (monomial (AddsCircles.topExponent n - β) 1)))
    ⟨_, Finset.univ, c, _, fun r _ => hc' r, stateTotal_single T n ∅ _ _ c hc⟩
    (fun t r => dvd_diagonal_rows_minimal T₀ n t r) (t := ∅) (S := ∅) hd ?_
  simp only [LinearMap.comp_apply, scaleBy_apply, Pi.smul_apply, smul_eq_mul,
    AddsCircles.circlesCounit, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, diagonal_C]
  rw [coeff_mul_monomial', if_pos tsub_le_self, tsub_tsub_cancel_of_le hβ, mul_one]
  exact hne

end TotalClasses

end Canon.LinkHomology.KhovanovRozansky

end
