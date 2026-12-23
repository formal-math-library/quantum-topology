import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.KnotPolynomial.Jones
import Canon.Other.Proofs.Lemmas.Knot.ClassCount
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SignCount

/-!
# First properties of the bracket and Jones state sums

How the two normalisations and the two variables are related, the values on crossingless diagrams
and behaviour under a new circle, renumbering, mirror image and reversal.
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon

theorem jonesToBracketVariable_T (k : ℤ) :
    jonesToBracketVariable (T k) = T (-2 * k) := by
  rw [jonesToBracketVariable, AddMonoidAlgebra.mapDomainAlgHom_apply, LaurentPolynomial.T,
    AddMonoidAlgebra.mapDomain_single]
  rfl

theorem jonesToBracketVariable_C (a : ℤ) : jonesToBracketVariable (C a) = C a := by
  simp

/-- The substitution `T ↦ a⁻²` loses nothing. -/
theorem jonesToBracketVariable_injective : Function.Injective jonesToBracketVariable :=
  AddMonoidAlgebra.mapDomain_injective fun a b h => by simpa using h

theorem jonesToBracketVariable_circle :
    jonesToBracketVariable (-T 1 - T (-1)) = circleValue := by
  simp only [map_sub, map_neg, jonesToBracketVariable_T, circleValue]
  norm_num
  ring

theorem circleValue_ne_zero : circleValue ≠ 0 := by
  intro h
  have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h
  simp [circleValue, T_apply] at this

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A state sum evaluated from the list of sizes and circle numbers of the states. -/
theorem sum_states_eq {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) {s : Multiset (ℕ × ℕ)}
    (h : (univ : Finset (Finset (Fin D.numCrossings))).val.map
      (fun B => (B.card, D.stateCircles B)) = s) :
    ∑ B : Finset (Fin D.numCrossings), f B.card (D.stateCircles B) =
      (s.map fun x => f x.1 x.2).sum := by
  rw [← h, Multiset.map_map]
  rfl

/-- A bracket with every circle counted is `δ` times the one that is `1` on a circle. -/
theorem circleValue_mul_reducedKauffmanBracket
    (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0) :
    circleValue * D.reducedKauffmanBracket = D.kauffmanBracket := by
  rw [reducedKauffmanBracket, kauffmanBracket, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  obtain ⟨c, hc⟩ : ∃ c, D.stateCircles B = c + 1 :=
    ⟨_, (Nat.sub_add_cancel (D.one_le_stateCircles h B)).symm⟩
  rw [hc, Nat.add_sub_cancel, pow_succ]
  ring

theorem sum_state_eq_of_isEmpty {M : Type*} [AddCommMonoid M] [IsEmpty (Fin D.numCrossings)]
    (f : Finset (Fin D.numCrossings) → M) : ∑ B, f B = f ∅ := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

theorem stateCircles_circles (n : ℕ) (B : Finset (Fin (circles n).numCrossings)) :
    (circles n).stateCircles B = n := by
  show numClassesUnder (α := Fin 0 × Fin 4) _ _ + n = n
  simp [numClassesUnder, univ_eq_empty]

/-- Crossingless diagrams. -/
theorem kauffmanBracket_circles (n : ℕ) : (circles n).kauffmanBracket = circleValue ^ n := by
  have : IsEmpty (Fin (circles n).numCrossings) := inferInstanceAs (IsEmpty (Fin 0))
  rw [kauffmanBracket, sum_state_eq_of_isEmpty, stateCircles_circles]
  rw [card_empty]
  simp [circles]

theorem reducedKauffmanBracket_circles (n : ℕ) :
    (circles n).reducedKauffmanBracket = circleValue ^ (n - 1) := by
  have : IsEmpty (Fin (circles n).numCrossings) := inferInstanceAs (IsEmpty (Fin 0))
  rw [reducedKauffmanBracket, sum_state_eq_of_isEmpty, stateCircles_circles]
  rw [card_empty]
  simp [circles]

theorem stateCircles_addCircle (B : Finset (Fin D.numCrossings)) :
    D.addCircle.stateCircles B = D.stateCircles B + 1 :=
  (Nat.add_assoc _ _ _).symm

/-- A disjoint circle multiplies the bracket by `δ`. -/
theorem kauffmanBracket_addCircle :
    D.addCircle.kauffmanBracket = circleValue * D.kauffmanBracket := by
  rw [kauffmanBracket, kauffmanBracket, mul_sum]
  refine sum_congr rfl fun (B : Finset (Fin D.numCrossings)) _ => ?_
  refine (congrArg (fun c => T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ c)
    (stateCircles_addCircle B)).trans ?_
  ring

theorem reducedKauffmanBracket_addCircle :
    D.addCircle.reducedKauffmanBracket = D.kauffmanBracket := by
  rw [reducedKauffmanBracket, kauffmanBracket]
  refine sum_congr rfl fun (B : Finset (Fin D.numCrossings)) _ => ?_
  refine (congrArg (fun c => T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ (c - 1))
    (stateCircles_addCircle B)).trans ?_
  rw [Nat.add_sub_cancel]

/-- Two codes whose slots correspond, with the smoothings of matching states, have matching
states. -/
theorem stateCircles_eq_of_equiv {D' : UnorientedDiagram}
    (φ : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (hfree : D.numFreeCircles = D'.numFreeCircles)
    (he : ∀ x, φ (D.edge x) = D'.edge (φ x))
    (hs : ∀ x, φ (D.smoothPartner B x) = D'.smoothPartner B' (φ x)) :
    D.stateCircles B = D'.stateCircles B' := by
  rw [stateCircles, stateCircles, numClassesUnder_congr φ he hs, hfree]

/-- Rotating the slots at each crossing: a crossing turned by an odd amount exchanges its two
smoothings. -/
theorem stateCircles_rotate (k : Fin D.numCrossings → Fin 4)
    (B B' : Finset (Fin D.numCrossings))
    (h : ∀ c, c ∈ B' ↔ Xor (c ∈ B) ((k c : ℕ) % 2 = 1)) :
    (D.rotate k).stateCircles B = D.stateCircles B' := by
  refine stateCircles_eq_of_equiv (D := D.rotate k) (D' := D) (D.rotateSlots k) B B' rfl
    (fun x => (D.rotateSlots k).apply_symm_apply _) ?_
  intro x
  obtain ⟨c, s⟩ : Fin D.numCrossings × Fin 4 := x
  have hc := h c
  refine Prod.ext rfl ?_
  simp only [smoothPartner, rotateSlots]
  show (if c ∈ B then (![3, 2, 1, 0] : Fin 4 → Fin 4) s else ![1, 0, 3, 2] s) + k c =
    if c ∈ B' then (![3, 2, 1, 0] : Fin 4 → Fin 4) (s + k c) else ![1, 0, 3, 2] (s + k c)
  simp only [hc]
  generalize k c = j
  clear hc h
  by_cases hB : c ∈ B <;> simp only [hB, xor_true, xor_false, id, if_true, if_false] <;>
    revert s j <;> decide

theorem IsIso.kauffmanBracket_eq {D' : UnorientedDiagram} (h : D.IsIso D') :
    D.kauffmanBracket = D'.kauffmanBracket := by
  obtain ⟨e, he⟩ := h.exists_stateCircles_eq
  exact Fintype.sum_equiv e.finsetCongr _ _ fun B => by
    simp [he, h.numCrossings_eq]

theorem IsIso.reducedKauffmanBracket_eq {D' : UnorientedDiagram} (h : D.IsIso D') :
    D.reducedKauffmanBracket = D'.reducedKauffmanBracket := by
  obtain ⟨e, he⟩ := h.exists_stateCircles_eq
  exact Fintype.sum_equiv e.finsetCongr _ _ fun B => by
    simp [he, h.numCrossings_eq]

theorem invert_circleValue : invert circleValue = circleValue := by
  simp only [circleValue, map_sub, map_neg, invert_T, neg_neg]
  ring

theorem stateCircles_mirror (B : Finset (Fin D.numCrossings)) :
    D.mirror.stateCircles B = D.stateCircles Bᶜ :=
  stateCircles_rotate _ B _ fun c => by simp [Xor]

theorem compl_term (B : Finset (Fin D.numCrossings)) :
    invert (T ((D.numCrossings : ℤ) - 2 * Bᶜ.card) : ℤ[T;T⁻¹]) =
      T ((D.numCrossings : ℤ) - 2 * B.card) := by
  have hB : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  rw [invert_T, card_compl, Fintype.card_fin]
  congr 1
  push_cast [Nat.cast_sub hB]
  ring

/-- The bracket of the mirror image. -/
theorem kauffmanBracket_mirror : D.mirror.kauffmanBracket = invert D.kauffmanBracket := by
  rw [kauffmanBracket, kauffmanBracket, map_sum]
  simp only [map_mul, map_pow, invert_circleValue]
  refine Fintype.sum_equiv (Equiv.ofBijective _ compl_bijective) _ _
    fun (B : Finset (Fin D.numCrossings)) => ?_
  show _ = invert (T ((D.numCrossings : ℤ) - 2 * Bᶜ.card)) * _
  rw [compl_term]
  exact congrArg (fun c => T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ c)
    (stateCircles_mirror B)

theorem reducedKauffmanBracket_mirror :
    D.mirror.reducedKauffmanBracket = invert D.reducedKauffmanBracket := by
  rw [reducedKauffmanBracket, reducedKauffmanBracket, map_sum]
  simp only [map_mul, map_pow, invert_circleValue]
  refine Fintype.sum_equiv (Equiv.ofBijective _ compl_bijective) _ _
    fun (B : Finset (Fin D.numCrossings)) => ?_
  show _ = invert (T ((D.numCrossings : ℤ) - 2 * Bᶜ.card)) * _
  rw [compl_term]
  exact congrArg (fun c => T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ (c - 1))
    (stateCircles_mirror B)

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The two normalisations of the Jones polynomial agree under `T = a⁻²`. -/
theorem jonesToBracketVariable_jonesPolynomial :
    jonesToBracketVariable D.jonesPolynomial = D.jonesPolynomialA := by
  simp only [jonesPolynomial, jonesPolynomialA, UnorientedDiagram.reducedKauffmanBracket, map_mul,
    map_sum, map_pow, jonesToBracketVariable_circle, jonesToBracketVariable_T,
    jonesToBracketVariable_C, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have hs : (-3 * D.writhe).negOnePow = D.writhe.negOnePow :=
    Int.negOnePow_eq_iff _ _ |>.2 ⟨-2 * D.writhe, by ring⟩
  have hn : D.numPositive + D.numNegative = D.numCrossings := by
    simpa [numPositive, numNegative, Bool.not_eq_true] using
      card_filter_add_card_filter_not (s := univ) (fun c => D.isPositive c = true)
  have he : -2 * ((D.numPositive : ℤ) - 2 * D.numNegative + B.card) =
      -3 * D.writhe + ((D.numCrossings : ℤ) - 2 * B.card) := by
    rw [D.writhe_eq_sub]
    linarith [show (D.numPositive : ℤ) + D.numNegative = D.numCrossings from by exact_mod_cast hn]
  rw [hs, he, T_add]
  ring

/-- The Jones polynomial from the bracket: `δ V = (-A³)^(-w) ⟨D⟩` with `T = A⁻²`. -/
theorem circleValue_mul_jonesToBracketVariable
    (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0) :
    circleValue * jonesToBracketVariable D.jonesPolynomial =
      C ((D.writhe.negOnePow : ℤˣ) : ℤ) * T (-3 * D.writhe) * D.kauffmanBracket := by
  have hs : (-3 * D.writhe).negOnePow = D.writhe.negOnePow :=
    Int.negOnePow_eq_iff _ _ |>.2 ⟨-2 * D.writhe, by ring⟩
  rw [jonesToBracketVariable_jonesPolynomial, jonesPolynomialA, hs,
    ← UnorientedDiagram.circleValue_mul_reducedKauffmanBracket h]
  ring

theorem jonesPolynomial_circles (n : ℕ) :
    (circles n).jonesPolynomial = (-T 1 - T (-1)) ^ (n - 1) := by
  apply jonesToBracketVariable_injective
  rw [jonesToBracketVariable_jonesPolynomial, map_pow, jonesToBracketVariable_circle,
    jonesPolynomialA]
  have hw : (circles n).writhe = 0 := Finset.sum_eq_zero fun c _ => c.elim0
  simp only [hw, mul_zero, Int.negOnePow_zero, Units.val_one, map_one, one_mul, T_zero]
  exact UnorientedDiagram.reducedKauffmanBracket_circles n

/-- A disjoint circle multiplies the Jones polynomial of a non-empty diagram by `-T - T⁻¹`. -/
theorem jonesPolynomial_addCircle (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0) :
    D.addCircle.jonesPolynomial = (-T 1 - T (-1)) * D.jonesPolynomial := by
  apply jonesToBracketVariable_injective
  rw [map_mul, jonesToBracketVariable_circle, D.circleValue_mul_jonesToBracketVariable h,
    jonesToBracketVariable_jonesPolynomial, jonesPolynomialA]
  have hs : (-3 * D.writhe).negOnePow = D.writhe.negOnePow :=
    Int.negOnePow_eq_iff _ _ |>.2 ⟨-2 * D.writhe, by ring⟩
  rw [← hs, ← UnorientedDiagram.reducedKauffmanBracket_addCircle]
  rfl

theorem IsIso.jonesPolynomialA_eq {D D' : LinkDiagram} (h : D.IsIso D') :
    D.jonesPolynomialA = D'.jonesPolynomialA := by
  rw [jonesPolynomialA, jonesPolynomialA, h.writhe_eq, h.toUnoriented.reducedKauffmanBracket_eq]

theorem IsIso.jonesPolynomial_eq {D D' : LinkDiagram} (h : D.IsIso D') :
    D.jonesPolynomial = D'.jonesPolynomial :=
  jonesToBracketVariable_injective <| by
    rw [jonesToBracketVariable_jonesPolynomial, jonesToBracketVariable_jonesPolynomial,
      h.jonesPolynomialA_eq]

theorem writhe_mirror : D.mirror.writhe = -D.writhe := by
  simp only [writhe, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp [sign, mirror]
  cases D.isPositive c <;> simp

/-- The bracket of the mirror image does not depend on how the slots are numbered. -/
theorem reducedKauffmanBracket_mirror :
    D.mirror.reducedKauffmanBracket = invert D.reducedKauffmanBracket := by
  rw [← UnorientedDiagram.reducedKauffmanBracket_mirror]
  refine Fintype.sum_congr _ _ fun (B : Finset (Fin D.numCrossings)) => ?_
  refine congrArg (fun c => T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ (c - 1)) ?_
  rw [UnorientedDiagram.stateCircles_mirror]
  refine UnorientedDiagram.stateCircles_rotate _ B _ fun c => ?_
  by_cases h : D.isPositive c <;> simp [h, Xor]

/-- The mirror image has `V(t⁻¹)`. -/
theorem jonesPolynomialA_mirror : D.mirror.jonesPolynomialA = invert D.jonesPolynomialA := by
  rw [jonesPolynomialA, jonesPolynomialA, writhe_mirror, reducedKauffmanBracket_mirror,
    map_mul, map_mul, invert_C, invert_T, mul_neg, Int.negOnePow_neg]

theorem jonesPolynomial_mirror : D.mirror.jonesPolynomial = invert D.jonesPolynomial := by
  apply jonesToBracketVariable_injective
  rw [jonesToBracketVariable_jonesPolynomial, jonesPolynomialA_mirror,
    ← jonesToBracketVariable_jonesPolynomial]
  suffices h : invert.toAlgHom.comp jonesToBracketVariable =
      jonesToBracketVariable.comp invert.toAlgHom from AlgHom.congr_fun h _
  ext n
  simp [jonesToBracketVariable_T]

/-- Reversing every component changes nothing. -/
theorem jonesPolynomial_reverse : D.reverse.jonesPolynomial = D.jonesPolynomial := by
  apply jonesToBracketVariable_injective
  rw [jonesToBracketVariable_jonesPolynomial, jonesToBracketVariable_jonesPolynomial,
    jonesPolynomialA, jonesPolynomialA]
  show _ * T (-3 * D.writhe) * _ = _
  refine congrArg₂ (· * ·) rfl (Fintype.sum_congr _ _ fun (B : Finset (Fin D.numCrossings)) => ?_)
  exact congrArg (fun c => T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ (c - 1))
    (UnorientedDiagram.stateCircles_rotate _ B B fun c => by simp [Xor])

end LinkDiagram

end Canon
