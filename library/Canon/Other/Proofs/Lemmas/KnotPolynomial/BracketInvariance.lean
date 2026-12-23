import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TriangleSum

/-!
# Invariance of the bracket and of the Jones polynomial of a diagram

The Kauffman bracket is invariant under regular isotopy and multiplies by `-A ^ (±3)` at a kink,
so that the Jones polynomial of a diagram, in both variables, and the unnormalised Jones
polynomial are invariant under Reidemeister equivalence. The proofs run through the sum over
states with arbitrary weights.
-/

namespace Canon

open LaurentPolynomial Finset

/-- The weights of the bracket satisfy the relation that the second move needs. -/
theorem circleValue_relation :
    (T 1 * T (-1) * circleValue + T 1 ^ 2 + T (-1) ^ 2 : ℤ[T;T⁻¹]) = 0 := by
  simp only [circleValue, T_pow, ← T_add, mul_sub, mul_neg]
  norm_num
  ring

theorem kink_factor_even : (T 1 * circleValue + T (-1) : ℤ[T;T⁻¹]) = -T 3 := by
  simp only [circleValue, mul_sub, mul_neg, ← T_add]
  norm_num

theorem kink_factor_odd : (T 1 + T (-1) * circleValue : ℤ[T;T⁻¹]) = -T (-3) := by
  simp only [circleValue, mul_sub, mul_neg, ← T_add]
  norm_num
  ring

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

theorem numComponents_ne_zero_iff (D : UnorientedDiagram) :
    D.numComponents ≠ 0 ↔ D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0 := by
  by_cases hn : D.numCrossings = 0
  · have : IsEmpty (Fin D.numCrossings) := by rw [hn]; infer_instance
    simp [numComponents, hn, numClassesUnder, univ_eq_empty]
  · have : 0 < numClassesUnder D.edge D.opposite :=
      card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨0, Nat.pos_of_ne_zero hn⟩, 0))⟩
    simp only [numComponents, hn, ne_eq, not_false_iff, true_or, iff_true]
    omega

theorem reducedKauffmanBracket_of_empty (hn : D.numCrossings = 0) (hf : D.numFreeCircles = 0) :
    D.reducedKauffmanBracket = 1 := by
  have : IsEmpty (Fin D.numCrossings) := by rw [hn]; infer_instance
  rw [reducedKauffmanBracket, sum_state_eq_of_isEmpty]
  simp [stateCircles, numClassesUnder, univ_eq_empty, hn, hf]

/-- A kink multiplies the bracket by `-A³` or `-A⁻³`, according to its sign. -/
theorem IsKink.kauffmanBracket_eq {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hk : D.IsKink c s)
    (he : D.IsErasure {c} D' e) :
    D.kauffmanBracket = (if (s : ℕ) % 2 = 0 then -T 3 else -T (-3)) * D'.kauffmanBracket := by
  rw [kauffmanBracket_eq_smoothingSum, kauffmanBracket_eq_smoothingSum, hk.smoothingSum_eq he,
    kink_factor_even, kink_factor_odd]

theorem IsReidemeisterTwo.kauffmanBracket_eq (h : D.IsReidemeisterTwo D') :
    D.kauffmanBracket = D'.kauffmanBracket := by
  obtain ⟨c, d, s, t, e, hk, he⟩ := h
  rw [kauffmanBracket_eq_smoothingSum, kauffmanBracket_eq_smoothingSum,
    hk.smoothingSum_eq circleValue_relation he, ← T_add]
  norm_num

theorem IsReidemeisterThree.kauffmanBracket_eq (h : D.IsReidemeisterThree D') :
    D.kauffmanBracket = D'.kauffmanBracket := by
  rw [kauffmanBracket_eq_smoothingSum, kauffmanBracket_eq_smoothingSum,
    h.smoothingSum_eq circleValue_relation]

/-- The bracket is invariant under regular isotopy. -/
theorem RegularEquiv.kauffmanBracket_eq (h : D.RegularEquiv D') :
    D.kauffmanBracket = D'.kauffmanBracket :=
  eqvGen_planarStep_invariant kauffmanBracket (fun _ _ h => h.kauffmanBracket_eq)
    (fun _ _ h => by rcases h with h | h <;> exact h.kauffmanBracket_eq) h

theorem reducedKauffmanBracket_eq_of_eq (hc : D.numComponents = D'.numComponents) {r : ℤ[T;T⁻¹]}
    (h : D.kauffmanBracket = r * D'.kauffmanBracket) (hne : D.numComponents ≠ 0) :
    D.reducedKauffmanBracket = r * D'.reducedKauffmanBracket := by
  refine mul_left_cancel₀ circleValue_ne_zero ?_
  rw [mul_left_comm, circleValue_mul_reducedKauffmanBracket (D.numComponents_ne_zero_iff.1 hne),
    circleValue_mul_reducedKauffmanBracket (D'.numComponents_ne_zero_iff.1 (hc ▸ hne)), h]

theorem IsKink.reducedKauffmanBracket_eq {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hk : D.IsKink c s)
    (he : D.IsErasure {c} D' e) :
    D.reducedKauffmanBracket =
      (if (s : ℕ) % 2 = 0 then -T 3 else -T (-3)) * D'.reducedKauffmanBracket :=
  reducedKauffmanBracket_eq_of_eq he.numComponents_eq.symm (hk.kauffmanBracket_eq he)
    (D.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne'))

/-- The reduced bracket is invariant under regular isotopy. -/
theorem RegularEquiv.reducedKauffmanBracket_eq (h : D.RegularEquiv D') :
    D.reducedKauffmanBracket = D'.reducedKauffmanBracket := by
  by_cases hne : D.numComponents = 0
  · have hne' := h.numComponents_eq ▸ hne
    obtain ⟨hn, hf⟩ := not_or.1 (mt D.numComponents_ne_zero_iff.2 (not_not.2 hne))
    obtain ⟨hn', hf'⟩ := not_or.1 (mt D'.numComponents_ne_zero_iff.2 (not_not.2 hne'))
    rw [reducedKauffmanBracket_of_empty (not_not.1 hn) (not_not.1 hf),
      reducedKauffmanBracket_of_empty (not_not.1 hn') (not_not.1 hf')]
  · simpa using reducedKauffmanBracket_eq_of_eq h.numComponents_eq (r := 1)
      (by simpa using h.kauffmanBracket_eq) hne

end UnorientedDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram} {R : Type*} [CommRing R] {a b d p m : R}

theorem prod_isPositive_eq_mul {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsErasure S D'.toUnorientedDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) (f : Bool → R) :
    ∏ c, f (D.isPositive c) = (∏ c ∈ S, f (D.isPositive c)) * ∏ x, f (D'.isPositive x) := by
  classical
  have hS : Sᶜ = Finset.univ.image e := by
    ext c
    simpa [eq_comm] using (h.mem_range c).symm
  rw [← prod_mul_prod_compl S, hS, prod_image fun x _ y _ hxy => h.injective hxy]
  simp [hsign]

theorem IsIso.prod_mul_smoothingSum_eq (h : D.IsIso D') (f : Bool → R) :
    (∏ c, f (D.isPositive c)) * D.smoothingSum a b d =
      (∏ c, f (D'.isPositive c)) * D'.smoothingSum a b d := by
  obtain ⟨e, he⟩ := h.toUnoriented.exists_stateCircles_eq
  obtain ⟨-, e', hsign, -⟩ := id h
  congr 1
  · exact Fintype.prod_equiv e' _ _ fun c => by rw [hsign]
  · exact Fintype.sum_equiv e.finsetCongr _ _ fun B => by
      simp [he, h.toUnoriented.numCrossings_eq]

/-- A state sum corrected by a factor for each crossing, inverse to that of a kink of its sign,
is invariant under Reidemeister equivalence. -/
theorem ReidemeisterEquiv.prod_mul_smoothingSum_eq (hab : a * b * d + a ^ 2 + b ^ 2 = 0)
    (hp : p * (a * d + b) = 1) (hm : m * (a + b * d) = 1) (hpm : p * m * (a * b) = 1)
    (h : D.ReidemeisterEquiv D') :
    (∏ c, bif D.isPositive c then p else m) * D.smoothingSum a b d =
      (∏ c, bif D'.isPositive c then p else m) * D'.smoothingSum a b d := by
  refine eqvGen_planarStep_invariant
    (fun E => (∏ c, bif E.isPositive c then p else m) * E.smoothingSum a b d)
    (fun _ _ h => h.prod_mul_smoothingSum_eq fun x => bif x then p else m) (fun E E' hE => ?_) h
  rcases hE with hE | hE | hE
  · obtain ⟨c, s, e, hk, he, hsign⟩ := hE
    rw [prod_isPositive_eq_mul he hsign (fun x => bif x then p else m), prod_singleton,
      hk.smoothingSum_eq he, isPositive_of_isKink hk]
    have key : (bif decide ((s : ℕ) % 2 = 0) then p else m) *
        (if (s : ℕ) % 2 = 0 then a * d + b else a + b * d) = 1 := by
      split_ifs with hs <;> simp [hs, hp, hm]
    linear_combination (∏ x, bif E'.isPositive x then p else m) *
      E'.smoothingSum a b d * key
  · obtain ⟨c, c', s, t, e, hk, he, hsign⟩ := hE
    rw [prod_isPositive_eq_mul he hsign (fun x => bif x then p else m), prod_pair hk.1,
      hk.smoothingSum_eq hab he, isPositive_of_isBigon hk]
    have key : (bif E.isPositive c then p else m) * (bif !E.isPositive c then p else m) =
        p * m := by
      cases E.isPositive c <;> simp [mul_comm]
    rw [key]
    linear_combination (∏ x, bif E'.isPositive x then p else m) *
      E'.smoothingSum a b d * hpm
  · have h3 := hE.toUnoriented.smoothingSum_eq hab
    obtain ⟨-, u, v, w, s, t, r, e, -, hsign, -⟩ := hE
    rw [h3, Fintype.prod_equiv e (fun c => bif E.isPositive c then p else m)
      (fun c => bif E'.isPositive c then p else m) fun c => by rw [hsign]]

theorem prod_bif_isPositive (D : LinkDiagram) (p m : R) :
    (∏ c, bif D.isPositive c then p else m) = p ^ D.numPositive * m ^ D.numNegative := by
  simp only [cond_eq_ite, prod_ite, prod_const, numPositive, numNegative, Bool.not_eq_true]

/-- The factor `(-A³) ^ (-w)` is a product over the crossings. -/
theorem writheFactor_eq_prod (D : LinkDiagram) :
    C ((D.writhe.negOnePow : ℤˣ) : ℤ) * T (-3 * D.writhe) =
      ∏ c, bif D.isPositive c then -T (-3) else (-T 3 : ℤ[T;T⁻¹]) := by
  rw [prod_bif_isPositive, D.writhe_eq_sub, Int.negOnePow_sub, neg_pow (T (-3) : ℤ[T;T⁻¹]),
    neg_pow (T 3 : ℤ[T;T⁻¹]), T_pow, T_pow]
  have hs : ∀ n : ℕ, ((((n : ℤ).negOnePow : ℤˣ) : ℤ)) = (-1) ^ n := fun n => by
    simp [Int.negOnePow_def]
  rw [Units.val_mul, hs, hs, map_mul, map_pow, map_pow, map_neg, map_one]
  rw [show -3 * ((D.numPositive : ℤ) - D.numNegative) =
    (D.numPositive : ℤ) * -3 + D.numNegative * 3 by ring, T_add]
  ring

/-- The bracket with the writhe factor is invariant under Reidemeister equivalence. -/
theorem ReidemeisterEquiv.writheFactor_mul_kauffmanBracket_eq (h : D.ReidemeisterEquiv D') :
    C ((D.writhe.negOnePow : ℤˣ) : ℤ) * T (-3 * D.writhe) * D.kauffmanBracket =
      C ((D'.writhe.negOnePow : ℤˣ) : ℤ) * T (-3 * D'.writhe) * D'.kauffmanBracket := by
  rw [writheFactor_eq_prod, writheFactor_eq_prod,
    UnorientedDiagram.kauffmanBracket_eq_smoothingSum,
    UnorientedDiagram.kauffmanBracket_eq_smoothingSum]
  refine h.prod_mul_smoothingSum_eq circleValue_relation ?_ ?_ ?_
  · rw [kink_factor_even, neg_mul_neg, ← T_add]; norm_num
  · rw [kink_factor_odd, neg_mul_neg, ← T_add]; norm_num
  · rw [neg_mul_neg, ← T_add, ← T_add, ← T_add]; norm_num

/-- The Jones polynomial in the variable of the bracket is an invariant of Reidemeister
equivalence. -/
theorem ReidemeisterEquiv.jonesPolynomialA_eq (h : D.ReidemeisterEquiv D') :
    D.jonesPolynomialA = D'.jonesPolynomialA := by
  by_cases hne : D.numComponents = 0
  · have hne' := h.numComponents_eq ▸ hne
    obtain ⟨hn, hf⟩ := not_or.1 (mt D.numComponents_ne_zero_iff.2 (not_not.2 hne))
    obtain ⟨hn', hf'⟩ := not_or.1 (mt D'.numComponents_ne_zero_iff.2 (not_not.2 hne'))
    have hw : ∀ E : LinkDiagram, E.numCrossings = 0 → E.writhe = 0 := fun E hE => by
      have : IsEmpty (Fin E.numCrossings) := by rw [hE]; infer_instance
      simp [writhe]
    simp only [jonesPolynomialA, hw D (not_not.1 hn), hw D' (not_not.1 hn'),
      UnorientedDiagram.reducedKauffmanBracket_of_empty (not_not.1 hn) (not_not.1 hf),
      UnorientedDiagram.reducedKauffmanBracket_of_empty (not_not.1 hn') (not_not.1 hf')]
  · refine mul_left_cancel₀ circleValue_ne_zero ?_
    rw [← jonesToBracketVariable_jonesPolynomial, ← jonesToBracketVariable_jonesPolynomial,
      D.circleValue_mul_jonesToBracketVariable (D.numComponents_ne_zero_iff.1 hne),
      D'.circleValue_mul_jonesToBracketVariable
        (D'.numComponents_ne_zero_iff.1 (h.numComponents_eq ▸ hne))]
    exact h.writheFactor_mul_kauffmanBracket_eq

/-- The Jones polynomial is an invariant of Reidemeister equivalence. -/
theorem ReidemeisterEquiv.jonesPolynomial_eq (h : D.ReidemeisterEquiv D') :
    D.jonesPolynomial = D'.jonesPolynomial :=
  jonesToBracketVariable_injective <| by
    rw [jonesToBracketVariable_jonesPolynomial, jonesToBracketVariable_jonesPolynomial,
      h.jonesPolynomialA_eq]

/-- The unnormalised Jones polynomial is an invariant of Reidemeister equivalence. -/
theorem ReidemeisterEquiv.unnormalizedJones_eq (h : D.ReidemeisterEquiv D') :
    D.unnormalizedJones = D'.unnormalizedJones := by
  have factor : ∀ E : LinkDiagram, E.unnormalizedJones =
      (∏ c, bif E.isPositive c then T 1 else (-T (-2) : ℤ[T;T⁻¹])) *
        E.smoothingSum 1 (-T 1) (T 1 + T (-1)) := fun E => by
    rw [unnormalizedJones, prod_bif_isPositive, neg_pow (T (-2) : ℤ[T;T⁻¹]), T_pow, T_pow,
      UnorientedDiagram.khovanovBracket_eq_smoothingSum,
      show (E.numPositive : ℤ) - 2 * E.numNegative =
        (E.numPositive : ℤ) * 1 + E.numNegative * -2 by ring, T_add]
    ring
  rw [factor, factor]
  refine h.prod_mul_smoothingSum_eq ?_ ?_ ?_ ?_
  all_goals
    simp only [mul_add, neg_mul, mul_neg, one_mul, mul_one, one_pow, neg_sq, T_pow,
      ← T_add]
    norm_num

end LinkDiagram

end Canon
