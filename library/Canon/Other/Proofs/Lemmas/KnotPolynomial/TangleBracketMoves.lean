import Canon.Other.Proofs.KnotPolynomial.TangleBracket
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveSigns
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentTopTerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TriangleSum

/-!
# The bracket of a tangle code under the Reidemeister moves

The state sum of a code closed up by a pairing of the ends is a combination of the coefficients of
the bracket with the powers `δ ^ loops`; as two different pairings form fewer circles than a
pairing with itself, the sums over all pairings determine the coefficients. So the moves keep the
normalised bracket of a tangle because they keep the state sums of link codes.
-/

noncomputable section

namespace Canon

open LaurentPolynomial Finset

/-- Pairings are summed over. -/
local instance (b : ℕ) : Fintype (EndPairing b) := Fintype.ofFinite _

/-- The values against all pairings determine a combination of pairings. -/
theorem EndPairing.eq_zero_of_sum_mul_pow_loops {b : ℕ} (x : EndPairing b → ℤ[T;T⁻¹])
    (h : ∀ Q, ∑ P, x P * (T 1 + T (-1)) ^ EndPairing.loops P Q = 0) (P : EndPairing b) :
    x P = 0 := by
  classical
  by_contra hP
  let s : Finset ℤ := univ.biUnion fun P => (x P).coeff.support
  obtain ⟨k, hk⟩ : (x P).coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun h0 => hP ?_
    ext i
    simp [h0]
  have hs : s.Nonempty := ⟨k, mem_biUnion.2 ⟨P, mem_univ _, hk⟩⟩
  obtain ⟨P₀, -, hP₀⟩ := mem_biUnion.1 (s.max'_mem hs)
  set M := s.max' hs
  set L : ℤ := (EndPairing.loops P₀ P₀ : ℤ)
  have hx : ∀ P, HasTopTerm (x P) M ((x P).coeff M) := fun P =>
    ⟨fun e he => by
      by_contra hne
      exact absurd (s.le_max' e (mem_biUnion.2 ⟨P, mem_univ _, Finsupp.mem_support_iff.2 hne⟩))
        (not_le.2 he), rfl⟩
  have hd : HasTopTerm (T 1 + T (-1) : ℤ[T;T⁻¹]) 1 1 := by
    simpa using (hasTopTerm_C_mul_T (1 : ℤ) 1).add
      ((hasTopTerm_C_mul_T (1 : ℤ) (-1)).of_lt (by norm_num))
  have hterm : ∀ P ∈ (univ : Finset (EndPairing b)), HasTopTerm
      (x P * (T 1 + T (-1)) ^ EndPairing.loops P P₀) (M + L)
      (if P = P₀ then (x P).coeff M else 0) := by
    intro P _
    have hP' := (hx P).mul (hd.pow (EndPairing.loops P P₀))
    rw [one_pow, mul_one, mul_one] at hP'
    split_ifs with hPP
    · subst hPP
      exact hP'
    · refine hP'.of_lt ?_
      have := EndPairing.loops_lt hPP
      omega
  have htop := (hasTopTerm_sum univ hterm).2
  rw [h P₀] at htop
  simp at htop
  exact Finsupp.mem_support_iff.1 hP₀ htop.symm

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {R : Type*} [CommRing R] (D : UnorientedVirtualTangleDiagram b)

open Classical in
/-- The part of the state sum of the states whose paths join the ends as `P` does. -/
def pairingSum (u v d : R) (P : EndPairing b) : R :=
  ∑ B : Finset (Fin D.numCrossings),
    if ∀ i, generatedSetoid D.edge (D.smoothPartner B) (.inr i) (.inr (P.1 i)) then
      u ^ (D.numCrossings - B.card) * v ^ B.card *
        d ^ (D.numClosed (D.smoothPartner B) + D.numFreeCircles)
    else 0

/-- The state sum of a closed-up code, from the coefficients of the pairings. -/
theorem smoothingSum_closeUp (u v d : R) (Q : EndPairing b) :
    (D.closeUp Q).smoothingSum u v d =
      (v + u * d) ^ b * ∑ P, D.pairingSum u v d P * d ^ EndPairing.loops P Q := by
  classical
  let σ : Finset (Fin D.numCrossings) × Finset (Fin b) ≃ Finset (Fin (D.numCrossings + b)) :=
    Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr
  have hl : ∀ B X c, Fin.castAdd b c ∈ σ (B, X) ↔ c ∈ B := fun B X c =>
    (Finset.mem_map' finSumFinEquiv.toEmbedding (a := .inl c)).trans Finset.inl_mem_disjSum
  have hr : ∀ B X i, Fin.natAdd D.numCrossings i ∈ σ (B, X) ↔ i ∈ X := fun B X i =>
    (Finset.mem_map' finSumFinEquiv.toEmbedding (a := .inr i)).trans Finset.inr_mem_disjSum
  have hcard : ∀ B X, (σ (B, X)).card = B.card + X.card := fun B X =>
    (Finset.card_map _).trans (Finset.card_disjSum B X)
  have hcirc : ∀ B X, (D.closeUp Q).stateCircles (σ (B, X)) =
      EndPairing.loops ((isPartner_smoothPartner B).endPairing Q) Q +
        (D.numClosed (D.smoothPartner B) + D.numFreeCircles) + (b - X.card) := by
    intro B X
    have hp := D.isPartner_smoothPartner B
    have h := hp.card_closeUp Q (g := (D.closeUp Q).smoothPartner (σ (B, X))) (A := Xᶜ)
      (π := fun i => if i ∈ X then ![3, 2, 1, 0] else ![1, 0, 3, 2]) ?_ ?_ ?_
    · rw [hp.card_pairPartner Q, card_compl, Fintype.card_fin] at h
      rw [UnorientedDiagram.stateCircles, numClassesUnder_eq_card_quotient
        (D.closeUp Q).edge.injective ((D.closeUp Q).smoothPartner_involutive _).injective]
      show Nat.card (Quotient (generatedSetoid (D.closeEdge Q) _)) + D.numFreeCircles = _
      rw [h]
      omega
    · rintro ⟨c, s⟩
      simp [UnorientedDiagram.smoothPartner, smoothPartner, closePlace, hl]
    · intro i r
      by_cases hi : i ∈ X <;> simp [UnorientedDiagram.smoothPartner, hr, hi]
    · intro i
      by_cases hi : i ∈ X <;> simp [hi]
  have hsum : ∀ B : Finset (Fin D.numCrossings),
      ∑ P, (if ∀ i, generatedSetoid D.edge (D.smoothPartner B) (.inr i) (.inr (P.1 i)) then
          u ^ (D.numCrossings - B.card) * v ^ B.card *
            d ^ (D.numClosed (D.smoothPartner B) + D.numFreeCircles) else 0) *
          d ^ EndPairing.loops P Q =
        u ^ (D.numCrossings - B.card) * v ^ B.card *
          d ^ (D.numClosed (D.smoothPartner B) + D.numFreeCircles) *
          d ^ EndPairing.loops ((isPartner_smoothPartner B).endPairing Q) Q := by
    intro B
    have hp := D.isPartner_smoothPartner B
    rw [sum_eq_single (hp.endPairing Q) (fun P _ hP => ?_) (by simp), if_pos (hp.rel_endPairing Q)]
    rw [if_neg fun hh => hP (hp.endPairing_eq Q hh).symm, zero_mul]
  rw [UnorientedDiagram.smoothingSum]
  simp only [pairingSum, sum_mul]
  rw [sum_comm (γ := EndPairing b)]
  simp only [hsum]
  rw [← Fintype.sum_equiv σ (fun x => u ^ (D.numCrossings + b - (σ x).card) * v ^ (σ x).card *
      d ^ (D.closeUp Q).stateCircles (σ x))
    (fun B => u ^ ((D.closeUp Q).numCrossings - B.card) * v ^ B.card *
      d ^ (D.closeUp Q).stateCircles B) (fun _ => rfl), Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have hbin : ∑ X : Finset (Fin b), v ^ X.card * (u * d) ^ (b - X.card) = (v + u * d) ^ b := by
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin b) v (u * d)
  rw [← hbin, sum_mul]
  refine sum_congr rfl fun X _ => ?_
  have h₁ : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  have h₂ : X.card ≤ b := by simpa using X.card_le_univ
  rw [hcard, hcirc, show D.numCrossings + b - (B.card + X.card) =
    (D.numCrossings - B.card) + (b - X.card) by omega]
  simp only [pow_add, mul_pow]
  ring

variable {D} {D' : UnorientedVirtualTangleDiagram b}

/-- Codes whose closed-up state sums agree up to factors have coefficients that agree up to the
same factors. -/
theorem pairingSum_eq_of_closeUp {k k' : ℤ[T;T⁻¹]}
    (h : ∀ Q, k * (D.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1)) =
      k' * (D'.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1))) (P : EndPairing b) :
    k * D.pairingSum 1 (-T (-1)) (T 1 + T (-1)) P =
      k' * D'.pairingSum 1 (-T (-1)) (T 1 + T (-1)) P := by
  refine sub_eq_zero.1 (EndPairing.eq_zero_of_sum_mul_pow_loops
    (fun P => k * D.pairingSum 1 (-T (-1)) (T 1 + T (-1)) P -
      k' * D'.pairingSum 1 (-T (-1)) (T 1 + T (-1)) P) (fun Q => ?_) P)
  have hh := h Q
  have hone : (-T (-1) + 1 * (T 1 + T (-1)) : ℤ[T;T⁻¹]) = T 1 := by ring
  rw [smoothingSum_closeUp, smoothingSum_closeUp, hone, mul_left_comm k, mul_left_comm k'] at hh
  have hcancel := ((isUnit_T (R := ℤ) 1).pow b).mul_left_cancel hh
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  rw [hcancel, sub_self]

variable {n m : ℕ}

open Classical in
/-- The circles of a resolution are the circles of the code that meet no end. -/
theorem stateCircles_eq_numClosed (D : UnorientedVirtualTangleDiagram b)
    (B : Finset (Fin D.numCrossings)) :
    D.stateCircles B = D.numClosed (D.smoothPartner B) + D.numFreeCircles := by
  have hg := (isPartner_smoothPartner (D := D) B).involutive.injective
  set K := generatedSetoid D.edge (D.smoothPartner B)
  set C := closureUnder D.edge (D.smoothPartner B)
  have hmem : ∀ {x y}, y ∈ C x ↔ K x y := fun {x y} => mem_closureUnder_iff D.edge.injective hg
  have hC : ∀ {x y}, K x y → C x = C y := fun {x y} hxy => by
    ext z
    rw [hmem, hmem]
    exact ⟨fun hz => .trans _ _ _ (.symm _ _ hxy) hz, fun hz => .trans _ _ _ hxy hz⟩
  rw [stateCircles, numClosed, Nat.add_right_cancel_iff, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  let F : {q : Quotient K // ∀ i, q ≠ Quotient.mk _ (.inr i)} →
      ↥((univ.image C).filter fun S => ∀ i, Sum.inr i ∉ S) := fun q =>
    ⟨Quotient.lift C (fun _ _ => hC) q.1, by
      obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn with | _ x => ?_
      exact mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x),
        fun i hi => hq i (Quotient.sound (hmem.1 hi))⟩⟩
  refine (Nat.card_eq_of_bijective F ⟨?_, ?_⟩).symm
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    induction p using Quotient.inductionOn with | _ x => ?_
    induction q using Quotient.inductionOn with | _ y => ?_
    have hxy : C x = C y := congrArg Subtype.val hpq
    exact Subtype.ext (Quotient.sound (hmem.1 (hxy ▸ hmem.2 (.refl y))))
  · rintro ⟨S, hS⟩
    obtain ⟨hS, hno⟩ := mem_filter.1 hS
    obtain ⟨x, -, rfl⟩ := mem_image.1 hS
    exact ⟨⟨Quotient.mk _ x, fun i hi => hno i (hmem.2 (Quotient.exact hi))⟩, rfl⟩

/-- A planar matching as a pairing of the ends round the boundary of the strip. -/
def toEndPairing (P : PlanarMatching n m) : EndPairing (n + m) :=
  ⟨fun i => stripBoundaryEquiv n m (P.partner ((stripBoundaryEquiv n m).symm i)),
    fun i => by simp,
    fun i h => P.partner_ne _ (((stripBoundaryEquiv n m).eq_symm_apply).2 h)⟩

/-- The bracket has the pairing sums as coefficients. -/
theorem khovanovBracket_eq_sum_pairingSum (D : UnorientedVirtualTangleDiagram (n + m)) :
    D.khovanovBracket = ∑ P : PlanarMatching n m,
      D.pairingSum 1 (-T (-1)) (T 1 + T (-1) : ℤ[T;T⁻¹]) (toEndPairing P) •
        TL.diagram _ P := by
  classical
  rw [khovanovBracket, sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [pairingSum, Finset.sum_smul]
  refine sum_congr rfl fun B _ => ?_
  have hg := (isPartner_smoothPartner (D := D) B).involutive.injective
  have hiff : D.IsResolutionMatching B P ↔ ∀ i, generatedSetoid D.edge (D.smoothPartner B)
      (.inr i) (.inr ((toEndPairing P).1 i)) := by
    constructor
    · intro h i
      have := (h ((stripBoundaryEquiv n m).symm i)).2
      rw [Equiv.apply_symm_apply] at this
      exact (mem_closureUnder_iff D.edge.injective hg).1 this
    · intro h x
      refine ⟨fun he => P.partner_ne x ((stripBoundaryEquiv n m).injective he).symm,
        (mem_closureUnder_iff D.edge.injective hg).2 ?_⟩
      simpa [toEndPairing] using h (stripBoundaryEquiv n m x)
  rw [ite_smul, zero_smul]
  refine if_congr hiff ?_ rfl
  rw [stateCircles_eq_numClosed, one_pow, one_mul, neg_pow (T (-1) : ℤ[T;T⁻¹]), T_pow, mul_neg_one]

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- The normalising factor of a crossing. -/
def crossingFactor (positive : Bool) : ℤ[T;T⁻¹] := bif positive then T (-1) else -T 2

theorem prod_crossingFactor (D : VirtualTangleDiagram b) :
    ∏ c, crossingFactor (D.isPositive c) =
      (-1) ^ D.numNegative * T (2 * (D.numNegative : ℤ) - (D.numPositive : ℤ)) := by
  simp only [crossingFactor, cond_eq_ite, prod_ite, prod_const, numPositive, numNegative,
    Bool.not_eq_true]
  rw [neg_pow (T 2 : ℤ[T;T⁻¹]), T_pow, T_pow, sub_eq_add_neg, T_add, mul_neg_one,
      mul_comm _ (2 : ℤ)]
  ring

theorem prod_crossingFactor_eq_mul {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsErasure S D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    ∏ c, crossingFactor (D.isPositive c) =
      (∏ c ∈ S, crossingFactor (D.isPositive c)) * ∏ x, crossingFactor (D'.isPositive x) := by
  classical
  have hS : Sᶜ = Finset.univ.image e := by
    ext c
    simpa [eq_comm] using (h.2.1 c).symm
  rw [← prod_mul_prod_compl S, hS, prod_image fun x _ y _ hxy => h.1 hxy]
  simp [hsign]

/-- The moves and isomorphisms keep the normalised state sum of every closed-up code. -/
theorem MoveEquiv.prod_mul_smoothingSum_closeUp_eq (h : D.MoveEquiv D') (Q : EndPairing b) :
    (∏ c, crossingFactor (D.isPositive c)) *
        (D.toUnorientedVirtualTangleDiagram.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1)) =
      (∏ c, crossingFactor (D'.isPositive c)) *
        (D'.toUnorientedVirtualTangleDiagram.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1))
            := by
  have h₁ : (T (-1) * T 1 : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; exact T_zero
  have h₂ : (T 2 * T (-1) * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, ← T_add]; exact T_zero
  have hab : (1 * -T (-1) * (T 1 + T (-1)) + 1 ^ 2 + (-T (-1)) ^ 2 : ℤ[T;T⁻¹]) = 0 := by
    linear_combination -h₁
  refine MoveEquiv.induction (r := fun E E' => (∏ c, crossingFactor (E.isPositive c)) *
      (E.toUnorientedVirtualTangleDiagram.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1)) =
      (∏ c, crossingFactor (E'.isPositive c)) *
      (E'.toUnorientedVirtualTangleDiagram.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_ ?_ h
  · intro E E' hE
    obtain ⟨k, hk⟩ := (hE.toUnoriented.closeUp Q).exists_stateCircles_eq
    obtain ⟨-, -, e, hsign, -⟩ := id hE
    congr 1
    · exact Fintype.prod_equiv e _ _ fun c => by rw [hsign]
    · exact Fintype.sum_equiv k.finsetCongr _ _ fun B => by
        simp [hk]
  · rintro E E' - - ⟨-, c, s, e, hk, he, hsign⟩
    rw [prod_crossingFactor_eq_mul he hsign, prod_singleton,
      hk.closeUp.smoothingSum_eq (by simpa using he.closeUp Q), isPositive_of_isKink hk]
    have hp : (T (-1) * (1 * (T 1 + T (-1)) + -T (-1)) : ℤ[T;T⁻¹]) = 1 := by
      linear_combination h₁
    have hm : (-T 2 * (1 + -T (-1) * (T 1 + T (-1))) : ℤ[T;T⁻¹]) = 1 := by
      linear_combination (T 2 : ℤ[T;T⁻¹]) * h₁ + h₂
    have key : crossingFactor (decide ((s : ℕ) % 2 = 0)) *
        (if (s : ℕ) % 2 = 0 then 1 * (T 1 + T (-1)) + -T (-1)
          else 1 + -T (-1) * (T 1 + T (-1))) = 1 := by
      split_ifs with hs <;>
        simp only [crossingFactor, hs, decide_true, decide_false, cond_true, cond_false, hp, hm]
    linear_combination (∏ x, crossingFactor (E'.isPositive x)) *
      (E'.toUnorientedVirtualTangleDiagram.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1)) * key
  · rintro E E' - - ⟨-, c, c', s, t, e, hk, he, hsign⟩
    rw [prod_crossingFactor_eq_mul he hsign, prod_pair hk.1,
      hk.closeUp.smoothingSum_eq hab (by simpa using he.closeUp Q), isPositive_of_isBigon hk]
    have key : crossingFactor (E.isPositive c) * crossingFactor (!E.isPositive c) *
        (1 * -T (-1) : ℤ[T;T⁻¹]) = 1 := by
      cases E.isPositive c <;> simp only [crossingFactor, cond_true, cond_false, Bool.not_true,
        Bool.not_false] <;> linear_combination h₂
    linear_combination (∏ x, crossingFactor (E'.isPositive x)) *
      (E'.toUnorientedVirtualTangleDiagram.closeUp Q).smoothingSum 1 (-T (-1)) (T 1 + T (-1)) * key
  · rintro E E' - - ⟨hfree, -, a, d, c, s, t, u, e, hT, hsign, he⟩
    rw [(closeUp_isReidemeisterThree hfree hT he Q).smoothingSum_eq hab,
      Fintype.prod_equiv e (fun c => crossingFactor (E.isPositive c))
        (fun c => crossingFactor (E'.isPositive c)) fun x => by rw [hsign]]

/-- Equivalence of tangle codes by moves and isomorphisms keeps the normalised bracket. -/
theorem MoveEquiv.normalizedBracket_eq {n m : ℕ} {D D' : VirtualTangleDiagram (n + m)}
    (h : D.MoveEquiv D') : D.normalizedBracket = D'.normalizedBracket := by
  rw [normalizedBracket, normalizedBracket, ← prod_crossingFactor, ← prod_crossingFactor,
    khovanovBracket_eq_sum_pairingSum, khovanovBracket_eq_sum_pairingSum, smul_sum, smul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [smul_smul, smul_smul,
    pairingSum_eq_of_closeUp h.prod_mul_smoothingSum_closeUp_eq (toEndPairing P)]

end VirtualTangleDiagram

end Canon
