import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Periphery
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Unknot
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# The A-polynomial of a twist knot

A non-trivial twist knot is `b(p, ± m)` with `p = |1 ∓ 2 l|` and odd `m < p`, and its reduced
A-polynomial is irreducible over `ℤ` of degree `(p - 1) / 2` in `L`.

## Main result

* `Canon.CharacterVariety.TwistKnot.exists_isReducedKnotAPolynomial`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety.TwistKnot

open Canon.TwistKnot

variable {l : ℤ} {D : UnorientedDiagram}

/-- A knot with a code of `J(2, l)` has such an A-polynomial. -/
theorem exists_isKnotAPolynomial_of_code (hl : l ≠ 0) (hn : relationExponent l ≠ 0)
    (hD : HasTwistCode l D) {L : Link} (hL : L.IsKnot) (h : D.Represents L) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree (relationExponent l) ∧
      IsKnotAPolynomial L.sphereImage ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := by
  have key : ∀ L' : Link, L'.IsKnot → (orientedDiagram hl hD).Represents L' →
      ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree (relationExponent l) ∧
        IsKnotAPolynomial L'.sphereImage
          ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := fun L' hL' ⟨M, hM, hP⟩ => by
    obtain ⟨V⟩ := hP.nonempty_visits
    obtain ⟨B, hB, hd, hA⟩ := exists_isKnotAPolynomial_of_visits hl hD hn
      (hM.numComponents_eq.symm.trans hL') V
    exact ⟨B, hB, hd, (isKnotAPolynomial_iff_of_isIsotopic hM _).2 hA⟩
  rcases h.represents_or_represents_reverse hL (isIso_orientedDiagram hl hD) with h | h
  · exact key _ hL h
  · rw [← Link.sphereImage_reverseComponents L fun _ => true]
    exact key _ hL h

/-- A knot with the mirror image of a code of `J(2, l)` has such an A-polynomial. -/
theorem exists_isKnotAPolynomial_of_mirror_code (hl : l ≠ 0) (hn : relationExponent l ≠ 0)
    (hD : HasTwistCode l D) {L : Link} (hL : L.IsKnot) (h : D.mirror.Represents L) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree (relationExponent l) ∧
      IsKnotAPolynomial L.sphereImage ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := by
  have h2 : D.mirror.mirror.IsIso D :=
    ⟨rfl, Equiv.refl _, fun _ => true, fun (x : Fin D.numCrossings × Fin 4) => by
      have e : ∀ a : Fin 4, a - 1 - 1 + 2 = a := by decide
      show ((D.edge (x.1, x.2 + 1 + 1)).1, (D.edge (x.1, x.2 + 1 + 1)).2 - 1 - 1 + 2) =
        D.edge (x.1, x.2 + 2)
      rw [e, add_assoc]
      rfl⟩
  have key : ∀ L' : Link, L'.IsKnot → (orientedDiagram hl hD).Represents L' →
      ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree (relationExponent l) ∧
        IsKnotAPolynomial L'.mirror.sphereImage
          ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := fun L' hL' ⟨M, hM, hP⟩ => by
    obtain ⟨V⟩ := hP.nonempty_visits
    obtain ⟨B, hB, hd, hA⟩ := exists_isKnotAPolynomial_mirror_of_visits hl hD hn
      (hM.numComponents_eq.symm.trans hL') V
    exact ⟨B, hB, hd, (isKnotAPolynomial_iff_of_isIsotopic hM.mirror _).2 hA⟩
  rcases ((UnorientedDiagram.Represents.mirror h).of_isIso h2).represents_or_represents_reverse
    hL (isIso_orientedDiagram hl hD) with h' | h'
  · simpa [Link.mirror_mirror] using key L.mirror hL h'
  · have hh := key L.mirror.reverse hL h'
    rw [Link.mirror_reverse, Link.mirror_mirror] at hh
    rw [← Link.sphereImage_reverseComponents L fun _ => true]
    exact hh

/-- The degree of the curve is `(p - 1) / 2` with `p = |1 - 2 l|`. -/
theorem rileyDegree_relationExponent (l : ℤ) :
    rileyDegree (relationExponent l) = ((1 - 2 * l).natAbs - 1) / 2 := by
  simp only [rileyDegree, relationExponent, Int.even_iff]
  split_ifs <;> omega

/-- The relation is trivial for `l = 0, 1` only. -/
theorem relationExponent_eq_zero {l : ℤ} (h : relationExponent l = 0) : l = 0 ∨ l = 1 := by
  simp only [relationExponent, Int.even_iff] at h
  split_ifs at h <;> omega

/-- The reduced A-polynomial and the name of a non-trivial twist knot. -/
theorem exists_isReducedKnotAPolynomial {K : Knot} (hK : K.IsTwistKnot) (h : ¬ K.1.IsUnknot) :
    ∃ p m : ℕ, Odd p ∧ Odd m ∧ m < p ∧
      (K.1.IsTwoBridgeOfType p m ∨ K.1.IsTwoBridgeOfType p (-m)) ∧
      ∃ A : ℂ[X][X], IsReducedKnotAPolynomial K.1.sphereImage A ∧
        (∃ B : ℤ[X][X], Irreducible B ∧
          B.map (mapRingHom (Int.castRingHom ℂ)) = A) ∧
        A.natDegree = (p - 1) / 2 := by
  obtain ⟨l, hk | hk⟩ := hK
  · have hl : l ≠ 0 ∧ l ≠ 1 := ⟨fun e => h (isUnknot_of_isDoubleTwist K.2 hk
      (.inl ⟨rfl, .inl e⟩)), fun e => h (isUnknot_of_isDoubleTwist K.2 hk (.inl ⟨rfl, .inr e⟩))⟩
    obtain ⟨B, hB, hd, hA⟩ := exists_isKnotAPolynomial_of_code hl.1
      (fun e => (relationExponent_eq_zero e).elim hl.1 hl.2)
      (hasTwistCode_doubleTwistDiagram hl.1) K.2 hk
    refine ⟨(1 - 2 * l).natAbs, if Even l then (1 - 2 * l).natAbs - l.natAbs else l.natAbs,
      ?_, ?_, ?_, ?_, _, hA, ⟨B, hB, rfl⟩, ?_⟩
    · rw [Int.natAbs_odd, Int.odd_iff]; omega
    · simp only [Int.even_iff]; rw [Nat.odd_iff]; split_ifs <;> omega
    · simp only [Int.even_iff]; split_ifs <;> omega
    · have key : ∀ m : ℤ, ((1 - 2 * l).natAbs : ℤ) ∣ m - l.natAbs →
          K.1.IsTwoBridgeOfType (1 - 2 * l).natAbs m := fun m ⟨d, hd⟩ => by
        refine ⟨[0, 2, -l], hk, ?_⟩
        simp only [Link.IsSchubertPair, continuedFractionPair]
        rcases lt_or_gt_of_ne hl.1 with hneg | hneg
        · refine .inl ⟨?_, .inl ⟨d, ?_⟩⟩ <;> [omega; (rw [← hd]; omega)]
        · refine .inr ⟨?_, .inl ⟨d, ?_⟩⟩ <;> [omega; (rw [← hd]; omega)]
      split_ifs
      · exact .inr (key _ ⟨-1, by rw [Nat.cast_sub (by omega)]; ring⟩)
      · exact .inl (key _ ⟨0, by simp⟩)
    · rw [natDegree_map_eq_of_injective (map_injective _ Int.cast_injective), hd,
        rileyDegree_relationExponent]
  · have hl : l ≠ 0 ∧ l ≠ -1 := ⟨fun e => h (isUnknot_of_isDoubleTwist K.2 hk
      (.inr ⟨rfl, .inl e⟩)), fun e => h (isUnknot_of_isDoubleTwist K.2 hk (.inr ⟨rfl, .inr e⟩))⟩
    obtain ⟨D, hD, hiso⟩ := exists_hasTwistCode_neg_two hl.1
    obtain ⟨B, hB, hd, hA⟩ := exists_isKnotAPolynomial_of_mirror_code (neg_ne_zero.2 hl.1)
      (fun e => (relationExponent_eq_zero e).elim (neg_ne_zero.2 hl.1)
        fun e' => hl.2 (neg_eq_iff_eq_neg.1 e'))
      hD K.2 (UnorientedDiagram.Represents.of_isIso hk hiso.symm)
    refine ⟨(1 + 2 * l).natAbs, if Even l then (1 + 2 * l).natAbs - l.natAbs else l.natAbs,
      ?_, ?_, ?_, ?_, _, hA, ⟨B, hB, rfl⟩, ?_⟩
    · rw [Int.natAbs_odd, Int.odd_iff]; omega
    · simp only [Int.even_iff]; rw [Nat.odd_iff]; split_ifs <;> omega
    · simp only [Int.even_iff]; split_ifs <;> omega
    · have key : ∀ m : ℤ, ((1 + 2 * l).natAbs : ℤ) ∣ m + l.natAbs →
          K.1.IsTwoBridgeOfType (1 + 2 * l).natAbs m := fun m ⟨d, hd⟩ => by
        refine ⟨[0, -2, -l], hk, ?_⟩
        simp only [Link.IsSchubertPair, continuedFractionPair]
        rcases lt_or_gt_of_ne hl.1 with hneg | hneg
        · refine .inr ⟨?_, .inl ⟨d, ?_⟩⟩ <;> [omega; (rw [← hd]; omega)]
        · refine .inl ⟨?_, .inl ⟨d, ?_⟩⟩ <;> [omega; (rw [← hd]; omega)]
      split_ifs
      · exact .inl (key _ ⟨1, by rw [Nat.cast_sub (by omega)]; ring⟩)
      · exact .inr (key _ ⟨0, by simp⟩)
    · rw [natDegree_map_eq_of_injective (map_injective _ Int.cast_injective), hd,
        rileyDegree_relationExponent]
      omega

end Canon.CharacterVariety.TwistKnot

end
