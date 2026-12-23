import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.Triangles

/-!
# Invariance of the arrow polynomial

A state of a virtual diagram joins the ends of strands in pairs, and the loops with their cusps are
read off from these splices. The moves are checked at a small face: once its sides are contracted,
finitely many splices are left to compare, with any directions of the strands.

## Main results

* `Virtual.OrientedDiagram.arrowPolynomial_invariant_switched`: invariance of the arrow polynomial.
-/

open LaurentPolynomial Virtual

namespace SharedLemmas.ArrowPolynomial

variable {X Y : OrientedDiagram}

/-- A virtual or a mixed move. -/
theorem curls_of_isVirtualMove (h : X.IsVirtualMove Y) : Curls 0 X Y := by
  have hcurl : ∀ {U V : OrientedDiagram}, U.AddsCurl true V → Curls 0 U V := by
    rintro U V ⟨d, -, hv, he⟩
    exact curls_zero_of_erases (List.nodup_singleton _) he fun c hc => List.mem_singleton.1 hc ▸ hv
  have hbigon : ∀ {U V : OrientedDiagram}, U.AddsVirtualBigon V → Curls 0 U V := by
    rintro U V ⟨a, b, hab, ha, hb, he⟩
    exact curls_zero_of_erases (by simpa using hab.1) he (by simp [ha, hb])
  have htriangle : ∀ {U V : OrientedDiagram}, U.FlipsVirtualTriangle V → Curls 0 U V := by
    rintro U V ⟨a, b, c, h, -, hb, hc, he⟩
    exact curls_of_flipsAt_virtual h hb hc he
  have hmixed : ∀ {U V : OrientedDiagram}, U.FlipsMixedTriangle V → Curls 0 U V := by
    rintro U V ⟨a, b, c, h, -, hb, hc, he⟩
    exact curls_of_flipsAt_virtual h hb hc he
  rcases h with (h | h) | (h | h) | (h | h) | h | h
  exacts [hcurl h, (hcurl h).symm, hbigon h, (hbigon h).symm, htriangle h, (htriangle h).symm,
    hmixed h, (hmixed h).symm]

/-- A move other than the classical first one. -/
theorem curls_zero_of_move (h : X.IsPlanarIsotopic Y ∨ X.IsClassicalMove2 Y ∨
    X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y) : Curls 0 X Y := by
  rcases h with h | (h | h) | (h | h) | h
  exacts [curls_of_isPlanarIsotopic h, curls_of_addsClassicalBigon h,
    (curls_of_addsClassicalBigon h).symm, curls_of_flipsClassicalTriangle h,
    (curls_of_flipsClassicalTriangle h).symm, curls_of_isVirtualMove h]

/-- The classical first move. -/
theorem curls_of_isClassicalMove1 (h : X.IsClassicalMove1 Y) : Curls 1 X Y ∨ Curls (-1) X Y := by
  rcases h with h | h
  · exact curls_of_addsCurl h
  · exact (curls_of_addsCurl h).symm.imp Curls.symm Curls.symm

end SharedLemmas.ArrowPolynomial

open SharedLemmas.ArrowPolynomial

/-- Invariance of the arrow polynomial: diagrams of one virtual link have equal `W`; the
unnormalised polynomial is kept by isotopy, by the classical moves II and III and by the virtual
and mixed moves; a classical first move changes the writhe by 1 and multiplies it by `-A³` when
the writhe goes up and by `-A⁻³` when it goes down.

Route: as the source, local skein tables with the cusps cancelling in each region
(`SharedLemmas.ArrowPolynomial.faceRel_curl`, `faceRel_bigon` and `faceRel_triangle`), the virtual and
mixed moves leaving every state alone; the arrow polynomial is read off from the loops of the states
(`SharedLemmas.ArrowPolynomial.C_delta_mul_arrowBracket`), and the writhe cancels the factor of a
first move. -/
theorem Virtual.OrientedDiagram.arrowPolynomial_invariant_switched (X Y : OrientedDiagram)
    (hX : 0 < X.code.numComponentsB) :
    (X.Equivalent Y → X.arrowPolynomial = Y.arrowPolynomial) ∧
      (X.IsPlanarIsotopic Y ∨ X.IsClassicalMove2 Y ∨ X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y →
        X.arrowBracket = Y.arrowBracket) ∧
      (X.IsClassicalMove1 Y →
        (Y.writhe = X.writhe + 1 ∧
            Y.arrowBracket = MvPolynomial.C (-T 3) * X.arrowBracket) ∨
          (Y.writhe = X.writhe - 1 ∧
            Y.arrowBracket = MvPolynomial.C (-T (-3)) * X.arrowBracket)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · suffices key : (0 < X.code.numComponentsB ↔ 0 < Y.code.numComponentsB) ∧
        (0 < X.code.numComponentsB → X.arrowPolynomial = Y.arrowPolynomial) from key.2 hX
    clear hX
    induction h with
    | rel U V h =>
      obtain ⟨n, hn⟩ : ∃ n, Curls n U V := by
        rcases h with h | h | h
        · exact ⟨0, curls_zero_of_move (Or.inl h)⟩
        · exact (curls_of_isClassicalMove1 h).elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩
        · exact ⟨0, curls_zero_of_move (Or.inr h)⟩
      exact ⟨hn.pos_iff, hn.arrowPolynomial_eq⟩
    | refl U => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm U V _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
    | trans U V W _ _ h₁ h₂ => exact ⟨h₁.1.trans h₂.1, fun h => (h₁.2 h).trans (h₂.2 (h₁.1.1 h))⟩
  · rw [(curls_zero_of_move h).arrowBracket_eq hX, zpow_zero, Units.val_one, map_one, one_mul]
  · exact (curls_of_isClassicalMove1 h).imp
      (fun h => ⟨h.writhe_eq, (h.arrowBracket_eq hX).trans
        (congrArg (MvPolynomial.C · * X.arrowBracket) (neg_unit_T_zpow false))⟩)
      fun h => ⟨h.writhe_eq, (h.arrowBracket_eq hX).trans
        (congrArg (MvPolynomial.C · * X.arrowBracket) (neg_unit_T_zpow true))⟩
