import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister

/-!
# Kauffman's invariant corrected by the writhe

Isomorphic diagrams have the same value of a regular isotopy invariant with curl factor `a`, and
times `a^(-w)`, with `w` the writhe, it is unchanged by all three oriented Reidemeister moves.
-/

noncomputable section

namespace Canon.IsRegularInvariant

variable {R : Type*} [CommRing R] {a : Rˣ} {Φ : UnorientedDiagram → R}

/-- Renumbering the crossings does not change the value. -/
theorem eq_of_isIso (hΦ : IsRegularInvariant a Φ) {D D' : UnorientedDiagram} (h : D.IsIso D') :
    Φ D = Φ D' := by
  by_cases hp : D.IsPlanar
  · exact hΦ.invariant _ _ hp (h.isPlanar_iff.1 hp) (Or.inl h)
  · rw [hΦ.eq_zero_of_not_isPlanar D hp,
      hΦ.eq_zero_of_not_isPlanar D' fun e => hp (h.isPlanar_iff.2 e)]

/-- The value times `a^(-w)` is an invariant of oriented Reidemeister equivalence. -/
theorem zpow_neg_writhe_mul_eq (hΦ : IsRegularInvariant a Φ) {D D' : LinkDiagram}
    (h : D.ReidemeisterEquiv D') :
    (↑(a ^ (-D.writhe)) : R) * Φ D.toUnorientedDiagram =
      (↑(a ^ (-D'.writhe)) : R) * Φ D'.toUnorientedDiagram := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel E E' r =>
    rcases r with r | ⟨E₁, E₂, h₁, h₂, p₁, p₂, r⟩
    · rw [r.writhe_eq, hΦ.eq_of_isIso r.toUnoriented]
    have move : ∀ {A B : LinkDiagram}, A.IsPlanar → B.IsPlanar →
        (A.IsReidemeisterOne B ∨ A.IsReidemeisterTwo B ∨ A.IsReidemeisterThree B) →
        (↑(a ^ (-A.writhe)) : R) * Φ A.toUnorientedDiagram =
          (↑(a ^ (-B.writhe)) : R) * Φ B.toUnorientedDiagram := by
      intro A B pA pB r
      rcases r with ⟨c, s, e, hk, he, hsign⟩ | r | r
      · rw [hΦ.curl _ _ c s e pA pB hk he, LinkDiagram.writhe_eq_add_sum he hsign,
          Finset.sum_singleton, LinkDiagram.sign, LinkDiagram.isPositive_of_isKink hk]
        by_cases hs : (s : ℕ) % 2 = 0
        · rw [if_pos (Nat.even_iff.2 hs), decide_eq_true hs, if_pos rfl, ← mul_assoc,
            ← Units.val_mul, neg_add, zpow_add, zpow_neg_one, inv_mul_cancel_right]
        · rw [if_neg (mt Nat.even_iff.1 hs), decide_eq_false hs, if_neg (by simp), ← mul_assoc,
            ← Units.val_mul, neg_add, zpow_add, neg_neg, zpow_one, mul_inv_cancel_right]
      · rw [r.writhe_eq, hΦ.invariant _ _ pA pB (Or.inr (Or.inl r.toUnoriented))]
      · rw [r.writhe_eq, hΦ.invariant _ _ pA pB (Or.inr (Or.inr r.toUnoriented))]
    rw [h₁.writhe_eq, h₂.writhe_eq, hΦ.eq_of_isIso h₁.toUnoriented,
      hΦ.eq_of_isIso h₂.toUnoriented]
    exact r.elim (move p₁ p₂) fun r => (move p₂ p₁ r).symm

end Canon.IsRegularInvariant
