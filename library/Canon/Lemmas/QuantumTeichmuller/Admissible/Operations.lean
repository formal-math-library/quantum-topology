import Canon.Lemmas.QuantumTeichmuller.Admissible.FlagClasses
import Canon.QuantumTeichmuller.LeveledMoves

/-!
# Admissible triangulations: tetrahedra, disjoint unions and the opposite orientation
-/

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- Tetrahedra without gluings are admissible. -/
theorem isAdmissible_of_partner_eq (h : ∀ s, X.partner s = s) : X.IsAdmissible :=
  isAdmissible_iff_flags.2 fun H h₁ _ _ => Finsupp.ext fun f => self_eq_neg.1 (by rw [← h₁, h])

/-- A disjoint union is admissible if both summands are. -/
theorem IsAdmissible.disjointUnion (hX : X.IsAdmissible) (hY : Y.IsAdmissible) :
    (X.disjointUnion Y).IsAdmissible := by
  refine isAdmissible_iff_flags.2 fun H h₁ h₂ h₃ => ?_
  have hX := isAdmissible_iff_flags.1 hX (Finsupp.equivFunOnFinite.symm fun f =>
    H ((.inl f.1.1, f.1.2), f.2)) (fun f => h₁ ((.inl f.1.1, f.1.2), f.2))
      (fun f => h₂ ((.inl f.1.1, f.1.2), f.2)) fun s => h₃ (.inl s.1, s.2)
  have hY := isAdmissible_iff_flags.1 hY (Finsupp.equivFunOnFinite.symm fun f =>
    H ((.inr f.1.1, f.1.2), f.2)) (fun f => h₁ ((.inr f.1.1, f.1.2), f.2))
      (fun f => h₂ ((.inr f.1.1, f.1.2), f.2)) fun s => h₃ (.inr s.1, s.2)
  ext ⟨⟨t | t, c⟩, k⟩
  · exact DFunLike.congr_fun hX ((t, c), k)
  · exact DFunLike.congr_fun hY ((t, c), k)

/-- Admissibility does not depend on the orientation. -/
theorem isAdmissible_reverse_iff : X.reverse.IsAdmissible ↔ X.IsAdmissible := by
  rw [isAdmissible_iff_flags, isAdmissible_iff_flags]
  rfl

end QuantumTeichmuller.OrderedTriangulation
