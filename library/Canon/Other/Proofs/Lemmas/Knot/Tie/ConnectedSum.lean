import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSymm
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.RoundLegs
import Canon.Other.Proofs.Lemmas.Knot.Tie.NormalForm
import Canon.Other.Proofs.Lemmas.Knot.Tie.TwoSites

/-!
# The connected sum of knots is well defined, commutative and associative

Every connected sum is isotopic to every sum formed by tying, so the type of a connected sum
depends on the types of the summands alone. Tying at two sites gives associativity.
-/

noncomputable section

namespace Canon

namespace Tie

/-- Every pair of knots has a sum formed by tying. -/
theorem exists_isTieSum_pair (K₁ K₂ : Knot) : ∃ M, IsTieSum K₁ K₂ M := by
  obtain ⟨χ₁, W₁, h₁⟩ := exists_chart K₁ 0
  obtain ⟨χ₂, W₂, h₂⟩ := exists_chart K₂ 0
  obtain ⟨M, hM, -⟩ := exists_isTieSum h₁ h₂
  exact ⟨M, hM⟩

/-- Every connected sum is isotopic to every sum of the same knots formed by tying. -/
theorem isIsotopic_of_isConnectedSum {K₁ K₂ K M : Knot} (h : Knot.IsConnectedSum K₁ K₂ K)
    (hM : IsTieSum K₁ K₂ M) : K.1.IsIsotopic M.1 := by
  obtain ⟨A, B, L, δ, hA, hB, hL, hN⟩ := Knot.exists_normalForm h
  obtain ⟨A', B', M', hA', hB', hL', hM'⟩ := exists_isTieSum_of_normalForm hN
  exact (hL.trans hL').trans
    (IsTieSum.isIsotopic (hA.trans hA').symm (hB.trans hB').symm hM' hM)

end Tie

namespace Knot.IsConnectedSum

variable {K₁ K₂ K : Knot}

/-- The type of a connected sum of knots depends on the types of the summands alone. -/
theorem isIsotopic {K₁' K₂' K' : Knot} (h : IsConnectedSum K₁ K₂ K)
    (h' : IsConnectedSum K₁' K₂' K') (h₁ : K₁.1.IsIsotopic K₁'.1)
    (h₂ : K₂.1.IsIsotopic K₂'.1) : K.1.IsIsotopic K'.1 := by
  obtain ⟨M, hM⟩ := Tie.exists_isTieSum_pair K₁' K₂'
  exact (Tie.isIsotopic_of_isConnectedSum
    (Link.IsConnectedSum.congr h h₁ h₂ (Link.isIsotopic_refl _)) hM).trans
      (Tie.isIsotopic_of_isConnectedSum h' hM).symm

/-- A sum formed by tying is a connected sum. -/
theorem of_isTieSum {M : Knot} (h : Tie.IsTieSum K₁ K₂ M) : IsConnectedSum K₁ K₂ M := by
  obtain ⟨K, hK⟩ := exists_isConnectedSum K₁ K₂
  exact Link.IsConnectedSum.congr hK (Link.isIsotopic_refl _) (Link.isIsotopic_refl _)
    (Tie.isIsotopic_of_isConnectedSum hK h)

/-- Connected sums with two further knots may be formed in either order. -/
theorem right_comm {K₃ K₁₂ K₁₃ L L' : Knot} (h₁₂ : IsConnectedSum K₁ K₂ K₁₂)
    (h₁₃ : IsConnectedSum K₁ K₃ K₁₃) (h : IsConnectedSum K₁₂ K₃ L)
    (h' : IsConnectedSum K₁₃ K₂ L') : L.1.IsIsotopic L'.1 := by
  obtain ⟨M₂, M₃, N, N', hM₂, hM₃, hN, hN', he⟩ := Tie.exists_isTieSum_right_comm K₁ K₂ K₃
  have e₂ := Tie.isIsotopic_of_isConnectedSum h₁₂ hM₂
  have e₃ := Tie.isIsotopic_of_isConnectedSum h₁₃ hM₃
  have r := fun K : Knot => Link.isIsotopic_refl K.1
  have hL := Tie.isIsotopic_of_isConnectedSum (Link.IsConnectedSum.congr h e₂ (r _) (r _)) hN
  have hL' := Tie.isIsotopic_of_isConnectedSum (Link.IsConnectedSum.congr h' e₃ (r _) (r _)) hN'
  exact hL.trans ((Knot.type_eq_iff.1 he).trans hL'.symm)

/-- The connected sum is associative up to isotopy. -/
theorem assoc {K₃ K₁₂ K₂₃ L L' : Knot} (h₁₂ : IsConnectedSum K₁ K₂ K₁₂)
    (h₂₃ : IsConnectedSum K₂ K₃ K₂₃) (h : IsConnectedSum K₁₂ K₃ L)
    (h' : IsConnectedSum K₁ K₂₃ L') : L.1.IsIsotopic L'.1 :=
  right_comm (Link.IsConnectedSum.comm h₁₂) h₂₃ h (Link.IsConnectedSum.comm h')

end Knot.IsConnectedSum

end Canon
