/-
The homeomorphism problem for Haken manifolds from searchable decompositions into pieces.
-/
import Canon.Lemmas.Computability.Matchings
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Reduction

/-!
# The homeomorphism problem, reduced to pieces

If every listed Haken manifold has a searchable decomposition, if two of them are homeomorphic
exactly when one of finitely many computed matchings of the pieces consists of matching pairs,
and if pairs of pieces that do not match have certificates, then homeomorphism is decidable.

## Main results

* `Manifold3.exists_algorithm_haken_homeomorphic_of_pieces`.
-/

namespace Manifold3

/-- **Homeomorphism of Haken manifolds is decidable if it can be decided on pieces.** -/
theorem exists_algorithm_haken_homeomorphic_of_pieces {π δ κ : Type} [Primcodable π]
    [Primcodable δ] [Primcodable κ] {IsPair P : π → Prop}
    {isDec : ℕ × List (List ℕ) → δ → Bool} {matchings : δ → δ → List (List π)}
    {refute : π → κ → Bool} (hdec : Primrec₂ isDec) (hmatch : Primrec₂ matchings)
    (href : Primrec₂ refute)
    (hexists : ∀ c, IsTetrahedronList c → IsTopologicalHaken (tetrahedraSpace c) →
      ∃ D, isDec c D = true)
    (hparts : ∀ c d D E, IsTopologicalHaken (tetrahedraSpace c) →
      IsTopologicalHaken (tetrahedraSpace d) → isDec c D = true → isDec d E = true →
      ∀ m ∈ matchings D E, ∀ p ∈ m, IsPair p)
    (hiff : ∀ c d D E, IsTopologicalHaken (tetrahedraSpace c) →
      IsTopologicalHaken (tetrahedraSpace d) → isDec c D = true → isDec d E = true →
      (Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace d) ↔ ∃ m ∈ matchings D E, ∀ p ∈ m, P p))
    (hsound : ∀ p a, IsPair p → refute p a = true → ¬ P p)
    (hcomplete : ∀ p, IsPair p → ¬ P p → ∃ a, refute p a = true) :
    ∃ f : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) →. Bool, Partrec f ∧
      ∀ c₁ c₂ : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c₁) →
        IsTopologicalHaken (tetrahedraSpace c₂) →
        ∃ b : Bool, b ∈ f (c₁, c₂) ∧
          (b = true ↔ Nonempty (tetrahedraSpace c₁ ≃ₜ tetrahedraSpace c₂)) := by
  obtain ⟨no, hno, hno_sound, hno_complete⟩ := Computability.exists_refutation_of_matchings
    (H := fun c => IsTetrahedronList c ∧ IsTopologicalHaken (tetrahedraSpace c))
    (R := fun c d => Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace d)) (HP := IsPair) (P := P)
    hdec hmatch href (fun c h => hexists c h.1 h.2)
    (fun c d D E hc hd => hparts c d D E hc.2 hd.2)
    (fun c d D E hc hd => hiff c d D E hc.2 hd.2) hsound hcomplete
  exact exists_algorithm_haken_homeomorphic_of_refutation hno.to_comp
    (fun c d a hc hd h₁ h₂ ha => not_nonempty_iff.1 (hno_sound c d a ⟨hc, h₁⟩ ⟨hd, h₂⟩ ha))
    (fun c d hc hd h₁ h₂ he => hno_complete c d ⟨hc, h₁⟩ ⟨hd, h₂⟩ (not_nonempty_iff.2 he))

end Manifold3
