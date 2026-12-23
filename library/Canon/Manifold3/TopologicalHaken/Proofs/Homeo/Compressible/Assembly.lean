/-
The homeomorphism problem for Haken manifolds from a decider of coloured pieces.
-/
import Canon.Lemmas.Computability.Matchings
import Canon.Lemmas.LowDimensionalTopology.PieceMatchings.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Recolour
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Reduction

/-!
# The homeomorphism problem, reduced to the piece problem

Suppose that every listed Haken manifold has a searchable decomposition along discs into pieces
with coloured boundary, that two such manifolds are homeomorphic exactly when their codes match by
signed homeomorphisms of recoloured pieces, and that pairs of pieces without a signed coloured
homeomorphism have certificates.  Then homeomorphism of Haken manifolds is decidable.

## Main results

* `LowDimensionalTopology.exists_algorithm_haken_homeomorphic_of_coloured_pieces`.
-/

open Manifold3

namespace LowDimensionalTopology

/-- **Homeomorphism of Haken manifolds is decidable if the piece problem is.** -/
theorem exists_algorithm_haken_homeomorphic_of_coloured_pieces {δ κ : Type} [Primcodable δ]
    [Primcodable κ] {isDec : ℕ × List (List ℕ) → δ → Bool} {code : δ → ColouredCode PieceInput}
    {refute : (PieceInput × PieceInput) × Bool → κ → Bool}
    (hdec : Computable₂ isDec) (hcode : Computable code) (href : Primrec₂ refute)
    (hexists : ∀ c, IsTetrahedronList c → IsTopologicalHaken (tetrahedraSpace c) →
      ∃ D, isDec c D = true)
    (hpieces : ∀ c D, IsTopologicalHaken (tetrahedraSpace c) → isDec c D = true →
      ∀ x ∈ (code D).2, IsPiece x)
    (hiff : ∀ c d D E, IsTopologicalHaken (tetrahedraSpace c) →
      IsTopologicalHaken (tetrahedraSpace d) → isDec c D = true → isDec d E = true →
      (Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace d) ↔
        ColouredCode.IsMatched RecolouredHomeo (code D) (code E)))
    (hsound : ∀ x y e a, IsPiece x → IsPiece y → refute ((x, y), e) a = true →
      ¬ SignedHomeo x y e)
    (hcomplete : ∀ x y e, IsPiece x → IsPiece y → ¬ SignedHomeo x y e →
      ∃ a, refute ((x, y), e) a = true) :
    ∃ f : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) →. Bool, Partrec f ∧
      ∀ c₁ c₂ : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c₁) →
        IsTopologicalHaken (tetrahedraSpace c₂) →
        ∃ b : Bool, b ∈ f (c₁, c₂) ∧
          (b = true ↔ Nonempty (tetrahedraSpace c₁ ≃ₜ tetrahedraSpace c₂)) := by
  obtain ⟨ask, hask, hasksound, haskcomplete⟩ := exists_refuter_of_signed href hsound hcomplete
  refine exists_algorithm_haken_homeomorphic_of_refutation (κ := δ × δ × List κ)
    (refute := fun q a => isDec q.1 a.1 && (isDec q.2 a.2.1 &&
      Computability.refutesAll ask (ColouredCode.matchings (code a.1) (code a.2.1)) a.2.2)) ?_ ?_ ?_
  · have hms : Computable fun x : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × δ × δ × List κ =>
        ColouredCode.matchings (code x.2.1) (code x.2.2.1) :=
      ColouredCode.primrec_matchings.to_comp.comp (hcode.comp (Computable.fst.comp Computable.snd))
        (hcode.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
    exact Primrec.and.to_comp.comp
      (hdec.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Primrec.and.to_comp.comp
        (hdec.comp (Computable.snd.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        ((Computability.primrec₂_refutesAll hask).to_comp.comp hms
          (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  · rintro c d ⟨D, E, l⟩ - - hc hd ha
    simp only [Bool.and_eq_true, Computability.refutesAll, decide_eq_true_eq] at ha
    obtain ⟨hD, hE, ha⟩ := ha
    refine ⟨fun h => ?_⟩
    obtain ⟨m, hm, hall⟩ :=
      ColouredCode.isMatched_iff_exists_matching.1 ((hiff c d D E hc hd hD hE).1 ⟨h⟩)
    obtain ⟨q, hq, a, -, hqa⟩ := ha m hm
    obtain ⟨hx, hy, -, -⟩ := ColouredCode.mem_of_mem_matchings hm hq
    exact hasksound _ _ _ _ a (hpieces c D hc hD _ hx) (hpieces d E hd hE _ hy) hqa (hall q hq)
  · intro c d hlc hld hc hd hno
    obtain ⟨D, hD⟩ := hexists c hlc hc
    obtain ⟨E, hE⟩ := hexists d hld hd
    have hbad : ∀ m ∈ ColouredCode.matchings (code D) (code E),
        ∃ q ∈ m, ∃ a, ask q a = true := by
      intro m hm
      by_contra! hall
      obtain ⟨h⟩ := (hiff c d D E hc hd hD hE).2
        (ColouredCode.isMatched_iff_exists_matching.2 ⟨m, hm, fun q hq => by
          by_contra hP
          obtain ⟨hx, hy, -, -⟩ := ColouredCode.mem_of_mem_matchings hm hq
          obtain ⟨a, ha⟩ := haskcomplete _ _ _ _ (hpieces c D hc hD _ hx)
            (hpieces d E hd hE _ hy) hP
          exact hall q hq a ha⟩)
      exact hno.false h
    obtain ⟨l, hl⟩ := Computability.exists_refutesAll _ hbad
    exact ⟨(D, E, l), by simp [hD, hE, hl]⟩

end LowDimensionalTopology
