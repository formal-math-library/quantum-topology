import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Regauge
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Step

/-!
# Removals do not depend on the representative

Two normal forms with a pair at the head are related only through regaugings that fix this pair, so
removing it leaves related normal forms.

## Main results

* `PairNormal.Related.exists_of_addPair`: relatedness under an inserted pair comes from below.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L : List O}

namespace PairNormal

/-- Normal forms related under an inserted pair are related below it. -/
theorem Related.exists_of_addPair (H : GaugeCoherent obj c) {K K' : PairNormal a b L}
    {τ : K.addPair.eval obj e c ≅ K'.addPair.eval obj e c}
    (h : Related obj e c K.addPair K'.addPair τ) :
    ∃ τ₀, Related obj e c K K' τ₀ ∧
      τ = (K.evalAddPair obj e c).symm ≪≫ whiskerRightIso τ₀ _ ≪≫ K'.evalAddPair obj e c := by
  obtain ⟨n, P, r⟩ := K
  obtain ⟨n', P', r'⟩ := K'
  cases h with
  | @mk _ _ _ _ _ σ hσ g m =>
    have hg : g.position 0 = 0 := by
      have h₀ : (g.double a b).position 0 = 0 := by
        apply (SwapWord.lift a (SwapWord.lift b r')).position_bijective.1
        have := congrFun m.position_eq 0
        simpa [SwapWord.position] using this
      have h₁ := (SwapWord.position_double (a := a) (b := b) g 0).1
      simp only [Nat.mul_zero] at h₁
      omega
    obtain ⟨g₁, ⟨k⟩⟩ := g.exists_move_lift hg
    obtain ⟨k', -⟩ := H.exists_respectsGauge k
    obtain ⟨m₁⟩ := SwapMove.nonempty_of_position_eq
      (p := SwapWord.comp (g₁.double a b) r') (q := r) (by
        funext i
        have h₂ := congrFun ((k'.symm.whiskerRight _).trans m).position_eq (i + 2)
        simpa [SwapWord.position] using h₂)
    refine ⟨_, .mk hσ g₁ m₁, ?_⟩
    rw [addPair_gauge σ g₁ m₁, gaugeIso_eq H m (liftGaugeMove m₁) k]

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
