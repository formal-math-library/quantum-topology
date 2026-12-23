import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.TopLayer
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Generation

/-!
# The categorification map as an isomorphism

The map of the integral idempotented quantum group to the Grothendieck group sends the divided
powers to the classes of their 1-morphisms and is surjective. It is injective, and therefore an
isomorphism, when the top layers have tests.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_categorificationIso_of_hasTopTests`
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k) [Finite I] [P.IsCyclic]

namespace CategorifiedQuantumGroup

open TwoPresentation

/-- A class whose product with the factorial of a single divided power is that of the path is the
class of that divided power. -/
lemma of_dividedPowerSequence_singleton {lam mu : X} (s : SignedIndex I) (m : ℕ)
    (h : lam + R.seqWeight (List.replicate m s) = mu) :
    TwoPresentation.K0.of (dividedPowerSequence R P [(s, m)] (by simpa using h)) =
      TwoPresentation.K0.of (dividedPower R P s m h) := by
  have hc : powersFactorial D [(s, m)] ≠ 0 := fun h0 =>
    integralLaurentHom_powersFactorial_ne_zero (D := D) [(s, m)] (by rw [h0, map_zero])
  refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero R P lam mu hc ?_)
  rw [smul_sub, ← ofPath_expandDivided (fun _ _ s m h => ofPath_replicate _ _ s m h),
    sub_eq_zero]
  have hf : powersFactorial D [(s, m)] = qFactorial (KLR.qUnit (D.d s.index)) m := by
    simp [powersFactorial]
  rw [hf, ← ofPath_replicate R P s m h]
  congr 1
  simp

/-- If every weight has tests of the top layers, the categorification map is an isomorphism. -/
theorem exists_categorificationIso_of_hasTopTests
    (hSp : SerreHolds R P SignedIndex.pos) (hSn : SerreHolds R P SignedIndex.neg)
    (hT : ∀ lam, HasTopTests R P lam) :
    ∃ γ : ∀ lam mu : X, R.integralForm lam mu →ₗ[integralLaurent]
          TwoPresentation.K0 (presentation R P) lam mu,
      (∀ lam : IntegralIdempotentedQuantumGroup R, γ lam lam (𝟙 lam) =
        TwoPresentation.K0.one (presentation R P) lam) ∧
      (∀ (lam mu nu : IntegralIdempotentedQuantumGroup R) (f : lam ⟶ mu) (g : mu ⟶ nu),
        γ lam nu (f ≫ g) =
          TwoPresentation.K0.mulLinear (presentation R P) lam mu nu
            (γ mu nu g) (γ lam mu f)) ∧
      (∀ (lam mu : X) (s : SignedIndex I) (a : ℕ) (_ : 1 ≤ a)
          (h : lam + R.seqWeight (List.replicate a s) = mu),
        γ lam mu (R.integralDividedPower s a h) =
          TwoPresentation.K0.of (dividedPower R P s a h)) ∧
      ∀ lam mu, Function.Bijective (γ lam mu) :=
  let ⟨γ, h₁, h₂, h₃, h₄, _⟩ := exists_categorificationMap hSp hSn
    (fun _ _ s m h => ofPath_replicate _ _ s m h)
    fun lam mu _ _ hc hx => eq_zero_of_smul_eq_zero R P lam mu hc hx
  ⟨γ, h₁, h₂, fun lam mu s a _ h => (h₄ lam mu [(s, a)] (by simpa using h)).trans
      (of_dividedPowerSequence_singleton R P s a h),
    fun lam mu => ⟨injective_of_hasTopTests (hT lam) (γ lam mu) (h₃ lam mu),
      surjective_of_dividedPowerSequence R P (γ lam mu) (h₄ lam mu)⟩⟩

end CategorifiedQuantumGroup

end Canon

end
