import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Categorification
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.DividedPower.Sequence
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.CategorificationMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Tests
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Isomorphism
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TorsionFree

/-!
# The categorification of the idempotented quantum group: proofs

## Main statements

* `Canon.exists_categorificationHom_proved`
* `Canon.exists_categorificationIso_proved`
-/

noncomputable section

open CategoryTheory

namespace Canon

open CategorifiedQuantumGroup TwoPresentation

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The homomorphism from the integral idempotented quantum group to the Grothendieck group.

Route: the relations of the quantum group hold on classes of paths: those between `E` and `F` of one
label and of two labels by `CategorifiedQuantumGroup.ofPath_pos_neg` and `ofPath_pos_neg_comm`, the
quantum Serre relations by `serreHolds_pos` and `serreHolds_neg`, from the KLR algebra acting on
strands and an elementary splitting (`exists_serreSplitting`) in place of the cited categorification
of `f`; the resulting map over `ℚ(q)` sends divided powers to integral classes by
`ofPath_replicate`, and a sequence of them to the composite of their 1-morphisms by
`categorificationMap_dividedPowerSequence`. Departures: of Krull–Schmidt we keep only that `K₀` has no torsion
(`eq_zero_of_smul_eq_zero`), which lets the map descend, in place of its freeness on the
indecomposables; the finite dimensionality of the hom spaces is proved by `finitelySpanned`, from a
spanning by arc diagrams, in place of the cited spanning sets. -/
theorem exists_categorificationHom_proved [Finite I] {D : CartanDatum I} [Module.Free ℤ X]
    [Module.Finite ℤ X] (R : RootDatum D X) (k : Type w) [Field k] :
    ∃ γ : ∀ lam mu : X, R.integralForm lam mu →ₗ[integralLaurent]
          K0 (presentation R (KLRParameters.khovanovLauda D k)) lam mu,
      (∀ lam : IntegralIdempotentedQuantumGroup R, γ lam lam (𝟙 lam) =
        K0.one (presentation R (KLRParameters.khovanovLauda D k)) lam) ∧
      (∀ (lam mu nu : IntegralIdempotentedQuantumGroup R) (f : lam ⟶ mu) (g : mu ⟶ nu),
        γ lam nu (f ≫ g) =
          K0.mulLinear (presentation R (KLRParameters.khovanovLauda D k)) lam mu nu
            (γ mu nu g) (γ lam mu f)) ∧
      (∀ (lam mu : X) (w : SignedSequence I) (h : lam + R.seqWeight w = mu),
        γ lam mu (R.integralOfSeq w h) = K0.ofPath w h) ∧
      (∀ (lam mu : X) (s : List (SignedIndex I × ℕ)) (_ : ∀ p ∈ s, 1 ≤ p.2)
          (h : lam + R.seqWeight (expandDivided s) = mu),
        γ lam mu ⟨R.dividedMonomial s h, R.dividedMonomial_mem_integralForm s h⟩ =
          K0.of (dividedPowerSequence R (KLRParameters.khovanovLauda D k) s h)) ∧
      ∀ (lam mu : X) (x : R.integralForm lam mu)
        (M : Completion (presentation R (KLRParameters.khovanovLauda D k)) lam mu),
        γ lam mu x = K0.of M →
          γ lam mu ((⟨_, qVar_zpow_mem_integralLaurent 1⟩ : integralLaurent) • x) =
            K0.of (M.shiftBy 1) :=
  let ⟨γ, h₁, h₂, h₃, h₄, h₅⟩ := exists_categorificationMap serreHolds_pos serreHolds_neg
    (fun _ _ s m h => ofPath_replicate _ _ s m h)
    fun lam mu _ _ hc hx => eq_zero_of_smul_eq_zero _ _ lam mu hc hx
  ⟨γ, h₁, h₂, h₃, fun lam mu s _ h => h₄ lam mu s h, h₅⟩

/-- The map of the integral idempotented quantum group to the Grothendieck group is an isomorphism.

Route: the map is that of `exists_categorificationHom_proved`. It is surjective as in Khovanov and
Lauda: every 1-morphism is a summand of sums of sorted sequences, whose indecomposable summands
come from `R(ν) ⊗ R(ν')` and have classes among the combinations of products of divided powers
(`CategorifiedQuantumGroup.surjective_of_dividedPowerSequence`). It is injective by their reduction
to top layers: a relation among classes of sorted sequences gives one in `K₀R(ν) ⊗ K₀R(ν')`, hence
by the categorification of `f` one in the quantum group (`injective_of_hasTopTests`), provided
each layer has a test. The tests (`hasTopTests`) are actions through Brundan's map to Rouquier's
2-category on presheaves between modules over two cyclotomic quotients, of high order at `0` and at
`1`, at a lowest tensor a highest vector; they see `R(ν) ⊗ R(ν')` in bounded degrees. Departures
from Webster's proof: the nondegeneracy of the diagrammatic calculus, that is bases of all
2-morphism spaces, is neither proved nor used, and the tensor product of representations is a sum
of mixed actions on presheaves in place of his categorified tensor products. -/
theorem exists_categorificationIso_proved [Finite I] {D : CartanDatum I} [Module.Free ℤ X]
    [Module.Finite ℤ X] (R : RootDatum D X) (k : Type w) [Field k] :
    ∃ γ : ∀ lam mu : X, R.integralForm lam mu →ₗ[integralLaurent]
          K0 (presentation R (KLRParameters.khovanovLauda D k)) lam mu,
      (∀ lam : IntegralIdempotentedQuantumGroup R, γ lam lam (𝟙 lam) =
        K0.one (presentation R (KLRParameters.khovanovLauda D k)) lam) ∧
      (∀ (lam mu nu : IntegralIdempotentedQuantumGroup R) (f : lam ⟶ mu) (g : mu ⟶ nu),
        γ lam nu (f ≫ g) =
          K0.mulLinear (presentation R (KLRParameters.khovanovLauda D k)) lam mu nu
            (γ mu nu g) (γ lam mu f)) ∧
      (∀ (lam mu : X) (s : SignedIndex I) (a : ℕ) (_ : 1 ≤ a)
          (h : lam + R.seqWeight (List.replicate a s) = mu),
        γ lam mu (R.integralDividedPower s a h) =
          K0.of (dividedPower R (KLRParameters.khovanovLauda D k) s a h)) ∧
      ∀ lam mu, Function.Bijective (γ lam mu) :=
  exists_categorificationIso_of_hasTopTests R _ serreHolds_pos serreHolds_neg fun lam =>
    hasTopTests R _ lam

end Canon

end
