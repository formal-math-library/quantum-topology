import Canon.Lemmas.Bordism.GradedFrobenius
import Canon.Lemmas.Verlinde.CircleAlgebras
import Canon.Lemmas.Verlinde.Theory
import Canon.Verlinde.ChernSimons.Proofs.Category

/-!
# The Verlinde theory exists and is unique

For a simple Lie algebra and a level there is a two-dimensional theory whose algebra on the circle is
the Verlinde algebra with its trace, and any two such theories are isomorphic.

## Main results

* `Verlinde.exists_isVerlindeTheory_and_nonempty_iso`
-/

open QuantumGroup CategoryTheory MonoidalCategory BordismB
open scoped TensorProduct

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- For a simple Lie algebra and a level there is exactly one Verlinde theory up to isomorphism. -/
theorem exists_isVerlindeTheory_and_nonempty_iso (hC : C.IsSimple) (k : ℕ) :
    (∃ R : TQFT 1 (ModuleCat.{0} ℂ), IsVerlindeTheory C k R) ∧
      ∀ R R' : TQFT 1 (ModuleCat.{0} ℂ), IsVerlindeTheory C k R → IsVerlindeTheory C k R' →
        Nonempty (R ≅ R') := by
  let z : ℂ := Real.pi * Complex.I / (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)
  let s : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
  obtain ⟨b, r, -, θ, hθ, hmod, -⟩ := exists_levelCategory C hC k s rfl
  obtain ⟨⟨e, he⟩, -⟩ := exists_linearEquiv_complexification C k hC rfl hθ hmod
  obtain ⟨ψ, hψ⟩ := exists_isHom_stateSumTQFT genusData ℂ
    (CommFrobAlgCat.ofTraces fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ))
  refine ⟨⟨_, hC.1, hC.2.1, e.trans ψ.symm, ?_, fun a b => ?_, fun a => ?_⟩, fun R R' h h' => ?_⟩
  · rw [LinearEquiv.trans_apply, he, one_smul]
    exact TQFT.symm_apply_one hψ
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, he, he,
      one_smul, one_smul, one_smul]
    exact TQFT.symm_apply_mul hψ _ _
  · rw [LinearEquiv.trans_apply, he, one_smul]
    exact TQFT.circleCounit_symm_apply hψ _
  · obtain ⟨-, -, φ, h1, hm, hc⟩ := h
    obtain ⟨-, -, φ', h1', hm', hc'⟩ := h'
    obtain ⟨χ, hχ, -⟩ := TQFT.exists_isHom_of_tensor_linearEquiv (ring C k) e he φ h1 hm hc
    obtain ⟨χ', hχ', -⟩ := TQFT.exists_isHom_of_tensor_linearEquiv (ring C k) e he φ' h1' hm' hc'
    exact TQFT.nonempty_iso_of_isHom χ hχ χ' hχ'

end Verlinde
