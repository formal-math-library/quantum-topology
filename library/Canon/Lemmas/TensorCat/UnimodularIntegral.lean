/-
The integral of the coend of a unimodular category with non-degenerate pairing.
-/
import Canon.Lemmas.TensorCat.CoendPairingMul
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.PairingIntegral
import Canon.Lemmas.TensorCat.UnimodularCointegral

/-!
# The integral of the coend

In a braided finite tensor category over an algebraically closed field whose simple unit is the
socle of its projective cover and whose coend `F` has a non-degenerate pairing, `F` has a nonzero
two-sided integral.

* `TensorCat.exists_twoSidedIntegral_coend`: the integral.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]

include k in
/-- The coend of a unimodular braided finite tensor category with non-degenerate pairing has a
nonzero two-sided integral. -/
theorem exists_twoSidedIntegral_coend [IsAlgClosed k] [Simple (𝟙_ C)] [BraidedCategory C]
    [RigidCategory C] (hD : IsDistinguishedInvertible (𝟙_ C)) {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) :
    ∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ IsTwoSidedIntegral m e Λ := by
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  obtain ⟨ν, hν0, hl, hr⟩ :=
    exists_cointegral_of_isDistinguishedInvertible_unit k hD hF (Δ := Δ) hΔ
  exact exists_twoSidedIntegral_of_cointegral hnd (hF.pairing_mul hω hm hΔ)
    (hF.pairing_unit hω he) hν0 hl hr

end TensorCat
