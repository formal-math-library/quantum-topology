import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy
import Canon.Lemmas.TensorCat.STransformIso
import Canon.TensorCat.CoendTwist

/-!
# The operators of the coend of a factorizable ribbon category

For a factorizable ribbon category the twist of the coend, its monodromies and the quantum Fourier
transform of a nonzero integral exist and are invertible.

## Main results

* `StatementNotions.exists_coendOperators`
-/

universe w v u

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  [Simple (𝟙_ C)] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
  [FiniteDimensional k (F ⟶ F)]

include k in
/-- **The monodromies, the twist and the Fourier transform of the coend** of a factorizable ribbon
category exist and are invertible. -/
theorem exists_coendOperators (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) (hnd : IsNondegeneratePairing ω)
    {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : IsCoendCounit (𝟭 C) F i ε) {Λ : 𝟙_ C ⟶ F} (hΛ : IsTwoSidedIntegral m ε Λ) (hΛ0 : Λ ≠ 0) :
    ∃ (Ω : F ⊗ F ≅ F ⊗ F) (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) (R : ∀ X : C, F ⊗ X ≅ F ⊗ X)
      (T S : F ≅ F), (∀ X, IsRightMonodromy (𝟭 C) F i X (R X).hom) ∧ IsCoendTwist θ hF T.hom ∧
      S.hom = sTransformMinus (𝟭 C) hε hΩ Λ := by
  obtain ⟨Ω, hΩ⟩ := exists_coendMonodromyIso hF
  obtain ⟨T, hT, -⟩ := hF.exists_twistAuto θ
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  choose R hR using exists_rightMonodromyIso hF
  have := hF.isIso_contract_integral k hθ hω hnd hm hΔ (fun X => by simpa using hε.2 X) hγ hΛ.2 hΛ0
  exact ⟨Ω, hΩ, R, T, asIso _, hR, hT, (hΩ.sTransformMinus_eq hε hω hΔ Λ).symm⟩

end StatementNotions
