import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Data
import Canon.Lemmas.TensorCat.FactorizableIntegral
import Canon.Lemmas.TensorCat.Shimizu.Consequences

/-!
# The operators of the coend when the Müger centre is trivial

A ribbon finite tensor category with trivial Müger centre has the coend `F = ∫ X ⊗ X∨`, a two-sided
integral of it, and the twist, the monodromies and the quantum Fourier transform as automorphisms.

## Main results

* `StatementNotions.exists_isDualCoend`, `StatementNotions.exists_integral_and_operators`
-/

universe v

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [IsFiniteAbelian k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsTensor k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

include k in
omit [BraidedCategory C] in
/-- **The coend exists** in a finite tensor category. -/
theorem exists_isDualCoend :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F), IsDualCoend (𝟭 C) F i := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := simple_tensorUnit_of_isTensor k C
  obtain ⟨P, _, _, _, T, -, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M, hM, -, -, ⟨ψ⟩⟩ := hT.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A, ev, j, -, -, -, hA⟩ := exists_coend_on_deligneSquare hT hM ψ
  exact ⟨_, _, hA⟩

include k in
/-- **The integral and the operators of the coend exist** when the Müger centre is trivial. -/
theorem exists_integral_and_operators (hθ : IsRibbon θ) (hC : HasTrivialMugerCenter C) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) :
    ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (hε : IsCoendCounit (𝟭 C) F i ε) (Λ : 𝟙_ C ⟶ F)
      (Ω : F ⊗ F ≅ F ⊗ F) (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) (R : ∀ X : C, F ⊗ X ≅ F ⊗ X)
      (T S : F ≅ F), IsDualCoendMul (𝟭 C) hF m ∧ IsTwoSidedIntegral m ε Λ ∧
        (∀ X, IsRightMonodromy (𝟭 C) F i X (R X).hom) ∧ IsCoendTwist θ hF T.hom ∧
          S.hom = sTransformMinus (𝟭 C) hε hΩ Λ := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  have : FiniteDimensional k (F ⟶ F) := IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  obtain ⟨ω, hω, -⟩ := existsUnique_isLeftCoendPairing hF
  obtain ⟨P, _, _, _, T, G, hG⟩ := exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
  have hnd := hG.isNondegeneratePairing_of_hasTrivialMugerCenter hC hF hω.2
  obtain ⟨m, hm⟩ := hF.exists_isDualCoendMul
  obtain ⟨ε, hε⟩ := hF.exists_isCoendCounit
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_twoSidedIntegral_of_isNondegeneratePairing k hθ hF hω.2 hnd hm
    fun X => by simpa using hε.2 X
  obtain ⟨Ω, hΩ, R, T, S, hR, hT, hS⟩ := exists_coendOperators k hθ hF hω.2 hnd hm hε hΛ hΛ0
  exact ⟨m, ε, hε, Λ, Ω, hΩ, R, T, S, hm, hΛ, hR, hT, hS⟩

end StatementNotions
