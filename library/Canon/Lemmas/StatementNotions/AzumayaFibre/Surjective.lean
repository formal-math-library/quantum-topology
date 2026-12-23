/-
At a good representation all endomorphisms of the invariants are values.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreMap
import Canon.Lemmas.StatementNotions.AzumayaFibre.InvariantLift

/-!
# The quantised character variety at a good representation

Let the simple module of the moduli algebra over a good representation be projective over the small
quantum group.  Then every endomorphism of the vectors that the small quantum group fixes is the
value of an invariant of the small quantum group, hence of the quantum group.

* `StatementNotions.AzumayaFibre.surjective_fibreMap`.
-/

open TensorProduct QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **At a good representation all endomorphisms are values** of the quantised character variety. -/
theorem surjective_fibreMap (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    {ρ : Representation (ClassicalFunctions G) g} (hρ : ρ.IsGood) {W : Type} [AddCommGroup W]
    [Module ℂ W] {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W}
    {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W}
    (h : IsFibreRep Fr (ρ.eval.comp (RepRing.mk (ClassicalFunctions G) g)) π φ)
    {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t) {y₀ : Module.End ℂ W}
    (hy : innerAct φ t y₀ = 1)
    {θ : quantumCharacterVariety D g →ₐ[ℂ] Module.End ℂ (invariantVectors φ)}
    (hθ : ∀ (x : quantumCharacterVariety D g) (a : moduliAlgebra D g),
      x.1 = Submodule.Quotient.mk a → ∀ w, (θ x w : W) = π a w) :
    Function.Surjective θ := fun b => by
  obtain ⟨b₁, hb₁⟩ := LinearMap.exists_extend ((invariantVectors φ).subtype ∘ₗ b)
  obtain ⟨a₁, ha₁⟩ := h.surjective (y₀ * b₁)
  obtain ⟨a, ha, h1⟩ := exists_invariant_sub_mem hGq hD hFr hρ
    (a := (smallAction D g).act t a₁) fun x => by
      change (smallAction D g).act (Ideal.Quotient.mk _ x) _ = _
      rw [← Module.End.mul_apply, ← map_mul, ht, map_smul]
      rfl
  refine ⟨⟨Submodule.Quotient.mk a, mk_mem_invariantsModulo_iff.2 ha⟩, LinearMap.ext fun w =>
    Subtype.ext ((hθ _ a rfl w).trans ?_)⟩
  have h2 : π (a - (smallAction D g).act t a₁) = 0 := by
    refine (Ideal.span_le (I := RingHom.ker π)).2 ?_ h1
    rintro _ ⟨f, hf, rfl⟩
    refine RingHom.mem_ker.2 ((h.map_frobenius f).trans ?_)
    rw [show (ρ.eval.comp (RepRing.mk (ClassicalFunctions G) g)) f = 0 from hf, map_zero]
  rw [map_sub, sub_eq_zero, map_smallAction h.isMomentMap, ha₁] at h2
  have h3 : b₁ w = b w := LinearMap.congr_fun hb₁ w
  rw [h2, innerAct_apply_apply w.2, Module.End.mul_apply, h3, ← innerAct_apply_apply (b w).2, hy,
    Module.End.one_apply]

end StatementNotions.AzumayaFibre

end
