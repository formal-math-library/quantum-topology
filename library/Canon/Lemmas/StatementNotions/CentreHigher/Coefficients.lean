/-
Finitely many functions on a reductive group are coefficients of one representation.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.FunctionsLift

/-!
# Functions on a reductive group as coefficients

* `StatementNotions.CentreHigher.exists_forall_coeff_eq`: finitely many functions are coefficients of
  one representation.
-/

open ChainFactorization QuantumGroup

noncomputable section

namespace StatementNotions.CentreHigher

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- Sums of coefficients of two representations are coefficients of their product. -/
theorem exists_coeff_prod (L L' : ClassicalRep G ℂ) [Module.Finite ℂ L.V] [Module.Finite ℂ L'.V] :
    ∃ (P : ClassicalRep G ℂ) (_ : Module.Finite ℂ P.V), ∀ v φ v' φ', ∃ w ψ,
      ClassicalFunctions.coeff P w ψ =
        ClassicalFunctions.coeff L v φ + ClassicalFunctions.coeff L' v' φ' := by
  let M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ) := { V := L.V, ρ := L.ρ }
  let M' : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ) := { V := L'.V, ρ := L'.ρ }
  let P := toClassicalRep G (coeffProd M M')
    (isGroupRep_prod G M M' L.iSup_weightSpace L'.iSup_weightSpace)
  have hP : Module.Finite ℂ P.V := inferInstanceAs (Module.Finite ℂ (L.V × L'.V))
  exact ⟨P, hP, fun v φ v' φ' => ⟨(v, v'), φ ∘ₗ LinearMap.fst ℂ L.V L'.V +
    φ' ∘ₗ LinearMap.snd ℂ L.V L'.V, Subtype.ext (WithConv.ext (LinearMap.ext fun _ => rfl))⟩⟩

/-- A function on the group is a coefficient of a representation. -/
theorem exists_coeff_eq (f : ClassicalFunctions G) :
    ∃ (L : ClassicalRep G ℂ) (_ : Module.Finite ℂ L.V) (v : L.V) (φ : Module.Dual ℂ L.V),
      ClassicalFunctions.coeff L v φ = f := by
  suffices h : ∀ f ∈ Hopf.FDRep.coeffSpan (isGroupRep G), ∃ (L : ClassicalRep G ℂ)
      (_ : Module.Finite ℂ L.V) (v : L.V) (φ : Module.Dual ℂ L.V),
        (ClassicalFunctions.coeff L v φ).1 = f by
    obtain ⟨L, hL, v, φ, h⟩ := h f.1 f.2
    exact ⟨L, hL, v, φ, Subtype.ext h⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨M, hM, v, φ, rfl⟩ := hf
    exact ⟨toClassicalRep G M hM, inferInstanceAs (Module.Finite ℂ M.V), v, φ, rfl⟩
  | zero => exact ⟨.trivial G ℂ, inferInstanceAs (Module.Finite ℂ ℂ), 0, 0, rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨L, hL, v, φ, rfl⟩ := h
    obtain ⟨L', hL', v', φ', rfl⟩ := h'
    obtain ⟨P, hP, h⟩ := exists_coeff_prod L L'
    obtain ⟨w, ψ, h⟩ := h v φ v' φ'
    exact ⟨P, hP, w, ψ, congrArg Subtype.val h⟩
  | smul c f _ h =>
    obtain ⟨L, hL, v, φ, rfl⟩ := h
    exact ⟨L, hL, v, c • φ, rfl⟩

/-- Finitely many functions are coefficients of one representation. -/
theorem exists_forall_coeff_eq (s : Finset (ClassicalFunctions G)) :
    ∃ (L : ClassicalRep G ℂ) (_ : Module.Finite ℂ L.V), ∀ f ∈ s, ∃ v φ,
      ClassicalFunctions.coeff L v φ = f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨L, hL, -⟩ := exists_coeff_eq (0 : ClassicalFunctions G)
    exact ⟨L, hL, by simp⟩
  | insert f s _ h =>
    obtain ⟨L, hL, h⟩ := h
    obtain ⟨L', hL', v', φ', h'⟩ := exists_coeff_eq f
    obtain ⟨P, hP, hPs⟩ := exists_coeff_prod L L'
    have h0 (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] : ClassicalFunctions.coeff L 0 0 = 0 := rfl
    refine ⟨P, hP, fun a ha => ?_⟩
    obtain rfl | ha := Finset.mem_insert.1 ha
    · obtain ⟨w, ψ, e⟩ := hPs 0 0 v' φ'
      exact ⟨w, ψ, by rw [e, h0, zero_add, h']⟩
    · obtain ⟨v, φ, rfl⟩ := h a ha
      obtain ⟨w, ψ, e⟩ := hPs v φ 0 0
      exact ⟨w, ψ, by rw [e, h0, add_zero]⟩

end StatementNotions.CentreHigher
