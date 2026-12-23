/-
Quotients of the moduli algebra by functions.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Generation
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension
import Mathlib.Algebra.Algebra.Shrink

/-!
# Quotients of the moduli algebra by functions

## Main result

* `StatementNotions.Thickening.exists_quotient`: the quotient of the moduli algebra by an ideal of
  functions is a noetherian algebra in the lowest universe.
-/

open QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.Thickening

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The quotients of the moduli algebra by ideals of functions are noetherian algebras in the lowest
universe. -/
theorem exists_quotient (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) (J : Ideal (FramedRing (ClassicalFunctions G) g)) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (_ : IsNoetherianRing B)
      (π : moduliAlgebra D g →ₐ[ℂ] B), Function.Surjective π ∧
      ∀ a, π a = 0 ↔ a ∈ Ideal.span (Fr '' J) := by
  have := ShortProofs.GoodLocus.finiteType_classicalFunctions G
  have := SurfaceRelations.smooth_framedRing (H := ClassicalFunctions G) g
  have := Algebra.FiniteType.isNoetherianRing ℂ (FramedRing (ClassicalFunctions G) g)
  have := moduleFinite_frobeniusRange hq.1 hD hFr
  have := isNoetherianRing_of_surjective _ _ Fr.rangeRestrict.toRingHom Fr.rangeRestrict_surjective
  have : IsNoetherianRing (moduliAlgebra D g) := isNoetherian_of_tower Fr.range inferInstance
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' Fr.range (moduliAlgebra D g)
  have : Small.{0} Fr.range := small_of_surjective Fr.rangeRestrict_surjective
  have : Small.{0} (moduliAlgebra D g) := small_of_surjective hf
  let K := Ideal.span (Fr '' (J : Set (FramedRing (ClassicalFunctions G) g)))
  have hK : K.IsTwoSided := ⟨fun b ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨f, hf, rfl⟩ := ha
      exact (Subalgebra.mem_center_iff.1 (SmallHopf.range_le_center hD hFr ⟨f, rfl⟩) b) ▸
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)
    | zero => rw [zero_mul]; exact zero_mem _
    | add a a' _ _ ha ha' => rw [add_mul]; exact add_mem ha ha'
    | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha⟩
  have : Small.{0} (moduliAlgebra D g ⧸ K) := small_of_surjective Ideal.Quotient.mk_surjective
  let e := (Shrink.algEquiv.{0} ℂ (moduliAlgebra D g ⧸ K)).symm
  have hπ := e.surjective.comp (Ideal.Quotient.mk_surjective (I := K))
  exact ⟨_, inferInstance, inferInstance,
    isNoetherianRing_of_surjective _ _ (e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ K)).toRingHom hπ,
    e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ K), hπ, fun a =>
      (map_eq_zero_iff e e.injective).trans Ideal.Quotient.eq_zero_iff_mem⟩

end StatementNotions.Thickening

end
