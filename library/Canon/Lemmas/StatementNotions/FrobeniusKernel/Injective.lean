/-
The quantum Frobenius of a closed surface is injective.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.CharacterVariety
import Canon.Lemmas.StatementNotions.CommutingPairs.ClassicalDensity
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral
import Canon.Lemmas.StatementNotions.SmallHopf.HigherGenus
import Canon.Lemmas.StatementNotions.TwistedTrace.Evaluation

/-!
# The quantum Frobenius of a closed surface is injective

A function on the character variety of a closed surface that the quantum Frobenius takes to zero has
an extension to the surface with one boundary circle whose image lies in the moment ideal.  In genus
at least two such a function vanishes on all representations.  In genus one it vanishes at the pairs
whose first point is conjugate to a point of finite order of the torus, and these are enough.

* `StatementNotions.FrobeniusKernel.injective_of_isReducedFrobeniusMap`: the injectivity.
-/

open QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs
open ShortProofs.GoodLocus StatementNotions.SurfaceRelations StatementNotions.CommutingPairs

namespace StatementNotions.FrobeniusKernel

/-- A function on the character variety has the same value at conjugate representations. -/
theorem eval_conj_inv {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ} {z : RepRing H g}
    (hz : z ∈ CoordinateRing H g) (h : AffineGroup.Points ℂ H ℂ) (ρ : Representation H g) :
    (ρ.conj h⁻¹).eval z = ρ.eval z := by
  rw [← eval_comp_point, AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.point_apply,
    RightComodule.reynolds_point_of_mem_invariants _ h.hom (mem_invariants_iff.2 hz)]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- **The quantum Frobenius of a closed surface is injective.** -/
theorem injective_of_isReducedFrobeniusMap (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (g : ℕ)
    {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}
    (hFrS : IsReducedFrobeniusMap D g FrS) : Function.Injective FrS := by
  have := Fact.mk hGq.isFrobeniusOrder
  have hθ := SmallHopf.isDoubleBraidingTwist hD
  obtain ⟨Fr, hFr, h⟩ := hFrS
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, hz⟩ h0
  obtain ⟨f, rfl⟩ : ∃ f, RepRing.mk (ClassicalFunctions G) g f = z := Ideal.Quotient.mk_surjective z
  have hf : Fr f ∈ momentIdeal D g := by
    have h1 := h f hz
    rw [h0] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  suffices hfz : RepRing.mk (ClassicalFunctions G) g f = 0 from Subtype.ext hfz
  match g with
  | 0 =>
    have h1 : momentIdeal D 0 = ⊥ := by
      rw [momentIdeal, Ideal.span_eq_bot]
      rintro _ ⟨V, ξ, rfl⟩
      rw [momentMatrix, List.ofFn_zero, List.prod_nil, sub_self, map_zero, LinearMap.zero_apply]
    rw [h1, Submodule.mem_bot] at hf
    rw [(injective_iff_map_eq_zero Fr).1
      (CharacterVariety.Model.injective_of_isFrobeniusMap hFr) f hf, map_zero]
  | 1 =>
    have := finiteType_classicalFunctions G
    have := isDomain_classicalFunctions G
    obtain ⟨φ₀, hφ₀, hP⟩ := exists_torus_forall_exists_conj hGq
    obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
    refine eq_zero_of_mem_coordinateRing
      (SatakeCategory.isReductive_of_isActSemisimple (isActSemisimple_of_hasStableComplements
        (hasStableComplements_classicalFunctions G)))
      (zero_lt_one.trans hGq.isFrobeniusOrder.one_lt) hP hμ hz ?_
    rintro ρ ⟨z, τ, ⟨m, hm, hmq, hτ⟩, hρ⟩
    rw [← eval_conj_inv hz z]
    refine TwistedTrace.eval_eq_zero hθ hD hFr hf hφ₀ _ hm hmq hτ ?_
    simp [Representation.conj, hρ, mul_assoc]
  | g + 2 =>
    exact Ideal.Quotient.eq_zero_iff_mem.2 (SmallHopf.mem_relationIdeal_of_map_mem hGq hD
      (Nat.le_add_left 2 g) hFr hf)

end StatementNotions.FrobeniusKernel
