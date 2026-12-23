/-
Functions in the moment ideal of the torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Proofs.GenericFraction

/-!
# Functions in the moment ideal of the torus

A function on the pairs whose image under the quantum Frobenius lies in the moment ideal vanishes at
the commuting pairs of each component whose general member has a regular first point: otherwise an
invariant function with this property would not vanish there, but the quantum Frobenius of the
quantised character variety is injective.

* `StatementNotions.GenusOne.mem_of_frobenius_mem_momentIdeal`
-/

open AffineGroup ChainFactorization ClassicalCharacterVariety QuantumGroup ShortProofs
open ShortProofs.GoodLocus StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {FrS : CoordinateRing (ClassicalFunctions G) 1 →ₐ[ℂ] quantumCharacterVariety D 1}

/-- **Functions in the moment ideal** vanish on the components whose general member has a regular
first point. -/
theorem mem_of_frobenius_mem_momentIdeal (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hS : ∀ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1),
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    {X Y ι : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y]
    [Finite ι] {R : RootDatum ι X Y} [R.IsReduced]
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : RootDecomposition φ₀ R)
    {Δ : ClassicalFunctions G} (hΔ : Δ ∈ SatakeCategory.classFunctions ℂ (ClassicalFunctions G))
    (hr : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hs : ∀ x : Points ℂ (ClassicalFunctions G) ℂ, x.hom Δ ≠ 0 →
      ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {p : Ideal (FramedRing (ClassicalFunctions G) 1)}
    (hp : p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes)
    (hpΔ : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom Δ ∉ p)
    {a : FramedRing (ClassicalFunctions G) 1} (ha : Fr a ∈ momentIdeal D 1) : a ∈ p := by
  by_contra hap
  have hq := hGq.isFrobeniusOrder
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  obtain ⟨p, _, rfl⟩ : ∃ p' : Ideal (RepRing (ClassicalFunctions G) 1), p'.IsPrime ∧
      p'.comap (Ideal.Quotient.mk (relationIdeal _ 1)) = p := by
    rw [Ideal.minimalPrimes_eq_comap] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    exact ⟨p, hp.1.1, rfl⟩
  obtain ⟨ρ, hρ, -, hρa⟩ := exists_isClosedOrbit_apply_ne_zero F hr hs hΔ hpΔ
    (a := RepRing.mk _ 1 a) hap
  have h0 : (Submodule.Quotient.mk (Fr a * 1) : moduliAlgebra D 1 ⧸ momentIdeal D 1) = 0 := by
    rwa [Submodule.Quotient.mk_eq_zero, mul_one]
  obtain ⟨f, hf, h⟩ := exists_sum_frobenius_mul_eq_zero hq hb hFr hS hρ (fun _ : Unit => 1)
    (a := fun _ => RepRing.mk _ 1 a) (i := ()) hρa <|
      (Fintype.sum_unique _).trans h0
  rw [Fintype.sum_unique, mul_one] at h
  refine hf ?_
  rw [(injective_iff_map_eq_zero FrS).1 (FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb 1
    ⟨Fr, hFr, hS⟩) _ h]
  exact map_zero _

end StatementNotions.GenusOne

end
