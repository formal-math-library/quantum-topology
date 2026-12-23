/-
The quantised character variety is Azumaya over the good locus.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.CentralStabilizer
import Canon.Lemmas.StatementNotions.AzumayaFibre.Generation
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization
import Canon.Lemmas.StatementNotions.AzumayaFibre.Module
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Projective
import Canon.Lemmas.StatementNotions.AzumayaFibre.Surjective

/-!
# The fibre of the quantised character variety at a good representation

At a root of unity the quantised character variety is an algebra over the functions on the character
variety.  Its fibre at a good representation is the algebra of all endomorphisms of the vectors that
the small quantum group fixes in a simple module.  So it is Azumaya over the good locus.

## Main results

* `StatementNotions.AzumayaFibre.exists_fibre`: the fibre is a matrix algebra.
* `StatementNotions.AzumayaFibre.isAzumaya_of_mem_goodLocus`: the Azumaya property.
-/

open TensorProduct QuantumGroup ChainFactorization AffineGroup ClassicalCharacterVariety
open ShortProofs

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}

/-- **The fibre of the quantised character variety** at a good representation is a matrix
algebra. -/
theorem exists_fibre (hGq : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D)
    (hFrS : IsReducedFrobeniusMap D g FrS) (hc : ∀ z a, FrS z * a = a * FrS z)
    (hinj : Function.Injective FrS) {ρ : Representation (ClassicalFunctions G) g}
    (hρ : ρ.IsGood) :
    ∃ (n : ℕ) (θ : quantumCharacterVariety D g →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ), n ≠ 0 ∧
      Function.Surjective θ ∧ (∀ s, θ (FrS s) = algebraMap ℂ _ (ρ.eval s)) ∧
      ∀ r, θ r = 0 → r ∈ Ideal.span (FrS '' {s | ρ.eval s = 0}) := by
  have hq : Fact (G.IsFrobeniusOrder q) := ⟨hGq.isFrobeniusOrder⟩
  have hD' := hD.bicharacter_nsmul_left hq.1
  obtain ⟨Fr, hFr, hFrS⟩ := hFrS
  obtain ⟨W, _, _, _, _, π, φ, h⟩ := exists_isFibreRep hD hFr
    (ρ.eval.comp (RepRing.mk (ClassicalFunctions G) g)) fun f hf => by
      rw [AlgHom.comp_apply, show RepRing.mk (ClassicalFunctions G) g f = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  obtain ⟨t, ht0, ht⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  have := GoodLocus.finiteType_classicalFunctions G
  obtain ⟨y₀, hy⟩ := exists_innerAct_eq_one_of_hasCentralStabilizer hFr (by
    convert hasCentralStabilizer_of_isGood hρ using 2 with i
    exact congrArg Points.hom (map_framedLift_universalPoint ρ.1 i)) h ht0 ht
  obtain ⟨θ, hθ⟩ := exists_fibreMap h
  have hs := surjective_fibreMap hGq hD' hFr hρ h ht hy hθ
  -- functions act as scalars
  have hθS (s) : θ (FrS s) = algebraMap ℂ _ (ρ.eval s) := by
    obtain ⟨s, hs⟩ := s
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) g) s
    refine LinearMap.ext fun w => Subtype.ext ((hθ _ _ (hFrS f hs) w).trans ?_)
    rw [h.map_frobenius]
    rfl
  have key {ι : Type} [Fintype ι] {c : ι → quantumCharacterVariety D g}
      (hc : Submodule.span ℂ (Set.range fun i => θ (c i)) = ⊤) (r : quantumCharacterVariety D g) :=
    exists_eq_sum hD' hFr h ht hy hθ hρ hFrS hc r
  let b := Module.finBasis ℂ (invariantVectors φ)
  refine ⟨_, (algEquivMatrix b).toAlgHom.comp θ, fun hn => ?_, ?_, fun s => ?_, fun r hr => ?_⟩
  · have : Subsingleton (invariantVectors φ) := Module.finrank_zero_iff.1 hn
    obtain ⟨s, f, hs, hf⟩ := key (c := Empty.elim) (Subsingleton.elim _ _) 1
    rw [mul_one, Fintype.sum_empty, map_eq_zero_iff _ hinj] at hf
    simp [hf] at hs
  · exact (algEquivMatrix b).surjective.comp hs
  · refine (congrArg (algEquivMatrix b) (hθS s)).trans ?_
    exact (algEquivMatrix b).commutes _
  · have hr : θ r = 0 := (algEquivMatrix b).injective (hr.trans (map_zero _).symm)
    let b' := Module.finBasis ℂ (Module.End ℂ (invariantVectors φ))
    choose c hcb using fun i => hs (b' i)
    obtain ⟨s, f, hs1, hf⟩ := key (c := c) (by simp_rw [hcb]; exact b'.span_eq) r
    have h0 (i) : ρ.eval (f i) = 0 := by
      have h1 := congrArg θ hf
      simp only [map_mul, hr, mul_zero, map_sum, hθS, hcb, ← Algebra.smul_def] at h1
      exact Fintype.linearIndependent_iff.1 b'.linearIndependent _ h1.symm i
    have h1 (s : CoordinateRing (ClassicalFunctions G) g) (r) (hs : ρ.eval s = 0) :
        FrS s * r ∈ Ideal.span (FrS '' {s | ρ.eval s = 0}) :=
      hc s r ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hs, rfl⟩)
    have h2 : r = FrS s * r + FrS (1 - s) * r := by rw [← add_mul, ← map_add]; simp
    rw [h2, hf]
    exact add_mem (sum_mem fun i _ => h1 _ _ (h0 i)) (h1 _ _ (by simp [hs1]))

/-- **The quantised character variety is Azumaya** over the good locus. -/
theorem isAzumaya_of_mem_goodLocus (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFrS : IsReducedFrobeniusMap D g FrS)
    (hc : ∀ z a, FrS.toRingHom z * a = a * FrS.toRingHom z) (hinj : Function.Injective FrS) :
    letI := FrS.toRingHom.toAlgebra' hc
    ∀ x ∈ goodLocus (ClassicalFunctions G) g,
      ∀ p : PrimeSpectrum (CoordinateRing (ClassicalFunctions G) g), p.asIdeal ≤ x.asIdeal →
        IsAzumaya (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal ⊗[CoordinateRing (ClassicalFunctions G) g]
            quantumCharacterVariety D g) := by
  rintro _ ⟨ρ, hρ, rfl⟩ p hp
  let _ := FrS.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (CoordinateRing (ClassicalFunctions G) g) (quantumCharacterVariety D g) :=
    .of_algebraMap_eq fun c => (FrS.commutes c).symm
  have := QuantumReduction.moduleFinite_quantumCharacterVariety hGq.isFrobeniusOrder
    (hD.bicharacter_nsmul_left hGq.isFrobeniusOrder) hc hFrS
  obtain ⟨n, θ, hn, hθ, hθS, hθ0⟩ := exists_fibre hGq hD hFrS hc hinj hρ
  exact isAzumaya_localization_of_fibre hinj hn θ hθ
    (ρ.eval.comp (CoordinateRing (ClassicalFunctions G) g).val) hθS hθ0 p.asIdeal hp

end StatementNotions.AzumayaFibre
