/-
The skein algebra of a closed surface as a factor of a finitely generated Ore domain.
-/
import Canon.Lemmas.Algebra.DomainEnvelope
import Canon.Lemmas.Skein.AlgebraBaseChange
import Canon.Lemmas.Skein.ClosedDomain.ClosedModel
import Canon.Lemmas.Skein.Domain.Assembly

/-!
# The skein algebra of a closed surface is an Ore factor

Let `R` be a commutative ring with a homomorphism to an algebraically closed field `K`.  The
Kauffman bracket skein algebra over `R` of a closed connected oriented surface is flat and
finitely generated, and over `K` it has a domain envelope: for the sphere it is `K`, for the
torus it lies in a quantum torus, in genus at least two it has leading terms of lifts and is of
polynomial growth.  So its tensor products with algebras of the same kind are domains.

## Main results

* `Skein.SkeinAlgebra.isOreFactor_of_isOfType`.
-/

open scoped Manifold ContDiff TensorProduct

universe u

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- Over an algebraically closed field the skein algebra of a closed connected surface has a
domain envelope. -/
theorem hasDomainEnvelope_of_isOfType {K : Type u} [Field K] [IsAlgClosed K]
    (o : Manifold.Orientation I F) {g : ℕ} (hF : Surface.IsOfType F g 0 0) (A : Kˣ) :
    Algebra.HasDomainEnvelope K (SkeinAlgebra o K A) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · let e := AlgEquiv.ofBijective (Algebra.ofId K (SkeinAlgebra o K A))
        (bijective_algebraMap_of_isOfType_sphere o hF K A)
      exact (Algebra.HasDomainEnvelope.of_leadingLift (GradedDomain.LeadingLift.base K)
        Algebra.HasWeightedGrowth.base).of_injective e.symm.toAlgHom e.symm.injective
    · obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o
        Surface.torusOrientation hF Surface.isOfType_torus
      obtain ⟨⟨Υ, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
        (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) K A
      let c : ℤ × ℤ → ℤ × ℤ → K := fun u v => ((A ^ detForm u v : Kˣ) : K)
      have hc : ∀ u v : ℤ × ℤ,
          QuantumTorus.basis A detForm u * QuantumTorus.basis A detForm v =
            c u v • QuantumTorus.basis A detForm (u + v) := fun u v => by
        simp only [QuantumTorus.basis_apply, QuantumTorus.e_mul_e, c]
      let f : ℤ × ℤ →+ (Fin 2 → ℤ) :=
        AddMonoidHom.mk' (fun v => ![v.1, v.2]) fun u v => by
          funext i
          fin_cases i <;> rfl
      have hf : Function.Injective f := fun u v h =>
        Prod.ext (congrFun h 0) (congrFun h 1)
      refine (Algebra.HasDomainEnvelope.of_twistedBasis (QuantumTorus.basis A detForm) c hc
        (fun _ _ => Units.ne_zero _) (Algebra.HasWeightedGrowth.of_twistedBasis _ c hc f hf)
        ((QuantumTorus.symmetricSubalgebra A detForm).val.comp Υ.toAlgHom)
        (Subtype.val_injective.comp Υ.injective)).of_injective
        (mapAlgEquiv (R := K) (A := A) Φ hΦ).toAlgHom (mapAlgEquiv Φ hΦ).injective
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((A⁻¹ : Kˣ) : K) two_pos
    have hz0 : z ≠ 0 := fun h0 => (A⁻¹).ne_zero (by rw [← hz, h0, zero_pow two_ne_zero])
    obtain rfl : A = (Units.mk0 z hz0)⁻¹ ^ 2 := by
      rw [inv_pow, eq_inv_iff_mul_eq_one]
      exact Units.ext (by simp [hz])
    obtain ⟨S, _, _, _, _, oS, hS, ⟨X⟩, hgr⟩ := exists_leadingLift_of_two_le (Units.mk0 z hz0) g hg
    obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o oS hF hS
    exact (Algebra.HasDomainEnvelope.of_leadingLift X hgr).of_injective
      (mapAlgEquiv (R := K) (A := (Units.mk0 z hz0)⁻¹ ^ 2) Φ hΦ).toAlgHom
      (mapAlgEquiv Φ hΦ).injective

/-- **The skein algebra of a closed connected surface is an Ore factor.** -/
theorem isOreFactor_of_isOfType {R K : Type u} [CommRing R] [Field K] [IsAlgClosed K]
    [Algebra R K] (o : Manifold.Orientation I F) {g : ℕ} (hF : Surface.IsOfType F g 0 0)
    (A : Rˣ) : Algebra.IsOreFactor R K (SkeinAlgebra o R A) where
  flat := by
    obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
    have := hF₀.t2Space
    obtain ⟨b, -⟩ := exists_basis_curveClass_smoothMulticurveClass o₀ R A
    have := Module.Free.of_basis b
    exact Module.Flat.of_linearEquiv (mapAlgEquiv (R := R) (A := A) Φ hΦ).toLinearEquiv
  finiteType := finiteType_of_isOfType o hF R A
  envelope := (hasDomainEnvelope_of_isOfType o hF _).of_injective
    (baseChangeAlgEquiv o R A K).toAlgHom (baseChangeAlgEquiv o R A K).injective

end SkeinAlgebra

end Skein
