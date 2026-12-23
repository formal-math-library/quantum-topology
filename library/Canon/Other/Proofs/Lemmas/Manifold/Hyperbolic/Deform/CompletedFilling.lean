import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FilledStructure
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SurgeryCoefficients

/-!
# Completions at primitive coefficients

The member of a deformation family whose coefficients are `∞` or coprime pairs is completed by
every Dehn filling of the truncation with these coefficients.

## Main results

* `Canon.DeformedEnd.IsDeformationFamily.isDevelopedEnds_of_toReal`
* `Canon.DeformedEnd.IsDeformationFamily.exists_isCompletedBy`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups OnePoint

namespace Canon.DeformedEnd

open UpperHalfSpace3 CoefficientMap

variable {ι M : Type*} [TopologicalSpace M] [Finite ι]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {H₀ : ι → ℝ} {U : Set (ι → ℂ)} {F : (ι → ℂ) → HyperbolicDevelopingPair Γ}
  {k : (ι → ℂ) → ι → SL(2, ℂ)} {T : (ι → ℂ) → ι → ℂ}

/-- A deformed structure with primitive coefficients has developed ends, and these carry its
coefficients. -/
theorem IsDeformationFamily.isDevelopedEnds_of_toReal {g₀ : ι → SL(2, ℂ)} {τ₀ : ι → ℂ}
    (hF : IsDeformationFamily g₀ τ₀ H₀ U F k T) {u : ι → ℂ} (hu : u ∈ U)
    {d : ι → PrimitiveSurgeryCoefficient}
    (hd : ∀ i, coefficient (T u i) (u i) = (d i).toReal) :
    IsDevelopedEnds g₀ τ₀ H₀ (F u) (k u) (T u) u ∧ (∀ i, d i = none → u i = 0) ∧
      ∀ i (hi : (d i).isSome), u i * ((((d i).get hi).1.1 : ℂ) + (((d i).get hi).1.2 : ℂ) * T u i) =
        2 * Real.pi * Complex.I := by
  have hd' : ∀ i, (u i = 0 ∧ d i = none) ∨ ∃ pq, d i = some pq ∧
      (pq.1.1 : ℂ) * u i + (pq.1.2 : ℂ) * (u i * T u i) = 2 * Real.pi * Complex.I := fun i => by
    have hi := hd i
    rcases eq_or_ne (u i) 0 with hui | hui
    · rw [hui, coefficient_zero] at hi
      match hdi : d i with
      | none => exact .inl ⟨hui, rfl⟩
      | some pq => rw [hdi] at hi; exact absurd hi (OnePoint.infty_ne_coe _)
    · rw [coefficient_of_ne_zero _ hui] at hi
      match hdi : d i with
      | none => rw [hdi] at hi; exact absurd hi (OnePoint.coe_ne_infty _)
      | some pq =>
        rw [hdi] at hi
        refine .inr ⟨pq, rfl, ?_⟩
        have := (realCoords_eq_iff (hF.modulus_im_ne_zero u hu i) hui _ _).2
          (OnePoint.coe_eq_coe.1 hi).symm
        exact_mod_cast this
  refine ⟨hF.isDevelopedEnds hu hd', fun i hi => ?_, fun i hi => ?_⟩
  · rcases hd' i with ⟨h0, -⟩ | ⟨pq, he, -⟩
    · exact h0
    · simp [hi] at he
  · rcases hd' i with ⟨-, he⟩ | ⟨pq, he, hpq⟩
    · simp [he] at hi
    · simp only [he, Option.get_some]
      linear_combination hpq

/-- A deformed structure with primitive coefficients is completed by every filling with these
coefficients, by an embedding homotopic to the map of the truncation. -/
theorem IsDeformationFamily.exists_isCompletedBy (H : IsHoroballTruncationBy Γ g h a b j e)
    (hF : IsDeformationFamily H.meridianFrame (fun i => a i / b i) H₀ U F k T)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    {u : ι → ℂ} (hu : u ∈ U) {d : ι → PrimitiveSurgeryCoefficient}
    (hd : ∀ i, coefficient (T u i) (u i) = (d i).toReal) {N : Type*} [TopologicalSpace N]
    (jN : C(M, N)) {tori : {i : ι // (d i).isSome} → SolidTorus → N}
    (hfill : IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
      (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN tori) :
    ∃ κ : C(manifoldInterior 3 M, N), IsCompletedBy φ (F u) κ ∧
      (jN.restrict (manifoldInterior 3 M)).HomotopicWith κ fun g => range g ⊆ range κ :=
  let ⟨hE, hnone, hsome⟩ := hF.isDevelopedEnds_of_toReal hu hd
  (hE.exists_isCompletedBy H φ hφ hnone hsome jN hfill).1

end Canon.DeformedEnd

end
