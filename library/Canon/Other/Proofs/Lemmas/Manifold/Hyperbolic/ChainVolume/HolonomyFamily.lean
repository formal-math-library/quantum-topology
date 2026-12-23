import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.NormalisedFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspDataConj
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.KnotHolonomyLift
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.PeripheralStabilizer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianNormalClosure
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot

/-!
# The family of holonomies of a hyperbolic knot

The group of the complement of a hyperbolic knot has a lift to `SL(2, ℂ)` of the holonomy of its
complete structure, normalised on the cusp, and an analytic family of irreducible representations
through it in the complex length `u` of the meridian. The traces of the family are even in `u`, and
representations with traces near those of the lift are conjugate to members of the family.

## Main results

* `Canon.exists_holonomyFamily`
-/

noncomputable section

open MeasureTheory Matrix Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 IdealTetrahedron Complex

/-- The holonomy family of a hyperbolic knot: an analytic family of representations of the knot
group through a lift of the holonomy of the complete structure, in normal form on the meridian and
with the longitude fixing the first basis vector up to the eigenvalue `L`, to which every
representation with nearby traces is conjugate. -/
theorem exists_holonomyFamily {K : Knot} (hK : IsHyperbolicKnot K.1.sphereImage)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hcore : tubeCore τ = K.1.sphereImage) :
    ∃ (U : Set ℂ) (ρ : ℂ → FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ))
      (L : ℂ → ℂ) (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
      (Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* Γ) (h : ℝ) (s : ℂ),
      IsOpen U ∧ 0 ∈ U ∧ (∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U) ∧
      AnalyticOnNhd ℂ L U ∧
      (∀ u ∈ U, (ρ u hτ.meridianClass).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))] ∧
        (ρ u hτ.longitudeClass).1 *ᵥ ![1, 0] = L u • ![1, 0] ∧
        ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ c : ℂ, (ρ u g).1 *ᵥ v = c • v) ∧
      (∀ u ∈ U, -u ∈ U ∧ ∀ g, (ρ (-u) g).1.trace = (ρ u g).1.trace) ∧
      IsUniformizingGroup Γ ↥(tubeCore τ)ᶜ ∧
      (∀ g, (Φ g).1 = toIsometryEquiv (ρ 0 g)) ∧ Function.Injective (ρ 0) ∧
      IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ hτ.meridianClass)
        (fun _ => Φ hτ.longitudeClass) (fun _ => s) ∧
      (∀ g, vecDet ![1, 0] ((ρ 0 g).1 *ᵥ ![1, 0]) = 0 ↔
        g ∈ Subgroup.closure {hτ.meridianClass, hτ.longitudeClass}) ∧
      ∃ T : Finset (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1))),
        ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ),
          ∀ ρ' : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
            (∀ g ∈ T, ‖(ρ' g).1.trace - (ρ 0 g).1.trace‖ < ε) →
            ∃ u ∈ N, u ∈ U ∧ ∃ C : SL(2, ℂ), ∀ g, ρ' g = C * ρ u g * C⁻¹ := by
  obtain ⟨-, v, hv⟩ := hK
  obtain ⟨-, Γ₀, hΓ₀, S, hS, hSv⟩ :=
    hv.congr (Homeomorph.setCongr (congrArg (·ᶜ) hcore.symm))
  have hSf : hyperbolicMeasure S ≠ ⊤ := by
    rw [hSv]
    exact ENNReal.ofReal_ne_top
  obtain ⟨Φ₀, g, h, s, hD₀⟩ := hτ.exists_isCuspData (Γ := Γ₀) hΓ₀ hS hSf
  have hμ₀ : (Φ₀ hτ.meridianClass).1 = frameTranslation g 1 := IsometryEquiv.ext fun p => by
    obtain ⟨q, rfl⟩ : ∃ q, p = g • q := ⟨g⁻¹ • p, (smul_inv_smul g p).symm⟩
    rw [frameTranslation_smul]
    exact hD₀.meridian_smul () q
  obtain ⟨σ₀, hσ₀, hσ₀μ⟩ := hτ.exists_holonomyLift hcore hΓ₀ hS hSf Φ₀ hμ₀
  -- the cusp moved to infinity
  obtain ⟨Γ, Φ, hΓ, hΦ, hD⟩ := hD₀.exists_frame_one hΓ₀
  set σ := (MulAut.conj g⁻¹).toMonoidHom.comp σ₀ with hσdef
  have hσ : ∀ x, (Φ x).1 = toIsometryEquiv (σ x) := fun x => by
    rw [hΦ, ← hσ₀]
    simp [hσdef, map_mul, map_inv]
  have hμ : σ hτ.meridianClass = translationMatrix 1 := by
    simp [hσdef, hσ₀μ, mul_assoc]
  obtain ⟨g₀, hg₀⟩ := hD.exists_apply_one_zero_ne_zero hσ hτ.normalClosure_meridianClass
  obtain ⟨U, ρ, L, hU, h0, hρ, hL, hnormal, heven, hρ0, hT⟩ := hD.exists_normalisedFamily hσ hμ
    (Φ.injective (by simpa only [map_mul] using (hD.commute_meridian_longitude ()).eq)) hg₀
    hτ.normalClosure_meridianClass
  refine ⟨U, ρ, L, Γ, Φ, h, s, hU, h0, hρ, hL, hnormal, heven, hΓ, fun x => by rw [hρ0, hσ],
    ?_, hD, fun x => by rw [hρ0]; exact hD.vecDet_eq_zero_iff_mem_closure hσ x, hT⟩
  intro x y hxy
  rw [hρ0] at hxy
  exact Φ.injective (Subtype.ext (by rw [hσ, hσ, hxy]))

end Canon

end
