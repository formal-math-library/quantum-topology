/-
The kappa classes of the closed group of the model.
-/
import Canon.Lemmas.StableMappingClass.Kappa.BundleNaturality
import Canon.Lemmas.StableMappingClass.Kappa.SplitKappa

/-!
# The universal kappa classes of the model

Forgetting the point from the pointed group to the closed group is a bundle of closed surfaces
whose Euler class is the class of the extension by the twist.  It has kappa classes, and those of
the bundle of any action through the pointed group are their pull-backs.

## Main results

* `StableMappingClass.Kappa.existsUnique_closedKappa`: the classes.
* `StableMappingClass.Kappa.eq_map_closedKappa`: the pull-back.
-/

open CategoryTheory groupCohomology
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ} {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}

/-- **The kappa classes of the closed group** exist and are unique. -/
theorem existsUnique_closedKappa (hg : 2 ≤ g) (hT : Closing.TwistKernel g)
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) (n : ℕ) :
    ∃! K, IsKappaIntegral (pointedProj g) ψ g n K := by
  obtain ⟨B, hB⟩ := exists_splitChains (MonoidHom.id (wordStabilizer g))
  obtain ⟨κ, T, ⟨hz, f, hf, hfr⟩, -⟩ :=
    (exists_splitKappa (MonoidHom.id (wordStabilizer g)) hT hψ hB).1 0
  refine existsUnique_isKappaIntegral pointedProj_surjective (by omega)
    (pointedKerEquiv hg hT) ⟨pushChain ((pointedProj g).comp (closedAction (MonoidHom.id _)))
      (pointMap hT _) 2 (T 0 ![]), 2 - 2 * (g : ℚ), ?_, ?_⟩ n
  · intro h0
    have : (2 : ℚ) * g = ((2 : ℕ) : ℚ) := by push_cast; linarith
    have : 2 * g = 2 := by exact_mod_cast this
    omega
  induction ψ using groupCohomology_induction_on with
  | h z =>
  obtain ⟨z', hz', hz'x⟩ := map_π (pointMap hT (closedAction (MonoidHom.id (wordStabilizer g)))) z
  refine ⟨by rw [fibreBoundary_pushChain (pointedProj_comp_pointMap hT _), hz, map_zero],
    z, rfl, ?_⟩
  rw [chainEval_pushChain]
  have h1 : IsFibreValue SemidirectProduct.rightHom (π _ 2 z') (T 0 ![]) (2 - 2 * (g : ℚ)) :=
    ⟨hz, f, hf.trans hz', hfr⟩
  exact IsFibreValue.unique ⟨hz, z', rfl, congrArg (fun F => chainEval F (T 0 ![]))
    (funext hz'x)⟩ h1

/-- **The kappa classes of a bundle are pulled back** from the closed group. -/
theorem eq_map_closedKappa (hg : 2 ≤ g) (hT : Closing.TwistKernel g) {n : ℕ}
    {K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup g) ℚ) (2 * n)}
    (hK : IsKappaIntegral (pointedProj g) ψ g n K) {G : Type} [Group G]
    (ρ : G →* pointedGroup g) {κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * n)}
    (hκ : IsKappaIntegral SemidirectProduct.rightHom (bundleEuler hT ψ ρ) g n κ) :
    κ = groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ)
      (B := Rep.trivial ℚ G ℚ) ((pointedProj g).comp ρ) (𝟙 _) (2 * n) K :=
  hK.eq_map pointedProj_surjective hg (pointedKerEquiv hg hT) (pointedProj_comp_pointMap hT ρ) hκ

end StableMappingClass.Kappa
