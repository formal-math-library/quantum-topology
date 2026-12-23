/-
The kappa classes of a surface are algebraically independent in the range of stability.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.Existence
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.NonVanishing
import Canon.Lemmas.StableMappingClass.Kappa.SignedEuler
import Canon.Lemmas.StableMappingClass.Kappa.StableIndependence

/-!
# Independence of the kappa classes of a surface

A marking carries the kappa classes of a surface with one boundary circle to those of the model
up to signs, so no non-zero polynomial of weight `d` in them vanishes when `3 d + 3 ≤ g`.

## Main results

* `StableMappingClass.eq_zero_of_evenEval_isKappaClass`.
-/

open Set Function groupCohomology StableMappingClass.Graded CategoryTheory MvPolynomial
open scoped Manifold ContDiff
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct pointedGroup pointedProj pointMap wordTwist)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

/-- **The kappa classes are algebraically independent** in weight `d` with `3 d + 3 ≤ g`. -/
theorem eq_zero_of_evenEval_isKappaClass (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (κ : (j : ℕ) → groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * (j + 1)))
    (hκ : ∀ j, IsKappaClass o g (j + 1) (κ j)) {d : ℕ} (hd : 3 * d + 3 ≤ g)
    {p : MvPolynomial ℕ ℚ} (hp : IsWeightedHomogeneous kappaWeight p d)
    (h0 : evenEval κ p = 0) : p = 0 := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨c, hx, μ, E, t, ε, hci, hcr, hμ, hE, ht, hεt⟩ := exists_markedModel o hS hg
  obtain ⟨κ₀, hspec, hadd, hstab, hne⟩ := Kappa.exists_nonvanishing_kappaFamily
  obtain ⟨ψ, hψ⟩ := Kappa.exists_twistClass hg
  have hT := twistKernel hg
  let u : ℕ → ℚ := fun j => ((ε : ℤ) : ℚ) ^ (j + 1)
  have hu : ∀ j, u j ≠ 0 := fun j => pow_ne_zero _ (by simp)
  have hmodel : ∀ j, κ j = u j • groupCohomology.map
      (A := Rep.trivial ℚ (wordStabilizer g) ℚ)
      (B := Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) E.toMonoidHom (𝟙 _) (2 * (j + 1))
      (κ₀ g j) := fun j => by
    obtain ⟨K, hK⟩ := (Kappa.existsUnique_closedKappa hg hT hψ (j + 1)).exists
    have h := hK.eq_pow_smul_map Kappa.pointedProj_surjective hg (Kappa.pointedKerEquiv hg hT)
      (Kappa.pointedProj_comp_pointMap hT ((pointedAct g).rangeRestrict.comp E.toMonoidHom))
      (c := ((ε : ℤ) : ℚ)) (by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp)
      ((isKappaClass_iff_model hS hg hci hcr hx μ hμ E hE hT ht hεt hψ (κ j)).1 (hκ j))
    rw [h, hspec g hg j ψ K hψ hK]
    exact congrArg (u j • ·) (map_hom_comp E.toMonoidHom
      ((pointedProj g).comp (pointedAct g).rangeRestrict) K).symm
  refine Kappa.eq_zero_of_evenEval_stable (fun a j => u j • κ₀ a j) (fun a b ha hb j => ?_)
    (fun a b ha hb j => ?_) (fun a j ha => smul_ne_zero (hu j) (hne a j ha)) hd hp ?_
  · rw [map_smul, map_smul, map_smul, hadd a b ha hb j, smul_add]
  · rw [map_smul, hstab a b ha hb j]
  · exact evenEval_eq_zero_of_injective E.toMonoidHom
      (fun j => (map_smul _ _ _).trans (hmodel j).symm) (Kappa.map_injective_of_mulEquiv E d) hp h0

end StableMappingClass
