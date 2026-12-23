/-
The oriented surface of a Heegaard splitting.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.HandlebodyCircles
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Halves
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar

/-!
# The oriented surface of a Heegaard splitting

A Heegaard splitting of genus `g` of a closed oriented three-manifold is a decomposition into two
handlebodies along a closed connected oriented surface of genus `g`, which is the oriented boundary
of the first piece and, with the other orientation, of the second.

* `Manifold3.isSmoothHeegaardSplitting_iff_exists_surface`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Manifold3

/-- **The two handlebodies of a Heegaard splitting and their oriented surface.** The pair
`(H₁, H₂)` is a smooth Heegaard splitting of genus `g` exactly when it splits `M` into two
handlebodies along a closed connected oriented surface `S` of genus `g`, embedded with a smooth
product `c` around it, on whose negative side `H₁` lies and on whose positive side `H₂` lies.
As `c` preserves the orientations, `S` is the oriented boundary of `H₁` and `-S` that of `H₂`. -/
theorem isSmoothHeegaardSplitting_iff_exists_surface {M : BordismB.ClosedOrientedManifold 3}
    {g : ℕ} {H₁ H₂ : Set M.carrier} :
    IsSmoothHeegaardSplitting g H₁ H₂ ↔ IsHeegaardSplitting g H₁ H₂ ∧
      ∃ (S : BordismB.ClosedOrientedManifold 2) (c : ℝ × S.carrier → M.carrier),
        Surface.IsOfType S.carrier g 0 0 ∧
        IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ c ∧ Injective c ∧
        (Manifold.lineOrientation.prod S.orientation).Preserves M.orientation c ∧
        (∀ p, c p ∈ H₁ ↔ p.1 ≤ 0) ∧ (∀ p, c p ∈ H₂ ↔ 0 ≤ p.1) ∧
        (range fun x => c (0, x)) = H₁ ∩ H₂ := by
  constructor
  · intro h
    refine ⟨h.isHeegaardSplitting, ?_⟩
    obtain ⟨S, c, hc, hinj, ho, h₁, h₂, h₁₂⟩ := GenusBound.exists_bicollar_of_splitting h
    have hr : (range fun x => c (0, x)) = H₁ ∩ H₂ := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨(h₁ _).2 le_rfl, (h₂ _).2 le_rfl⟩
      · obtain ⟨⟨t, x⟩, rfl : t = 0, rfl⟩ := h₁₂ hy
        exact ⟨x, rfl⟩
    have hcont : Continuous fun x => c (0, x) :=
      (IsLocalDiffeomorph.contMDiff (n := ∞) hc).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hemb : Topology.IsEmbedding fun x => c (0, x) :=
      (hcont.isClosedEmbedding fun _ _ e => congrArg Prod.snd (hinj e)).isEmbedding
    refine ⟨S, c, ?_, hc, hinj, ho, h₁, h₂, hr⟩
    exact (Checks.HandlebodyCircles.isOfType_frontier h.isSmoothHandlebody_fst).of_homeomorph
      ((Homeomorph.setCongr (hr.trans h.inter_eq_frontier_fst)).symm.trans hemb.toHomeomorph.symm)
  · rintro ⟨h, S, c, -, hc, hinj, -, h₁, h₂, hr⟩
    let e : (S.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S.carrier) :=
      Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ) S.carrier ℝ ∞
    exact HandleCalculus.PieceSplitting.isSmoothHeegaardSplitting_of_bicollar (u := c ∘ e) h
      (fun z => IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (e.isLocalDiffeomorph z) (hc _))
      (hinj.comp e.injective) hr (fun p t => h₁ (t, p)) fun p t => h₂ (t, p)

end Manifold3
