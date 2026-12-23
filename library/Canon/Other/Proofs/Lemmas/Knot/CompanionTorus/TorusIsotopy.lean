import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Manifold.Isotopy

/-!
# Diffeomorphisms of the torus homotopic to the identity

The torus is the standard surface of genus one, so by Baer's theorem a diffeomorphism of it that is
homotopic to the identity is isotopic to the identity.

## Main results

* `Canon.areIsotopic_refl_of_homotopic_id`
-/

noncomputable section

open scoped Manifold ContDiff unitInterval

namespace Canon

open HandlebodyProfile

/-- The torus is diffeomorphic to the standard surface of genus one. -/
theorem exists_diffeomorph_surface_one :
    Nonempty (Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ Surface 1) := by
  obtain ⟨e, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (g := 1) (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  exact ⟨FlatTorus.torusDiffeomorph.symm.trans e⟩

/-- **Baer on the torus**: a diffeomorphism of the torus homotopic to the identity is isotopic
to it. -/
theorem areIsotopic_refl_of_homotopic_id (φ : Torus ≃ₜ Torus)
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ)
    (hφ' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ.symm)
    (h : (φ : C(Torus, Torus)).Homotopic (ContinuousMap.id Torus)) :
    AreIsotopic (Homeomorph.refl Torus) φ := by
  obtain ⟨e⟩ := exists_diffeomorph_surface_one
  let f : Surface 1 ≃ₜ Surface 1 := (e.symm.toHomeomorph.trans φ).trans e.toHomeomorph
  have hf : f ∈ diffeomorphismGroup (𝓡 2) (Surface 1) :=
    ⟨e.contMDiff.comp (hφ.comp e.symm.contMDiff), e.contMDiff.comp (hφ'.comp e.symm.contMDiff)⟩
  have hom : (f : C(Surface 1, Surface 1)).Homotopic (ContinuousMap.id (Surface 1)) := by
    have := ((ContinuousMap.Homotopic.refl (⟨e, e.continuous⟩ : C(Torus, Surface 1))).comp
      h).comp (ContinuousMap.Homotopic.refl (⟨e.symm, e.symm.continuous⟩ : C(Surface 1, Torus)))
    convert this using 1 <;> ext1 y <;> simp [f]
  let x : Surface 1 := e 1
  obtain ⟨q, hq⟩ := exists_mulEquiv_of_homotopic hom (x := x) rfl rfl
  have hfix : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (f : C(Surface 1, Surface 1)) x a) = a := fun a => by
    have hm : ∀ F : C(Surface 1, Surface 1), FundamentalGroup.mapOfEq F (rfl : F x = F x) a =
        FundamentalGroup.map F x a := fun F =>
      (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
    have := hq a
    rw [hm, hm] at this
    exact this.trans (fundamentalGroup_map_id a)
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ :=
    Baer.isSmoothlyIsotopicToId_of_inner le_rfl f hf q hfix
  have hFc := hF.continuous
  have hGc := hG.continuous
  have he := e.continuous
  have he' := e.symm.continuous
  refine ⟨{ toFun := fun p => (p.1, e.symm (F ((p.1 : ℝ), e p.2)))
            invFun := fun p => (p.1, e.symm (G ((p.1 : ℝ), e p.2)))
            left_inv := fun p => by simp [hGF]
            right_inv := fun p => by simp [hFG]
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun _ => rfl, fun y => ?_, fun y => ?_⟩
  · simp [h0]
  · simp [h1, f]

end Canon
