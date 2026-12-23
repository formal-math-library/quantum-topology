import Canon.Lemmas.Port.Knot.TorusClass
import Canon.Lemmas.Port.Manifold.FlatTorus.Diffeomorph
import Canon.Lemmas.Port.Manifold.Surface.Baer.Main
import Canon.Lemmas.Port.TQFT.StandardSurface.Classification
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Canon.Lemmas.Port.Compare.Isotopy
import Canon.Manifold.CompactIsotopy

/-!
# Diffeomorphisms of the torus homotopic to the identity

The torus is the standard surface of genus one, so by Baer's theorem a diffeomorphism of it that is
homotopic to the identity is isotopic to the identity.

## Main results

* `Port.exists_smoothIsotopy_of_homotopic_id`, `Port.areIsotopic_refl_of_homotopic_id`
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Port

open HandlebodyProfile

/-- The torus is diffeomorphic to the standard surface of genus one. -/
theorem exists_diffeomorph_surface_one :
    Nonempty (Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ Surface 1) := by
  obtain ⟨e, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (g := 1) (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  exact ⟨FlatTorus.torusDiffeomorph.symm.trans e⟩

/-- **Baer on the torus**: a diffeomorphism of the torus homotopic to the identity is joined to
it by a smooth isotopy through diffeomorphisms. -/
theorem exists_smoothIsotopy_of_homotopic_id (φ : Torus ≃ₜ Torus)
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ)
    (hφ' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ.symm)
    (h : (φ : C(Torus, Torus)).Homotopic (ContinuousMap.id Torus)) :
    ∃ ψ : ℝ → Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus,
      Manifold.IsCompactlySupportedIsotopy ((𝓡 1).prod (𝓡 1)) ψ ∧ ∀ x, ψ 1 x = φ x := by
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
  have hin : ∀ K : ℝ × Surface 1 → Surface 1, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ K →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
        fun p : ℝ × Torus => e.symm (K (p.1, e p.2)) := fun K hK =>
    e.symm.contMDiff.comp (hK.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)))
  have hat : ∀ K : ℝ × Surface 1 → Surface 1, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ K →
      ∀ t : ℝ, ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
        fun x : Torus => e.symm (K (t, e x)) := fun K hK t =>
    (hin K hK).comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun t =>
      { toFun := fun x => e.symm (F (t, e x))
        invFun := fun x => e.symm (G (t, e x))
        left_inv := fun x => by simp [hGF]
        right_inv := fun x => by simp [hFG]
        contMDiff_toFun := hat F hF t
        contMDiff_invFun := hat G hG t },
    ⟨hin F hF, Diffeomorph.ext fun x => ?_, univ, isCompact_univ,
      fun t x hx => absurd (mem_univ x) hx⟩, fun x => ?_⟩
  · show e.symm (F (0, e x)) = x
    simp [h0]
  · show e.symm (F (1, e x)) = φ x
    simp [h1, f]

/-- **Baer on the torus**: a diffeomorphism of the torus homotopic to the identity is isotopic
to it. -/
theorem areIsotopic_refl_of_homotopic_id (φ : Torus ≃ₜ Torus)
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ)
    (hφ' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ.symm)
    (h : (φ : C(Torus, Torus)).Homotopic (ContinuousMap.id Torus)) :
    AreIsotopic (Homeomorph.refl Torus) φ := by
  obtain ⟨ψ, ⟨hψ, h0, -⟩, h1⟩ := exists_smoothIsotopy_of_homotopic_id φ hφ hφ' h
  have hf : Continuous fun p : I × Torus => ψ p.1 p.2 :=
    hψ.continuous.comp (by fun_prop : Continuous fun p : I × Torus => ((p.1 : ℝ), p.2))
  have hs := continuous_symm_family_of_compactSpace (fun t : I => (ψ t).toHomeomorph) hf
  refine ⟨{ toFun := fun p => (p.1, ψ p.1 p.2)
            invFun := fun p => (p.1, (ψ p.1).symm p.2)
            left_inv := fun p => by simp
            right_inv := fun p => by simp
            continuous_toFun := continuous_fst.prodMk hf
            continuous_invFun := continuous_fst.prodMk hs }, fun _ => rfl, fun y => ?_, fun y => ?_⟩
  · simp [h0]
  · simp [h1]

end Port
