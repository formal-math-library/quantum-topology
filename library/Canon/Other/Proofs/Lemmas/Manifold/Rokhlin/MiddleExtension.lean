import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ExtensionGluing
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FillingSignature
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandlesOfField
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTubes
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueInvariance

/-!
# The middle of a filling as an extension of a presentation

The upper level of the middle part of an ordered Morse function is presented by an extension of a
presentation of the lower level by the attaching circles of the middle handles, with the spin
structure of the same sublink, and the difference of the signatures is that of the filling.

## Main results

* `Canon.Bordism.exists_extension_middle`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

namespace Bordism

open SphereThree

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier}

/-- The upper level of the middle is presented, with its spin structure, by an extension of a
presentation of the lower one, and the signatures differ by that of the filling. -/
theorem exists_extension_middle {τ : ManifoldSpinStructure W.orientation 4}
    {s : ManifoldSpinStructure N.orientation 3} {s' : ManifoldSpinStructure N'.orientation 3}
    (hf : W.IsOrderedMorse f a b) (hι : W.IsRegularLevel f a ι) (hs : W.RestrictsTo τ f ι s)
    (hι' : W.IsRegularLevel f b ι') (hs' : W.RestrictsTo τ f ι' s') {F : SpatialFramedLink}
    {C : Finset (Fin F.numComponents)} (hF : F.PresentsSpin C s) :
    ∃ (G : SpatialFramedLink) (e : Fin F.numComponents ↪ Fin G.numComponents),
      F.IsExtension G e ∧ G.PresentsSpin (C.map e) s' ∧
        IsCharacteristicSet G.linkingMatrix (C.map e) ∧
        HasSignature W.orientation (IntegralForm.signature G.linkingMatrix -
          IntegralForm.signature F.linkingMatrix) := by
  obtain ⟨f₁, hf₁, hla, hlb, hev, hchart⟩ := hf.exists_morseChart
  have hev₁ : ∀ x, f₁ =ᶠ[𝓝 (ι x)] f := fun x => hev _ (.inl (hι.range_eq.le (mem_range_self x)))
  have hev₂ : ∀ x, f₁ =ᶠ[𝓝 (ι' x)] f :=
    fun x => hev _ (.inr (hι'.range_eq.le (mem_range_self x)))
  replace hs := hs.congr hev₁
  replace hs' := hs'.congr hev₂
  replace hι := hι.congr hla fun x hx => hev x (.inl hx)
  replace hι' := hι'.congr hlb fun x hx => hev x (.inr hx)
  obtain ⟨T, ψ, σ, hT, g, hpar⟩ := hF
  obtain ⟨V, φ, hV, hφ, hdesc⟩ := hf₁.exists_field_descendsOff hι hchart g.isClosed_outside
    g.coveredByCurves_outside
  obtain ⟨H, hH⟩ := exists_middleHandles_of_field hf₁ hι hι' hV hφ g.isClosed_outside hdesc
  obtain ⟨T', C₀, hT', hC₀, hC₀F, hT'C, hTH⟩ := g.exists_tubes_space H.gluing.link hH
  have hglue : IsFramedSurgeryGluing N.orientation N'.orientation
      (fun j => ψ ∘ toSphereThree ∘ T' j) H.newTube H.climb := by
    rw [funext hTH]; exact H.gluing
  obtain ⟨G, x, hext, hnum, hcurve, hframe, T'', σ', hT'', g'⟩ :=
    SpatialFramedLink.exists_extension_gluing g hT hT' hC₀ hC₀F hT'C hglue
  have hcore : ∀ p ∉ G.toLink.image, ψ (toSphereThree p) ∉ ⋃ j, coreCircle (H.tube j) := by
    intro p hp hm
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    have hpF : p ∉ F.toLink.image := fun h => hp <| by
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨_, u, (congrFun (hext k).1 u).trans hu⟩
    rw [← hTH j] at hz
    have hqF : T' j (Circle.exp (2 * π * t), 0) ∉ F.toLink.image :=
      disjoint_left.1 hC₀F (hT'C j (mem_range_self _))
    have e := toSphereThree_injective (g.exterior_injective
      (fun h => hqF (toSphereThree_injective.mem_set_image.1 h))
      (fun h => hpF (toSphereThree_injective.mem_set_image.1 h)) hz)
    exact hp (mem_iUnion.2 ⟨x (.inr j), t, (congrFun (hcurve j) t).trans e⟩)
  have hpar' := H.hasSublinkParity_extension hf₁.isAdapted.isMorse.1 hι hι' hf₁.lt.le hs hs'
    hext g hpar hcore
  have hG : G.PresentsSpin (C.map (Embedding.inl.trans x.toEmbedding)) s' :=
    ⟨T'', H.climb ∘ ψ, σ', hT'', g', hpar'⟩
  exact ⟨G, _, hext, hG, hG.isCharacteristicSet,
    H.hasSignature_sub hf₁ hι (e := Embedding.inl.trans x.toEmbedding)
      (π' := fun j => x (.inr j)) (T := T')
      (SpatialFramedLink.isTubedExtension_of_equiv hT' x hext (fun j => hC₀F.mono_left (hT'C j))
        hcurve hframe) hT g fun j p => (congrFun (hTH j) p).symm⟩

end Bordism

end Canon

end
