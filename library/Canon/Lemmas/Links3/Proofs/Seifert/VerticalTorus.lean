/-
Vertical tori of a Seifert fibration, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Seifert.RegularPoints
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Tori
import Canon.Published3.Seifert.IncompressibleVerticalTorus

/-!
# Vertical tori

The proofs speak of a map of the torus whose second circles are fibres, officially a vertical torus
is a subset. The map is a vertical torus exactly when it is injective, carries the second circles
onto fibres and has an incompressible vertical torus as its image.

## Main results

* `Published3.Links.isVerticalTorus_iff`
-/

open Set Function Topology

namespace Published3.Links

open Manifold3 SeifertIsotopy

/-- An embedding is injective on fundamental groups exactly when its image is. -/
theorem isPi1Injective_range_iff {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {f : C(X, M)} (hf : IsEmbedding f) :
    IsPi1Injective (range f) ↔ ∀ p, Injective (FundamentalGroup.map f p) := by
  have key (p : X) : ⇑(FundamentalGroup.map f p) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(range f, M))
        (hf.toHomeomorph p) ∘ FundamentalGroup.map (hf.toHomeomorph : C(X, range f)) p :=
    funext fun γ => FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range f, M)) (hf.toHomeomorph : C(X, range f)) p γ
  have hb (p : X) := FundamentalGroup.map_homeomorph_bijective hf.toHomeomorph p
  refine ⟨fun h p => ?_, fun h x => ?_⟩
  · rw [key]
    exact (h _).comp (hb p).1
  · obtain ⟨p, rfl⟩ := hf.toHomeomorph.surjective x
    have h1 := h p
    rw [key] at h1
    exact h1.of_comp_right (hb p).2

variable {M : Type} [TopologicalSpace M] {S : SeifertFibration M} {τ : C(Circle × Circle, M)}

/-- **Vertical tori.** -/
theorem isVerticalTorus_iff :
    IsVerticalTorus S τ ↔ Injective τ ∧ (∀ u, (range fun v => τ (u, v)) ∈ S.fibres.classes) ∧
      Seifert.IsIncompressibleVerticalTorus S (range τ) := by
  have := S.isOrientableManifold.1
  constructor
  · intro h
    obtain ⟨c, hc, hc0⟩ := h.exists_collar
    have hr : (range fun p => c (p, 0)) = range τ := congrArg range (funext hc0)
    have hτ : IsEmbedding τ := by
      have h1 := hc.isEmbedding.comp (isEmbedding_prodMkLeft (X := Circle × Circle) (0 : ℝ))
      rwa [show c ∘ (fun p => (p, 0)) = τ from funext hc0] at h1
    refine ⟨hτ.injective, h.fibre, ⟨hτ.toHomeomorph.symm⟩,
      hr ▸ isTwoSided_range_of_isOpenEmbedding_real hc,
      (isPi1Injective_range_iff hτ).2 h.injective_map, ?_, ?_⟩
    · rintro _ ⟨⟨u, v⟩, rfl⟩ y hy
      obtain ⟨a, ha⟩ := h.fibre u
      have hva : S.fibres (τ (u, v)) a := ha.subset ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := ha.superset (S.fibres.trans (S.fibres.symm hy) hva)
      exact ⟨(u, w), hw⟩
    · rintro _ ⟨p, rfl⟩
      have h1 := h.regular p
      rw [Seifert.regularPart_eq] at h1
      exact h1.1
  · rintro ⟨hi, hf, ⟨e⟩, h2, hp, hv, hreg⟩
    have hτ : IsEmbedding τ := (τ.continuous.isClosedEmbedding hi).isEmbedding
    have hK : IsCompact (range τ) := isCompact_range τ.continuous
    obtain ⟨h, hh, h0, hn, -⟩ := h2
    obtain ⟨c, hc, hc0⟩ := exists_isOpenEmbedding_real_of_bicollarNhd hK hh h0 hn
    let e' : (Circle × Circle) × ℝ ≃ₜ range τ × ℝ := hτ.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
    have hc' : IsOpenEmbedding (c ∘ e') := hc.comp e'.isOpenEmbedding
    refine ⟨⟨c ∘ e', hc', fun p => hc0 _⟩, (isPi1Injective_range_iff hτ).1 hp, hf, fun p => ?_⟩
    rw [Seifert.regularPart_eq]
    refine ⟨hreg _ ⟨p, rfl⟩, ?_⟩
    rintro ⟨b, hb, hbp⟩
    obtain ⟨q, rfl⟩ := hv _ ⟨p, rfl⟩ b (S.fibres.symm (Quotient.exact hbp))
    rw [show τ q = (c ∘ e') (q, 0) from (hc0 (hτ.toHomeomorph q)).symm,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding hc',
      TorusBoundary.boundary_torus_prod_real] at hb
    exact hb

end Published3.Links
