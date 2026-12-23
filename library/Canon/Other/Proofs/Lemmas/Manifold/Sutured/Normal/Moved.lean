import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.BandParallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Normal sheets moved

The rim off a band in which the sheet climbs is the rim without the circles parallel to filled
sutures. So normality depends on the sets of the piece, on the sheet near that part of the rim and
on the presence of some band rim, and is carried along diffeomorphisms.

## Main results

* `Canon.Sutured.Piece.HasBandRimOfWidth.rim_sdiff_filledBand`
* `Canon.Sutured.Piece.IsNormal.of_diffeomorph`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P P₁ : Piece N}
  {φ φ₁ : N → ℂ}

/-- Off a band in which the sheet climbs the rim is what is not parallel to filled sutures. -/
theorem HasBandRimOfWidth.rim_sdiff_filledBand {δ : ℝ} (hb : P.HasBandRimOfWidth φ δ)
    (hφ : P.IsSheet φ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    P.rim φ \ P.filledBand δ = P.rim φ \ {y | P.IsParallelToFilled φ y} :=
  Set.ext fun y => and_congr_right fun hy => not_congr ⟨fun ⟨x, hx, hyx⟩ =>
    have ⟨_, hmono, hcont, hl, hr, heq⟩ := hb.1 x hx
    hφ.isParallelToFilled_of_mem_band hx hδ hδ1 hmono hcont hl hr heq hy hyx, hb.2 y⟩

/-- A normal sheet read through a diffeomorphism on a piece with the same sets is normal, if it
runs in bands about the filled sutures and is changed only near the circles parallel to them. -/
theorem IsNormal.of_diffeomorph (hn : P.IsNormal φ) (hφ : P.IsSheet φ)
    {Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hs : (P.comap Ψ).HasSameSets P₁) (hφ₁ : P₁.IsSheet φ₁)
    (hb : P₁.HasBandRim φ₁)
    (hrim : P₁.rim φ₁ \ {y | P₁.IsParallelToFilled φ₁ y} =
      Ψ ⁻¹' (P.rim φ \ {y | P.IsParallelToFilled φ y}))
    (hgerm : ∀ y ∈ P₁.rim φ₁, ¬ P₁.IsParallelToFilled φ₁ y → φ₁ =ᶠ[𝓝 y] φ ∘ Ψ) :
    P₁.IsNormal φ₁ := by
  obtain ⟨δ, hδ, hδ1, hband, hleaf⟩ := hn
  obtain ⟨δ', hδ', hδ'1, hband'⟩ := hb
  refine ⟨δ', hδ', hδ'1, hband', fun L x hL hdisj hmeet => ?_⟩
  rw [hband.rim_sdiff_filledBand hφ hδ hδ1] at hleaf
  rw [hband'.rim_sdiff_filledBand hφ₁ hδ' hδ'1] at hL hmeet ⊢
  set C := P.rim φ \ {y | P.IsParallelToFilled φ y}
  set C₁ := P₁.rim φ₁ \ {y | P₁.IsParallelToFilled φ₁ y}
  have hsur : Surjective Ψ := Ψ.surjective
  set L₀ := Ψ '' L with hL₀
  have hLL : L = Ψ ⁻¹' L₀ := (preimage_image_eq L Ψ.injective).symm
  have hcl : closure L = Ψ ⁻¹' closure L₀ := by
    rw [hLL]
    exact (Ψ.toHomeomorph.preimage_closure L₀).symm
  have hpart : x ∈ P₁.rPlus \ C₁ ∧ L = connectedComponentIn (P₁.rPlus \ C₁) x ∨
      x ∈ P₁.rMinus \ C₁ ∧ L = connectedComponentIn (P₁.rMinus \ C₁) x → (Ψ x ∈ P.rPlus \ C ∧
      L₀ = connectedComponentIn (P.rPlus \ C) (Ψ x) ∨
      Ψ x ∈ P.rMinus \ C ∧ L₀ = connectedComponentIn (P.rMinus \ C) (Ψ x)) := by
    rw [hs.rPlus_eq, hs.rMinus_eq, hrim, comap_rPlus, comap_rMinus, ← preimage_sdiff,
      ← preimage_sdiff, connectedComponentIn_preimage, connectedComponentIn_preimage, hL₀]
    rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact .inl ⟨h1, image_preimage_eq _ hsur⟩
    · exact .inr ⟨h1, image_preimage_eq _ hsur⟩
  have hmeet₀ : (closure L₀ ∩ C).Nonempty := by
    obtain ⟨y, hy⟩ := hmeet
    rw [hcl, hrim, ← preimage_inter] at hy
    exact ⟨Ψ y, hy⟩
  have hdisj₀ : Disjoint (closure L₀) (P.sutures \ P.filled) := by
    rw [hcl, hs.sutures_eq, hs.filled_eq, comap_sutures, comap_filled, ← preimage_sdiff] at hdisj
    exact Disjoint.of_preimage hsur hdisj
  have hcard : eulerCharacteristic ↥(closure L) +
      (connectedComponentIn P₁.filled '' (P₁.filled ∩ closure L)).ncard =
        eulerCharacteristic ↥(closure L₀) +
          (connectedComponentIn P.filled '' (P.filled ∩ closure L₀)).ncard := by
    rw [hs.filled_eq, comap_filled, hcl, ← preimage_inter,
      image_congr fun y _ => connectedComponentIn_preimage Ψ P.filled y,
      show (fun y => Ψ ⁻¹' connectedComponentIn P.filled (Ψ y)) '' (Ψ ⁻¹' (P.filled ∩ closure L₀))
        = (Ψ ⁻¹' ·) '' (connectedComponentIn P.filled '' (P.filled ∩ closure L₀)) by
          conv_rhs => rw [← image_preimage_eq (P.filled ∩ closure L₀) hsur,
            image_image, image_image],
      ncard_image_of_injective _ hsur.preimage_injective,
      eulerCharacteristic_eq_of_homotopyEquiv
        (Ψ.toHomeomorph.subtype (p := (· ∈ Ψ ⁻¹' closure L₀)) (q := (· ∈ closure L₀))
          fun _ => Iff.rfl).toHomotopyEquiv]
  -- the signs next to the circles
  have hsign : ∀ {p : ℝ → Prop}, (∃ a ∈ C ∩ closure L₀, ∃ᶠ y in 𝓝[L₀] a, p (φ y).im) →
      ∃ a ∈ C₁ ∩ closure L, ∃ᶠ y in 𝓝[L] a, p (φ₁ y).im := by
    rintro p ⟨a, ⟨haC, haL⟩, ha⟩
    obtain ⟨a, rfl⟩ := hsur a
    have haC₁ : a ∈ C₁ := hrim.ge haC
    refine ⟨a, ⟨haC₁, hcl ▸ haL⟩, ?_⟩
    have hmap : map Ψ (𝓝[L] a) = 𝓝[L₀] (Ψ a) := Ψ.toHomeomorph.isEmbedding.map_nhdsWithin_eq L a
    rw [← hmap, frequently_map] at ha
    exact (ha.and_eventually ((hgerm a haC₁.1 haC₁.2).filter_mono nhdsWithin_le_nhds)).mono
      fun y hy => by rw [hy.2]; exact hy.1
  simp only
  rw [hcard]
  rcases hleaf L₀ (Ψ x) (hpart hL) hdisj₀ hmeet₀ with h | ⟨h, hp, hq⟩
  · exact .inl h
  · exact .inr ⟨h, hsign (p := (0 < ·)) hp, hsign (p := (· < 0)) hq⟩

end Canon.Sutured.Piece

end
