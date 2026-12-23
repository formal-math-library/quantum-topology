/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.SeamBoxes

/-!
# Diffeomorphisms of glued cobordisms

Two cobordisms are glued from the same pieces.  Diffeomorphisms of the pieces that carry the collars
of the seam in the first one to those in the second one fit together to a diffeomorphism of the
glued cobordisms.

## Main results

* `Supplements.GraphHQFT.exists_diffeomorph_glued`: the diffeomorphism.
-/

open Set Topology Filter Function Manifold HQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {W₀ W₁ W W' : XCobordism.{0} X x 2}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}

/-- **A diffeomorphism of glued cobordisms** from diffeomorphisms of the pieces that match the
collars of the seam. -/
theorem exists_diffeomorph_glued (g : XCobordism.Gluing W₀ W₁ W f)
    (g' : XCobordism.Gluing W₀ W₁ W' f)
    {c₀ c₀' : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₀.W}
    {c₁ c₁' : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₁.W}
    (h₀ : ∀ y, c₀ (halfLineMk 0, y) = W₀.incl₁ y)
    (h₁ : ∀ y, c₁ (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y))
    (hs : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (seamMap g c₀ c₁) (0, y))
    (hs' : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (seamMap g' c₀' c₁') (0, y))
    {Φ₀ : W₀.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W₀.W} {Φ₁ : W₁.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W₁.W}
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hc₀ : ∀ p : EuclideanHalfSpace 1 × W₀.xBase₁.M, halfLineCoord p.1 < ε₀ → Φ₀ (c₀ p) = c₀' p)
    (hc₁ : ∀ p : EuclideanHalfSpace 1 × W₀.xBase₁.M, halfLineCoord p.1 < ε₁ → Φ₁ (c₁ p) = c₁' p)
    (hb₀ : ∀ y, Φ₀ (W₀.incl₁ y) = W₀.incl₁ y)
    (hb₁ : ∀ y, Φ₁ (W₁.incl₀ (f.toDiffeomorph y)) = W₁.incl₀ (f.toDiffeomorph y))
    (ho₀ : W₀.orientation.IsPreserving W₀.orientation Φ₀)
    (ho₁ : W₁.orientation.IsPreserving W₁.orientation Φ₁) :
    ∃ Ψ : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W, W.orientation.IsPreserving W'.orientation Ψ ∧
      (∀ a, Ψ (g.j₀ a) = g'.j₀ (Φ₀ a)) ∧ ∀ b, Ψ (g.j₁ b) = g'.j₁ (Φ₁ b) := by
  have hf : range W₁.incl₀ = range fun m => W₁.incl₀ (f.toDiffeomorph m) :=
    (f.toDiffeomorph.surjective.range_comp W₁.incl₀).symm
  obtain ⟨Ψ, hΨ₀, hΨ₁⟩ := exists_diffeomorph_of_seam
    (c₁ := c₀) (c₂ := c₁) (j₁ := g.j₀) (j₂ := g.j₁) (j₁' := g'.j₀ ∘ Φ₀) (j₂' := g'.j₁ ∘ Φ₁)
    ⟨g.isClosedEmbedding₀.injective, g.isClosedEmbedding₁.injective⟩ g.range_union
    (fun a b => ⟨fun e => by
      obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, e.symm⟩⟩
      obtain rfl := g.isClosedEmbedding₀.injective hm
      exact ⟨m, (h₀ m).symm, (g.isClosedEmbedding₁.injective
        ((g.glue m).symm.trans e)).symm.trans (h₁ m).symm⟩,
      fun ⟨m, ha, hb⟩ => by rw [ha, hb, h₀, h₁]; exact g.glue m⟩)
    (fun a ha => (isLocalDiffeomorphAt_gluing₀ g (image_collar_bottom h₀ ▸ ha)).1)
    (fun b hb => (isLocalDiffeomorphAt_gluing₁ g (hf ▸ image_collar_bottom h₁ ▸ hb)).1)
    hs
    ⟨g'.isClosedEmbedding₀.injective.comp Φ₀.injective,
      g'.isClosedEmbedding₁.injective.comp Φ₁.injective⟩
    ((congrArg₂ (· ∪ ·) (Φ₀.surjective.range_comp g'.j₀)
      (Φ₁.surjective.range_comp g'.j₁)).trans g'.range_union)
    (fun a b => ⟨fun e => by
      obtain ⟨m, hm⟩ := g'.range_inter.subset ⟨⟨_, rfl⟩, ⟨_, e.symm⟩⟩
      have ha : W₀.incl₁ m = Φ₀ a := g'.isClosedEmbedding₀.injective hm
      have hb : W₁.incl₀ (f.toDiffeomorph m) = Φ₁ b :=
        g'.isClosedEmbedding₁.injective ((g'.glue m).symm.trans (hm.trans e))
      exact ⟨m, (Φ₀.injective (ha.symm.trans (hb₀ m).symm)).trans (h₀ m).symm,
        (Φ₁.injective (hb.symm.trans (hb₁ m).symm)).trans (h₁ m).symm⟩,
      fun ⟨m, ha, hb⟩ => by
        rw [ha, hb, h₀, h₁, comp_apply, comp_apply]
        exact ((congrArg g'.j₀ (hb₀ m)).trans (g'.glue m)).trans (congrArg g'.j₁ (hb₁ m).symm)⟩)
    (fun a ha => IsLocalDiffeomorphAt.comp _ _ (Φ₀.isLocalDiffeomorph a)
      (isLocalDiffeomorphAt_gluing₀ g' (fun ⟨m, hm⟩ => ha (image_collar_bottom h₀ ▸
        ⟨m, Φ₀.injective ((hb₀ m).trans hm)⟩))).1)
    (fun b hb => IsLocalDiffeomorphAt.comp _ _ (Φ₁.isLocalDiffeomorph b)
      (isLocalDiffeomorphAt_gluing₁ g' (fun hm => hb (by
        obtain ⟨m, hm⟩ := hf.subset hm
        exact image_collar_bottom h₁ ▸ ⟨m, Φ₁.injective ((hb₁ m).trans hm)⟩))).1)
    fun y => isLocalDiffeomorphAt_congr_of_eventuallyEq (hs' y) (by
      have hs : ∀ᶠ p : ℝ × W₀.xBase₁.M in 𝓝 (0, y), |p.1| < min ε₀ ε₁ :=
        (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simpa using ⟨hε₀, hε₁⟩))
      filter_upwards [hs] with p hp
      simp only [seamMap, comp_apply]
      split_ifs with h
      · refine (congrArg g'.j₀ (hc₀ (halfLineMk (-p.1), p.2) ?_)).symm
        rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h)]
        exact (neg_le_abs _).trans_lt (hp.trans_le (min_le_left _ _))
      · refine (congrArg g'.j₁ (hc₁ (halfLineMk p.1, p.2) ?_)).symm
        rw [halfLineCoord_mk_of_nonneg (not_le.1 h).le]
        exact (le_abs_self _).trans_lt (hp.trans_le (min_le_right _ _)))
  refine ⟨Ψ, ?_, hΨ₀, hΨ₁⟩
  rw [ManifoldOrientation.isPreserving_iff_preservesAt] at ho₀ ho₁ ⊢
  intro z
  have hd : ∀ z, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z := fun z =>
    Ψ.mdifferentiable (by simp) z
  rcases (g.range_union.symm ▸ mem_univ z : z ∈ range g.j₀ ∪ range g.j₁) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · refine Orientation.PreservesAt.of_comp_right
      ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₀ a) ?_ (hd _)
      ((g.contMDiff₀ a).mdifferentiableAt (by simp))
    exact (((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g'.isPreserving₀ _).comp
      (ho₀ a) ((g'.contMDiff₀ _).mdifferentiableAt (by simp))
      (Φ₀.mdifferentiable (by simp) a)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hΨ₀ u).symm)
  · refine Orientation.PreservesAt.of_comp_right
      ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₁ b) ?_ (hd _)
      ((g.contMDiff₁ b).mdifferentiableAt (by simp))
    exact (((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g'.isPreserving₁ _).comp
      (ho₁ b) ((g'.contMDiff₁ _).mdifferentiableAt (by simp))
      (Φ₁.mdifferentiable (by simp) b)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hΨ₁ u).symm)

end Supplements.GraphHQFT
