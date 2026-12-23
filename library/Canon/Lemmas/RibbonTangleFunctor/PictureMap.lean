/-
The figures in the cube of ribbon tangles that are moved in the slab.
-/
import Canon.Lemmas.RibbonTangleFunctor.EdgeMap
import Canon.Lemmas.RibbonTangleFunctor.Picture

/-!
# Figures of moved tangles

A map `S` of the slab and a map `Θ` of the cube correspond in charts.  Then the figure of the edges
that are moved by `S` is the figure of the edges moved by `Θ`.

## Main results

* `RibbonTangle.slabFigure_map`
-/

open Set Topology RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u}

/-- **Moved figures.**  Near the points of `E`, the map `S` of the slab is the map `Θ` of the cube
in the charts `u` and `u'`, and it carries the framing vectors `N` to `N'`. -/
theorem slabFigure_map {u u' : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    {N N' S Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : Differentiable ℝ S) (hΘ : Differentiable ℝ Θ)
    {E : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V)}
    (h : ∀ z ∈ E, ∀ᶠ p in 𝓝 z.1, slabMap u' (S p) = Θ (slabMap u p))
    (hN : ∀ z ∈ E, N' (S z.1) = fderiv ℝ S z.1 (N z.1)) :
    slabFigure u' N' (mapPoint S '' E) = mapPoint Θ '' slabFigure u N E := by
  have hd : ∀ z ∈ E, ∀ v, fderiv ℝ (slabMap u') (S z.1) (fderiv ℝ S z.1 v) =
      fderiv ℝ Θ (slabMap u z.1) (fderiv ℝ (slabMap u) z.1 v) := fun z hz v => by
    have h1 := ((contDiff_slabMap hu').differentiable (by simp) (S z.1)).hasFDerivAt.comp z.1
      (hS z.1).hasFDerivAt
    have h2 := (hΘ (slabMap u z.1)).hasFDerivAt.comp z.1
      ((contDiff_slabMap hu).differentiable (by simp) z.1).hasFDerivAt
    exact congrArg (fun L => L v) (h1.unique (h2.congr_of_eventuallyEq (h z hz)))
  have key : ∀ z ∈ E, ∀ b r : ℝ, (slabMap u' (mapPoint S z).1,
      -fderiv ℝ (slabMap u') (mapPoint S z).1 (mapPoint S z).2.1,
      fderiv ℝ (slabMap u') (mapPoint S z).1 (b • N' (mapPoint S z).1 + r • (mapPoint S z).2.1),
      (mapPoint S z).2.2.2) = mapPoint Θ (slabMap u z.1, -fderiv ℝ (slabMap u) z.1 z.2.1,
        fderiv ℝ (slabMap u) z.1 (b • N z.1 + r • z.2.1), z.2.2.2) := fun z hz b r => by
    simp only [mapPoint, hN z hz, map_neg, ← map_smul, ← map_add, hd z hz,
      (h z hz).self_of_nhds]
  ext w
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, b, hb, r, rfl⟩
    exact ⟨_, ⟨z, hz, b, hb, r, rfl⟩, (key z hz b r).symm⟩
  · rintro ⟨_, ⟨z, hz, b, hb, r, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, b, hb, r, (key z hz b r).symm⟩

/-- The figure of a union. -/
theorem slabFigure_union (u : ℝ × ℝ → ℝ) (N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (E E' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V)) :
    slabFigure u N (E ∪ E') = slabFigure u N E ∪ slabFigure u N E' := by
  ext w
  constructor
  · rintro ⟨z, hz | hz, h⟩
    exacts [Or.inl ⟨z, hz, h⟩, Or.inr ⟨z, hz, h⟩]
  · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    exacts [⟨z, Or.inl hz, h⟩, ⟨z, Or.inr hz, h⟩]

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
