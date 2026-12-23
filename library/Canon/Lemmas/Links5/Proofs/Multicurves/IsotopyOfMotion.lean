/-
Multicurves of a marked surface that move into each other are moved by an isotopy of the surface.
-/
import Canon.Lemmas.Links5.Proofs.Multicurves.MovingTangles
import Canon.Other.Proofs.Skein.MarkedMulticurve

/-!
# Isotopies of the surface that follow a moving multicurve

A multicurve of a marked surface is on the one hand a link that lies flat, on the other hand the
set of the points of its curves.  If a flat link moves through flat links into another, then an
isotopy of the surface that fixes the marked points carries the curves of the one onto those of the
other.

## Main definitions

* `Links5.curves`: the points of the curves of a flat link.

## Main results

* `Links5.exists_isotopy_of_isIsotopic`: the isotopy of the surface.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff
open Canon Canon.Skein Canon.MarkedSurface

noncomputable section

namespace Links5

variable {S : MarkedSurface}

/-- The points of the surface under a tangle over the surface without its marked points. -/
def curves (T : Tangle S.punctured) : Set S.carrier :=
  (fun k : FramedPoint S.punctured => (k.proj.1 : S.carrier)) '' T.support

/-- If a flat link moves through flat links into another, then an isotopy of the surface that fixes
the marked points carries the curves of the one onto those of the other. -/
theorem exists_isotopy_of_isIsotopic {C C' : S.FlatMulticurve} (h : C.IsIsotopic C') :
    ∃ Φ : (ℝ × S.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S.carrier),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
      (∀ t, ∀ b ∈ (S.marked : Set S.carrier), Φ (t, b) = (t, b)) ∧
      (fun x => (Φ (1, x)).2) '' curves C.link.toTangle = curves C'.link.toTangle := by
  obtain ⟨Φ, Ψ, hb, hΦ, hΨ, hflat, h0, h0', h1⟩ := h
  obtain ⟨Θ, hΘ, hΘ0, hΘb, hΘc, hΘa⟩ :=
    (isMovingCurves_of_isEmbeddedDiagram hb hΦ hΨ fun s => (hflat s).1).exists_isotopy
      S.marked.finite_toSet.isClosed (fun i q => (Φ i q).proj.1.2)
      fun i s t _ => (Ψ i (s, t)).proj.1.2
  refine ⟨Θ, hΘ, hΘ0, hΘb, ?_⟩
  rw [curves, curves, ← h1, image_image]
  simp only [Tangle.support, image_union, image_iUnion, ← range_comp, ← image_comp]
  refine congrArg₂ _ (iUnion_congr fun i => congrArg range (funext fun t => ?_))
    (iUnion_congr fun i => image_congr fun t ht => ?_)
  · rw [Function.comp_apply, ← h0]
    exact congrArg Prod.snd (hΘc i t)
  · rw [Function.comp_apply, ← h0' i t ht]
    exact congrArg Prod.snd (hΘa i t ht)

end Links5
