import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Curves crossing once

Crossing once is symmetric, is kept by diffeomorphisms and depends only on the points of the two
curves.

## Main results

* `SimpleClosedCurve.MeetsOnce.symm`, `SimpleClosedCurve.MeetsOnce.mapDiffeomorph`,
  `SimpleClosedCurve.MeetsOnce.of_range_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace SimpleClosedCurve.MeetsOnce

variable {γ δ γ' : SimpleClosedCurve (𝓡 2) F}

/-- Crossing once is symmetric. -/
protected theorem symm (h : γ.MeetsOnce δ) : δ.MeetsOnce γ :=
  ⟨h.1.symm, inter_comm γ.range δ.range ▸ h.2⟩

/-- Diffeomorphisms keep crossing once. -/
protected theorem mapDiffeomorph (h : γ.MeetsOnce δ) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    (γ.mapDiffeomorph φ).MeetsOnce (δ.mapDiffeomorph φ) := by
  refine ⟨h.1.mapDiffeomorph φ, ?_⟩
  rw [range_mapDiffeomorph, range_mapDiffeomorph, ← image_inter (f := ⇑φ) φ.injective,
    ncard_image_of_injective (f := ⇑φ) _ φ.injective, h.2]

/-- Curves crossing once are not disjoint. -/
theorem not_disjoint (h : γ.MeetsOnce δ) : ¬ Disjoint γ.range δ.range := fun hd => by
  have h2 := h.2
  rw [disjoint_iff_inter_eq_empty.1 hd, ncard_empty] at h2
  exact absurd h2 zero_ne_one

/-- Curves crossing once have different points. -/
theorem range_ne (h : γ.MeetsOnce δ) : γ.range ≠ δ.range := fun he => by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h.2
  rw [← he, inter_self] at hp
  have h0 : γ.toFun 0 = p := (hp ▸ mem_range_self 0 : γ.toFun 0 ∈ ({p} : Set F))
  have h1 : γ.toFun (1 / 2) = p := (hp ▸ mem_range_self _ : γ.toFun (1 / 2) ∈ ({p} : Set F))
  obtain ⟨k, hk⟩ := γ.injective_mod 0 (1 / 2) (h0.trans h1.symm)
  have : (2 * k : ℤ) = 1 := by
    have : (2 * k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Crossing once depends only on the points of the curves. -/
theorem of_range_eq (h : γ.MeetsOnce δ)
    (hr : γ.range = γ'.range) : γ'.MeetsOnce δ :=
  ⟨h.1.of_range_eq hr.symm rfl, hr ▸ h.2⟩

end SimpleClosedCurve.MeetsOnce

end Canon
