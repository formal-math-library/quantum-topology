/-
The open model of a diagram with its region.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Lemmas.Sutured.DiagramModel.Region

/-!
# The model with its region

## Main definitions

* `Sutured.DiagramModel.IsRegion`: the product of a surface and the line with handles, with its
  level, a vertical field and the region.

## Main results

* `Sutured.DiagramModel.IsSignedTubes.exists_isRegion`: the model exists.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The product `S × ℝ` with handles at the tubes `a i`, its level `s`, a vertical field `V` and the
region `0 ≤ H`, whose middle level is the part `ρ ≤ 1` of the surface. -/
structure IsRegion (a : ι → Circle × ℝ → S) (ε : ι → ℝ) (ρ : S → ℝ) (j : S × ℝ → N)
    (k : ι → ℂ × ℝ → N) (s R H : N → ℝ) (V : N → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The tubes. -/
  tubes : IsSignedTubes a ε
  /-- The product with the handles. -/
  space : IsModelSpace a ε j k
  /-- The compact part of the surface. -/
  shell : IsShell a ρ
  /-- The level is smooth. -/
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  /-- The level is the coordinate of the line. -/
  level_old : ∀ x ∉ slits a ε, s (j x) = x.2
  /-- The level has saddles in the handles. -/
  level_handle : ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)
  /-- The field is vertical. -/
  vertical : IsVertical a ε j k s V
  /-- The function `ρ` of the surface is smooth on the whole. -/
  contMDiff_radius : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R
  /-- It is `ρ` off the handles. -/
  radius_old : ∀ x ∉ slits a ε, R (j x) = ρ x.1
  /-- It vanishes on the handles. -/
  radius_handle : ∀ i p, R (k i p) = 0
  /-- The height of the region. -/
  height_eq : ∀ m, H m = 1 - R m - s m ^ 2 / 4
  /-- The region is a compact side. -/
  isCompactSide : Canon.Chartwise.IsCompactSide H
  /-- The height decreases along the field above the middle level and increases below it. -/
  rate : ∀ m, Canon.Sutured.rateAlong V H m = -(s m / 2 * Canon.Sutured.rateAlong V s m)
  /-- Near the middle level the edge is transverse to the levels. -/
  surjective : ∀ m, H m = 0 → |2 * s m| ≤ 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (H x, 2 * s x)) m)

variable {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {ρ : S → ℝ} {j : S × ℝ → N} {k : ι → ℂ × ℝ → N}
  {s R H : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

/-- **The model with its region exists.** -/
theorem IsSignedTubes.exists_isRegion [Finite ι] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space N]
    [SigmaCompactSpace N] (h : IsSignedTubes a ε) (P : IsModelSpace a ε j k) (hρ : IsShell a ρ) :
    ∃ (s R H : N → ℝ) (V : N → EuclideanSpace ℝ (Fin 3)), IsRegion a ε ρ j k s R H V := by
  obtain ⟨s, hs, hsj, hsk⟩ := exists_level P
  obtain ⟨V, hV⟩ := h.exists_isVertical P hs hsj hsk
  obtain ⟨H, R, hR, hRj, hRk, hH, hHs, hHc, hHV, hreg, hsur⟩ := hρ.exists_region h P hs hsj hsk hV
  exact ⟨s, R, H, V, h, P, hρ, hs, hsj, hsk, hV, hR, hRj, hRk, hH, ⟨hHs, hreg, hHc⟩, hHV, hsur⟩

namespace IsRegion

variable (D : IsRegion a ε ρ j k s R H V)

include D

theorem radius_nonneg (m : N) : 0 ≤ R m := by
  rcases D.space.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, -, rfl⟩
  · exact (D.shell.nonneg x.1).trans_eq (D.radius_old x hx).symm
  · exact (D.radius_handle i p).ge

/-- In the region the level is at most two in absolute value. -/
theorem abs_level_le {m : N} (hm : 0 ≤ H m) : |s m| ≤ 2 := by
  have h1 := D.radius_nonneg m
  rw [D.height_eq] at hm
  exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)

/-- The middles of the handles are in the region. -/
theorem middle (i : ι) : s (k i 0) = ε i ∧ H (k i 0) = 3 / 4 := by
  have h1 : s (k i 0) = ε i := by simp [D.level_handle]
  refine ⟨h1, ?_⟩
  rw [D.height_eq, D.radius_handle, h1, sq, D.tubes.mul_self]
  norm_num

end IsRegion

end Sutured.DiagramModel

end
