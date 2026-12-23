/-
Orientations and the gluing of two ends of a manifold.
-/
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.Lemmas.Manifold.SelfGluing
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Orientations and the gluing of two ends

If both collars preserve orientation, the gluing map preserves it above the core of the band and
reverses it below the core.

## Main result

* `Manifold.SelfGluing.preservesAt_side`.
-/

open Set Function Topology Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SelfGluing

/-- Off height one, the distance from it is a coordinate, which preserves orientation above and
reverses it below. -/
theorem preservesAt_abs_sub {q : EuclideanHalfSpace 1} (hq : halfLineCoord q ≠ 1) :
    MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap fun t => |t - 1|) q ∧
      BordismB.halfLine.PreservesAt
        (if 1 < halfLineCoord q then BordismB.halfLine else -BordismB.halfLine)
        (halfLineMap fun t => |t - 1|) q := by
  have hc := (hasMFDerivAt_halfLineCoord q).mdifferentiableAt
  have hcomp : halfLineCoord ∘ (halfLineMap fun t => |t - 1|) =
      (fun t : ℝ => |t - 1|) ∘ halfLineCoord :=
    funext fun t => halfLineCoord_map (φ := fun t => |t - 1|) (abs_nonneg _)
  have hd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap fun t => |t - 1|) q := by
    have h : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) ∞ (halfLineCoord ∘ (halfLineMap fun t => |t - 1|)) q := by
      rw [hcomp]
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => |t - 1|) (halfLineCoord q) :=
        ContDiffAt.comp (f := fun t : ℝ => t - 1) (halfLineCoord q)
          (contDiffAt_abs (sub_ne_zero.2 hq)) (contDiffAt_id.sub contDiffAt_const)
      exact h1.contMDiffAt.comp q contMDiff_halfLineCoord.contMDiffAt
    exact (contMDiffAt_iff_halfLineCoord_comp.2 h).mdifferentiableAt (by simp)
  have hs : HasDerivAt (fun t : ℝ => t - 1) 1 (halfLineCoord q) :=
    (hasDerivAt_id (halfLineCoord q)).sub_const 1
  refine ⟨hd, ?_⟩
  split_ifs with h
  · have h1 : HasDerivAt (fun t : ℝ => |t - 1|) 1 (halfLineCoord q) :=
      (HasDerivAt.comp (h := fun t : ℝ => t - 1) (halfLineCoord q)
        (hasDerivAt_abs_pos (sub_pos.2 h)) hs).congr_deriv (mul_one 1)
    refine Orientation.PreservesAt.of_comp_left (preservesAt_halfLineCoord _) ?_
      (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hd
    rw [hcomp]
    exact Orientation.PreservesAt.comp
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos h1 one_pos _)
      (preservesAt_halfLineCoord q) h1.differentiableAt.mdifferentiableAt hc
  · have h1 : HasDerivAt (fun t : ℝ => |t - 1|) (-1) (halfLineCoord q) :=
      (HasDerivAt.comp (h := fun t : ℝ => t - 1) (halfLineCoord q)
        (hasDerivAt_abs_neg (sub_neg.2 (lt_of_le_of_ne (not_lt.1 h) hq))) hs).congr_deriv
        (mul_one (-1))
    refine Orientation.PreservesAt.of_comp_left
      (Orientation.preservesAt_neg_neg_iff.2 (preservesAt_halfLineCoord _)) ?_
      (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hd
    rw [hcomp]
    exact Orientation.PreservesAt.comp
      (Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg h1 (by norm_num) _)
      (preservesAt_halfLineCoord q) h1.differentiableAt.mdifferentiableAt hc

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J 1 N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) G) W] [IsManifold ((𝓡∂ 1).prod J) 1 W]
  {c : Bool → EuclideanHalfSpace 1 × N → W} {oN : Orientation J N}
  {o : Orientation ((𝓡∂ 1).prod J) W}

/-- If the collars preserve orientation, the gluing map preserves it above the core and reverses it
below. -/
theorem preservesAt_side
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (c b))
    (ho : ∀ b, (BordismB.halfLine.prod oN).Preserves o (c b)) {p : EuclideanHalfSpace 1 × N}
    (hp : halfLineCoord p.1 ≠ 1) :
    (BordismB.halfLine.prod oN).PreservesAt (if 1 < halfLineCoord p.1 then o else -o) (side c)
      p := by
  obtain ⟨hd, h⟩ := preservesAt_abs_sub hp
  have h1 := Orientation.PreservesAt.prodMap h (Orientation.preservesAt_id oN p.2) hd
    mdifferentiableAt_id
  have h2 : side c =ᶠ[𝓝 p] c (decide (1 < halfLineCoord p.1)) ∘
      Prod.map (halfLineMap fun t => |t - 1|) id := by
    filter_upwards [eventually_decide_eq hp] with q hq
    rw [side, hq]
    rfl
  refine Orientation.PreservesAt.congr_of_eventuallyEq (Orientation.PreservesAt.comp
    (g := c (decide (1 < halfLineCoord p.1))) ?_ h1
      ((hc _ _).mdifferentiableAt (by simp)) (hd.prodMap mdifferentiableAt_id)) h2.symm
  split_ifs
  · exact ho _ _
  · rw [Orientation.neg_prod]
    exact Orientation.preservesAt_neg_neg_iff.2 (ho _ _)

end Manifold.SelfGluing
