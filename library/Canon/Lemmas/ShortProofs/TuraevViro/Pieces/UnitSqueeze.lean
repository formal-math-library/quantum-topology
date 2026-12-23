/-
The squeezes of the unit isomorphisms commute with maps that keep the collars.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitLeft
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitRight

/-!
# Squeezes and maps that keep a collar

An injective map of bordisms which carries a collar exactly to a collar, over a surjection of the
ends, commutes with the squeeze along that collar.

## Main results

* `map_collarTwist`: twists along corresponding collars correspond.
* `map_leftUnitDiffeo_glueL`, `map_leftUnitDiffeo_glueR`: the left squeeze.
* `map_rightUnitDiffeo_glueL`, `map_rightUnitDiffeo_glueR`: the right squeeze.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB
open Unoriented.BordismB (stdShift stdReparam)

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Twists along corresponding collars correspond. -/
theorem map_collarTwist {X X' W W' : Type*} {c : EuclideanHalfSpace 1 × X → W}
    {c' : EuclideanHalfSpace 1 × X' → W'} {e : W → W'} {φ : X → X'} (hc : Injective c)
    (hc' : Injective c') (he : Injective e) (hφ : Surjective φ)
    (h : ∀ t x, e (c (t, x)) = c' (t, φ x)) (s : ℝ → ℝ) (w : W) :
    e (collarTwist c s w) = collarTwist c' s (e w) := by
  by_cases hw : w ∈ range c
  · obtain ⟨⟨t, x⟩, rfl⟩ := hw
    rw [collarTwist_apply hc, h, h, collarTwist_apply hc']
  · rw [collarTwist_of_notMem_range hw, collarTwist_of_notMem_range]
    rintro ⟨⟨t, y⟩, hy⟩
    obtain ⟨x, rfl⟩ := hφ y
    exact hw ⟨(t, x), he ((h t x).trans hy)⟩

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {W : BordismB M N} {W' : BordismB M' N'}
  {e : W.carrier → W'.carrier} {δ : ℝ} (hδ : 0 < δ)

/-- The left squeeze of the cylinder commutes with a map keeping the incoming collar. -/
theorem map_leftUnitDiffeo_glueL {φ : M.carrier → M'.carrier}
    (hin : ∀ t x, e (W.inCollar (t, x)) = W'.inCollar (t, φ x)) (u : Icc (0 : ℝ) 1)
    (x : M.carrier) :
    e (leftUnitDiffeo W δ hδ (glueL (cylinder M) W ((cylinderDiffeomorph M).symm (u, x)))) =
      leftUnitDiffeo W' δ hδ
        (glueL (cylinder M') W' ((cylinderDiffeomorph M').symm (u, φ x))) := by
  rw [leftUnitDiffeo_glueL, leftUnitDiffeo_glueL, Diffeomorph.apply_symm_apply,
    Diffeomorph.apply_symm_apply]
  exact hin _ _

/-- The left squeeze of the bordism commutes with a map keeping the incoming collar. -/
theorem map_leftUnitDiffeo_glueR {φ : M.carrier → M'.carrier} (he : Injective e)
    (hφ : Surjective φ) (hin : ∀ t x, e (W.inCollar (t, x)) = W'.inCollar (t, φ x))
    (w : W.carrier) :
    e (leftUnitDiffeo W δ hδ (glueR (cylinder M) W w)) =
      leftUnitDiffeo W' δ hδ (glueR (cylinder M') W' (e w)) := by
  rw [leftUnitDiffeo_glueR, leftUnitDiffeo_glueR]
  exact map_collarTwist (injective_shrunkCollar W.injective_inCollar hδ)
    (injective_shrunkCollar W'.injective_inCollar hδ) he hφ (fun _ _ => hin _ _) _ w

/-- The right squeeze of the cylinder commutes with a map keeping the outgoing collar. -/
theorem map_rightUnitDiffeo_glueR {ψ : N.carrier → N'.carrier}
    (hout : ∀ t y, e (W.outCollar (t, y)) = W'.outCollar (t, ψ y)) (u : Icc (0 : ℝ) 1)
    (y : N.carrier) :
    e (rightUnitDiffeo W δ hδ (glueR W (cylinder N) ((cylinderDiffeomorph N).symm (u, y)))) =
      rightUnitDiffeo W' δ hδ
        (glueR W' (cylinder N') ((cylinderDiffeomorph N').symm (u, ψ y))) := by
  rw [rightUnitDiffeo_glueR, rightUnitDiffeo_glueR, Diffeomorph.apply_symm_apply,
    Diffeomorph.apply_symm_apply]
  exact hout _ _

/-- The right squeeze of the bordism commutes with a map keeping the outgoing collar. -/
theorem map_rightUnitDiffeo_glueL {ψ : N.carrier → N'.carrier} (he : Injective e)
    (hψ : Surjective ψ) (hout : ∀ t y, e (W.outCollar (t, y)) = W'.outCollar (t, ψ y))
    (w : W.carrier) :
    e (rightUnitDiffeo W δ hδ (glueL W (cylinder N) w)) =
      rightUnitDiffeo W' δ hδ (glueL W' (cylinder N') (e w)) := by
  rw [rightUnitDiffeo_glueL, rightUnitDiffeo_glueL]
  exact map_collarTwist (injective_shrunkCollar W.injective_outCollar hδ)
    (injective_shrunkCollar W'.injective_outCollar hδ) he hψ (fun _ _ => hout _ _) _ w

end ShortProofs.TuraevViroExtended
