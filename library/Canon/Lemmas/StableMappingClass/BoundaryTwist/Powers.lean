/-
Powers of a left boundary twist.
-/
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Direction
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Powers of a left boundary twist

All left boundary twists act on the fundamental group at a boundary point as conjugation by the
boundary loop, whose powers are distinct and not central from genus one on.

## Main results

* `StableMappingClass.IsLeftBoundaryTwist.eq_one_of_zpow`: the only power of a left boundary twist
  that is a left boundary twist is the first.
-/

open Set Surface
open scoped Manifold ContDiff

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

/-- **A left boundary twist is no other power of another**: for one boundary circle and genus at
least one, if `t` and `t ^ m` are left boundary twists then `m = 1`. -/
theorem IsLeftBoundaryTwist.eq_one_of_zpow (hS : IsOfType S g 1 0) (hg : 1 ≤ g)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {m : ℤ}
    (htm : IsLeftBoundaryTwist o (t ^ m)) : m = 1 := by
  have := hS.t2Space
  have hb : (𝓡∂ 2).boundary S = {y : S | ¬ IsPlanarAt y} :=
    boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin
  have hpc : IsPathConnected ((𝓡∂ 2).boundary S) := by
    have h := BirmanCraggs.isPathConnected_boundary_of_isOfType hS
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt, ← hb] at h
  obtain ⟨x, hx⟩ := hpc.nonempty
  obtain ⟨b, hbe, rfl, -, -, hr, hact⟩ :=
    exists_boundaryAction_eq_conj hpc.isConnected.isPreconnected ht hx
  have heq := boundaryAction_leftTwist_eq hpc.isConnected.isPreconnected htm ht hx
  rw [map_zpow, hact, ← map_zpow] at heq
  obtain ⟨μ', hμ'⟩ := hS.exists_mulEquiv_circleClass (bottomCircle hbe.continuous)
    (fun z w h => (Prod.ext_iff.1 (hbe.injective h)).1) fun z => by
      have hz : bottomCircle hbe.continuous z ∈ (𝓡∂ 2).boundary S := hr ▸ mem_range_self z
      rwa [hb] at hz
  set B := bottomClass hbe.continuous (rfl : b (1, ⊥) = b (1, ⊥))
  let μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g) := μ'
  have hμB : μ B = surfaceRelator g := hμ'
  have hone : MulAut.conj (B ^ (m - 1)) = 1 := by
    rw [zpow_sub_one, map_mul, heq, map_inv, mul_inv_cancel]
  have hcen : surfaceRelator g ^ (m - 1) ∈ Subgroup.center (FreeGroup (Fin g ⊕ Fin g)) := by
    rw [Subgroup.mem_center_iff]
    intro v
    have h : μ (B ^ (m - 1) * μ.symm v * (B ^ (m - 1))⁻¹) = μ (μ.symm v) :=
      congrArg μ (DFunLike.congr_fun hone (μ.symm v))
    simp only [map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, hμB] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have : Nontrivial (Fin g ⊕ Fin g) := ⟨⟨.inl ⟨0, hg⟩, .inr ⟨0, hg⟩, by simp⟩⟩
  rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hcen
  exact sub_eq_zero.1
    ((IsMulTorsionFree.zpow_eq_one_iff_right (surfaceRelator_ne_one (by omega))).1 hcen)

end StableMappingClass
