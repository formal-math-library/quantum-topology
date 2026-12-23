/-
A creased sphere, and smooth surfaces as local preimages.
-/
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Manifold3.WeakReducibility
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A creased sphere and local preimages of smooth surfaces

The boundary of the part of the closed unit ball in the wedge `|x| ≤ z` is a topological sphere
which near the origin is the folded sheet.  A set that is locally the preimage of a smooth surface
under local diffeomorphisms is a smooth surface.

## Main results

* `Manifold3.SmoothIrreducibleTest.nonempty_homeomorph_creasedSphere`
* `Manifold3.SmoothIrreducibleTest.mem_creasedSphere_iff`
* `Manifold3.SmoothIrreducibleTest.isSmoothSurface_of_local`
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Manifold3

open WeakReducibilityTest

namespace SmoothIrreducibleTest

/-- The half ball cut off by the wedge `|x| ≤ z`. -/
def wedgeBody : Set E3 := {q | |q 0| ≤ q 2} ∩ closedBall 0 1

theorem convex_wedgeBody : Convex ℝ wedgeBody := by
  refine Convex.inter ?_ (convex_closedBall 0 1)
  intro p hp q hq a b ha hb _
  simp only [mem_ofPred_eq] at hp hq ⊢
  calc |(a • p + b • q) 0| ≤ |a * p 0| + |b * q 0| := by
        simpa using abs_add_le (a * p 0) (b * q 0)
    _ ≤ a * p 2 + b * q 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = (a • p + b • q) 2 := by simp

theorem interior_wedgeBody_nonempty : (interior wedgeBody).Nonempty := by
  refine ⟨EuclideanSpace.single (2 : Fin 3) (1 / 2 : ℝ), mem_interior.2
    ⟨{q | |q 0| < q 2} ∩ ball 0 1, fun q hq => ⟨show |q 0| ≤ q 2 from
      le_of_lt hq.1, ball_subset_closedBall hq.2⟩, ?_, ?_⟩⟩
  · exact (isOpen_lt (by fun_prop) (by fun_prop)).inter isOpen_ball
  · constructor
    · simp
    · simp [mem_ball, dist_zero_right]
      norm_num

/-- A sphere with a crease along a segment through the origin. -/
def creasedSphere : Set E3 := frontier wedgeBody

theorem nonempty_homeomorph_creasedSphere :
    Nonempty (creasedSphere ≃ₜ sphere (0 : E3) 1) := by
  obtain ⟨h, -, -, hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_wedgeBody interior_wedgeBody_nonempty (isBounded_closedBall.subset inter_subset_right)
  exact ⟨(h.image creasedSphere).trans (Homeomorph.setCongr hs)⟩

theorem mem_creasedSphere_iff {q : E3} (hq : q ∈ ball (0 : E3) 1) :
    q ∈ creasedSphere ↔ q ∈ folded := by
  have hclosed : IsClosed {q : E3 | |q 0| ≤ q 2} := isClosed_le (by fun_prop) (by fun_prop)
  rw [creasedSphere, wedgeBody, (hclosed.inter isClosed_closedBall).frontier_eq]
  show _ ∧ q ∉ interior ({q : E3 | |q 0| ≤ q 2} ∩ closedBall 0 1) ↔ _
  rw [interior_inter]
  constructor
  · rintro ⟨⟨hle, -⟩, hni⟩
    by_contra hne
    have hlt : |q 0| < q 2 := lt_of_le_of_ne hle (fun h => hne h.symm)
    exact hni ⟨mem_interior.2 ⟨_, fun p (hp : |p 0| < p 2) => show |p 0| ≤ p 2 from hp.le,
      isOpen_lt (show Continuous fun p : E3 => |p 0| by fun_prop)
      (show Continuous fun p : E3 => p 2 by fun_prop), hlt⟩, interior_maximal ball_subset_closedBall
      isOpen_ball hq⟩
  · intro hf
    refine ⟨⟨(show q 2 = |q 0| from hf).ge, ball_subset_closedBall hq⟩, fun hi => ?_⟩
    let c : ℝ → E3 := fun t => q - t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    have hc : Continuous c := by fun_prop
    have hmem : c ⁻¹' {q : E3 | |q 0| ≤ q 2} ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa [c] using mem_interior_iff_mem_nhds.1 hi.1)
    obtain ⟨t, ht, htm⟩ := (Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (nhdsWithin_le_nhds hmem)).exists
    have hq2 : q 2 = |q 0| := hf
    have : |q 0| ≤ q 2 - t := by simpa [c] using htm
    linarith [show (0 : ℝ) < t from ht]

/-- Scaling by `c`, on the set of points that it carries into the open unit ball. -/
noncomputable def shrink (c : ℝ) (hc : 0 < c) : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun z := c • z
  invFun z := c⁻¹ • z
  source := {z | c • z ∈ ball (0 : E3) 1}
  target := ball (0 : E3) 1
  map_source' _ h := h
  map_target' z h := by simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using h
  left_inv' z _ := by simp [smul_smul, inv_mul_cancel₀ hc.ne']
  right_inv' z _ := by simp [smul_smul, mul_inv_cancel₀ hc.ne']
  open_source := isOpen_ball.preimage (continuous_const_smul c)
  open_target := isOpen_ball
  contMDiffOn_toFun := (contDiff_const_smul c).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_const_smul c⁻¹).contMDiff.contMDiffOn

/-- A set that is near each of its points the preimage of a smooth surface under a local
diffeomorphism is a smooth surface. -/
theorem isSmoothSurface_of_local {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [TopologicalSpace N] [ChartedSpace E3 N] {S : Set M} {T : Set N} (hS : IsSmoothSurface S)
    (h : ∀ y ∈ T, ∃ Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) N M ∞,
      y ∈ Ψ.source ∧ ∀ z ∈ Ψ.source, z ∈ T ↔ Ψ z ∈ S) : IsSmoothSurface T := by
  intro y hy
  obtain ⟨Ψ, hyΨ, hiff⟩ := h y hy
  obtain ⟨Φ, hxΦ, himg⟩ := hS (Ψ y) ((hiff y hyΨ).1 hy)
  let g := Ψ.toOpenPartialHomeomorph ≫ₕ Φ.toOpenPartialHomeomorph
  refine ⟨⟨g.toPartialEquiv, g.open_source, g.open_target,
    Φ.contMDiffOn_toFun.comp (Ψ.contMDiffOn_toFun.mono inter_subset_left) fun z hz => hz.2,
    Ψ.contMDiffOn_invFun.comp (Φ.contMDiffOn_invFun.mono inter_subset_left) fun z hz => hz.2⟩,
    ⟨hyΨ, hxΦ⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, ⟨hz, hzT⟩, rfl⟩
    exact ⟨g.map_source hz, (himg.subset ⟨_, ⟨hz.2, (hiff z hz.1).1 hzT⟩, rfl⟩).2⟩
  · rintro p ⟨hp, hpp⟩
    obtain ⟨w, ⟨hw, hwS⟩, hwp⟩ := himg.superset ⟨hp.1, hpp⟩
    have hback : Φ.symm p = w := hwp ▸ Φ.left_inv hw
    refine ⟨g.symm p, ⟨g.map_target hp, (hiff _ (g.map_target hp).1).2 ?_⟩, g.right_inv hp⟩
    have : Ψ (Ψ.symm (Φ.symm p)) = Φ.symm p := Ψ.right_inv hp.2
    exact this.symm ▸ hback.symm ▸ hwS

end SmoothIrreducibleTest

end Manifold3
