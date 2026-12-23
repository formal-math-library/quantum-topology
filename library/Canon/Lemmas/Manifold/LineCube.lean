/-
The cube map of the line: a smooth homeomorphism which is not a local diffeomorphism.
-/
import Canon.Lemmas.Manifold.StructuredPlane
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The cube map of the line

The map `lineCube` of the line to itself which cubes the coordinate is smooth and is a
homeomorphism, hence an open embedding of topological spaces (`isOpenEmbedding_lineCube`), but it
is not a local diffeomorphism (`not_isLocalDiffeomorph_lineCube`): a smooth local inverse `g` at
the origin would satisfy `g (t ^ 3) = t` near `0`, and the derivative of the left side at `0`
vanishes.
-/

open CategoryTheory Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

/-- The cube map of the line: the coordinate `t` goes to `t ^ 3`. -/
def lineCube : line ⟶ line :=
  (⟨fun u => linePoint (lineCoord u ^ 3),
      contMDiff_linePoint.comp ((contDiff_id.pow 3).contMDiff.comp contMDiff_lineCoord)⟩ :
    C^∞⟮𝓡 line.dim, line; 𝓡 line.dim, line⟯)

/-- The cube map sends the point with coordinate `t` to the point with coordinate `t ^ 3`. -/
@[simp]
theorem lineCube_apply (u : line) : lineCube u = linePoint (lineCoord u ^ 3) := rfl

/-- The line is homeomorphic to the real numbers by its coordinate. -/
def lineHomeomorph : line ≃ₜ ℝ where
  toFun := lineCoord
  invFun := linePoint
  left_inv := linePoint_lineCoord
  right_inv := lineCoord_linePoint
  continuous_toFun := contMDiff_lineCoord.continuous
  continuous_invFun := contMDiff_linePoint.continuous

/-- Every real number is a cube. -/
theorem surjective_cube : Function.Surjective (fun t : ℝ => t ^ 3) := by
  refine Continuous.surjective (by fun_prop) (tendsto_pow_atTop (by norm_num)) ?_
  have h : (fun t : ℝ => t ^ 3) = fun t => -((-t) ^ 3) := by
    funext t
    ring
  rw [h]
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop)

/-- The cube map of the real numbers, as a homeomorphism. -/
def realCubeHomeomorph : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).orderIsoOfSurjective (fun t : ℝ => t ^ 3)
    surjective_cube).toHomeomorph

/-- The cube map of the line is an open embedding of topological spaces: it is a
homeomorphism. -/
theorem isOpenEmbedding_lineCube : Topology.IsOpenEmbedding lineCube := by
  have h : (lineCube : line → line) =
      (lineHomeomorph.trans (realCubeHomeomorph.trans lineHomeomorph.symm)) := by
    funext u
    rfl
  rw [h]
  exact Homeomorph.isOpenEmbedding _

/-- The cube map of the line is not a local diffeomorphism. -/
theorem not_isLocalDiffeomorph_lineCube :
    ¬ _root_.IsLocalDiffeomorph (𝓡 line.dim) (𝓡 line.dim) ∞ lineCube := by
  intro h
  obtain ⟨Φ, hΦ, hEq⟩ := h (linePoint 0)
  -- the local inverse, read in the coordinate
  set g : ℝ → ℝ := fun s => lineCoord (Φ.symm (linePoint s)) with hg
  have h0 : linePoint 0 ∈ Φ.target := by
    have h1 : Φ (linePoint 0) ∈ Φ.target := Φ.map_source hΦ
    have h2 : Φ (linePoint 0) = linePoint 0 := by
      rw [← hEq hΦ]
      simp
    rwa [h2] at h1
  have hsymm : ContMDiffAt (𝓡 line.dim) (𝓡 line.dim) ∞ Φ.symm (linePoint 0) :=
    (Φ.contMDiffOn_invFun (linePoint 0) h0).contMDiffAt (Φ.open_target.mem_nhds h0)
  have hgs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g 0 :=
    (contMDiff_lineCoord _).comp (0 : ℝ) (hsymm.comp (0 : ℝ) (contMDiff_linePoint 0))
  have hgd : DifferentiableAt ℝ g 0 :=
    (contMDiffAt_iff_contDiffAt.1 hgs).differentiableAt (by simp)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, g (t ^ 3) = t := by
    have hs : ∀ᶠ t : ℝ in 𝓝 0, linePoint t ∈ Φ.source :=
      contMDiff_linePoint.continuous.continuousAt.eventually (Φ.open_source.mem_nhds hΦ)
    filter_upwards [hs] with t ht
    have h1 : Φ (linePoint t) = linePoint (t ^ 3) := by
      rw [← hEq ht]
      simp
    have h2 : Φ.symm (Φ (linePoint t)) = linePoint t := Φ.left_inv ht
    rw [hg]
    simp only
    rw [← h1, h2, lineCoord_linePoint]
  have hd1 : HasDerivAt (fun t : ℝ => g (t ^ 3)) (deriv g 0 * (3 * (0 : ℝ) ^ 2)) 0 := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    have hg0 : HasDerivAt g (deriv g 0) ((0 : ℝ) ^ 3) := by
      rw [zero_pow (by norm_num)]
      exact hgd.hasDerivAt
    exact HasDerivAt.comp (h := fun t : ℝ => t ^ 3) (h₂ := g) (0 : ℝ) hg0 hp
  have hd2 : HasDerivAt (fun t : ℝ => g (t ^ 3)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev
  have := hd1.unique hd2
  simp at this

end StructuredManifoldSite.Sanity

end
