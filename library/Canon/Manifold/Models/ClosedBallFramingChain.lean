/-
The constant frame field of the closed 3-ball as a singular chain of its frame bundle, and
singular simplices in the fibres of the frame bundle.
-/
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.SimplexBoundaryValue

/-!
# Chains of frames of the closed 3-ball

The frame bundle of the closed unit ball `D³` of `ℝ³`, for its standard orientation, is the
product of the ball and the triples of vectors of `ℝ³` with positive determinant
(`Manifold.ClosedBall.frameHomeomorph`).  This file gives the examples of singular chains of
that bundle which the tests of framings by chains use.

## Main definitions

* `Manifold.ClosedBall.scaledFrame x c hc`: the frame `(c e₀, c e₁, c e₂)` at the point `x`, for
  a factor `c > 0`.
* `Manifold.ClosedBall.constantSection`: the section `x ↦ (e₀, e₁, e₂)` of the frame bundle.
* `Manifold.ClosedBall.fibreSimplex x`: a singular 3-simplex in the fibre of the frame bundle
  over `x`, the frames `((1 + t₀) e₀, (1 + t₀) e₁, (1 + t₀) e₂)` for the barycentric
  coordinates `t`.

## Main results

* `Manifold.ClosedBall.singularChainPush_proj_constantSection`: the projection of the bundle
  maps the image of a chain under the constant section back to the chain; for the fundamental
  cycle `Manifold.ClosedBall.ballChain 3` the boundary of the image lies over the boundary sphere
  (`Manifold.ClosedBall.singularChainBoundary_constantSection_mem`).
* `Manifold.ClosedBall.singularChainBoundary_fibreSimplex_ne_zero`: the simplex in the fibre is
  not a cycle; its boundary is carried by the fibre
  (`Manifold.ClosedBall.singularChainBoundary_fibreSimplex_mem`).
* `Manifold.ClosedBall.singularChainPush_proj_fibreSimplex`: the projection maps the simplex in
  the fibre over `x` to the constant simplex at `x`, which is a boundary.
-/

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace Manifold

namespace ClosedBall

/-- The triple `(c e₀, c e₁, c e₂)` of multiples of the standard basis vectors of `ℝ³` by a
positive factor `c` has positive determinant. -/
theorem smul_single_mem_positiveFrames {c : ℝ} (hc : 0 < c) :
    (fun i : Fin 3 => c • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) ∈
      PositiveFrames 3 := by
  have h1 : (fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    simp
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det _
  rw [AlternatingMap.map_smul_univ _ (fun _ : Fin 3 => c), h1, Basis.det_self]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  positivity

/-- The frame at the point `x` of the closed 3-ball whose vectors are `c e₀, c e₁, c e₂` in the
coordinates of `ℝ³`, for a factor `c > 0`. -/
def scaledFrame (x : ClosedBall 3) (c : ℝ) (hc : 0 < c) :
    OrientedFrameBundle (orientation 3) :=
  (frameHomeomorph 3).symm
    (x, ⟨fun i => c • EuclideanSpace.single i 1, smul_single_mem_positiveFrames hc⟩)

/-- The frame `scaledFrame x c hc` is a frame at the point `x`. -/
theorem proj_scaledFrame (x : ClosedBall 3) (c : ℝ) (hc : 0 < c) :
    OrientedFrameBundle.proj (scaledFrame x c hc) = x :=
  rfl

/-- The differential of the inclusion of the ball in `ℝ³` sends the `i`-th vector of the frame
`scaledFrame x c hc` to `c eᵢ`. -/
theorem mvfderiv_val_vec_scaledFrame (x : ClosedBall 3) (c : ℝ) (hc : 0 < c) (i : Fin 3) :
    mvfderiv (𝓡∂ 3) (val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) x
        (OrientedFrameBundle.vec (scaledFrame x c hc)
          (finCongr finrank_euclideanSpace_fin.symm i)) =
      c • EuclideanSpace.single i 1 := by
  have h := congrArg (fun q => q.2.1 i) ((frameHomeomorph 3).apply_symm_apply
    (x, ⟨fun i => c • EuclideanSpace.single i 1, smul_single_mem_positiveFrames hc⟩))
  exact h

/-- The constant section of the frame bundle of the closed 3-ball: the frame `(e₀, e₁, e₂)` at
every point. -/
def constantSection : C(ClosedBall 3, OrientedFrameBundle (orientation 3)) where
  toFun x := scaledFrame x 1 one_pos
  continuous_toFun := (frameHomeomorph 3).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- The constant section is a section of the frame bundle. -/
theorem proj_constantSection (x : ClosedBall 3) :
    OrientedFrameBundle.proj (constantSection x) = x :=
  rfl

/-- The projection of the frame bundle maps the image of a chain under the constant section
back to the chain. -/
theorem singularChainPush_proj_constantSection (n : ℕ) (z : singularChain (ClosedBall 3) n) :
    singularChainPush n OrientedFrameBundle.proj (singularChainPush n constantSection z) = z := by
  have hid : singularSimplexMap n
      ((OrientedFrameBundle.proj (o := orientation 3)).comp constantSection) = id :=
    funext fun σ => SingularSimplex.ext_toMap fun t => rfl
  rw [← singularChainPush_comp, singularChainPush, Finsupp.lmapDomain_apply, hid,
    Finsupp.mapDomain_id]

/-- The boundary of the image under the constant section of the fundamental cycle `ballChain 3`
of the ball is carried by the frames at the points of the boundary sphere. -/
theorem singularChainBoundary_constantSection_mem :
    singularChainBoundary (OrientedFrameBundle (orientation 3)) 3
        (singularChainPush 3 constantSection (ballChain 3)) ∈
      singularChainsIn (OrientedFrameBundle (orientation 3))
        (OrientedFrameBundle.proj ⁻¹' (𝓡∂ 3).boundary (ClosedBall 3)) 2 := by
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn 2 constantSection (fun x hx => hx)
    singularChainBoundary_ballChain_mem

/-- The map of the standard 3-simplex to the fibre over `x` of the frame bundle of the closed
3-ball sending the barycentric coordinates `t` to the frame with vectors `(1 + t₀) eᵢ`. -/
def fibreSimplexMap (x : ClosedBall 3) :
    C(stdSimplex ℝ (Fin 4), OrientedFrameBundle (orientation 3)) where
  toFun t := scaledFrame x (1 + t 0) (add_pos_of_pos_of_nonneg one_pos (t.2.1 0))
  continuous_toFun := (frameHomeomorph 3).symm.continuous.comp
    (continuous_const.prodMk (Continuous.subtype_mk (continuous_pi fun _ =>
      (continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)).smul
        continuous_const) _))

/-- A singular 3-simplex in the fibre over `x` of the frame bundle of the closed 3-ball: the
frames with vectors `(1 + t₀) eᵢ`, for the barycentric coordinates `t`. -/
def fibreSimplex (x : ClosedBall 3) :
    (TopCat.toSSet.obj (TopCat.of (OrientedFrameBundle (orientation 3)))) _⦋3⦌ :=
  SingularSimplex.ofMap (fibreSimplexMap x)

/-- The simplex `fibreSimplex x` lies in the fibre over `x`. -/
theorem proj_toMap_fibreSimplex (x : ClosedBall 3) (t : stdSimplex ℝ (Fin 4)) :
    OrientedFrameBundle.proj (SingularSimplex.toMap (fibreSimplex x) t) = x := by
  rw [fibreSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The boundary of the simplex in the fibre over `x` is carried by the frames at `x`. -/
theorem singularChainBoundary_fibreSimplex_mem (x : ClosedBall 3) :
    singularChainBoundary (OrientedFrameBundle (orientation 3)) 3
        (Finsupp.single (fibreSimplex x) 1) ∈
      singularChainsIn (OrientedFrameBundle (orientation 3))
        (OrientedFrameBundle.proj ⁻¹' {x}) 2 := by
  have h : Finsupp.single (fibreSimplex x) (1 : ℤ) ∈
      singularChainsIn (OrientedFrameBundle (orientation 3))
        (OrientedFrameBundle.proj ⁻¹' {x}) 3 := by
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
    exact proj_toMap_fibreSimplex x t
  have h' := singularChainBoundary_mem_singularChainsIn h
  exact h'

/-- The projection of the frame bundle maps the simplex in the fibre over `x` to the constant
simplex at `x`, which is the boundary of the constant 4-simplex at `x`. -/
theorem singularChainPush_proj_fibreSimplex (x : ClosedBall 3) :
    singularChainPush 3 OrientedFrameBundle.proj (Finsupp.single (fibreSimplex x) 1) =
      singularChainBoundary (ClosedBall 3) 4 (Finsupp.single
        (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 5)) x)) 1) := by
  rw [singularChainBoundary_single_const, singularChainPush_single]
  refine congrArg (fun τ => Finsupp.single τ (1 : ℤ)) (SingularSimplex.ext_toMap fun t => ?_)
  rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
  exact proj_toMap_fibreSimplex x t

/-- **The simplex in the fibre is not a cycle.**  Its face opposite to the vertex `0` is the
constant simplex at the frame `(e₀, e₁, e₂)`, and its three other faces are equal and begin at
the frame `(2 e₀, 2 e₁, 2 e₂)`. -/
theorem singularChainBoundary_fibreSimplex_ne_zero (x : ClosedBall 3) :
    singularChainBoundary (OrientedFrameBundle (orientation 3)) 3
      (Finsupp.single (fibreSimplex x) 1) ≠ 0 := by
  refine singularChainBoundary_single_ne_zero_of_apply_eq (fibreSimplexMap x)
    (fun p => (frameHomeomorph 3 p).2.1 0 0) fun t => ?_
  have h1 := congrArg (fun q => q.2.1 0 0) ((frameHomeomorph 3).apply_symm_apply
    (x, ⟨fun i => (1 + t 0) • EuclideanSpace.single i 1, smul_single_mem_positiveFrames
      (add_pos_of_pos_of_nonneg one_pos (t.2.1 0))⟩))
  refine h1.trans ?_
  simp

end ClosedBall

end Manifold
