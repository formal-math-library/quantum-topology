/-
The constant frame field of the flat 3-torus as a singular chain of its frame bundle, and
singular simplices in the fibres of the frame bundle.
-/
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.SimplexBoundaryValue

/-!
# Chains of frames of the flat 3-torus

Every tangent space of the flat torus `ℝ³ / ℤ³` is `ℝ³`, and the standard basis is a positively
oriented frame at every point, for the standard orientation.  This file gives singular chains
of the oriented frame bundle of the torus: examples of framings by chains on a closed manifold.

## Main definitions

* `Manifold.FlatTorus.scaledFrame q c hc`: the frame `(c e₀, c e₁, c e₂)` at the point `q`, for
  a factor `c > 0`.
* `Manifold.FlatTorus.constantSection`: the section `q ↦ (e₀, e₁, e₂)` of the frame bundle.
* `Manifold.FlatTorus.fibreSimplex q`: a singular 3-simplex in the fibre of the frame bundle
  over `q`, the frames `((1 + t₀) e₀, (1 + t₀) e₁, (1 + t₀) e₂)` for the barycentric
  coordinates `t`.

## Main results

* `Manifold.FlatTorus.singularChainPush_proj_constantSection`: the projection of the bundle
  maps the image of a chain under the constant section back to the chain; the image of the
  fundamental cycle `Manifold.FlatTorus.cubeCycle 3` of the torus is a cycle
  (`Manifold.FlatTorus.singularChainBoundary_constantSection_cubeCycle`).
* `Manifold.FlatTorus.singularChainBoundary_fibreSimplex_ne_zero`: the simplex in the fibre is
  not a cycle.
* `Manifold.FlatTorus.singularChainPush_proj_fibreSimplex`: the projection maps the simplex in
  the fibre over `q` to the constant simplex at `q`, which is a boundary.
-/

open scoped Manifold Topology
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace Manifold

namespace FlatTorus

/-- A vector field on the flat torus which is constant, as a map to `ℝᵈ`, is continuous as a
map to the tangent bundle: in the preferred charts it is constant, the changes of coordinates
being translations. -/
theorem continuous_totalSpaceMk_of_const {d : ℕ} (w : (q : FlatTorus d) → TangentSpace (𝓡 d) q)
    (v : EuclideanSpace ℝ (Fin d)) (hw : ∀ q, w q = v) :
    Continuous (fun q : FlatTorus d =>
      (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q (w q) :
        TangentBundle (𝓡 d) (FlatTorus d))) := by
  have h : ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 0
      (fun q : FlatTorus d => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q (w q) :
        TangentBundle (𝓡 d) (FlatTorus d))) := by
    intro q₀
    rw [Bundle.contMDiffAt_section]
    have hev : (fun q : FlatTorus d =>
        (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) q₀
          (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q (w q))).2) =ᶠ[𝓝 q₀]
        fun _ => v := by
      have hs : (extChartAt (𝓡 d) q₀).source ∈ 𝓝 q₀ := extChartAt_source_mem_nhds q₀
      filter_upwards [hs] with q hq
      rw [TangentBundle.trivializationAt_apply]
      have h := tangentCoordChange_eq_id (x := q) (y := q₀) (z := q) (mem_extChartAt_source q) hq
      rw [tangentCoordChange_def] at h
      simp only [extChartAt, mfld_simps] at h ⊢
      rw [h]
      exact hw q
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  exact h.continuous

/-- The standard basis of `ℝ³`, as a basis of the tangent space of the flat 3-torus at `q`
indexed by `Fin (finrank ℝ ℝ³)`. -/
def tangentBasis (q : FlatTorus 3) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) q) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)

/-- The standard basis is positively oriented at every point of the torus. -/
theorem orientation_tangentBasis (q : FlatTorus 3) :
    (tangentBasis q).orientation = (orientation 3).toFun q :=
  Basis.orientation_reindex _ _

/-- The multiples `(c e₀, c e₁, c e₂)` of the standard basis vectors by a factor `c > 0` form a
positively oriented frame of the flat 3-torus at every point `q`. -/
theorem isOrientedFrame_smul (q : FlatTorus 3) {c : ℝ} (hc : 0 < c) :
    IsOrientedFrame (orientation 3) (q, fun i => ⟨q, c • tangentBasis q i⟩) := by
  have h := OrientedFrameBundle.isOrientedFrame_sum_smul (o := orientation 3) (tangentBasis q)
    (orientation_tangentBasis q)
    (A := c • (1 : Matrix (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ))
    (by rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_pos hc _)
  have h2 : (fun i => (⟨q, ∑ j, (c • (1 : Matrix (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ)) j i • tangentBasis q j⟩ :
        TangentBundle (𝓡 3) (FlatTorus 3))) = fun i => ⟨q, c • tangentBasis q i⟩ := by
    funext i
    congr 1
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  rwa [h2] at h

/-- The frame at the point `q` of the flat 3-torus with the vectors `c e₀, c e₁, c e₂`, for a
factor `c > 0`. -/
def scaledFrame (q : FlatTorus 3) (c : ℝ) (hc : 0 < c) : OrientedFrameBundle (orientation 3) :=
  ⟨(q, fun i => ⟨q, c • tangentBasis q i⟩), isOrientedFrame_smul q hc⟩

/-- The frame `scaledFrame q c hc` is a frame at the point `q`. -/
theorem proj_scaledFrame (q : FlatTorus 3) (c : ℝ) (hc : 0 < c) :
    OrientedFrameBundle.proj (scaledFrame q c hc) = q :=
  rfl

/-- The `i`-th vector of the frame `scaledFrame q c hc` is `c eᵢ`. -/
theorem vec_scaledFrame (q : FlatTorus 3) (c : ℝ) (hc : 0 < c)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    OrientedFrameBundle.vec (scaledFrame q c hc) i =
      c • (EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) := by
  change c • ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) i :
      EuclideanSpace ℝ (Fin 3)) = _
  rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

/-- The constant section of the frame bundle of the flat 3-torus: the frame `(e₀, e₁, e₂)` at
every point. -/
def constantSection : C(FlatTorus 3, OrientedFrameBundle (orientation 3)) where
  toFun q := scaledFrame q 1 one_pos
  continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun i =>
    continuous_totalSpaceMk_of_const (fun q => (1 : ℝ) • tangentBasis q i)
      ((1 : ℝ) • tangentBasis 0 i) fun _ => rfl)) _

/-- The constant section is a section of the frame bundle. -/
theorem proj_constantSection (q : FlatTorus 3) :
    OrientedFrameBundle.proj (constantSection q) = q :=
  rfl

/-- The projection of the frame bundle maps the image of a chain under the constant section
back to the chain. -/
theorem singularChainPush_proj_constantSection (n : ℕ) (z : singularChain (FlatTorus 3) n) :
    singularChainPush n OrientedFrameBundle.proj (singularChainPush n constantSection z) = z := by
  have hid : singularSimplexMap n
      ((OrientedFrameBundle.proj (o := orientation 3)).comp constantSection) = id :=
    funext fun σ => SingularSimplex.ext_toMap fun t => rfl
  rw [← singularChainPush_comp, singularChainPush, Finsupp.lmapDomain_apply, hid,
    Finsupp.mapDomain_id]

/-- The image under the constant section of the fundamental cycle `cubeCycle 3` of the torus is
a cycle. -/
theorem singularChainBoundary_constantSection_cubeCycle :
    singularChainBoundary (OrientedFrameBundle (orientation 3)) 3
      (singularChainPush 3 constantSection (cubeCycle 3)) = 0 := by
  have h : singularChainBoundary (FlatTorus 3) 3 (cubeCycle 3) = 0 :=
    singularChainBoundary_cubeCycle 2
  rw [singularChainBoundary_singularChainPush, h, map_zero]

/-- The map of the standard 3-simplex to the fibre over `q` of the frame bundle of the flat
3-torus sending the barycentric coordinates `t` to the frame with vectors `(1 + t₀) eᵢ`. -/
def fibreSimplexMap (q : FlatTorus 3) :
    C(stdSimplex ℝ (Fin 4), OrientedFrameBundle (orientation 3)) where
  toFun t := scaledFrame q (1 + t 0) (add_pos_of_pos_of_nonneg one_pos (t.2.1 0))
  continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun _ =>
    (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) q).comp
      ((continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)).smul
        continuous_const))) _

/-- A singular 3-simplex in the fibre over `q` of the frame bundle of the flat 3-torus: the
frames with vectors `(1 + t₀) eᵢ`, for the barycentric coordinates `t`. -/
def fibreSimplex (q : FlatTorus 3) :
    (TopCat.toSSet.obj (TopCat.of (OrientedFrameBundle (orientation 3)))) _⦋3⦌ :=
  SingularSimplex.ofMap (fibreSimplexMap q)

/-- The simplex `fibreSimplex q` lies in the fibre over `q`. -/
theorem proj_toMap_fibreSimplex (q : FlatTorus 3) (t : stdSimplex ℝ (Fin 4)) :
    OrientedFrameBundle.proj (SingularSimplex.toMap (fibreSimplex q) t) = q := by
  rw [fibreSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The projection of the frame bundle maps the simplex in the fibre over `q` to the constant
simplex at `q`, which is the boundary of the constant 4-simplex at `q`. -/
theorem singularChainPush_proj_fibreSimplex (q : FlatTorus 3) :
    singularChainPush 3 OrientedFrameBundle.proj (Finsupp.single (fibreSimplex q) 1) =
      singularChainBoundary (FlatTorus 3) 4 (Finsupp.single
        (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 5)) q)) 1) := by
  rw [singularChainBoundary_single_const, singularChainPush_single]
  refine congrArg (fun τ => Finsupp.single τ (1 : ℤ)) (SingularSimplex.ext_toMap fun t => ?_)
  rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
  exact proj_toMap_fibreSimplex q t

/-- **The simplex in the fibre is not a cycle.**  Its face opposite to the vertex `0` is the
constant simplex at the frame `(e₀, e₁, e₂)`, and its three other faces begin at the frame
`(2 e₀, 2 e₁, 2 e₂)`. -/
theorem singularChainBoundary_fibreSimplex_ne_zero (q : FlatTorus 3) :
    singularChainBoundary (OrientedFrameBundle (orientation 3)) 3
      (Finsupp.single (fibreSimplex q) 1) ≠ 0 := by
  refine singularChainBoundary_single_ne_zero_of_apply_eq (fibreSimplexMap q)
    (fun p => EuclideanSpace.proj (0 : Fin 3)
      (OrientedFrameBundle.vec p ((finCongr finrank_euclideanSpace_fin).symm 0))) fun t => ?_
  have h := vec_scaledFrame q (1 + t 0) (add_pos_of_pos_of_nonneg one_pos (t.2.1 0))
    ((finCongr finrank_euclideanSpace_fin).symm 0)
  refine (congrArg (EuclideanSpace.proj (0 : Fin 3)) h).trans ?_
  simp

end FlatTorus

end Manifold
