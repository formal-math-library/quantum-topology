import Canon.Lemmas.Topology.TorusChain.Orient

/-!
# The chain of one torus

`StandardSurface.ChainSpace 1` is diffeomorphic to the flat torus, with the same orientation.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas
open StandardSurface.TorusChain.Smooth StandardSurface.TorusChain.Orient
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.One

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- Every point of `Σ_1` lies in the same piece. -/
theorem pieceIdx_one (x y : ChainSpace 1) : pieceIdx x = pieceIdx y := by
  apply Subtype.ext
  apply Fin.ext
  have h1 := (pieceIdx x).1.isLt
  have h2 := (pieceIdx y).1.isLt
  simp only [chainLength] at h1 h2
  omega

/-- The only piece of `Σ_1`. -/
def k1 : Fin (chainLength 1) := ⟨0, by decide⟩

/-- Piece `0` of `Σ_1` is the whole torus. -/
theorem mem_region_one (p : Circle × Circle) : p ∈ chainRegion 1 k1 := by
  rw [Atlas.chainRegion_one]
  trivial

/-- The quotient map on the whole torus, for `g = 1`. -/
def torusOne (p : Circle × Circle) : ChainSpace 1 :=
  Quot.mk (Neck 1) ⟨(k1, p), mem_region_one p⟩

/-- The quotient map on the whole torus is continuous. -/
theorem continuous_torusOne : Continuous torusOne :=
  continuous_quot_mk.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)

/-- The quotient map on the whole torus is bijective (no neck for `g = 1`). -/
theorem torusOne_bijective : Function.Bijective torusOne := by
  refine ⟨fun p q h => ?_, fun x => ?_⟩
  · exact congrArg (fun a : ChainPiece 1 => a.1.2) (Topo.mk_injective_one h)
  · obtain ⟨⟨⟨k, p⟩, hp⟩, rfl⟩ := Quot.exists_rep x
    have hk : k = k1 := by
      apply Fin.ext
      have := k.isLt
      simp only [chainLength] at this
      change k.val = 0
      omega
    subst hk
    exact ⟨p, rfl⟩

/-- For `g = 1`, the quotient map is a homeomorphism from the whole torus `S¹ × S¹`. -/
def torusOneHomeo : Circle × Circle ≃ₜ ChainSpace 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective torusOne torusOne_bijective)
    continuous_torusOne

/-- `torusOneHomeo` is the quotient map. -/
theorem torusOneHomeo_apply (p : Circle × Circle) : torusOneHomeo p = torusOne p :=
  rfl

/-- A piece followed by a chart of `Y2` is a chart of `Σ_g`. -/
theorem piece_trans_mem {g : ℕ} (k : Idx g) (y : Y2) :
    piece pieceEmb' k ≫ₕ chartAt (EuclideanSpace ℝ (Fin 2)) y ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ChainSpace g) :=
  IsManifold.subset_maximalAtlas ⟨k, _, chart_mem_atlas _ _, rfl⟩

/-- Each piece is `C^∞` on its source. -/
theorem contMDiffOn_piece {g : ℕ} (k : Idx g) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (piece pieceEmb' k) (piece pieceEmb' k).source := by
  intro x hx
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' k x)
  have hxe : x ∈ (piece pieceEmb' k ≫ₕ c).source :=
    ⟨hx, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' k x)⟩
  have h1 := (contMDiffOn_of_mem_maximalAtlas (piece_trans_mem k (piece pieceEmb' k x))).contMDiffAt
    ((piece pieceEmb' k ≫ₕ c).open_source.mem_nhds hxe)
  have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm (c (piece pieceEmb' k x)) :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  refine ((h2.comp x h1).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(piece pieceEmb' k ≫ₕ c).open_source.mem_nhds hxe] with z hz
  exact (c.left_inv hz.2).symm

/-- The inverse of each piece is `C^∞` on its target. -/
theorem contMDiffOn_piece_symm {g : ℕ} (k : Idx g) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (piece pieceEmb' k).symm (piece pieceEmb' k).target := by
  intro y hy
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) y
  have hyt : c y ∈ (piece pieceEmb' k ≫ₕ c).target := by
    refine ⟨c.map_source (mem_chart_source _ _), ?_⟩
    change c.symm (c y) ∈ (piece pieceEmb' k).target
    rw [c.left_inv (mem_chart_source _ _)]
    exact hy
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas (piece_trans_mem k y)).contMDiffAt
    ((piece pieceEmb' k ≫ₕ c).open_target.mem_nhds hyt)
  have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c y :=
    (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))
  refine ((h1.comp y h2).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _)] with z hz
  change (piece pieceEmb' k).symm z = (piece pieceEmb' k).symm (c.symm (c z))
  rw [c.left_inv hz]

/-- The only piece of `Σ_1`. -/
def i1 : Idx 1 := ⟨k1, ⟨_, mem_region_one (1, 1)⟩⟩

/-- Every point of `Σ_1` is in the source of the piece. -/
theorem mem_source_one (x : ChainSpace 1) : x ∈ (piece pieceEmb' i1).source := by
  rw [piece_source]
  obtain ⟨p, rfl⟩ := torusOne_bijective.2 x
  exact ⟨⟨p, mem_region_one p⟩, rfl⟩

/-- Every point of `Y2` is in the target of the piece of `Σ_1`. -/
theorem mem_target_one (y : Y2) : y ∈ (piece pieceEmb' i1).target := by
  have h := (piece pieceEmb' i1).map_source
    (x := pieceMap 1 i1.1 ⟨toY2.symm y, mem_region_one (toY2.symm y)⟩)
    (mem_source_one _)
  rwa [piece_apply, Homeomorph.apply_symm_apply] at h

/-- `Σ_1` is diffeomorphic to the flat torus `Y2 = (ℝ/ℤ)²`, the carrier of the
library's `LagrangianTorusModel.torus2`, by its single piece. -/
def diffeoOne : Diffeomorph (𝓡 2) (𝓡 2) (ChainSpace 1) Y2 ∞ where
  toFun := piece pieceEmb' i1
  invFun := (piece pieceEmb' i1).symm
  left_inv x := (piece pieceEmb' i1).left_inv (mem_source_one x)
  right_inv y := (piece pieceEmb' i1).right_inv (mem_target_one y)
  contMDiff_toFun x := (contMDiffOn_piece i1 x (mem_source_one x)).contMDiffAt
    ((piece pieceEmb' i1).open_source.mem_nhds (mem_source_one x))
  contMDiff_invFun y := (contMDiffOn_piece_symm i1 y (mem_target_one y)).contMDiffAt
    ((piece pieceEmb' i1).open_target.mem_nhds (mem_target_one y))

/-- `diffeoOne` reads `[p]` as `p` in the coordinates of `Y2`. -/
theorem diffeoOne_torusOne (p : Circle × Circle) : diffeoOne (torusOne p) = toY2 p :=
  piece_apply pieceEmb' i1 ⟨p, mem_region_one p⟩

/-- The piece of every point of `Σ_1` is `i1`. -/
theorem pieceIdx_eq_i1 (x : ChainSpace 1) : pieceIdx x = i1 := by
  apply Subtype.ext
  apply Fin.ext
  have h := (pieceIdx x).1.isLt
  simp only [chainLength] at h
  change (pieceIdx x).1.val = 0
  omega

/-- `diffeoOne` reads as the identity in the charts: its derivative is the identity. -/
theorem hasMFDerivAt_diffeoOne (x : ChainSpace 1) :
    HasMFDerivAt (𝓡 2) (𝓡 2) diffeoOne x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨diffeoOne.continuous.continuousAt, ?_⟩
  have hi := pieceIdx_eq_i1 x
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' i1 x)
  have hy : extChartAt (𝓡 2) x x = c (piece pieceEmb' i1 x) := by
    change chartAt (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' (pieceIdx x) x) (piece pieceEmb' (pieceIdx x) x) = _
    rw [hi]
  have hyr : extChartAt (𝓡 2) x x ∈ range (𝓡 2) := by
    rw [modelWithCornersSelf_coe, range_id]
    trivial
  have hev : writtenInExtChartAt (𝓡 2) (𝓡 2) x diffeoOne =ᶠ[𝓝[range (𝓡 2)]
      extChartAt (𝓡 2) x x] id := by
    rw [hy]
    filter_upwards [nhdsWithin_le_nhds
      (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))] with w hw
    change chartAt (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' i1 x) (piece pieceEmb' i1
      ((piece pieceEmb' (pieceIdx x)).symm
        ((chartAt (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' (pieceIdx x) x)).symm w))) = w
    rw [hi, (piece pieceEmb' i1).right_inv (mem_target_one _)]
    exact c.right_inv hw
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin hyr)

/-- `diffeoOne` carries the orientation of `Σ_1` to that of the flat torus. -/
theorem isPreservedBy_diffeoOne : (chainOrientation 1).IsPreservedBy oY2 diffeoOne := by
  intro x b b' hb
  have hbb : ∀ i, b' i = b i := fun i => by
    rw [hb i, (hasMFDerivAt_diffeoOne x).mfderiv]
    rfl
  exact Iff.of_eq (congrArg (· = std2.orientation)
    (congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq hbb)).symm)

/-- With the reversed orientation on `Σ_1`, `diffeoOne` does not carry it to the orientation of
the flat torus. -/
theorem not_isPreservedBy_neg_diffeoOne :
    ¬(chainOrientation 1).neg.IsPreservedBy oY2 diffeoOne := by
  intro hp
  let x : ChainSpace 1 := torusOne 1
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ i, b i = mfderiv (𝓡 2) (𝓡 2) diffeoOne x (b i) := fun i => by
    rw [(hasMFDerivAt_diffeoOne x).mfderiv]
    rfl
  have hpos := isPreservedBy_diffeoOne x b b hb
  have hneg := hp x b b hb
  have := Module.Finite.of_basis b
  have hne := Module.Ray.ne_neg_self ((chainOrientation 1).toFun x)
  rcases Orientation.eq_or_eq_neg b.orientation ((chainOrientation 1).toFun x)
    (Module.finrank_eq_card_basis b).symm with h | h
  · exact hne (h.symm.trans (hneg.2 (hpos.1 h)))
  · exact hne ((hpos.2 (hneg.1 h)).symm.trans h)

end StandardSurface.TorusChain.One
