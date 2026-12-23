import Canon.Topology.MappingClassGroup.StandardSurface
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean

/-!
# The plane over a piece of a chain of tori

A piece of the chain is an open subset of a torus, so it is covered by an open set of the plane of
angles.  The covering map is smooth and carries the standard orientation of the plane to
`StandardSurface.TorusChain.chartOrientation`.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open StandardSurface.TorusChain.Orient
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.PieceCover

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- The point of piece `k` at the turns `u`, if there is one. -/
def cover {g : ℕ} (k : Idx g) : EuclideanSpace ℝ (Fin 2) → ChainSpace g :=
  (P k).symm ∘ proj

/-- The turns over the region of piece `k`. -/
def coverDom {g : ℕ} (k : Idx g) : Set (EuclideanSpace ℝ (Fin 2)) := proj ⁻¹' (P k).target

/-- Angles inside the region of a piece give turns in its domain, and `cover` is the class of the
point with these angles. -/
theorem cover_turn {g : ℕ} (k : Idx g) {θ : ℝ × ℝ}
    (h : (Circle.exp θ.1, Circle.exp θ.2) ∈ chainRegion g k.1) :
    turn θ ∈ coverDom k ∧ cover k (turn θ) = Quot.mk _ ⟨(k.1, _), h⟩ := by
  have hθ : proj (turn θ) = toY2 (Circle.exp θ.1, Circle.exp θ.2) := (toY2_exp θ).symm
  have hs : pieceMap g k.1 ⟨_, h⟩ ∈ (P k).source := by
    rw [piece_source]
    exact ⟨_, rfl⟩
  have e : P k (pieceMap g k.1 ⟨_, h⟩) = proj (turn θ) := by rw [piece_apply, hθ]
  refine ⟨?_, ?_⟩
  · rw [coverDom, mem_preimage, ← e]
    exact (P k).map_source hs
  · change (P k).symm (proj (turn θ)) = _
    rw [← e, (P k).left_inv hs]
    rfl

/-- The plane covers a piece smoothly. -/
theorem contMDiffAt_cover {g : ℕ} (k : Idx g) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coverDom k) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (cover k) u := by
  have h : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (P k).symm (P k).target := by
    intro y hy
    set c := chartAt (EuclideanSpace ℝ (Fin 2)) y
    have hm : P k ≫ₕ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ChainSpace g) :=
      IsManifold.subset_maximalAtlas ⟨k, _, chart_mem_atlas _ _, rfl⟩
    have hyt : c y ∈ (P k ≫ₕ c).target := by
      refine ⟨c.map_source (mem_chart_source _ _), ?_⟩
      change c.symm (c y) ∈ (P k).target
      rw [c.left_inv (mem_chart_source _ _)]
      exact hy
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hm).contMDiffAt
      ((P k ≫ₕ c).open_target.mem_nhds hyt)
    have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c y :=
      (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))
    refine ((h1.comp y h2).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _)] with z hz
    change (P k).symm z = (P k).symm (c.symm (c z))
    rw [c.left_inv hz]
  exact (h.contMDiffAt ((P k).open_target.mem_nhds hu)).comp u (contMDiff_proj u)

/-- A local form of `cover k` in the chart at the image point: `w ↦ L (w + m) + c`, with `L` the
identity or a lift of a neck, in any case of positive Jacobian. -/
theorem hasMFDerivAt_cover {g : ℕ} (k : Idx g) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coverDom k) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasMFDerivAt (𝓡 2) (𝓡 2) (cover k) u D ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set x := cover k u with hx
  have hxk : x ∈ (P (pieceIdx x)).source := mem_piece_source pieceEmb' x
  have hzs : proj u ∈ ((P k).symm ≫ₕ P (pieceIdx x)).source := ⟨hu, hxk⟩
  -- it is enough to lift the piece transition near some lift of `proj u`
  suffices h : ∃ u₀ : EuclideanSpace ℝ (Fin 2), proj u₀ = proj u ∧
      ∃ L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), HasFDerivAt L D u₀ ∧
        0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) ∧
      ∀ᶠ v in 𝓝 u₀, proj v ∈ ((P k).symm ≫ₕ P (pieceIdx x)).source →
        P (pieceIdx x) ((P k).symm (proj v)) = proj (L v) by
    obtain ⟨u₀, h0, L, ⟨D, hD, hdet⟩, hev⟩ := h
    refine ⟨D, ⟨(contMDiffAt_cover k hu).continuousAt, ?_⟩, hdet⟩
    have hshift : ∀ v, proj (v + (u₀ - u)) = proj v := fun v => by
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only [proj] at h1 h2 ⊢
      simp only [PiLp.add_apply, PiLp.sub_apply, AddCircle.coe_add, AddCircle.coe_sub, h1, h2,
        sub_self, add_zero]
    have hL0 : proj (L u₀) = P (pieceIdx x) x := by
      rw [← (hev.self_of_nhds (h0 ▸ hzs)), h0]
      rfl
    obtain ⟨c, hc⟩ := trans2_eventuallyEq 0 0 (ctr (P (pieceIdx x) x).1)
      (ctr (P (pieceIdx x) x).2) (z := L u₀ - pt 0 0) (by
        rw [← proj_eq_symm, hL0]
        exact mem_chart_source _ _)
    have hsh : Tendsto (fun w => w + (u₀ - u)) (𝓝 u) (𝓝 u₀) := by
      have := (continuous_add_const (u₀ - u)).tendsto u
      rwa [add_sub_cancel] at this
    have hw1 := hsh.eventually hev
    have hw2 : ∀ᶠ w in 𝓝 u, proj w ∈ ((P k).symm ≫ₕ P (pieceIdx x)).source :=
      ((contMDiff_proj u).continuousAt).eventually
        (((P k).symm ≫ₕ P (pieceIdx x)).open_source.mem_nhds hzs)
    have hw3 := (((continuous_sub_right (pt 0 0)).tendsto (L u₀)).comp
      (hD.continuousAt.tendsto.comp hsh)).eventually hc
    have hform : writtenInExtChartAt (𝓡 2) (𝓡 2) u (cover k) =ᶠ[𝓝 u]
        fun w => L (w + (u₀ - u)) + (c - pt 0 0) := by
      filter_upwards [hw1, hw2, hw3] with w h1 h2 h3
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_apply, id]
      change chartAt (EuclideanSpace ℝ (Fin 2)) (P (pieceIdx x) x)
        (P (pieceIdx x) ((P k).symm (proj w))) = _
      rw [← hshift w] at h2 ⊢
      rw [h1 h2, proj_eq_symm 0 0]
      refine h3.trans ?_
      simp only [Function.comp_apply]
      abel
    have hd : HasFDerivAt (fun w => L (w + (u₀ - u)) + (c - pt 0 0)) D u := by
      have h1 : HasFDerivAt (fun w => w + (u₀ - u))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) u :=
        (hasFDerivAt_id u).add_const _
      have h2 : HasFDerivAt L D (u + (u₀ - u)) := by rwa [add_sub_cancel]
      exact ((h2.comp u h1).add_const _).congr_fderiv (ContinuousLinearMap.comp_id D)
    exact (hd.congr_of_eventuallyEq hform).hasFDerivWithinAt
  rcases trans_cases pieceEmb' k (pieceIdx x) hzs with h | h | h
  · refine ⟨u, rfl, id, ⟨_, hasFDerivAt_id u, by simp⟩, Eventually.of_forall fun v hv => ?_⟩
    rcases trans_cases pieceEmb' k (pieceIdx x) hv with h' | h' | h'
    · exact h'.2
    · have := congrArg Fin.val h.1; omega
    · have := congrArg Fin.val h.1; omega
  · obtain ⟨u₀, hu₀, h0⟩ := toY2_neckSrc_subset h.2.1
    refine ⟨u₀, h0, Lneck, hasFDerivAt_Lneck hu₀, ?_⟩
    filter_upwards [isOpen_annT.mem_nhds hu₀] with v hva hv
    rcases trans_cases pieceEmb' k (pieceIdx x) hv with h' | h' | h'
    · have := congrArg Fin.val h'.1; omega
    · exact h'.2.2.trans (neckY_proj hva)
    · omega
  · obtain ⟨hkj, q, hq, hzq, -⟩ := h
    obtain ⟨u₀, hu₀, h0⟩ := neckY_image_subset ⟨q, hq, hzq.symm⟩
    refine ⟨u₀, h0, Linv, hasFDerivAt_Linv hu₀, ?_⟩
    filter_upwards [isOpen_annPiT.mem_nhds hu₀] with v hva hv
    rcases trans_cases pieceEmb' k (pieceIdx x) hv with h' | h' | h'
    · have := congrArg Fin.val h'.1; omega
    · omega
    · obtain ⟨-, q', hq', hv', hw⟩ := h'
      refine hw.trans ?_
      rw [← psiY_neckY hq', ← hv']
      exact psiY_proj hva

/-- The plane covers a piece preserving the orientation. -/
theorem preservesAt_cover {g : ℕ} (k : Idx g) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coverDom k) :
    (Manifold.Orientation.euclidean 2).PreservesAt (chartOrientation g) (cover k) u := by
  obtain ⟨D, hD, hdet⟩ := hasMFDerivAt_cover k hu
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin std2 std2 ?_ rfl ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · rw [hD.mfderiv]
    have h := std2.det_comp (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) std2
    rw [std2.det_self, mul_one] at h
    exact lt_of_lt_of_eq hdet h.symm

end StandardSurface.TorusChain.PieceCover
