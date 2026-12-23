/-
A factor of a 3-manifold with the line is a surface.
-/
import Canon.Lemmas.PlanarSpace.Chart
import Canon.Lemmas.PlanarSpace.Proofs.LineFactorHomology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible

/-!
# A factor of a 3-manifold with the line is a surface

If near one of the points over `x` the product of a space `X` and the line is homeomorphic to an
open set of 3-space, then `X` has a chart to the plane at `x`.  The space need not be a manifold by
assumption, and no general position is available: `X` is seen to separate like the plane near `x`,
since its homology is that of an open set of 3-space.

## Main results

* `Jordan.exists_openPartialHomeomorph_of_isOpenEmbedding`: the case of an open embedding of the
  product.
* `Jordan.exists_openPartialHomeomorph_of_prod`: the general case.
-/

open Set Metric Topology

namespace Jordan

section Embedding

variable {O : Type} [TopologicalSpace O] {ψ : O × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The line over a point is not open in the product. -/
theorem not_isOpen_singleton_of_isOpenEmbedding (hψ : IsOpenEmbedding ψ) (x : O) :
    ¬ IsOpen ({x} : Set O) := by
  intro h
  have hr : IsOpen (ψ '' ({x} ×ˢ univ)) := hψ.isOpenMap _ (h.prod isOpen_univ)
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hr (ψ (x, 0)) ⟨(x, 0), ⟨rfl, trivial⟩, rfl⟩
  -- the height is injective on a ball, but opposite points of a sphere have the same height
  have : Nonempty (O × ℝ) := ⟨(x, 0)⟩
  let Ψ := hψ.toOpenPartialHomeomorph ψ
  have hΨ : ∀ y ∈ ball (ψ (x, 0)) r, ψ (x, (Ψ.symm y).2) = y := by
    intro y hy
    obtain ⟨⟨x', s⟩, ⟨rfl, -⟩, rfl⟩ := hball hy
    rw [show Ψ.symm (ψ (x', s)) = (x', s) from Ψ.left_inv (mem_univ (x', s))]
  have hc : ContinuousOn (fun y => (Ψ.symm y).2) (ball (ψ (x, 0)) r) :=
    continuous_snd.comp_continuousOn (Ψ.continuousOn_symm.mono fun y hy => by
      rw [← hΨ y hy]
      exact Ψ.map_source (mem_univ _))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  have hmem : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (r / 2),
      ψ (x, 0) + v ∈ ball (ψ (x, 0)) r := fun v hv => by
    rw [mem_ball, dist_self_add_left, mem_sphere_zero_iff_norm.1 hv]
    exact half_lt_self hr0
  have hneg : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (r / 2),
      -v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (r / 2) := fun v hv => by
    rwa [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]
  obtain ⟨v₀, hv₀⟩ := (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3))
    (half_pos hr0).le).nonempty
  have hcf : ContinuousOn (fun v => (Ψ.symm (ψ (x, 0) + v)).2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) (r / 2)) :=
    hc.comp (by fun_prop) hmem
  have hcg : ContinuousOn (fun v => (Ψ.symm (ψ (x, 0) + -v)).2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) (r / 2)) :=
    hcf.comp continuous_neg.continuousOn hneg
  obtain ⟨v, hv, he⟩ : ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (r / 2),
      (Ψ.symm (ψ (x, 0) + v)).2 = (Ψ.symm (ψ (x, 0) + -v)).2 := by
    rcases le_total (Ψ.symm (ψ (x, 0) + v₀)).2 (Ψ.symm (ψ (x, 0) + -v₀)).2 with h | h
    · exact (isPreconnected_sphere hrank _ _).intermediate_value₂ hv₀ (hneg v₀ hv₀) hcf hcg h
        (by simpa using h)
    · exact (isPreconnected_sphere hrank _ _).intermediate_value₂ (hneg v₀ hv₀) hv₀ hcf hcg
        (by simpa using h) h
  have h1 := hΨ _ (hmem v hv)
  rw [he, hΨ _ (hmem _ (hneg v hv)), add_right_inj] at h1
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel v
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, mem_sphere_zero_iff_norm, norm_zero] at hv
  linarith

/-- If the product of `O` with the line is an open set of 3-space, then `O` is a surface. -/
theorem exists_openPartialHomeomorph_of_isOpenEmbedding (hψ : IsOpenEmbedding ψ) (x : O) :
    ∃ Φ : OpenPartialHomeomorph O (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  have : Nonempty (O × ℝ) := ⟨(x, 0)⟩
  have : LocallyPathConnectedSpace (O × ℝ) := hψ.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace O := (isOpenMap_fst.isQuotientMap continuous_fst
    (Prod.fst_surjective (α := O) (β := ℝ))).locallyPathConnectedSpace
  have hemb : IsEmbedding fun z : O => ψ (z, 0) := hψ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let _ : MetricSpace O := hemb.comapMetricSpace _
  have : LocallyCompactSpace (O × ℝ) := hψ.locallyCompactSpace
  have : LocallyCompactSpace O := IsClosedEmbedding.locallyCompactSpace
    (f := fun z : O => (z, (0 : ℝ))) ⟨isEmbedding_prodMkLeft 0, by
      convert isClosed_singleton.preimage (continuous_snd : Continuous (Prod.snd : O × ℝ → ℝ))
        using 1
      ext q
      exact ⟨by rintro ⟨z, rfl⟩; rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩⟩
  -- a neighbourhood of `x` that is contractible in `O`
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hψ.isOpen_range (ψ (x, 0)) (mem_range_self _)
  have hF : IsOpen ((fun z : O => ψ (z, 0)) ⁻¹' ball (ψ (x, 0)) r) :=
    isOpen_ball.preimage hemb.continuous
  set Z := pathComponentIn ((fun z : O => ψ (z, 0)) ⁻¹' ball (ψ (x, 0)) r) x with hZdef
  have hxF : x ∈ (fun z : O => ψ (z, 0)) ⁻¹' ball (ψ (x, 0)) r := mem_ball_self hr0
  have hZ : IsOpen Z := hF.pathComponentIn x
  have hZc : IsPathConnected Z := isPathConnected_pathComponentIn hxF
  have hxZ : x ∈ Z := mem_pathComponentIn_self hxF
  have hZF : ∀ z ∈ Z, ψ (z, 0) ∈ ball (ψ (x, 0)) r := fun z hz =>
    (pathComponentIn_subset hz : z ∈ (fun z : O => ψ (z, 0)) ⁻¹' ball (ψ (x, 0)) r)
  have hnull : (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, O)).Nullhomotopic := by
    have hline : ∀ q : unitInterval × Z,
        AffineMap.lineMap (ψ (q.2, 0)) (ψ (x, 0)) (q.1 : ℝ) ∈ range ψ := fun q =>
      hball ((convex_ball _ _).lineMap_mem (hZF q.2 q.2.2) (mem_ball_self hr0) q.1.2)
    have hinv : ∀ (y : O × ℝ) (h : ψ y ∈ range ψ),
        hψ.isEmbedding.toHomeomorph.symm ⟨ψ y, h⟩ = y := fun y _ =>
      hψ.isEmbedding.toHomeomorph.symm_apply_apply y
    refine ⟨x, ⟨{
      toFun q := (hψ.isEmbedding.toHomeomorph.symm ⟨_, hline q⟩).1
      continuous_toFun := ?_
      map_zero_left z := ?_
      map_one_left z := ?_ }⟩⟩
    · refine continuous_fst.comp ((Homeomorph.continuous _).comp (Continuous.subtype_mk ?_ _))
      simp only [AffineMap.lineMap_apply_module']
      have := hemb.continuous
      fun_prop
    · simp [AffineMap.lineMap_apply_zero, hinv]
    · simp [AffineMap.lineMap_apply_one, hinv]
  have hP := isPlanar_of_isOpenEmbedding hψ hZ hZc hnull
  have : ConnectedSpace Z := isConnected_iff_connectedSpace.1 hZc.isConnected
  have := hZ.locallyPathConnectedSpace
  have := hZ.locallyCompactSpace
  have : Nontrivial Z := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine not_isOpen_singleton_of_isOpenEmbedding hψ x ?_
    rwa [← ((subsingleton_coe Z).1 h).eq_singleton_of_mem hxZ]
  obtain ⟨Φ, hΦ⟩ := hP.exists_openPartialHomeomorph ⟨x, hxZ⟩
  have : Nonempty Z := ⟨⟨x, hxZ⟩⟩
  let Ψ := hZ.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have h1 : Ψ.symm x = ⟨x, hxZ⟩ := Ψ.left_inv (x := ⟨x, hxZ⟩) (mem_univ _)
  refine ⟨Ψ.symm.trans Φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, h1]
  exact ⟨Ψ.map_source (x := ⟨x, hxZ⟩) (mem_univ _), hΦ⟩

end Embedding

/-- **A factor of a 3-manifold with the line is a surface.** If near a point over `x` the product of
`X` with the line is homeomorphic to an open set of 3-space, then `X` has a chart to the plane
at `x`. -/
theorem exists_openPartialHomeomorph_of_prod {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph (X × ℝ) (EuclideanSpace ℝ (Fin 3))) {x : X} {t : ℝ}
    (h : (x, t) ∈ e.source) :
    ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ c.source := by
  obtain ⟨U, V, hU, hV, hxU, htV, hUV⟩ := isOpen_prod_iff.1 e.open_source x t h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV t htV
  -- the open embedding of the product
  let l := OpenPartialHomeomorph.univBall t δ
  have hl : IsOpenEmbedding l := l.isOpenEmbedding (OpenPartialHomeomorph.univBall_source t δ)
  have hlV : ∀ s, l s ∈ V := fun s => hball (by
    rw [← OpenPartialHomeomorph.univBall_target t hδ]
    exact l.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial))
  let φ : U × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => e (q.1, l q.2)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hφ : IsOpenEmbedding φ := by
    have hk := hU.isOpenEmbedding_subtypeVal.prodMap hl
    refine ((hk.toOpenPartialHomeomorph _).trans e).isOpenEmbedding (eq_univ_of_forall fun q => ?_)
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨trivial, hUV ⟨q.1.2, hlV q.2⟩⟩
  -- a copy of the neighbourhood in 3-space
  have hemb : IsEmbedding fun z : U => φ (z, 0) := hφ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let E := hemb.toHomeomorph
  obtain ⟨Φ, hΦ⟩ := exists_openPartialHomeomorph_of_isOpenEmbedding
    (hφ.comp (E.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) (E ⟨x, hxU⟩)
  let Ψ := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have h1 : Ψ.symm x = ⟨x, hxU⟩ := Ψ.left_inv (x := ⟨x, hxU⟩) (mem_univ _)
  refine ⟨Ψ.symm.trans (E.transOpenPartialHomeomorph Φ), ?_⟩
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, h1]
  exact ⟨Ψ.map_source (x := ⟨x, hxU⟩) (mem_univ _), hΦ⟩

end Jordan
