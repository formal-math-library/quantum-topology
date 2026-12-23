/-
Positive numberings of smooth tetrahedra.
-/
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.RelativeModular.StateSum.Basic.Numbering

/-!
# Positive numberings of smooth tetrahedra

The tetrahedra of an H-triangulation need only be topologically embedded, and a numbering of their
vertices is positive by a local degree. Where they are smooth, this is a condition on the edges.

## Main results

* `TuraevViro.HTriangulation.isPositiveNumbering_iff_edges`: if the tetrahedra are smooth at their
  first vertices, the edges from there to the other vertices form positive bases.
-/

noncomputable section

open Set Topology Filter Ptolemy Module
open scoped Manifold

namespace TuraevViro.HTriangulation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {L : Set M} {H : HTriangulation M L} {o : Manifold.Orientation (𝓡 3) M}
  {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- Every neighbourhood of the first vertex has points inside the tetrahedron. -/
theorem exists_mem_openTetrahedron {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ openTetrahedron, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
  have h : Tendsto (fun s : ℝ => s • barycentre) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s • barycentre) (𝓝 0) (𝓝 ((0 : ℝ) • barycentre)) :=
      tendsto_id.smul tendsto_const_nhds
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hs'⟩, hb⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
    (h.eventually (Metric.ball_mem_nhds 0 hr))).exists
  refine ⟨s • barycentre, fun c => ?_, hb⟩
  have e := simplexPoint_combination 0 barycentre (sub_add_cancel 1 s) c
  rw [smul_zero, zero_add] at e
  rw [e, simplexPoint_barycentre]
  have : 0 ≤ simplexPoint 0 c := by
    refine Fin.cases ?_ (fun i => ?_) c <;> simp [simplexPoint]
  nlinarith

/-- The sign of a tetrahedron is that at its first vertex of a map which extends it. -/
theorem hasLocalSign_numberingMap_of_zero {t : H.tri.Tet} {σ : Equiv.Perm (Fin 4)} {s : ℤ}
    {g : EuclideanSpace ℝ (Fin 3) → M} (hg : EqOn g (H.numberingMap t σ) openTetrahedron)
    (hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) 1 g 0) (h : o.HasLocalSign g 0 s) :
    o.HasLocalSign (H.numberingMap t σ) barycentre s := by
  obtain ⟨Φ, h0, hΦ⟩ := hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_source 0 h0
  obtain ⟨y, hy, hyr⟩ := exists_mem_openTetrahedron hr
  have hc : ContinuousOn g (Metric.ball 0 r) :=
    (Φ.contMDiffOn_toFun.continuousOn.congr hΦ).mono hball
  have hi : InjOn g (Metric.ball 0 r) := fun a ha b hb e =>
    Φ.toPartialEquiv.injOn (hball ha) (hball hb) ((hΦ (hball ha)).symm.trans
      (e.trans (hΦ (hball hb))))
  have hs := (h.of_isPreconnected (by norm_num) Metric.isOpen_ball hc hi
    (convex_ball _ r).isPreconnected subset_rfl (Metric.mem_ball_self hr) hyr).congr
      (hg.eventuallyEq_of_mem (isOpen_openTetrahedron.mem_nhds hy))
  exact hs.of_isPreconnected (by norm_num) isOpen_openTetrahedron
    ((continuousOn_numberingMap t σ).mono openTetrahedron_subset)
    ((injOn_numberingMap t σ).mono openTetrahedron_subset) convex_openTetrahedron.isPreconnected
    subset_rfl hy barycentre_mem_openTetrahedron

/-- **Smooth tetrahedra.** Where the tetrahedra are smooth at their first vertices `v₁`, a numbering
is positive exactly when the edges from `v₁` to `v₂, v₃, v₄` form a positive basis at `v₁`. -/
theorem isPositiveNumbering_iff_edges {g : H.tri.Tet → EuclideanSpace ℝ (Fin 3) → M}
    (hg : ∀ t, EqOn (g t) (H.numberingMap t (π t)) openTetrahedron)
    (hd : ∀ t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) 1 (g t) 0)
    {b : ∀ t, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (g t 0))}
    (hb : ∀ t i, b t i = mfderiv (𝓡 3) (𝓡 3) (g t) 0 (EuclideanSpace.single i 1)) :
    H.tri.IsPositiveNumbering o π ↔
      ∀ t, ((b t).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        o.toFun (g t 0) := by
  rw [isPositiveNumbering_iff_hasLocalSign]
  refine forall_congr' fun t => ?_
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b t
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := e.equiv b' (Equiv.refl _)
  have he : ∀ i, e i = EuclideanSpace.single i 1 := fun i => by simp [e]
  have hA : ∀ v, A v = mfderiv (𝓡 3) (𝓡 3) (g t) 0 v := LinearMap.congr_fun (f := A.toLinearMap)
    (g := (mfderiv (𝓡 3) (𝓡 3) (g t) 0).toLinearMap) (e.ext fun i =>
      (e.equiv_apply i b' (Equiv.refl _)).trans ((hb t i).trans
        (congrArg (mfderiv (𝓡 3) (𝓡 3) (g t) 0) (he i).symm)))
  have key : ∀ o' : Manifold.Orientation (𝓡 3) M,
      (b'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o'.toFun (g t 0) →
        o'.HasLocalSign (g t) 0 1 := fun o' h => by
    refine Manifold.Orientation.hasLocalSign_of_preservesAt ⟨A, hA,
      (Manifold.Orientation.reindex_finCongr_self _ _).trans (Eq.trans ?_ h)⟩
      ((hd t).mdifferentiableAt one_ne_zero) ?_
    · show _root_.Orientation.map _ A (_root_.Orientation.reindex ℝ _ _ e.orientation) = _
      rw [← Basis.orientation_reindex, ← Basis.orientation_map]
      refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
      rw [Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply]
      exact e.equiv_apply _ b' (Equiv.refl _)
    · obtain ⟨Φ, h0, hΦ⟩ := hd t
      filter_upwards [Φ.open_source.mem_nhds h0] with z hz
      exact (Φ.contMDiffOn_toFun.continuousOn.congr hΦ).continuousAt (Φ.open_source.mem_nhds hz)
  refine ⟨fun h => ?_, fun h => hasLocalSign_numberingMap_of_zero (hg t) (hd t) (key o h)⟩
  refine (_root_.Orientation.eq_or_eq_neg (b'.reindex _).orientation _
    (Fintype.card_fin _)).resolve_right fun h' => ?_
  obtain ⟨A, ⟨-, hA⟩ | ⟨h1, -⟩, hp⟩ := key (-o) h'
  · have := hasLocalSign_numberingMap_unique h
      (hasLocalSign_numberingMap_of_zero (hg t) (hd t) ⟨A, Or.inr ⟨rfl, hA⟩, hp⟩)
    norm_num at this
  · norm_num at h1

end TuraevViro.HTriangulation

end
