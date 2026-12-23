import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The topological manifold under a polyhedral one

A chart of a piecewise-linear manifold in a vector space is a chart of its topological manifold, so
the boundary of the polyhedral manifold is that of the space.

## Main results

* `Canon.mem_plBoundary_iff_mem_manifoldBoundary`
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [NeZero n] {X U : Set E}
  {f : E → Fin n → ℝ}

/-- A piecewise-linear chart gives a chart of the subspace with the same values. -/
theorem IsPLChartOn.exists_halfSpace_chart (hf : IsPLChartOn n X U f) (x : X) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace n),
      e.source = {y | y.1 ∈ U} ∧ ∀ y ∈ e.source, WithLp.ofLp (e y).val = f y.1 := by
  classical
  have : Nonempty E := ⟨x⟩
  obtain ⟨W, hW, hWeq⟩ := hf.exists_isOpen
  let φ : X → EuclideanHalfSpace n := fun y ↦
    if h : y.1 ∈ U then ⟨WithLp.toLp 2 (f y.1), hf.nonneg ⟨y.2, h⟩⟩ else ⟨0, le_rfl⟩
  have hφ : ∀ y : X, y.1 ∈ U → (φ y).val = WithLp.toLp 2 (f y.1) := fun y hy ↦ by
    simp only [φ, dif_pos hy]
  let g : EuclideanHalfSpace n → X := fun q ↦
    if h : WithLp.ofLp q.val ∈ f '' (X ∩ U) then
      ⟨Function.invFunOn f (X ∩ U) (WithLp.ofLp q.val), (Function.invFunOn_mem h).1⟩ else x
  have hg : ∀ q : EuclideanHalfSpace n, WithLp.ofLp q.val ∈ f '' (X ∩ U) →
      (g q).1 = Function.invFunOn f (X ∩ U) (WithLp.ofLp q.val) := fun q hq ↦ by
    simp only [g, dif_pos hq]
  have htgt : ∀ q : EuclideanHalfSpace n,
      WithLp.ofLp q.val ∈ W ↔ WithLp.ofLp q.val ∈ f '' (X ∩ U) := fun q ↦
    ⟨fun h ↦ hWeq.superset ⟨h, q.2⟩, fun h ↦ (hWeq.subset h).1⟩
  let e : OpenPartialHomeomorph X (EuclideanHalfSpace n) :=
    { toFun := φ
      invFun := g
      source := {y | y.1 ∈ U}
      target := {q | WithLp.ofLp q.val ∈ W}
      map_source' := fun y hy ↦ by
        refine (htgt _).2 ⟨y.1, ⟨y.2, hy⟩, ?_⟩
        rw [hφ y hy]
      map_target' := fun q hq ↦ by
        show (g q).1 ∈ U
        rw [hg q ((htgt q).1 hq)]
        exact (Function.invFunOn_mem ((htgt q).1 hq)).2
      left_inv' := fun y hy ↦ by
        have hm : WithLp.ofLp (φ y).val ∈ f '' (X ∩ U) := ⟨y.1, ⟨y.2, hy⟩, by rw [hφ y hy]⟩
        refine Subtype.ext ?_
        rw [hg _ hm]
        refine hf.injOn (Function.invFunOn_mem hm) ⟨y.2, hy⟩ ?_
        rw [Function.invFunOn_eq hm, hφ y hy]
      right_inv' := fun q hq ↦ by
        have hm := (htgt q).1 hq
        refine Subtype.ext ?_
        rw [hφ _ ((hg q hm).symm ▸ (Function.invFunOn_mem hm).2), hg q hm,
          Function.invFunOn_eq hm]
      open_source := hf.isOpen.preimage continuous_subtype_val
      open_target := hW.preimage ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
      continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2
        (((PiLp.continuous_toLp 2 _).comp_continuousOn (hf.continuousOn.comp
          continuous_subtype_val.continuousOn fun y hy ↦ ⟨y.2, hy⟩)).congr hφ)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((hf.continuousOn_invFunOn.comp ((PiLp.continuous_ofLp 2 _).comp
          continuous_subtype_val).continuousOn fun q hq ↦ (htgt q).1 hq).congr
          fun q hq ↦ hg q ((htgt q).1 hq)) }
  exact ⟨e, rfl, fun y hy ↦ by show WithLp.ofLp (φ y).val = f y.1; rw [hφ y hy]⟩

/-- The boundary of a piecewise-linear manifold is that of its space as a topological manifold. -/
theorem mem_plBoundary_iff_mem_manifoldBoundary (hX : IsPLManifoldSet n X) (x : X) :
    x.1 ∈ plBoundary n X ↔ x ∈ manifoldBoundary n X := by
  obtain ⟨U, f, hf, hxU⟩ := hX x.1 x.2
  obtain ⟨e, hes, hev⟩ := hf.exists_halfSpace_chart x
  have he : x ∈ e.source := hes ▸ hxU
  have h0 : (e x).val 0 = f x.1 0 := congrFun (hev x he) 0
  rw [hf.mem_plBoundary_iff ⟨x.2, hxU⟩, OpenPartialHomeomorph.mem_manifoldBoundary_iff e he,
    mem_manifoldBoundary_halfSpace_iff, h0]

/-- A piecewise-linear manifold without boundary is locally Euclidean everywhere. -/
theorem manifoldInterior_space_eq_univ (hX : IsPLManifoldSet n X) (hb : plBoundary n X = ∅) :
    manifoldInterior n X = univ :=
  manifoldBoundary_eq_empty_iff.1 <| eq_empty_of_forall_notMem fun x hx ↦ by
    have := (mem_plBoundary_iff_mem_manifoldBoundary hX x).2 hx
    rw [hb] at this
    exact this

end Canon
