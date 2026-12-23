import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Homotopy classes of paths in locally simply connected spaces

A property of path classes that is stable under concatenation and holds for small paths holds for
all paths; two paths inside a simply connected set are homotopic; manifolds have simply connected
neighbourhoods.
-/

open Set Topology unitInterval

namespace Canon.PathClass

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A property of path classes that is stable under concatenation and holds for the paths inside a
neighbourhood of one of their ends holds for every path class. -/
theorem induction_of_centred {U : X → Set X} (hU : ∀ x, U x ∈ 𝓝 x)
    {R : ∀ y z : X, Path.Homotopic.Quotient y z → Prop}
    (htrans : ∀ (a b c : X) (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c),
      R a b p → R b c q → R a c (p.trans q))
    (hlocal : ∀ (a b : X) (p : Path a b), range p ⊆ U a ∨ range p ⊆ U b →
      R a b (Path.Homotopic.Quotient.mk p))
    {y z : X} (q : Path.Homotopic.Quotient y z) : R y z q := by
  induction q using Path.Homotopic.Quotient.ind with | mk p =>
  let S : I → Prop := fun t ↦ R (p 0) (p t) (Path.Homotopic.Quotient.mk (p.subpath 0 t))
  have step : ∀ s t : I, R (p s) (p t) (Path.Homotopic.Quotient.mk (p.subpath s t)) →
      S s → S t := by
    intro s t h hs
    have h' := htrans _ _ _ _ _ hs h
    rwa [← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p 0 s t⟩] at h'
  have hloc : IsLocallyConstant S := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (p.continuous.continuousAt.preimage_mem_nhds (hU (p t)))
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have small : ∀ a b : I, dist a t < ε → dist b t < ε → a = t ∨ b = t →
        R (p a) (p b) (Path.Homotopic.Quotient.mk (p.subpath a b)) := by
      intro a b ha hb hat
      suffices h : range (p.subpath a b) ⊆ U (p t) from
        hlocal _ _ _ (hat.imp (fun e => h.trans_eq (congrArg (fun s => U (p s)) e.symm))
          fun e => h.trans_eq (congrArg (fun s => U (p s)) e.symm))
      rw [Path.range_subpath]
      rintro - ⟨c, hc, rfl⟩
      refine hball ?_
      have hc' : (c : ℝ) ∈ uIcc (a : ℝ) b := by
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at hc
          rw [uIcc_of_le (show (a : ℝ) ≤ b from hab)]
          exact hc
        · rw [uIcc_of_ge hab] at hc
          rw [uIcc_of_ge (show (b : ℝ) ≤ a from hab)]
          exact hc
      exact (convex_ball (t : ℝ) ε).segment_subset (x := (a : ℝ)) (y := (b : ℝ))
        ha hb (by rwa [segment_eq_uIcc])
    exact propext ⟨fun h ↦ step s t (small s t hs (by simpa using hε) (.inr rfl)) h,
      fun h ↦ step t s (small t s (by simpa using hε) hs (.inl rfl)) h⟩
  have h0 : S 0 := by
    refine hlocal _ _ _ (.inl ?_)
    simpa [Path.range_subpath] using mem_of_mem_nhds (hU (p 0))
  have h1 : S 1 := (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0)
    (mem_univ 1)).mp h0
  have hcast : ∀ (a b : X) (ha : a = y) (hb : b = z),
      R a b (Path.Homotopic.Quotient.mk (p.cast ha hb)) →
      R y z (Path.Homotopic.Quotient.mk p) := by
    rintro a b rfl rfl h
    exact h
  refine hcast _ _ p.source p.target ?_
  simpa only [S, Path.subpath_zero_one] using h1

/-- A property of path classes that is stable under concatenation and holds for paths inside the
members of an open cover holds for every path class. -/
theorem induction_of_local {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) {R : ∀ y z : X, Path.Homotopic.Quotient y z → Prop}
    (htrans : ∀ (a b c : X) (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c),
      R a b p → R b c q → R a c (p.trans q))
    (hlocal : ∀ (i : ι) (a b : X) (p : Path a b), range p ⊆ U i →
      R a b (Path.Homotopic.Quotient.mk p))
    {y z : X} (q : Path.Homotopic.Quotient y z) : R y z q := by
  choose i hi using hcov
  exact induction_of_centred (fun x ↦ (hU (i x)).mem_nhds (hi x)) htrans
    (fun a b p hp ↦ hp.elim (hlocal (i a) a b p) (hlocal (i b) a b p)) q

/-- Two paths that stay in a simply connected set are homotopic in the whole space. -/
theorem eq_of_range_subset {U : Set X} (hU : IsSimplyConnected U) {a b : X} {p q : Path a b}
    (hp : range p ⊆ U) (hq : range q ⊆ U) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have := hU.simplyConnectedSpace
  have ha : a ∈ U := p.source ▸ hp (mem_range_self 0)
  have hb : b ∈ U := p.target ▸ hp (mem_range_self 1)
  let p' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨p t, hp (mem_range_self t)⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨q t, hq (mem_range_self t)⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have h : (p'.map continuous_subtype_val).Homotopic (q'.map continuous_subtype_val) :=
    (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩
  exact Path.Homotopic.Quotient.eq.mpr h

/-- A space charted on a model with corners has arbitrarily small open simply connected
neighbourhoods. -/
theorem exists_isSimplyConnected_nhd_of_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H X] (x : X)
    {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ IsSimplyConnected U := by
  let e := chartAt H x
  have hx : x ∈ e.source := mem_chart_source H x
  have hW' : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) := by
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_
    exact (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx])
  rw [J.isClosedEmbedding.isInducing.nhds_eq_comap] at hW'
  obtain ⟨V, hV, hVW⟩ := hW'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let B : Set H := J ⁻¹' Metric.ball (J (e x)) ε
  have hBo : IsOpen B := Metric.isOpen_ball.preimage J.continuous
  have hBW : B ⊆ e.target ∩ e.symm ⁻¹' W := fun y hy ↦ hVW (hball hy)
  have hsub : B ⊆ e.target := fun y hy ↦ (hBW hy).1
  refine ⟨e.symm '' B, e.isOpen_image_symm_of_subset_target hBo hsub,
    ⟨e x, Metric.mem_ball_self hε, e.left_inv hx⟩, ?_, ?_⟩
  · rintro - ⟨y, hy, rfl⟩
    exact (hBW hy).2
  · have := ((convex_ball (J (e x)) ε).inter J.convex_range).contractibleSpace
      ⟨_, Metric.mem_ball_self hε, mem_range_self (e x)⟩
    have himg : J '' B = Metric.ball (J (e x)) ε ∩ range J := image_preimage_eq_inter_range
    have hsc : SimplyConnectedSpace B :=
      ((J.isClosedEmbedding.isEmbedding.homeomorphImage B).trans
        (Homeomorph.setCongr himg)).toHomotopyEquiv.simplyConnectedSpace
    exact (e.symm.homeomorphOfImageSubsetSource hsub rfl).symm.toHomotopyEquiv
      |>.simplyConnectedSpace

/-- A space charted on a real normed space has arbitrarily small open simply connected
neighbourhoods. -/
theorem exists_isSimplyConnected_nhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (x : X) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ IsSimplyConnected U :=
  exists_isSimplyConnected_nhd_of_model (modelWithCornersSelf ℝ E) x hW

end Canon.PathClass
