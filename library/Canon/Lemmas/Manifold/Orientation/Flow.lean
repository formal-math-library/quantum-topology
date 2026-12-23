/-
A manifold carrying a flow whose time-one map is a local reflection at a fixed point is not
orientable.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Topology.LocalDegreeConj
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Flows and orientations

Let `M` be a `C¹` manifold without boundary, of finite dimension, with a continuous flow `Φ`.
If `M` is oriented, every map `Φ t` preserves the orientation, in the sense of the local degree:
read in the preferred charts at a point `x₀` and at `Φ t x₀`, and corrected by a linear
isomorphism that carries the orientation at `x₀` to the orientation at `Φ t x₀`, it has local
degree one at `x₀` (`IsOrientationPreservingAt`).  The maps `Φ t` need not be differentiable.

Hence a manifold with a flow whose time-one map fixes a point and is a reflection in some
topological chart around it is not orientable.  The hypothesis speaks of the topology of `M`
alone, so no other `C¹` atlas of the space `M` is orientable either.

## Main definitions

* `Manifold.Orientation.GermPreserves o F p c₁ c₂`: the map `F`, read from the preferred chart at
  `c₁` to the preferred chart at `c₂`, preserves the orientation `o` at the point `p`.

## Main results

* `Manifold.Orientation.germPreserves_flow`: the maps of a flow preserve orientation.
* `Manifold.not_isOrientable_of_flow_of_reflection`: a manifold with a flow whose time-one map
  is a reflection at a fixed point, in a topological chart, is not orientable.
-/

open scoped Manifold Topology
open Module Set Filter Metric

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- On a manifold without boundary, the target of an extended chart is a neighbourhood of the
image of every point of its source. -/
theorem extChartAt_target_mem_nhds_of_mem_source [BoundarylessManifold I M] {c p : M}
    (hp : p ∈ (extChartAt I c).source) :
    (extChartAt I c).target ∈ 𝓝 (extChartAt I c p) := by
  have hp' : p ∈ (chartAt H c).source := by rwa [extChartAt_source] at hp
  have h := (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H c) hp').1
    BoundarylessManifold.isInteriorPoint
  exact mem_interior_iff_mem_nhds.1 h

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- The inverse of an extended chart tends to a point of the source at the image of this
point. -/
theorem tendsto_extChartAt_symm_of_mem_source {c p : M} (hp : p ∈ (extChartAt I c).source) :
    Tendsto (extChartAt I c).symm (𝓝 (extChartAt I c p)) (𝓝 p) := by
  have h := continuousAt_extChartAt_symm'' (I := I) ((extChartAt I c).map_source hp)
  have e : (extChartAt I c).symm (extChartAt I c p) = p := (extChartAt I c).left_inv hp
  rw [ContinuousAt, e] at h
  exact h

namespace Orientation

/-- The map `F : M → M` **preserves the orientation `o` at the point `p`, read from the preferred
chart at `c₁` to the preferred chart at `c₂`**: there is a linear isomorphism `B` of the model
vector space that carries the orientation at `c₁` to the orientation at `c₂` (both tangent spaces
are the model vector space) such that `B⁻¹ ∘ ψ₂ ∘ F ∘ ψ₁⁻¹` has local degree one at `ψ₁ p`, where
`ψ₁` and `ψ₂` are the extended charts at `c₁` and at `c₂`.  The map `F` need not be
differentiable. -/
def GermPreserves (o : Orientation I M) (F : M → M) (p c₁ c₂ : M) : Prop :=
  ∃ B : E ≃L[ℝ] E,
    _root_.Orientation.map (Fin (finrank ℝ E)) B.toLinearEquiv (o.toFun c₁) = o.toFun c₂ ∧
      IsOrientationPreservingAt
        (fun y => B.symm (extChartAt I c₂ (F ((extChartAt I c₁).symm y)))) (extChartAt I c₁ p)

variable [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
/-- The composite of two maps that preserve the orientation, at `p` and at the image of `p`,
preserves the orientation at `p`. -/
theorem GermPreserves.comp {o : Orientation I M} {F F' : M → M} {p c₁ c₂ c₃ : M}
    (hp : p ∈ (extChartAt I c₁).source) (hFp : F p ∈ (extChartAt I c₂).source)
    (hF : ContinuousAt F p) (h : o.GermPreserves F p c₁ c₂)
    (h' : o.GermPreserves F' (F p) c₂ c₃) : o.GermPreserves (F' ∘ F) p c₁ c₃ := by
  obtain ⟨B, hB, hg⟩ := h
  obtain ⟨B', hB', hg'⟩ := h'
  refine ⟨B.trans B', ?_, ?_⟩
  · rw [← hB', ← hB]
    exact Orientation.map_trans_apply B.toLinearEquiv B'.toLinearEquiv _
  · have e : (extChartAt I c₁).symm (extChartAt I c₁ p) = p := (extChartAt I c₁).left_inv hp
    have h1 := hg'.conj B.symm
    have h2 : IsOrientationPreservingAt
        ((B.symm ∘ (fun y => B'.symm (extChartAt I c₃ (F' ((extChartAt I c₂).symm y)))) ∘
          B.symm.symm) ∘
          fun y => B.symm (extChartAt I c₂ (F ((extChartAt I c₁).symm y))))
        (extChartAt I c₁ p) := by
      refine IsOrientationPreservingAt.comp ?_ hg
      simpa only [e] using h1
    refine h2.congr ?_
    have h3 : ∀ᶠ y in 𝓝 (extChartAt I c₁ p),
        F ((extChartAt I c₁).symm y) ∈ (extChartAt I c₂).source :=
      (hF.tendsto.comp (tendsto_extChartAt_symm_of_mem_source hp))
        ((isOpen_extChartAt_source (I := I) c₂).mem_nhds hFp)
    filter_upwards [h3] with y hy
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.apply_symm_apply, (extChartAt I c₂).left_inv hy]
    rfl

/-- The identity preserves the orientation at every point of a chart, read in this chart. -/
theorem germPreserves_id (o : Orientation I M) {p c : M} (hp : p ∈ (extChartAt I c).source) :
    o.GermPreserves id p c c := by
  refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_, ?_⟩
  · exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
  · refine (isOrientationPreservingAt_id (extChartAt I c p)).congr ?_
    filter_upwards [extChartAt_target_mem_nhds_of_mem_source hp] with y hy
    exact ((extChartAt I c).right_inv hy).symm

/-- **Changes of charts preserve the orientation.**  For `a` near `q` the identity preserves the
orientation at `a`, read from the preferred chart at `a` to the preferred chart at `q`, and
back. -/
theorem eventually_germPreserves_id (o : Orientation I M) (q : M) :
    ∀ᶠ a in 𝓝 q, o.GermPreserves id a a q ∧ o.GermPreserves id a q a := by
  filter_upwards [o.locally_const q, extChartAt_source_mem_nhds (I := I) q] with a ha haq
  obtain ⟨A, hA, hAo⟩ := ha
  have haa : a ∈ (extChartAt I a).source := mem_extChartAt_source a
  -- the linear correction: the derivative of the change of charts at `a`
  let A' : E ≃ₗ[ℝ] E := A
  let B : E ≃L[ℝ] E := A'.toContinuousLinearEquiv
  have hB : ∀ v : E, B v = tangentCoordChange I a q a v := hA
  -- the two changes of charts are continuous near the points considered
  have hcont : ∀ {c c' : M}, a ∈ (extChartAt I c).source → a ∈ (extChartAt I c').source →
      ∀ᶠ y in 𝓝 (extChartAt I c a), ContinuousAt (extChartAt I c' ∘ (extChartAt I c).symm) y := by
    intro c c' hc hc'
    have h1 : (extChartAt I c).target ∈ 𝓝 (extChartAt I c a) :=
      extChartAt_target_mem_nhds_of_mem_source hc
    have h2 : ContinuousAt (extChartAt I c).symm (extChartAt I c a) :=
      continuousAt_extChartAt_symm'' ((extChartAt I c).map_source hc)
    have h3 : (extChartAt I c').source ∈ 𝓝 ((extChartAt I c).symm (extChartAt I c a)) := by
      rw [(extChartAt I c).left_inv hc]
      exact extChartAt_source_mem_nhds' hc'
    filter_upwards [h1, h2 h3] with y hy hy'
    exact (continuousAt_extChartAt' hy').comp (continuousAt_extChartAt_symm'' hy)
  refine ⟨⟨B, ?_, ?_⟩, ⟨B.symm, ?_, ?_⟩⟩
  · exact hAo
  · refine isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_
    · have h1 : HasFDerivAt (extChartAt I q ∘ (extChartAt I a).symm) (tangentCoordChange I a q a)
          (extChartAt I a a) :=
        (hasFDerivWithinAt_tangentCoordChange ⟨haa, haq⟩).hasFDerivAt
          (range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint' a))
      have h2 := (B.symm : E →L[ℝ] E).hasFDerivAt.comp (extChartAt I a a) h1
      have e : (B.symm : E →L[ℝ] E).comp (tangentCoordChange I a q a) =
          ContinuousLinearMap.id ℝ E := by
        ext v
        show B.symm (tangentCoordChange I a q a v) = v
        rw [← hB, B.symm_apply_apply]
      rw [e] at h2
      exact h2
    · filter_upwards [hcont haa haq] with y hy
      exact B.symm.continuous.continuousAt.comp hy
  · have h := hAo
    rw [← h]
    exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).symm_apply_apply (o.toFun a)
  · refine isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_
    · have hr : range I ∈ 𝓝 (extChartAt I q a) :=
        mem_of_superset (extChartAt_target_mem_nhds_of_mem_source haq)
          (extChartAt_target_subset_range q)
      have h1 : HasFDerivAt (extChartAt I a ∘ (extChartAt I q).symm) (tangentCoordChange I q a a)
          (extChartAt I q a) :=
        (hasFDerivWithinAt_tangentCoordChange ⟨haq, haa⟩).hasFDerivAt hr
      have h2 := (B : E →L[ℝ] E).hasFDerivAt.comp (extChartAt I q a) h1
      have e : (B : E →L[ℝ] E).comp (tangentCoordChange I q a a) =
          ContinuousLinearMap.id ℝ E := by
        ext v
        show B (tangentCoordChange I q a a v) = v
        rw [hB, tangentCoordChange_comp ⟨⟨haq, haa⟩, haq⟩, tangentCoordChange_self haq]
      rw [e] at h2
      exact h2
    · filter_upwards [hcont haq haa] with y hy
      exact B.continuous.continuousAt.comp hy

/-- **Small times of a flow preserve the orientation.**  Read in the preferred chart at `q`,
the maps `Φ τ` of a continuous flow preserve the orientation at all points near `q`, for all
small times. -/
theorem exists_germPreserves_flow (o : Orientation I M) (Φ : ℝ → M → M)
    (hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) (q : M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in 𝓝 q, ∀ τ : ℝ, |τ| < δ → o.GermPreserves (Φ τ) a q q := by
  -- times and points which the flow keeps in the chart at `q`
  have hW : {p : ℝ × M | Φ p.1 p.2 ∈ (extChartAt I q).source} ∈ 𝓝 ((0 : ℝ), q) := by
    refine hΦ.continuousAt ((isOpen_extChartAt_source (I := I) q).mem_nhds ?_)
    simp only [h0]
    exact mem_extChartAt_source q
  obtain ⟨U, hU, V₀, hV₀, hUV₀⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨V, hVsub, hVopen, hqV⟩ := mem_nhds_iff.1 hV₀
  have hUV : U ×ˢ V ⊆ {p : ℝ × M | Φ p.1 p.2 ∈ (extChartAt I q).source} :=
    (Set.prod_mono_right hVsub).trans hUV₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hVopen.mem_nhds hqV] with a ha τ hτ
  have hV : V ∈ 𝓝 a := hVopen.mem_nhds ha
  have hin : ∀ σ : ℝ, |σ| < δ → ∀ x ∈ V, Φ σ x ∈ (extChartAt I q).source := by
    intro σ hσ x hx
    have hσU : σ ∈ U := hδU (by rwa [mem_ball, Real.dist_eq, sub_zero])
    exact hUV (Set.mk_mem_prod hσU hx)
  have haq : a ∈ (extChartAt I q).source := by
    have := hin 0 (by rwa [abs_zero]) a ha
    rwa [h0] at this
  -- the maps of the flow are injective
  have hinj : ∀ σ : ℝ, Function.Injective (Φ σ) := by
    intro σ x y hxy
    have := congrArg (Φ (-σ)) hxy
    rwa [← hadd, ← hadd, neg_add_cancel, h0, h0] at this
  have e : (extChartAt I q).symm (extChartAt I q a) = a := (extChartAt I q).left_inv haq
  refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_, ?_⟩
  · exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
  -- a ball around the image of `a` inside the target, which the inverse chart maps into `V`
  have h1 : (extChartAt I q).target ∈ 𝓝 (extChartAt I q a) :=
    extChartAt_target_mem_nhds_of_mem_source haq
  have h2 : (extChartAt I q).symm ⁻¹' V ∈ 𝓝 (extChartAt I q a) :=
    tendsto_extChartAt_symm_of_mem_source haq hV
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, |(1 - s) * τ| < δ := by
    intro s hs
    rw [abs_mul]
    have h3 : |1 - s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    calc |1 - s| * |τ| ≤ 1 * |τ| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ = |τ| := one_mul _
      _ < δ := hτ
  refine isOrientationPreservingAt_of_homotopy ?_ hε
    (fun s y => extChartAt I q (Φ ((1 - s) * τ) ((extChartAt I q).symm y)) -
      extChartAt I q (Φ ((1 - s) * τ) a)) ?_ ?_ ?_ ?_
  · -- continuity at the image of `a`
    have hΦτ : Continuous (Φ τ) := hΦ.comp (Continuous.prodMk_right τ)
    change ContinuousAt (fun y => extChartAt I q (Φ τ ((extChartAt I q).symm y))) (extChartAt I q a)
    refine ContinuousAt.comp (f := fun y => Φ τ ((extChartAt I q).symm y)) ?_
      (hΦτ.continuousAt.comp (continuousAt_extChartAt_symm'' ((extChartAt I q).map_source haq)))
    rw [e]
    exact continuousAt_extChartAt' (hin τ hτ a ha)
  · -- joint continuity of the deformation
    have hA : ContinuousOn (fun p : ℝ × E => Φ ((1 - p.1) * τ) ((extChartAt I q).symm p.2))
        (Icc (0 : ℝ) 1 ×ˢ (ball (extChartAt I q a) ε \ {extChartAt I q a})) := by
      refine hΦ.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
      exact (continuousOn_extChartAt_symm q).comp continuousOn_snd
        fun p hp => (hεball hp.2.1).1
    have hB : ContinuousOn (fun p : ℝ × E => Φ ((1 - p.1) * τ) a)
        (Icc (0 : ℝ) 1 ×ˢ (ball (extChartAt I q a) ε \ {extChartAt I q a})) :=
      (hΦ.comp (by fun_prop : Continuous fun p : ℝ × E => ((1 - p.1) * τ, a))).continuousOn
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_extChartAt q).comp hA
        fun p hp => hin _ (hσ p.1 hp.1) _ (hεball hp.2.1).2
    · exact (continuousOn_extChartAt q).comp hB fun p hp => hin _ (hσ p.1 hp.1) a ha
  · intro y hy
    simp only [sub_zero, one_mul, e]
    rfl
  · intro y hy
    simp only [sub_self, zero_mul, h0]
    rw [(extChartAt I q).right_inv (hεball hy.1).1]
  · intro s hs y hy h
    have h3 : extChartAt I q (Φ ((1 - s) * τ) ((extChartAt I q).symm y)) =
        extChartAt I q (Φ ((1 - s) * τ) a) := sub_eq_zero.1 h
    have h4 := (extChartAt I q).injOn (hin _ (hσ s hs) _ (hεball hy.1).2)
      (hin _ (hσ s hs) a ha) h3
    have h5 : (extChartAt I q).symm y = a := hinj _ h4
    apply hy.2
    rw [mem_singleton_iff, ← (extChartAt I q).right_inv (hεball hy.1).1, h5]

/-- **The maps of a flow preserve the orientation.**  For a continuous flow `Φ` on an oriented
manifold without boundary, every map `Φ t` preserves the orientation at every point `x₀`, read
from the preferred chart at `x₀` to the preferred chart at `Φ t x₀`. -/
theorem germPreserves_flow (o : Orientation I M) (Φ : ℝ → M → M)
    (hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) (x₀ : M) (t : ℝ) :
    o.GermPreserves (Φ t) x₀ x₀ (Φ t x₀) := by
  have hΦc : ∀ s : ℝ, Continuous (Φ s) := fun s => hΦ.comp (Continuous.prodMk_right s)
  have horb : Continuous fun s : ℝ => Φ s x₀ := hΦ.comp (Continuous.prodMk_left x₀)
  have hx₀ : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  -- the property is locally constant in the time
  have key : ∀ t : ℝ, ∀ᶠ t' in 𝓝 t,
      (o.GermPreserves (Φ t) x₀ x₀ (Φ t x₀) ↔ o.GermPreserves (Φ t') x₀ x₀ (Φ t' x₀)) := by
    intro t
    obtain ⟨δ, hδ, hev⟩ := exists_germPreserves_flow o Φ hΦ h0 hadd (Φ t x₀)
    have h1 : ∀ᶠ t' in 𝓝 t, |t' - t| < δ := by
      filter_upwards [Metric.ball_mem_nhds t hδ] with t' ht'
      rwa [mem_ball, Real.dist_eq] at ht'
    filter_upwards [h1, horb.continuousAt.eventually hev,
      horb.continuousAt.eventually (eventually_germPreserves_id o (Φ t x₀)),
      horb.continuousAt (extChartAt_source_mem_nhds (I := I) (Φ t x₀))] with t' ht' hev' hid' hsrc
    have hq := hev.self_of_nhds
    constructor
    · intro hP
      have e1 : Φ (t' - t) (Φ t x₀) = Φ t' x₀ := by rw [← hadd, sub_add_cancel]
      have c1 : o.GermPreserves (Φ (t' - t) ∘ Φ t) x₀ x₀ (Φ t x₀) :=
        hP.comp hx₀ (mem_extChartAt_source _) (hΦc t).continuousAt (hq _ ht')
      have c2 : o.GermPreserves (id ∘ (Φ (t' - t) ∘ Φ t)) x₀ x₀ (Φ t' x₀) := by
        refine c1.comp hx₀ ?_ ((hΦc _).comp (hΦc t)).continuousAt ?_
        · rw [Function.comp_apply, e1]
          exact hsrc
        · rw [Function.comp_apply, e1]
          exact hid'.2
      have e2 : id ∘ (Φ (t' - t) ∘ Φ t) = Φ t' := by
        funext x
        simp only [Function.comp_apply, id, ← hadd, sub_add_cancel]
      rwa [e2] at c2
    · intro hP
      have c1 : o.GermPreserves (id ∘ Φ t') x₀ x₀ (Φ t x₀) :=
        hP.comp hx₀ (mem_extChartAt_source _) (hΦc t').continuousAt hid'.1
      have c2 : o.GermPreserves (Φ (-(t' - t)) ∘ (id ∘ Φ t')) x₀ x₀ (Φ t x₀) := by
        refine c1.comp hx₀ hsrc (hΦc t').continuousAt (hev' _ ?_)
        rwa [abs_neg]
      have e2 : Φ (-(t' - t)) ∘ (id ∘ Φ t') = Φ t := by
        funext x
        simp only [Function.comp_apply, id, ← hadd, neg_sub, sub_add_cancel]
      rwa [e2] at c2
  -- hence the set of times at which it holds is open and closed; it contains `0`
  have hclopen : IsClopen {t : ℝ | o.GermPreserves (Φ t) x₀ x₀ (Φ t x₀)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [key t] with t' ht'
      exact fun h => ht (ht'.2 h)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [key t] with t' ht'
      exact ht'.1 ht
  have h0' : (0 : ℝ) ∈ {t : ℝ | o.GermPreserves (Φ t) x₀ x₀ (Φ t x₀)} := by
    have e : Φ 0 = id := funext h0
    show o.GermPreserves (Φ 0) x₀ x₀ (Φ 0 x₀)
    rw [e]
    exact germPreserves_id o hx₀
  have huniv : {t : ℝ | o.GermPreserves (Φ t) x₀ x₀ (Φ t x₀)} = univ := by
    refine (isClopen_iff.1 hclopen).resolve_left fun h => ?_
    rw [h] at h0'
    exact h0'
  exact (huniv ▸ mem_univ t : t ∈ {t : ℝ | o.GermPreserves (Φ t) x₀ x₀ (Φ t x₀)})

end Orientation

variable [BoundarylessManifold I M]

/-- **A flow that ends in a reflection excludes orientations.**  Let `M` be a `C¹` manifold
without boundary, of finite dimension, with a continuous flow `Φ` (an action of the additive
group of the reals).  Suppose that the time-one map fixes a point `x₀` and that, in some
topological chart `κ` around `x₀` (a homeomorphism of an open set onto an open subset of the model
vector space, not asked to belong to the atlas), it is affine near `x₀` with a linear part `R` of
negative determinant.  Then `M` is not orientable. -/
theorem not_isOrientable_of_flow_of_reflection (Φ : ℝ → M → M)
    (hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) (x₀ : M) (hfix : Φ 1 x₀ = x₀)
    (κ : OpenPartialHomeomorph M E) (hx₀ : x₀ ∈ κ.source) (R : E →L[ℝ] E) (hR : R.det < 0)
    (hκ : ∀ᶠ x in 𝓝 x₀, κ (Φ 1 x) = κ x₀ + R (κ x - κ x₀)) :
    ¬ IsOrientableB I M := by
  rintro ⟨o⟩
  -- the time-one map preserves the orientation at its fixed point, read in the preferred chart
  have hflow := o.germPreserves_flow Φ hΦ h0 hadd x₀ 1
  rw [hfix] at hflow
  obtain ⟨B, hB, hop⟩ := hflow
  set ψ := extChartAt I x₀ with hψ
  have hxψ : x₀ ∈ ψ.source := mem_extChartAt_source x₀
  have hψx : ψ.symm (ψ x₀) = x₀ := ψ.left_inv hxψ
  have hΦ1 : Continuous (Φ 1) := hΦ.comp (Continuous.prodMk_right 1)
  -- the linear correction has positive determinant, so it may be removed
  have hdet : 0 < (B : E →L[ℝ] E).det := by
    have hB' : _root_.Orientation.map (Fin (finrank ℝ E)) B.toLinearEquiv
        (o.toFun x₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun x₀ := hB
    exact (_root_.Orientation.map_eq_iff_det_pos (M := E) _ B.toLinearEquiv (by simp)).1 hB'
  have hG : IsOrientationPreservingAt (fun y => ψ (Φ 1 (ψ.symm y))) (ψ x₀) := by
    have h1 := IsOrientationPreservingAt.comp
      ((B : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos hdet _) hop
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    show B (B.symm (ψ (Φ 1 (ψ.symm y)))) = _
    rw [B.apply_symm_apply]
  have hGx : (fun y => ψ (Φ 1 (ψ.symm y))) (ψ x₀) = ψ x₀ := by
    show ψ (Φ 1 (ψ.symm (ψ x₀))) = ψ x₀
    rw [hψx, hfix]
  -- conjugate by the change of charts from the preferred chart to the chart `κ`
  have hψt : ψ.target ∈ 𝓝 (ψ x₀) := extChartAt_target_mem_nhds_of_mem_source hxψ
  have hψsymm : ContinuousAt ψ.symm (ψ x₀) := continuousAt_extChartAt_symm'' (ψ.map_source hxψ)
  have hκsrc : ∀ᶠ y in 𝓝 (ψ x₀), ψ.symm y ∈ κ.source := by
    refine hψsymm ?_
    rw [hψx]
    exact κ.open_source.mem_nhds hx₀
  have hκsymm : ContinuousAt κ.symm (κ x₀) := κ.continuousAt_symm (κ.map_source hx₀)
  have hκx : κ.symm (κ x₀) = x₀ := κ.left_inv hx₀
  have hκt : κ.target ∈ 𝓝 (κ x₀) := κ.open_target.mem_nhds (κ.map_source hx₀)
  have hψsrc : ∀ᶠ z in 𝓝 (κ x₀), κ.symm z ∈ ψ.source := by
    refine hκsymm ?_
    rw [hκx]
    exact extChartAt_source_mem_nhds' hxψ
  have hconj := IsOrientationPreservingAt.conj_of_leftInverse (h := fun y => κ (ψ.symm y))
    (h' := fun z => ψ (κ.symm z)) hG hGx ?_ ?_ ?_ ?_
  · -- the conjugate is the affine map with linear part `R`, near `κ x₀`
    rw [hψx] at hconj
    have hΦsrc : ∀ᶠ z in 𝓝 (κ x₀), Φ 1 (κ.symm z) ∈ ψ.source := by
      have hc : ContinuousAt (fun z => Φ 1 (κ.symm z)) (κ x₀) :=
        hΦ1.continuousAt.comp hκsymm
      refine hc ?_
      show ψ.source ∈ 𝓝 (Φ 1 (κ.symm (κ x₀)))
      rw [hκx, hfix]
      exact extChartAt_source_mem_nhds' hxψ
    have hκ' : ∀ᶠ z in 𝓝 (κ x₀), κ (Φ 1 (κ.symm z)) = κ x₀ + R (κ (κ.symm z) - κ x₀) := by
      have ht : Tendsto κ.symm (𝓝 (κ x₀)) (𝓝 x₀) := by
        have := hκsymm.tendsto
        rwa [hκx] at this
      exact ht.eventually hκ
    have haff : IsOrientationPreservingAt (fun z => κ x₀ + R (z - κ x₀)) (κ x₀) := by
      refine hconj.congr ?_
      filter_upwards [hψsrc, hΦsrc, hκ', hκt] with z hz1 hz2 hz3 hz4
      show κ (ψ.symm (ψ (Φ 1 (ψ.symm (ψ (κ.symm z)))))) = κ x₀ + R (z - κ x₀)
      rw [ψ.left_inv hz1, ψ.left_inv hz2, hz3, κ.right_inv hz4]
    have hder : HasFDerivAt (fun z => κ x₀ + R (z - κ x₀)) R (κ x₀) := by
      have h1 : HasFDerivAt (fun z : E => z - κ x₀) (ContinuousLinearMap.id ℝ E) (κ x₀) :=
        (hasFDerivAt_id (κ x₀)).sub_const (κ x₀)
      have h2 := (R.hasFDerivAt.comp (κ x₀) h1).const_add (κ x₀)
      simpa using h2
    exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hder hR haff
  · filter_upwards [hψt, hκsrc] with y hy1 hy2
    show ψ (κ.symm (κ (ψ.symm y))) = y
    rw [κ.left_inv hy2, ψ.right_inv hy1]
  · rw [hψx]
    filter_upwards [hκt, hψsrc] with z hz1 hz2
    show κ (ψ.symm (ψ (κ.symm z))) = z
    rw [ψ.left_inv hz2, κ.right_inv hz1]
  · filter_upwards [hψt, hκsrc] with y hy1 hy2
    exact (κ.continuousAt hy2).comp (continuousAt_extChartAt_symm'' hy1)
  · rw [hψx]
    filter_upwards [hκt, hψsrc] with z hz1 hz2
    exact (continuousAt_extChartAt' hz2).comp (κ.continuousAt_symm hz1)

end Manifold
