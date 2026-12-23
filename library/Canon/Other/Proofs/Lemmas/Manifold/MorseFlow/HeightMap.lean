import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSurface
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing the height in the collar of a middle surface

A smooth self-map of the line that is the identity near one end changes the height in the collar
of a middle surface and extends by the identity over the graph at that end.

## Main definitions

* `HeegaardFlow.MiddleSurface.heightMap m σ`: the change of height by `σ`.

## Main results

* `HeegaardFlow.MiddleSurface.eventually_lt_of_mem_lowGraph` and its twin for the upper graph;
* `HeegaardFlow.MiddleSurface.contMDiffAt_heightMap`;
* `HeegaardFlow.MiddleSurface.preservesOrientationAt_heightMap`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- An increasing function with positive derivative preserves the orientation of the line. -/
theorem isOrientationPreserving_real_of_deriv_pos {σ : ℝ → ℝ} (hσ : ∀ s, 0 < deriv σ s) :
    IsOrientationPreserving ManifoldOrientation.real ManifoldOrientation.real σ := fun s => by
  have hd : differential 𝓘(ℝ) 𝓘(ℝ) σ s = deriv σ s • ContinuousLinearMap.id ℝ ℝ := by
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) σ s = _
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun v => by
      rw [fderiv_eq_smul_deriv]; simp [mul_comm]
  show PreservesOrientation _ realOrientation realOrientation
  rw [preservesOrientation_self_iff_det_pos, hd]
  simpa using hσ s

open Real in
/-- The line is carried below any bound by an increasing map that is the identity near minus
infinity. -/
theorem exists_increasing_lt (c : ℝ) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, 0 < deriv σ s) ∧
    (∀ s ≤ c - 2, σ s = s) ∧ ∀ s, σ s < c := by
  let g : ℝ → ℝ := fun u =>
    exp (u - 2) + smoothTransition (u - 1) * (u - exp (u - 2))
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hg' : ∀ u, 0 < deriv g u := fun u => by
    have h₁ : HasDerivAt smoothTransition (deriv smoothTransition (u - 1)) (u - 1) :=
      (hT.differentiable (by simp) _).hasDerivAt
    have h₂ : HasDerivAt (fun v => exp (v - 2)) (exp (u - 2)) u := by
      simpa using ((hasDerivAt_id u).sub_const 2).exp
    have h : HasDerivAt g (exp (u - 2) + (deriv smoothTransition (u - 1) * (u - exp (u - 2)) +
        smoothTransition (u - 1) * (1 - exp (u - 2)))) u := by
      simpa [g] using h₂.fun_add ((h₁.comp_sub_const u 1).fun_mul ((hasDerivAt_id u).fun_sub h₂))
    rw [h.deriv]
    have hnn : 0 ≤ deriv smoothTransition (u - 1) * (u - exp (u - 2)) := by
      rcases lt_or_ge u 1 with hu | hu
      · have : deriv smoothTransition (u - 1) = 0 := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
            (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : u - 1 < 0))
              fun v hv => smoothTransition.zero_of_nonpos (mem_Iio.1 hv).le), deriv_const]
        rw [this, zero_mul]
      rcases le_or_gt u 2 with hu' | hu'
      · refine mul_nonneg smoothTransition.monotone.deriv_nonneg ?_
        have := exp_le_one_iff.2 (by linarith : u - 2 ≤ 0)
        linarith
      · have : deriv smoothTransition (u - 1) = 0 := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
            (Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : 1 < u - 1))
              fun v hv => smoothTransition.one_of_one_le (mem_Ioi.1 hv).le), deriv_const]
        rw [this, zero_mul]
    have h0 := smoothTransition.nonneg (u - 1)
    have h1 := smoothTransition.le_one (u - 1)
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1]; linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (exp_pos (u - 2))]
  have hpos : ∀ u, 0 < g u := fun u => by
    have h0 := smoothTransition.nonneg (u - 1)
    have h1 := smoothTransition.le_one (u - 1)
    rcases le_or_gt u 1 with hu | hu
    · simp [g, smoothTransition.zero_of_nonpos (by linarith : u - 1 ≤ 0), exp_pos]
    · simp only [g]
      rcases h1.eq_or_lt with h1 | h1
      · rw [h1]; linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (exp_pos (u - 2))]
  refine ⟨fun s => c - g (c - s), contDiff_const.sub (hg.comp (contDiff_const.sub contDiff_id)),
    fun s => ?_, fun s hs => ?_, fun s => sub_lt_self _ (hpos _)⟩
  · rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact hg' _
  · simp [g, smoothTransition.one_of_one_le (by linarith : 1 ≤ c - s - 1)]

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The change of height by `σ` in the collar, extended by the identity. -/
def heightMap (σ : ℝ → ℝ) : M.carrier → M.carrier :=
  extend m.collar (fun z => m.collar (z.1, σ z.2)) id

/-- In the collar the height changes by `σ`. -/
theorem heightMap_collar (σ : ℝ → ℝ) (p : m.surface.carrier) (s : ℝ) :
    m.heightMap σ (m.collar (p, s)) = m.collar (p, σ s) :=
  m.injective.extend_apply _ _ (p, s)

/-- The points of the two graphs are those off the collar. -/
theorem mem_lowGraph_union_highGraph_iff {x : M.carrier} :
    x ∈ H.lowGraph ∪ H.highGraph ↔ x ∉ range m.collar := by
  rw [m.range_eq, mem_compl_iff, not_not]

/-- The graphs stay. -/
theorem heightMap_of_mem (σ : ℝ → ℝ) {x : M.carrier} (hx : x ∈ H.lowGraph ∪ H.highGraph) :
    m.heightMap σ x = x :=
  extend_apply' _ _ _ (m.mem_lowGraph_union_highGraph_iff.1 hx)

/-- The points off the two graphs are those of the collar. -/
theorem exists_collar_eq {x : M.carrier} (hl : x ∉ H.lowGraph) (hh : x ∉ H.highGraph) :
    ∃ p s, m.collar (p, s) = x := by
  obtain ⟨⟨p, s⟩, hz⟩ : x ∈ range m.collar := by simp [m.range_eq, hl, hh]
  exact ⟨p, s, hz⟩

/-- A change of height keeps the points of the lower graph and no others there. -/
theorem heightMap_mem_lowGraph_iff (σ : ℝ → ℝ) (x : M.carrier) :
    m.heightMap σ x ∈ H.lowGraph ↔ x ∈ H.lowGraph := by
  by_cases hx : x ∈ range m.collar
  · obtain ⟨⟨p, s⟩, rfl⟩ := hx
    rw [heightMap_collar]
    exact iff_of_false (fun h => m.mem_lowGraph_union_highGraph_iff.1 (.inl h) ⟨_, rfl⟩)
      fun h => m.mem_lowGraph_union_highGraph_iff.1 (.inl h) ⟨_, rfl⟩
  · rw [heightMap, extend_apply' _ _ _ hx, id]

/-- A change of height keeps the points of the upper graph and no others there. -/
theorem heightMap_mem_highGraph_iff (σ : ℝ → ℝ) (x : M.carrier) :
    m.heightMap σ x ∈ H.highGraph ↔ x ∈ H.highGraph := by
  by_cases hx : x ∈ range m.collar
  · obtain ⟨⟨p, s⟩, rfl⟩ := hx
    rw [heightMap_collar]
    exact iff_of_false (fun h => m.mem_lowGraph_union_highGraph_iff.1 (.inr h) ⟨_, rfl⟩)
      fun h => m.mem_lowGraph_union_highGraph_iff.1 (.inr h) ⟨_, rfl⟩
  · rw [heightMap, extend_apply' _ _ _ hx, id]

/-- An injective change of height is injective. -/
theorem injective_heightMap {σ : ℝ → ℝ} (hσ : Injective σ) : Injective (m.heightMap σ) := by
  intro x y h
  by_cases hx : x ∈ range m.collar <;> by_cases hy : y ∈ range m.collar
  · obtain ⟨⟨p, s⟩, rfl⟩ := hx
    obtain ⟨⟨q, t⟩, rfl⟩ := hy
    rw [heightMap_collar, heightMap_collar, m.injective.eq_iff, Prod.mk.injEq, hσ.eq_iff] at h
    rw [h.1, h.2]
  · obtain ⟨⟨p, s⟩, rfl⟩ := hx
    rw [heightMap_collar, heightMap, extend_apply' _ _ _ hy] at h
    exact absurd ⟨_, h⟩ hy
  · obtain ⟨⟨q, t⟩, rfl⟩ := hy
    rw [heightMap_collar, heightMap, extend_apply' _ _ _ hx] at h
    exact absurd ⟨_, h.symm⟩ hx
  · rwa [heightMap, extend_apply' _ _ _ hx, extend_apply' _ _ _ hy] at h

/-- Near the lower graph the heights in the collar are below every bound. -/
theorem eventually_lt_of_mem_lowGraph {x : M.carrier} (hx : x ∈ H.lowGraph) (T : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ p t, m.collar (p, t) = y → t < T := by
  have hH := H.hasBranchesToExtrema
  have hc := m.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨W, V, hW, hV, hxW, hhV, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x)) (LinearZeroFlow.isCompact_highGraph hH)
    (disjoint_singleton_left.2
      (disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) hx))
  obtain ⟨R, hR⟩ := LinearZeroFlow.exists_time_mapsTo_highGraph hH hV hhV
    (C := m.collar '' (univ ×ˢ {T})) ((isCompact_univ.prod isCompact_singleton).image hc)
    (disjoint_left.2 fun y ⟨z, _, e⟩ hy =>
      m.mem_lowGraph_union_highGraph_iff.1 (.inl hy) ⟨z, e⟩)
  filter_upwards [(hW.inter ((isCompact_univ.prod (isCompact_Icc (a := T) (b := T + R))).image
    hc).isClosed.isOpen_compl).mem_nhds
    ⟨hxW rfl, fun ⟨z, _, e⟩ => m.mem_lowGraph_union_highGraph_iff.1 (.inl hx) ⟨z, e⟩⟩]
    with y hy p t ht
  by_contra! htT
  rcases le_or_gt t (T + R) with h | h
  · exact hy.2 ⟨(p, t), ⟨mem_univ p, htT, h⟩, ht⟩
  · have hV' := hR (t - T) (by linarith) (mem_image_of_mem m.collar
      (mk_mem_prod (mem_univ p) (mem_singleton T)))
    rw [m.flow_collar, sub_add_cancel, ht] at hV'
    exact hd.le_bot ⟨hy.1, hV'⟩

/-- Near the upper graph the heights in the collar are above every bound. -/
theorem eventually_lt_of_mem_highGraph {x : M.carrier} (hx : x ∈ H.highGraph) (T : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ p t, m.collar (p, t) = y → T < t := by
  have hH := H.hasBranchesToExtrema
  have hc := m.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨W, V, hW, hV, hxW, hlV, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x)) (LinearZeroFlow.isCompact_lowGraph hH)
    (disjoint_singleton_left.2
      (disjoint_right.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH) hx))
  obtain ⟨R, hR⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH hV hlV
    (C := m.collar '' (univ ×ˢ {T})) ((isCompact_univ.prod isCompact_singleton).image hc)
    (disjoint_left.2 fun y ⟨z, _, e⟩ hy =>
      m.mem_lowGraph_union_highGraph_iff.1 (.inr hy) ⟨z, e⟩)
  filter_upwards [(hW.inter ((isCompact_univ.prod (isCompact_Icc (a := T - R) (b := T))).image
    hc).isClosed.isOpen_compl).mem_nhds
    ⟨hxW rfl, fun ⟨z, _, e⟩ => m.mem_lowGraph_union_highGraph_iff.1 (.inr hx) ⟨z, e⟩⟩]
    with y hy p t ht
  by_contra! htT
  rcases le_or_gt (T - R) t with h | h
  · exact hy.2 ⟨(p, t), ⟨mem_univ p, h, htT⟩, ht⟩
  · have hV' := hR (T - t) (by linarith) (mem_image_of_mem m.collar
      (mk_mem_prod (mem_univ p) (mem_singleton T)))
    rw [m.flow_collar, neg_sub, sub_add_cancel, ht] at hV'
    exact hd.le_bot ⟨hy.1, hV'⟩

/-- A family of changes of height that are the identity near the end at `x`, if `x` is on a graph,
is near `x` the identity. -/
theorem eventually_heightMap_eq_self {P : Type*} [TopologicalSpace P] {σ : P → ℝ → ℝ}
    {x : M.carrier} (hlow : x ∈ H.lowGraph → ∃ T, ∀ u, ∀ s ≤ T, σ u s = s)
    (hhigh : x ∈ H.highGraph → ∃ T, ∀ u s, T ≤ s → σ u s = s)
    (hx : x ∈ H.lowGraph ∪ H.highGraph) : ∀ᶠ y in 𝓝 x, ∀ u, m.heightMap (σ u) y = y := by
  rcases hx with hx | hx
  · obtain ⟨T, hT⟩ := hlow hx
    filter_upwards [m.eventually_lt_of_mem_lowGraph hx T] with y hy u
    by_cases hr : y ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hr
      rw [heightMap_collar, hT u s (hy p s rfl).le]
    · exact extend_apply' _ _ _ hr
  · obtain ⟨T, hT⟩ := hhigh hx
    filter_upwards [m.eventually_lt_of_mem_highGraph hx T] with y hy u
    by_cases hr : y ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hr
      rw [heightMap_collar, hT u s (hy p s rfl).le]
    · exact extend_apply' _ _ _ hr

/-- A smooth family of changes of height that are the identity near the ends is smooth. -/
theorem contMDiffAt_heightMap {σ : ℝ → ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 q.2) {x : M.carrier}
    (hlow : x ∈ H.lowGraph → ∃ T, ∀ u, ∀ s ≤ T, σ u s = s)
    (hhigh : x ∈ H.highGraph → ∃ T, ∀ u s, T ≤ s → σ u s = s) (u : ℝ) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.carrier => m.heightMap (σ q.1) q.2)
      (u, x) := by
  have := m.connectedSpace
  by_cases hx : x ∈ H.lowGraph ∪ H.highGraph
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (u, x)).eventually
      (m.eventually_heightMap_eq_self hlow hhigh hx)] with q hq
    exact hq q.1
  set C := m.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m.injective
  have hxr : x ∈ range m.collar := by
    by_contra h
    exact hx (m.mem_lowGraph_union_highGraph_iff.2 h)
  have hopen := m.isLocalDiffeomorph.isOpen_range
  have hinv : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun m.collar) x :=
    C.contMDiffOn_invFun.contMDiffAt (hopen.mem_nhds hxr)
  have hz : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun q : ℝ × M.carrier => invFun m.collar q.2) (u, x) :=
    hinv.comp (u, x) contMDiffAt_snd
  have hg : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.carrier =>
      m.collar ((invFun m.collar q.2).1, σ q.1 (invFun m.collar q.2).2)) (u, x) :=
    m.isLocalDiffeomorph.contMDiff.contMDiffAt.comp (u, x)
      (hz.fst.prodMk (hσ.contMDiff.contMDiffAt.comp (u, x)
        (contMDiffAt_fst.prodMk_space hz.snd)))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (u, x)).eventually (hopen.mem_nhds hxr)]
    with q ⟨z, hz⟩
  rw [← hz, heightMap_collar, leftInverse_invFun m.injective]

/-- An increasing change of height that is the identity near the ends preserves the orientation. -/
theorem preservesOrientationAt_heightMap {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hpos : ∀ s, 0 < deriv σ s) {x : M.carrier}
    (hlow : x ∈ H.lowGraph → ∃ T, ∀ s ≤ T, σ s = s)
    (hhigh : x ∈ H.highGraph → ∃ T, ∀ s, T ≤ s → σ s = s) :
    PreservesOrientationAt M.orientation M.orientation (m.heightMap σ) x := by
  by_cases hx : x ∈ H.lowGraph ∪ H.highGraph
  · exact (preservesOrientationAt_id x).congr ((m.eventually_heightMap_eq_self
      (σ := fun _ : Unit => σ) (fun h => (hlow h).imp fun T hT _ => hT)
      (fun h => (hhigh h).imp fun T hT _ => hT) hx).mono fun y hy => hy ())
  have hxr : x ∈ range m.collar := by
    by_contra h
    exact hx (m.mem_lowGraph_union_highGraph_iff.2 h)
  obtain ⟨z, rfl⟩ := hxr
  have hcd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar :=
    m.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
  have hσd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) σ := hσ.contMDiff.mdifferentiable (by simp)
  have hc : IsOrientationPreserving (m.surface.orientation.prod ManifoldOrientation.real)
      M.orientation m.collar := fun w => m.preservesOrientation w
  have hcomp := IsOrientationPreserving.comp hc
    ((isOrientationPreserving_id m.surface.orientation).prodMap
      (isOrientationPreserving_real_of_deriv_pos hpos) mdifferentiable_id hσd)
    hcd (mdifferentiable_id.prodMap hσd)
  have hm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (m.heightMap σ) (m.collar z) := by
    have := m.contMDiffAt_heightMap (σ := fun _ => σ) (hσ.comp contDiff_snd)
      (fun h => (hlow h).imp fun T hT _ => hT) (fun h => (hhigh h).imp fun T hT _ => hT) 0
    exact this.comp (m.collar z) (contMDiffAt_const.prodMk contMDiffAt_id)
  refine PreservesOrientationAt.of_comp_right (f := m.collar) (hc z)
    (g := m.heightMap σ) ?_ (hm.mdifferentiableAt (by simp)) (hcd z)
  rw [show m.heightMap σ ∘ m.collar = m.collar ∘ Prod.map id σ from
    funext fun w => m.heightMap_collar σ w.1 w.2]
  exact hcomp z

end HeegaardFlow.MiddleSurface

end Canon
