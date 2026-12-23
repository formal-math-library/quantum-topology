/-
Domains beside circles that pass a gate.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FloerAnalysis.BP.SignedArea
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.RefinedNotions.OpenBookClass.KeptTuples

/-!
# The count at a gate

Circles on a surface enter a set through a gate only.  A domain beside them, with its other curves
off the gate, changes along the gate as often as the boundary of the domain passes there, and so
does the number of the points of a tuple in the set.  So a domain that vanishes behind the gate and
is nowhere negative does not let this number fall.

## Main results

* `RefinedNotions.IsGate.sub_eq`: the change of a domain along a gate.
* `RefinedNotions.IsGate.keepsTuples`: the tuples with all points but one behind a gate are kept.
* `RefinedNotions.IsGate.map_mem_iff`: isotopies that fix a gate keep the set.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis Manifold3 FloerAnalysis.HS Function
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace RefinedNotions

/-- A function has the same value at two points of a connected set if it has one value near each of
its points, which may be an exception itself. -/
private theorem eq_of_eventually_eq_punctured {E : ℝ → ℤ} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ x ∈ I, ∃ c, ∀ᶠ y in 𝓝[≠] x, E y = c) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hx' : ∀ᶠ z in 𝓝[>] x, E z = E x) (hy' : ∀ᶠ z in 𝓝[>] y, E z = E y) : E x = E y := by
  choose! c hc using h
  have huniq : ∀ {z : ℝ} {u v : ℤ}, (∀ᶠ w in 𝓝[≠] z, E w = u) → (∀ᶠ w in 𝓝[≠] z, E w = v) →
      u = v := fun h1 h2 => by
    obtain ⟨w, h3, h4⟩ := (h1.and h2).exists
    exact h3.symm.trans h4
  have hright : ∀ {z : ℝ} {u : ℤ}, (∀ᶠ w in 𝓝[>] z, E w = u) → (∀ᶠ w in 𝓝[≠] z, E w = c z) →
      u = c z := fun {z u} h1 h2 => by
    obtain ⟨w, h3, h4⟩ :=
      (h1.and (h2.filter_mono (nhdsWithin_mono _ fun w hw => ne_of_gt hw))).exists
    exact h3.symm.trans h4
  rw [hright hx' (hc x hx), hright hy' (hc y hy)]
  refine hI.induction₂' (fun x y => c x = c y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) hx hy
  have h1 := eventually_eventually_nhdsWithin.2 (hc x hx)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with y hy h2
  rcases eq_or_ne y x with rfl | hne
  · exact ⟨rfl, rfl⟩
  · have h3 := h2 hne
    rw [isOpen_compl_singleton.nhdsWithin_eq hne] at h3
    have := huniq (h3.filter_mono nhdsWithin_le_nhds) (hc y hy)
    exact ⟨this, this.symm⟩

open Classical in
/-- The number of turns just after and just before an angle. -/
private theorem eventually_floor_eq (θ r₀ : ℝ) :
    (∀ᶠ r in 𝓝[>] r₀, ⌊(r - θ) / (2 * π)⌋ = ⌊(r₀ - θ) / (2 * π)⌋) ∧
      ∀ᶠ r in 𝓝[<] r₀, ⌊(r - θ) / (2 * π)⌋ =
        ⌊(r₀ - θ) / (2 * π)⌋ - if Circle.exp r₀ = Circle.exp θ then 1 else 0 := by
  have hπ := Real.two_pi_pos
  set g : ℝ → ℝ := fun r => (r - θ) / (2 * π)
  have hg : Continuous g := by fun_prop
  have hmono : StrictMono g := fun x y hxy => div_lt_div_of_pos_right (by linarith) hπ
  constructor
  · have h1 : Tendsto g (𝓝[>] r₀) (𝓝[≥] g r₀) := tendsto_nhdsWithin_iff.2
      ⟨hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r hr => (hmono hr).le⟩
    exact tendsto_pure.1 ((tendsto_floor_right_pure_floor (g r₀)).comp h1)
  · have h1 : Tendsto g (𝓝[<] r₀) (𝓝[<] g r₀) := tendsto_nhdsWithin_iff.2
      ⟨hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r hr => hmono hr⟩
    filter_upwards [tendsto_pure.1 ((tendsto_floor_left_pure_ceil_sub_one (g r₀)).comp h1)]
      with r hr
    refine hr.trans ?_
    split_ifs with he
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have : g r₀ = m := by
        show (r₀ - θ) / (2 * π) = m
        rw [hm]
        field_simp
        ring
      show ⌈g r₀⌉ - 1 = ⌊g r₀⌋ - 1
      rw [this, Int.ceil_intCast, Int.floor_intCast]
    · have h2 : ∀ m : ℤ, g r₀ ≠ m := fun m hm => he (Circle.exp_eq_exp.2 ⟨m, by
        have : (r₀ - θ) / (2 * π) = m := hm
        field_simp at this
        linarith⟩)
      show ⌈g r₀⌉ - 1 = ⌊g r₀⌋ - 0
      have h3 : ⌈g r₀⌉ = ⌊g r₀⌋ + 1 := Int.ceil_eq_iff.2 ⟨by
          push_cast
          rw [add_sub_cancel_right]
          exact lt_of_le_of_ne (Int.floor_le _) (h2 _).symm, by
          push_cast
          exact (Int.lt_floor_add_one _).le⟩
      rw [h3]
      ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {i₀ : Fin d} {T : Set S} {ψ : ℂ → S} {O : Set ℂ} {p q : ℝ}

/-- A function with a zero and a derivative other than zero there has different signs before and
after it. -/
private theorem eventually_pos_iff {u : ℝ → ℝ} {u' x : ℝ} (h : HasDerivAt u u' x) (h0 : u x = 0)
    (hu : u' ≠ 0) : (∀ᶠ y in 𝓝[>] x, 0 < u y ↔ 0 < u') ∧ ∀ᶠ y in 𝓝[<] x, 0 < u y ↔ u' < 0 := by
  have h1 : ∀ᶠ y in 𝓝[≠] x, 0 < slope u x y * u' :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually
      (((continuous_id.mul continuous_const).continuousAt (x := u')).eventually
        (lt_mem_nhds (mul_self_pos.2 hu)))
  have h2 : ∀ y, 0 < slope u x y * u' → 0 < u y / (y - x) * u' := fun y hy => by
    rwa [slope_def_field, h0, sub_zero] at hy
  constructor
  · filter_upwards [h1.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy),
      self_mem_nhdsWithin] with y hy (hxy : x < y)
    have h3 := h2 y hy
    rw [div_mul_eq_mul_div, div_pos_iff_of_pos_right (sub_pos.2 hxy), mul_pos_iff] at h3
    exact ⟨fun h4 => h3.elim (·.2) fun h5 => absurd h4 h5.1.not_gt,
      fun h4 => h3.elim (·.1) fun h5 => absurd h4 h5.2.not_gt⟩
  · filter_upwards [h1.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy),
      self_mem_nhdsWithin] with y hy (hxy : y < x)
    have h3 := h2 y hy
    rw [div_mul_eq_mul_div, div_pos_iff, or_iff_right (fun h => by linarith [h.2]),
      and_iff_left (sub_neg.2 hxy), mul_neg_iff] at h3
    exact ⟨fun h4 => h3.elim (·.2) fun h5 => absurd h4 h5.1.not_gt,
      fun h4 => h3.elim (·.1) fun h5 => absurd h4 h5.2.not_gt⟩

/-- The signed area of the velocities of a circle and of the gate at a common point. -/
def gateArea (c : Circle → S) (ψ : ℂ → S) (θ t : ℝ) : ℝ :=
  signedArea (velocity c (Circle.exp θ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ t (1 : ℂ))

omit [RiemannSurface S] in
/-- Near a point of one of the circles there are no others. -/
private theorem eventually_mem_range [T2Space S] (ha : CurveFamily.IsCurveFamily a) {B : Set S}
    (hB : IsClosed B) {k : Fin d} {u : Circle} (hu : a k u ∉ B) :
    ∀ᶠ y in 𝓝 (a k u), y ∈ circleSet a ∪ B → y ∈ range (a k) := by
  have h1 : IsClosed (⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j)) :=
    (toFinite _).isClosed_biUnion fun j _ => (isCompact_range (ha.continuous j)).isClosed
  have h2 : a k u ∉ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j) := fun hj => by
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hj
    exact disjoint_left.1 (ha.disjoint hj) hj' (mem_range_self _)
  filter_upwards [h1.isOpen_compl.mem_nhds h2, hB.isOpen_compl.mem_nhds hu] with y h3 h4 h5
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h5.resolve_right h4)
  obtain rfl : j = k := by_contra fun hjk => h3 (mem_biUnion hjk hj)
  exact hj

omit [RiemannSurface S] in
/-- A disc is continuous along a gate. -/
private theorem IsGate.continuousAt [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : IsGate a i₀ T ψ O p q) {x : ℝ}
    (hx : (x : ℂ) ∈ O) : ContinuousAt (fun t : ℝ => ψ t) x :=
  ((h.isDisc.contMDiffOn.continuousOn.continuousAt (h.isDisc.isOpen.mem_nhds hx)).comp
    (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt :)

/-- A circle enters or leaves the set where it crosses the gate. -/
theorem IsGate.eventually_crossing (ha : CurveFamily.IsCurveFamily a) (h : IsGate a i₀ T ψ O p q)
    {k : Fin d} {θ t₀ : ℝ} (ht : t₀ ∈ Icc p q) (e : a k (Circle.exp θ) = ψ t₀) :
    (∀ᶠ r in 𝓝[>] θ, a k (Circle.exp r) ∈ T ↔ gateArea (a k) ψ θ t₀ < 0) ∧
      (∀ᶠ r in 𝓝[<] θ, a k (Circle.exp r) ∈ T ↔ 0 < gateArea (a k) ψ θ t₀) ∧
        ∀ᶠ t : ℝ in 𝓝[≠] t₀, ψ t ∉ circleSet a := by
  have hO := h.mem t₀ ht
  have hd := h.isDisc.det_pos _ hO
  have hc := ha.contMDiff k
  set γ : ℝ → ℂ := fun r => invFunOn ψ O (a k (Circle.exp r)) with hγ
  have hγθ : γ θ = t₀ := by
    show invFunOn ψ O (a k (Circle.exp θ)) = t₀
    rw [e, h.isDisc.injOn.leftInvOn_invFunOn hO]
  have hW : ∀ᶠ r in 𝓝 θ, a k (Circle.exp r) ∈ ψ '' O :=
    hc.continuous.continuousAt.eventually
      ((h.isDisc.isOpen_image h.isDisc.isOpen subset_rfl).mem_nhds ⟨t₀, hO, e.symm⟩)
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (invFunOn ψ O) (a k (Circle.exp θ)) := e ▸
    ((Manifold.isLocalDiffeomorphAt_invFunOn h.isDisc.isOpen h.isDisc.injOn hO
      (h.isDisc.isLocalDiffeomorphAt hO)).contMDiffAt.of_le (by simp))
  have hγc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ θ := hinv.comp θ (hc θ)
  have hγd : HasDerivAt γ (deriv γ θ) θ :=
    ((contMDiffAt_iff_contDiffAt.1 hγc).differentiableAt one_ne_zero).hasDerivAt
  have hev : (fun r => a k (Circle.exp r)) =ᶠ[𝓝 θ] ψ ∘ γ := by
    filter_upwards [hW] with r hr using (invFunOn_eq hr).symm
  -- the velocity in the disc
  have hv : gateArea (a k) ψ θ t₀ =
      -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (t₀ : ℂ) : ℂ →L[ℝ] ℂ).det * (deriv γ θ).im := by
    rw [gateArea, ← RegionIndex.curveVelocity_comp_exp hc, BP.curveVelocity_congr hev,
      BP.curveVelocity_comp (hγθ ▸ h.isDisc.mdifferentiableAt hO) hγd, hγθ]
    refine (BP.signedArea_eq_im _ _).trans ((BP.im_conj_map_mul_map _ _ _).trans ?_)
    simp
    exact .inl rfl
  have hne : gateArea (a k) ψ θ t₀ ≠ 0 := h.transverse k θ t₀ ht e
  have him : (deriv γ θ).im ≠ 0 := fun h0 => hne (by rw [hv, h0, mul_zero])
  have hu : HasDerivAt (fun r => (γ r).im) (deriv γ θ).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hγd
  have hu0 : (γ θ).im = 0 := by rw [hγθ, Complex.ofReal_im]
  have hT : ∀ᶠ r in 𝓝 θ, a k (Circle.exp r) ∈ T ↔ 0 < (γ r).im := by
    filter_upwards [hW] with r hr
    rw [← h.mem_iff _ (invFunOn_mem hr)]
    exact iff_of_eq (congrArg (· ∈ T) (invFunOn_eq hr).symm)
  have h1 := eventually_pos_iff hu hu0 him
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1.1, hT.filter_mono nhdsWithin_le_nhds] with r h2 h3
    rw [h3, h2, hv, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hd]
  · filter_upwards [h1.2, hT.filter_mono nhdsWithin_le_nhds] with r h2 h3
    rw [h3, h2, hv, neg_mul_comm, mul_pos_iff_of_pos_left hd, neg_pos]
  -- the other circles are away, and this one crosses once
  have h2 : ∀ᶠ r in 𝓝 θ, r = θ ∨ (γ r).im ≠ 0 := by
    have := eventually_nhdsWithin_iff.1 (hu.eventually_ne (c := 0) him)
    filter_upwards [this] with r hr using or_iff_not_imp_left.2 hr
  obtain ⟨V, hV, hVs⟩ : ∃ V ∈ 𝓝 (a k (Circle.exp θ)), a k ⁻¹' V ⊆
      Circle.exp '' {r | (r = θ ∨ (γ r).im ≠ 0) ∧ a k (Circle.exp r) ∈ ψ '' O} := by
    have h3 : Circle.exp '' {r | (r = θ ∨ (γ r).im ≠ 0) ∧ a k (Circle.exp r) ∈ ψ '' O} ∈
        𝓝 (Circle.exp θ) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.image_mem_nhds (h2.and hW)
    rwa [((ha.continuous k).isClosedEmbedding (ha.injective k)).isInducing.nhds_eq_comap,
      mem_comap] at h3
  have h3 := h.continuousAt hO
  have h4 := eventually_mem_range ha isClosed_empty (notMem_empty (a k (Circle.exp θ)))
  have h6 : ∀ᶠ t : ℝ in 𝓝 t₀, (t : ℂ) ∈ O :=
    Complex.continuous_ofReal.continuousAt.eventually (h.isDisc.isOpen.mem_nhds hO)
  rw [e] at hV h4
  filter_upwards [(h3.eventually hV).filter_mono nhdsWithin_le_nhds,
    (h3.eventually h4).filter_mono nhdsWithin_le_nhds,
    h6.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hVt hjt hOt (htt : t ≠ t₀) hC
  obtain ⟨u, hu'⟩ := hjt (.inl hC)
  obtain ⟨r, ⟨hr, hrO⟩, rfl⟩ := hVs (show a k u ∈ V by rwa [hu'])
  have hγr : γ r = t := by
    show invFunOn ψ O (a k (Circle.exp r)) = t
    rw [hu', h.isDisc.injOn.leftInvOn_invFunOn hOt]
  rcases hr with rfl | hr
  · exact htt (by exact_mod_cast hγr.symm.trans hγθ)
  · exact hr (by rw [hγr, Complex.ofReal_im])

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The gate in the surface. -/
theorem image_segment_ofReal (ψ : ℂ → S) (h : p ≤ q) :
    ψ '' segment ℝ (p : ℂ) q = (fun t : ℝ => ψ t) '' Icc p q := by
  rw [← segment_eq_Icc h, ← image_image ψ fun t : ℝ => (t : ℂ)]
  exact congrArg (ψ '' ·)
    (image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap p q).symm

/-- The values of a function before and after the gate crosses a circle. -/
theorem IsGate.exists_eventually_eq (ha : CurveFamily.IsCurveFamily a)
    (h : IsGate a i₀ T ψ O p q) {B : Set S} (hB : IsClosed B)
    (hψB : Disjoint (ψ '' segment ℝ (p : ℂ) q) B) {f : S → ℤ}
    (hf : ∀ u ∈ (circleSet a ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet a ∪ B)ᶜ u, f v = f u)
    {k : Fin d} {θ t₀ : ℝ} (ht : t₀ ∈ Icc p q) (e : a k (Circle.exp θ) = ψ t₀) {n : ℤ}
    (hn : HasJump f (a k) θ n) :
    ∃ l l' : ℤ, (∀ᶠ t : ℝ in 𝓝[<] t₀, f (ψ t) = l) ∧ (∀ᶠ t : ℝ in 𝓝[>] t₀, f (ψ t) = l') ∧
      (0 < gateArea (a k) ψ θ t₀ → l' - l = n) ∧ (gateArea (a k) ψ θ t₀ < 0 → l' - l = -n) := by
  have hO := h.mem t₀ ht
  have hcl : ∀ j, IsClosed (range (a j)) := fun j => (isCompact_range (ha.continuous j)).isClosed
  have hC : IsClosed (circleSet a ∪ B) := (isClosed_iUnion_of_finite hcl).union hB
  have hB₀ : ψ t₀ ∉ B := disjoint_left.1 hψB
    (image_segment_ofReal ψ h.le ▸ mem_image_of_mem (fun t : ℝ => ψ t) ht)
  -- a short path along the gate
  obtain ⟨τ, hτ, hτC⟩ : ∃ τ > 0, ∀ t : ℝ, |t| ≤ τ → ((t₀ + t : ℝ) : ℂ) ∈ O ∧
      (t ≠ 0 → ψ (t₀ + t : ℝ) ∉ circleSet a ∪ B) := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 t₀, (t : ℂ) ∈ O ∧ (t ≠ t₀ → ψ t ∉ circleSet a ∪ B) := by
      filter_upwards [eventually_nhdsWithin_iff.1 (h.eventually_crossing ha ht e).2.2,
        (h.continuousAt hO).eventually (hB.isOpen_compl.mem_nhds hB₀),
        Complex.continuous_ofReal.continuousAt.eventually (h.isDisc.isOpen.mem_nhds hO)]
        with t h1 h2 h3 using ⟨h3, fun hne => not_or.2 ⟨h1 hne, h2⟩⟩
    obtain ⟨τ, hτ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨τ / 2, half_pos hτ, fun t ht => ?_⟩
    have h3 := h2 (y := t₀ + t) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact ht.trans_lt (half_lt_self hτ))
    exact ⟨h3.1, fun h0 => h3.2 (by simpa using h0)⟩
  set σ : ℝ → S := fun t => ψ (t₀ + t : ℝ) with hσ
  have hσc : ∀ t, |t| ≤ τ → ContinuousAt σ t := fun t ht =>
    (h.continuousAt (hτC t ht).1).comp (f := fun t => t₀ + t) (by fun_prop)
  have hconst : ∀ I ⊆ Icc (-τ) τ, IsPreconnected I → (∀ t ∈ I, t ≠ 0) → ∀ s ∈ I, ∀ t ∈ I,
      f (σ t) = f (σ s) := fun I hI hIc hI0 s hs t ht =>
    hf _ ((hτC s (abs_le.2 (hI hs))).2 (hI0 s hs)) _ ((hIc.image σ fun r hr =>
      (hσc r (abs_le.2 (hI hr))).continuousWithinAt).subset_connectedComponentIn ⟨s, hs, rfl⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact (hτC r (abs_le.2 (hI hr))).2 (hI0 r hr)) ⟨t, ht, rfl⟩)
  have hshift : ∀ {t : ℝ}, σ (t - t₀) = ψ t := fun {t} => by
    show ψ (t₀ + (t - t₀) : ℝ) = ψ t
    rw [add_sub_cancel]
  refine ⟨f (σ (-τ)), f (σ τ), ?_, ?_, ?_⟩
  · filter_upwards [Ico_mem_nhdsLT (show t₀ - τ < t₀ by linarith)] with t ht
    rw [← hshift]
    exact hconst (Ico (-τ) 0) (fun r hr => ⟨hr.1, hr.2.le.trans hτ.le⟩) isPreconnected_Ico
      (fun r hr => hr.2.ne) _ ⟨le_rfl, by linarith⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · filter_upwards [Ioc_mem_nhdsGT (show t₀ < t₀ + τ by linarith)] with t ht
    rw [← hshift]
    exact hconst (Ioc 0 τ) (fun r hr => ⟨by linarith [hr.1], hr.2⟩) isPreconnected_Ioc
      (fun r hr => hr.1.ne') _ ⟨hτ, le_rfl⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ t₀ (1 : ℂ) := ⟨_, rfl⟩
  have hσw : HasDerivAt (fun t => chartAt ℂ (a k (Circle.exp θ)) (σ t)) w 0 := by
    have hd := (h.isDisc.mdifferentiableAt hO).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id,
      id_comp] at hd
    have h1 : HasDerivAt (fun t : ℝ => ((t₀ + t : ℝ) : ℂ)) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t₀).ofReal_comp
    rw [e, hw]
    exact (hd.hasFDerivAt univ_mem).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have key := sub_eq_of_crossing_path hC hf (ha.injective k) (ha.contMDiff k)
    (ha.velocity_ne_zero k) hn (eventually_mem_range ha hB (e ▸ hB₀)) (mem_chart_source ℂ _) hτ
    (fun t ht => (hσc t (abs_le.2 ht)).continuousWithinAt) (by simp [hσ, e])
    (fun t ht h0 => (hτC t (abs_le.2 ht)).2 h0) hσw
  have harea : (conj (CurveFamily.coordVelocity (a k) (a k (Circle.exp θ)) (Circle.exp θ)) *
      w).im = gateArea (a k) ψ θ t₀ := by
    rw [CurveFamily.coordVelocity, tangentCoordChange_self (mem_extChartAt_source _), hw]
    exact (BP.signedArea_eq_im _ _).symm
  rwa [harea] at key

open Classical in
/-- **The count at a gate.**  Along the gate a domain changes as the number of points in the set
does from one end of the edge to the other. -/
theorem IsGate.sub_eq (ha : CurveFamily.IsCurveFamily a) (h : IsGate a i₀ T ψ O p q) {B : Set S}
    (hB : IsClosed B) (hψB : Disjoint (ψ '' segment ℝ (p : ℂ) q) B) {f : S → ℤ}
    (hf : ∀ u ∈ (circleSet a ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet a ∪ B)ᶜ u, f v = f u)
    {s t : Fin d → ℝ} (hs : ∀ k, a k (Circle.exp (s k)) ∈ B) (ht : ∀ k, a k (Circle.exp (t k)) ∈ B)
    (hj : ∀ k θ, a k (Circle.exp θ) ∉ B → HasJump f (a k) θ (crossCount θ (s k) (t k))) :
    f (ψ p) - f (ψ q) = ∑ k, ((if a k (Circle.exp (t k)) ∈ T then 1 else 0) -
      if a k (Circle.exp (s k)) ∈ T then 1 else 0 : ℤ) := by
  rw [image_segment_ofReal ψ h.le] at hψB
  have hgB : ∀ x ∈ Icc p q, ψ x ∉ B := fun x hx =>
    disjoint_left.1 hψB (mem_image_of_mem (fun t : ℝ => ψ t) hx)
  have hcl : ∀ j, IsClosed (range (a j)) := fun j => (isCompact_range (ha.continuous j)).isClosed
  have hC : IsClosed (circleSet a ∪ B) := (isClosed_iUnion_of_finite hcl).union hB
  -- there are finitely many crossings
  have hfin : {x : ℝ | x ∈ Icc p q ∧ ψ x ∈ circleSet a}.Finite := by
    refine isCompact_Icc.induction_on (p := fun s => (s ∩ {x : ℝ | ψ x ∈ circleSet a}).Finite)
      (by simp) (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
      (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) fun x hx =>
        ⟨{z | z ≠ x → ψ z ∉ circleSet a}, mem_nhdsWithin_of_mem_nhds ?_,
          (finite_singleton x).subset fun z hz => by_contra fun hne => hz.1 hne hz.2⟩
    by_cases hxC : ψ x ∈ circleSet a
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hxC
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact eventually_nhdsWithin_iff.1 (h.eventually_crossing ha hx hu).2.2
    · filter_upwards [(h.continuousAt (h.mem x hx)).eventually
        ((isClosed_iUnion_of_finite hcl).isOpen_compl.mem_nhds hxC)] with z hz using fun _ => hz
  have := hfin.fintype
  set Z := {x : ℝ | x ∈ Icc p q ∧ ψ x ∈ circleSet a}
  have hZ : ∀ z : Z, ∃ k θ, a k (Circle.exp θ) = ψ z := fun z => by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 z.2.2
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨k, θ, hu⟩
  choose κ θ hθ using hZ
  let ε : Z → ℤ := fun z => if 0 < gateArea (a (κ z)) ψ (θ z) z then -1 else 1
  let n : Z → ℤ := fun z => crossCount (θ z) (s (κ z)) (t (κ z))
  -- along the gate
  have h1 : f (ψ p) - f (ψ q) = ∑ z, ε z * n z := by
    have hside : ∀ x₀ : ℝ, (∀ᶠ x in 𝓝[>] x₀, ∀ z : Z, (z : ℝ) < x ↔ (z : ℝ) ≤ x₀) ∧
        ∀ᶠ x in 𝓝[<] x₀, ∀ z : Z, (z : ℝ) < x ↔ (z : ℝ) < x₀ := fun x₀ => by
      constructor
      · refine eventually_all.2 fun z => ?_
        rcases le_or_gt (z : ℝ) x₀ with hz | hz
        · filter_upwards [self_mem_nhdsWithin] with x hx using iff_of_true (hz.trans_lt hx) hz
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with x hx using
            iff_of_false hx.not_gt hz.not_ge
      · refine eventually_all.2 fun z => ?_
        rcases lt_or_ge (z : ℝ) x₀ with hz | hz
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz)] with x hx using
            iff_of_true hx hz
        · filter_upwards [self_mem_nhdsWithin] with x hx using
            iff_of_false (hx.le.trans hz).not_gt hz.not_gt
    have hoff : ∀ x ∈ Icc p q, ψ x ∉ circleSet a → ∀ᶠ z : ℝ in 𝓝 x, f (ψ z) = f (ψ x) :=
      fun x hx hxC => (h.continuousAt (h.mem x hx)).eventually
        (eventually_eq_of_components hC hf (not_or.2 ⟨hxC, hgB x hx⟩))
    let Λ : ℝ → ℤ := fun x => ∑ z : Z, if (z : ℝ) < x then ε z * n z else 0
    have hΛ : ∀ x : ℝ, ψ x ∉ circleSet a → ∀ᶠ y in 𝓝[>] x, Λ y = Λ x := fun x hxC => by
      filter_upwards [(hside x).1] with y hy
      refine Finset.sum_congr rfl fun z _ => if_congr ((hy z).trans ?_) rfl rfl
      exact ⟨fun h1 => lt_of_le_of_ne h1 fun h2 => hxC (h2 ▸ z.2.2), le_of_lt⟩
    have hΛ' : ∀ x, ∀ᶠ y in 𝓝[<] x, Λ y = Λ x := fun x => by
      filter_upwards [(hside x).2] with y hy
      exact Finset.sum_congr rfl fun z _ => if_congr (hy z) rfl rfl
    have hright : ∀ x ∈ Icc p q, ψ x ∉ circleSet a → ∀ᶠ y : ℝ in 𝓝[>] x,
        f (ψ y) + Λ y = f (ψ x) + Λ x := fun x hx hxC => by
      filter_upwards [hΛ x hxC, (hoff x hx hxC).filter_mono nhdsWithin_le_nhds] with y h1 h2
      rw [h1, h2]
    have hE := eq_of_eventually_eq_punctured (E := fun x => f (ψ x) + Λ x)
      (isPreconnected_Icc (a := p) (b := q)) (fun x hx => ?_) (left_mem_Icc.2 h.le)
      (right_mem_Icc.2 h.le) (hright p (left_mem_Icc.2 h.le) h.left_notMem)
      (hright q (right_mem_Icc.2 h.le) h.right_notMem)
    · have hp : Λ p = 0 := Finset.sum_eq_zero fun z _ => if_neg z.2.1.1.not_gt
      have hq : Λ q = ∑ z, ε z * n z := Finset.sum_congr rfl fun z _ =>
        if_pos (lt_of_le_of_ne z.2.1.2 fun h2 => h.right_notMem (h2 ▸ z.2.2))
      simp only [hp, hq] at hE
      linarith
    · rw [← nhdsLT_sup_nhdsGT]
      simp only [eventually_sup]
      by_cases hxC : ψ x ∈ circleSet a
      · let z₀ : Z := ⟨x, hx, hxC⟩
        obtain ⟨l, l', h1, h2, h3, h4⟩ := h.exists_eventually_eq ha hB
          (by rwa [image_segment_ofReal ψ h.le]) hf hx (hθ z₀)
          (hj _ _ (by rw [hθ z₀]; exact hgB x hx))
        refine ⟨l + Λ x, ?_, ?_⟩
        · filter_upwards [h1, hΛ' x] with y h5 h6
          rw [h5, h6]
        · filter_upwards [h2, (hside x).1] with y h5 h6
          have h7 : Λ y = Λ x + ε z₀ * n z₀ := by
            rw [← Fintype.sum_ite_eq' z₀ fun z => ε z * n z, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            rcases eq_or_ne z z₀ with rfl | hne
            · rw [if_pos ((h6 _).2 le_rfl), if_neg (lt_irrefl x), if_pos rfl, zero_add]
            · rw [if_neg hne, add_zero]
              refine if_congr ((h6 z).trans ⟨fun h1 => lt_of_le_of_ne h1 fun h2 =>
                hne (Subtype.ext h2), le_of_lt⟩) rfl rfl
          rw [h5, h7]
          have h8 : gateArea (a (κ z₀)) ψ (θ z₀) x ≠ 0 := h.transverse _ _ x hx (hθ z₀)
          rcases h8.lt_or_gt with h8 | h8
          · have h9 : ε z₀ = 1 := if_neg h8.not_gt
            have := h4 h8
            rw [h9]
            linarith
          · have h9 : ε z₀ = -1 := if_pos h8
            have := h3 h8
            rw [h9]
            linarith
      · refine ⟨f (ψ x) + Λ x, ?_, hright x hx hxC⟩
        filter_upwards [hΛ' x, (hoff x hx hxC).filter_mono nhdsWithin_le_nhds] with y h1 h2
        rw [h1, h2]
  -- along the circles
  have h2 : ∀ k, ((if a k (Circle.exp (t k)) ∈ T then 1 else 0) -
      if a k (Circle.exp (s k)) ∈ T then 1 else 0 : ℤ) =
        ∑ z : Z, if κ z = k then ε z * n z else 0 := fun k => by
    let g : ℝ → ℤ := fun r => if a k (Circle.exp r) ∈ T then 1 else 0
    let Λ : ℝ → ℤ := fun r => ∑ z : Z, if κ z = k then ε z * ⌊(r - θ z) / (2 * π)⌋ else 0
    have hΛ : ∀ r₀, ∀ᶠ r in 𝓝[>] r₀, Λ r = Λ r₀ := fun r₀ => by
      filter_upwards [eventually_all.2 fun z : Z => (eventually_floor_eq (θ z) r₀).1] with r hr
      exact Finset.sum_congr rfl fun z _ => by rw [hr z]
    have hΛ' : ∀ r₀, ∀ᶠ r in 𝓝[<] r₀, Λ r + (∑ z : Z, if κ z = k ∧ Circle.exp r₀ =
        Circle.exp (θ z) then ε z else 0) = Λ r₀ := fun r₀ => by
      filter_upwards [eventually_all.2 fun z : Z => (eventually_floor_eq (θ z) r₀).2] with r hr
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hr z]
      by_cases h1 : κ z = k <;> by_cases h2 : Circle.exp r₀ = Circle.exp (θ z) <;>
        simp [h1, h2, mul_sub]
    have hg : ∀ r₀, (∀ x ∈ Icc p q, a k (Circle.exp r₀) ≠ ψ x) → ∀ᶠ r in 𝓝 r₀, g r = g r₀ :=
      fun r₀ h3 => (h.eventually k r₀ h3).mono fun r hr => if_congr hr rfl rfl
    have hoff : ∀ {r₀}, a k (Circle.exp r₀) ∈ B → ∀ x ∈ Icc p q, a k (Circle.exp r₀) ≠ ψ x :=
      fun h3 x hx h4 => hgB x hx (h4 ▸ h3)
    have hright : ∀ {r₀}, a k (Circle.exp r₀) ∈ B → ∀ᶠ r in 𝓝[>] r₀, g r - Λ r = g r₀ - Λ r₀ :=
      fun {r₀} h3 => by
        filter_upwards [hΛ r₀, (hg r₀ (hoff h3)).filter_mono nhdsWithin_le_nhds] with r h4 h5
        rw [h4, h5]
    have hE := eq_of_eventually_eq_punctured (E := fun r => g r - Λ r) isPreconnected_univ
      (fun r₀ _ => ?_) (mem_univ (s k)) (mem_univ (t k)) (hright (hs k)) (hright (ht k))
    · have h3 : Λ (t k) - Λ (s k) = ∑ z : Z, if κ z = k then ε z * n z else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h3
        · rw [← mul_sub, ← h3]
          rfl
        · exact sub_zero 0
      rw [← h3]
      show g (t k) - g (s k) = _
      linarith
    · rw [← nhdsLT_sup_nhdsGT]
      simp only [eventually_sup]
      by_cases h3 : ∀ x ∈ Icc p q, a k (Circle.exp r₀) ≠ ψ x
      · refine ⟨g r₀ - Λ r₀, ?_, ?_⟩
        · filter_upwards [hΛ' r₀, (hg r₀ h3).filter_mono nhdsWithin_le_nhds] with r h4 h5
          rw [h5, ← h4, Finset.sum_eq_zero fun (z : Z) _ => if_neg fun h6 => h3 z z.2.1 (by
            rw [h6.2, ← h6.1, hθ z]), add_zero]
        · filter_upwards [hΛ r₀, (hg r₀ h3).filter_mono nhdsWithin_le_nhds] with r h4 h5
          rw [h4, h5]
      · push Not at h3
        obtain ⟨x, hx, h3⟩ := h3
        let z₀ : Z := ⟨x, hx, mem_iUnion.2 ⟨k, _, h3⟩⟩
        have h4 : κ z₀ = k := by_contra fun hne => disjoint_left.1 (ha.disjoint hne)
          (mem_range_self (Circle.exp (θ z₀))) (by rw [hθ z₀]; exact ⟨_, h3⟩)
        have h5 : Circle.exp r₀ = Circle.exp (θ z₀) := ha.injective k (by
          rw [h3]
          exact (hθ z₀).symm.trans (by rw [h4]))
        obtain ⟨h6, h7, -⟩ := h.eventually_crossing ha hx h3
        have h8 : gateArea (a k) ψ r₀ x = gateArea (a (κ z₀)) ψ (θ z₀) x := by
          rw [h4, gateArea, gateArea, h5]
        have h9 : (∑ z : Z, if κ z = k ∧ Circle.exp r₀ = Circle.exp (θ z) then ε z else 0) =
            ε z₀ := by
          refine (Finset.sum_eq_single_of_mem z₀ (Finset.mem_univ _) fun z _ hne => if_neg fun h9 =>
            hne (Subtype.ext ?_)).trans (if_pos ⟨h4, h5⟩)
          refine Complex.ofReal_injective (h.isDisc.injOn (h.mem z z.2.1) (h.mem x hx) ?_)
          rw [← hθ z, ← h3, h9.1, h9.2]
        refine ⟨(if gateArea (a k) ψ r₀ x < 0 then 1 else 0) - Λ r₀, ?_, ?_⟩
        · filter_upwards [hΛ' r₀, h7] with r h10 h11
          rw [← h10, h9]
          have h12 : gateArea (a k) ψ r₀ x ≠ 0 := h.transverse k r₀ x hx h3
          rcases h12.lt_or_gt with h12 | h12
          · have h13 : ε z₀ = 1 := if_neg (h8 ▸ h12.not_gt)
            have h14 : g r = 0 := if_neg fun h14 => h12.not_gt (h11.1 h14)
            rw [h13, h14, if_pos h12]
            ring
          · have h13 : ε z₀ = -1 := if_pos (h8 ▸ h12)
            have h14 : g r = 1 := if_pos (h11.2 h12)
            rw [h13, h14, if_neg h12.not_gt]
            ring
        · filter_upwards [hΛ r₀, h6] with r h10 h11
          rw [h10]
          exact congrArg (· - Λ r₀) (if_congr h11 rfl rfl)
  rw [h1, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm]
  simp

/-- If the number of the points in a set does not fall from one tuple to another, and all points but
one of the first tuple lie there, then so do those of the second. -/
private theorem forall_of_sum_nonneg {A B : Fin d → Prop} [DecidablePred A] [DecidablePred B]
    (hA : ∀ k, k ≠ i₀ → A k) (hB : ¬ B i₀)
    (h : (0 : ℤ) ≤ ∑ k, ((if B k then 1 else 0) - if A k then 1 else 0)) : ∀ k, k ≠ i₀ → B k := by
  by_contra! hk
  obtain ⟨k, hk, hkB⟩ := hk
  refine h.not_gt (Finset.sum_neg' (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩)
  · rcases eq_or_ne j i₀ with rfl | hj
    · rw [if_neg hB]
      split_ifs <;> simp
    · rw [if_pos (hA j hj)]
      split_ifs <;> simp
  · rw [if_neg hkB, if_pos (hA k hk)]
    simp

/-- **The tuples with all points but one behind a gate are kept.** -/
theorem IsGate.keepsTuples (ha : CurveFamily.IsCurveFamily a) (h : IsGate a i₀ T ψ O p q) :
    KeepsTuples a (ψ q) (ψ '' segment ℝ (p : ℂ) q) {ψ p, ψ q}
      {x | ∀ k : {k // k ≠ i₀}, ∃ y ∈ SymmetricProductSpace.points x, y ∈ range (a k) ∩ T} := by
  classical
  have hmk : ∀ (s : Fin d → ℝ) k, a k (Circle.exp (s k)) ∈ SymmetricProductSpace.points
      (SymmetricProductSpace.mk fun k => a k (Circle.exp (s k))) := fun s k =>
    SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
  have hR : ∀ s : Fin d → ℝ, (∀ k : {k // k ≠ i₀}, ∃ y ∈ SymmetricProductSpace.points
      (SymmetricProductSpace.mk fun k => a k (Circle.exp (s k))), y ∈ range (a k) ∩ T) ↔
        ∀ k, k ≠ i₀ → a k (Circle.exp (s k)) ∈ T := fun s => by
    refine ⟨fun h1 k hk => ?_, fun h1 k => ⟨_, hmk s k, mem_range_self _, h1 k k.2⟩⟩
    obtain ⟨y, hy, hyk, hyT⟩ := h1 ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hy
    obtain rfl : j = k := by_contra fun hne =>
      disjoint_left.1 (ha.disjoint hne) (mem_range_self _) hyk
    exact hyT
  have hi : ∀ θ, a i₀ (Circle.exp θ) ∉ T := fun θ h1 =>
    disjoint_left.1 h.disjoint h1 (mem_range_self _)
  have hends : ∀ {B : Set S}, Disjoint (ψ '' segment ℝ (p : ℂ) q) B → ψ p ∉ B ∧ ψ q ∉ B :=
    fun hB => ⟨disjoint_left.1 hB ⟨p, left_mem_segment ℝ _ _, rfl⟩,
      disjoint_left.1 hB ⟨q, right_mem_segment ℝ _ _, rfl⟩⟩
  refine ⟨fun {B f x x'} hB hKB hf h0 hw hj hx hx' hxR => ?_,
    fun {B f x x'} hB hKB hf h0 hj hx hx' => ?_⟩ <;> obtain ⟨s, t, rfl, rfl, hj⟩ := hj
  · have key := h.sub_eq ha hB hKB hf (fun k => hx _ (hmk s k)) (fun k => hx' _ (hmk t k)) hj
    refine (hR t).2 (forall_of_sum_nonneg ((hR s).1 hxR) (hi _) ?_)
    rw [← key, hw, sub_zero]
    exact h0 _ (not_or.2 ⟨h.left_notMem, (hends hKB).1⟩)
  · have key := h.sub_eq ha hB hKB hf (fun k => hx _ (hmk s k)) (fun k => hx' _ (hmk t k)) hj
    rw [h0 _ (.inl rfl), h0 _ (.inr rfl), sub_zero] at key
    refine (hR t).trans (Iff.trans ⟨fun h1 => ?_, fun h1 => ?_⟩ (hR s).symm)
    · refine forall_of_sum_nonneg h1 (hi _) ?_
      rw [← neg_nonpos, ← Finset.sum_neg_distrib]
      simpa only [neg_sub] using key.symm.le
    · exact forall_of_sum_nonneg h1 (hi _) key.le

/-- An isotopy that fixes a gate and keeps a circle moves no point of the circle into the set or out
of it. -/
theorem IsGate.map_mem_iff (ha : CurveFamily.IsCurveFamily a) (h : IsGate a i₀ T ψ O p q)
    (Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' segment ℝ (p : ℂ) q)) {k : Fin d}
    (hΦ : ∀ t, Φ.map t '' range (a k) = range (a k)) {y : S} (hy : y ∈ range (a k)) (t : ℝ) :
    Φ.map t y ∈ T ↔ y ∈ T := by
  by_cases hyK : y ∈ ψ '' segment ℝ (p : ℂ) q
  · rw [Φ.map_eq_self t y hyK]
  have hoff : ∀ r, Φ.map r y ∉ ψ '' segment ℝ (p : ℂ) q := fun r hr =>
    hyK ((Φ.map r).injective (Φ.map_eq_self r _ hr) ▸ hr)
  have hloc : ∀ r, ∀ᶠ r' in 𝓝 r, Φ.map r' y ∈ T ↔ Φ.map r y ∈ T := fun r => by
    obtain ⟨u, hu⟩ := (hΦ r).le (mem_image_of_mem _ hy)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h1 := h.eventually k θ fun x hx h2 => hoff r (by
      rw [← hu, h2]
      exact (image_segment_ofReal ψ h.le).ge (mem_image_of_mem (fun t : ℝ => ψ t) hx))
    have h2 : Circle.exp '' {θ' | a k (Circle.exp θ') ∈ T ↔ a k (Circle.exp θ) ∈ T} ∈
        𝓝 (Circle.exp θ) := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.image_mem_nhds h1
    rw [((ha.continuous k).isClosedEmbedding (ha.injective k)).isInducing.nhds_eq_comap,
      mem_comap, hu] at h2
    obtain ⟨V, hV, hVs⟩ := h2
    have h3 : Continuous fun r => Φ.map r y :=
      Φ.contMDiff_map.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [h3.continuousAt.eventually hV] with r' hr'
    obtain ⟨u', hu'⟩ := (hΦ r').le (mem_image_of_mem _ hy)
    obtain ⟨θ', h4, rfl⟩ := hVs (show a k u' ∈ V by rwa [hu'])
    rw [← hu']
    exact h4
  have := isPreconnected_univ.induction₂' (fun r r' => Φ.map r y ∈ T ↔ Φ.map r' y ∈ T)
    (fun r _ => by
      rw [nhdsWithin_univ]
      exact (hloc r).mono fun r' hr' => ⟨hr'.symm, hr'⟩)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (mem_univ t) (mem_univ 0)
  rwa [Φ.map_zero] at this

end RefinedNotions
