import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Push

/-!
# Sliding one curve over another along a third

Let `a` and `c` cross once, and let a curve `x` disjoint from `a` cross `c` at a point which is
joined to the crossing by a free arc of `c`. Pushed along the arc, `x` crosses a parallel of `a`
in crossings as ordered on it as on the parallel, and surgery at the outermost two gives a curve
which misses `a`, crosses `c` less, and crosses a curve away from the arc as often as `x` and `a`
together do.

## Main results

* `Canon.exists_slide`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- No integer lies strictly between `0` and `1`. -/
private lemma false_of_pos_of_lt_one {m : ℤ} (h₀ : (0 : ℝ) < m) (h₁ : (m : ℝ) < 1) : False := by
  have h₀' : (0 : ℤ) < m := Int.cast_pos.1 h₀
  have h₁' : m < 1 := (Int.cast_lt (R := ℝ)).1 (by simpa using h₁)
  omega

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The fibred curve stays out of the strip at the parameters away from the crossing. -/
lemma IsFibredBand.apply_ne {e : ℝ × ℝ → F} {a : SimpleClosedCurve (𝓡 2) F} {w s u t z : ℝ}
    (hfib : IsFibredBand e a w) (hs : |z| < s) (hsw : s ≤ w) (hu : u ∈ Icc s (1 - s)) :
    e (t, z) ≠ a u := fun h => by
  obtain ⟨hz₁, hz₂⟩ := abs_lt.1 hs
  have hz : ((t, z) : ℝ × ℝ) ∈ strip w := hs.trans_le hsw
  have hinj : ∀ u', |u'| < w → a u' = a u → z = u' := fun u' hu' he =>
    (hfib.band.injective_mod _ hz _ (show ((0, u') : ℝ × ℝ) ∈ strip w from hu')
      (by rw [hfib.fibre u' hu', he]; exact h)).1
  rcases lt_or_ge u w with h' | h'
  · linarith [hinj u (abs_lt.2 ⟨by linarith [hu.1], h'⟩) rfl, hu.1]
  rcases lt_or_ge (1 - w) u with h'' | h''
  · linarith [hinj (u - 1) (abs_lt.2 ⟨by linarith, by linarith [hu.2, hfib.band.pos]⟩)
      (a.periodic.sub_eq u), hu.2]
  · exact hfib.avoid u ⟨h', h''⟩ ⟨_, hz, h⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A map keeping the height carries a curve transverse to a parallel to such a curve. -/
lemma IsAnnularBand.isTransverse_parallel_map {E : ℝ × ℝ → F} (hE : IsAnnularBand (𝓡 2) E)
    {h : F → F} (hh : ∀ z, (h z ∈ range E ↔ z ∈ range E) ∧
      (z ∈ range E → bandHeight E (h z) = bandHeight E z))
    {x x' : SimpleClosedCurve (𝓡 2) F} (hx' : x'.toFun = h ∘ x.toFun) {s : ℝ}
    (hs : (hE.parallel s).IsTransverse x) : (hE.parallel s).IsTransverse x' := by
  rw [hE.isTransverse_parallel_iff] at hs ⊢
  intro v hvE hvs
  rw [hx', comp_apply] at hvE hvs
  have hxv := (hh _).1.1 hvE
  rw [(hh _).2 hxv] at hvs
  have heq : (fun u => bandHeight E (x' u)) =ᶠ[𝓝 v] fun u => bandHeight E (x u) := by
    filter_upwards [x.contMDiff_toFun.continuous.continuousAt.eventually
      (hE.isOpen_range.mem_nhds hxv)] with u hu
    rw [hx', comp_apply, (hh _).2 hu]
  rw [heq.deriv_eq]
  exact hs v hxv hvs

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- About a transverse crossing with the core a curve has a lift to the band whose height is
strictly monotone, and stays in a given neighbourhood. -/
lemma IsAnnularBand.exists_height_window {E : ℝ × ℝ → F} (hE : IsAnnularBand (𝓡 2) E)
    {x : SimpleClosedCurve (𝓡 2) F} (hx : (hE.parallel 0).IsTransverse x) {v₀ t₁ b : ℝ}
    (hv₀ : E (t₁, 0) = x v₀) (hb : b < t₁) {O : Set F} (hO : IsOpen O) (hv₀O : x v₀ ∈ O) :
    ∃ (L : ℝ → ℝ × ℝ) (η : ℝ), 0 < η ∧ η < 1 / 4 ∧ L v₀ = (t₁, 0) ∧
      (∀ v ∈ Icc (v₀ - η) (v₀ + η),
        ContinuousAt L v ∧ E (L v) = x v ∧ b < (L v).1 ∧ x v ∈ O) ∧
      (StrictMonoOn (fun v => (L v).2) (Icc (v₀ - η) (v₀ + η)) ∨
        StrictAntiOn (fun v => (L v).2) (Icc (v₀ - η) (v₀ + η))) := by
  obtain ⟨L, hLs, hL0, hLev⟩ := (hE.isBandOn (w := 1) one_pos).exists_lift (z := v₀)
    (mk_zero_mem_strip one_pos t₁) x.contMDiff_toFun hv₀
  set y := fun v => bandHeight E (x v) with hy
  have hxv₀ : x v₀ ∈ range E ∧ y v₀ = 0 := hE.mem_range_parallel_iff.1 ⟨t₁, hv₀⟩
  have hD0 : deriv y v₀ ≠ 0 := (hE.isTransverse_parallel_iff x 0).1 hx v₀ hxv₀.1 hxv₀.2
  have hcd : ContinuousAt (deriv y) v₀ :=
    (((hE.contDiffAt_height_comp x hxv₀.1).fderiv_right (m := ∞)
      (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun u => fderiv_apply_one_eq_deriv)
  have hev := hLev.and (((continuousAt_const.mul hcd).eventually
    (lt_mem_nhds (mul_self_pos.2 hD0))).and
    (((continuous_fst.continuousAt.comp hLs.continuousAt).eventually
      (lt_mem_nhds (show b < (L v₀).1 by rw [hL0]; exact hb))).and
    (x.contMDiff_toFun.continuous.continuousAt.eventually (hO.mem_nhds hv₀O))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨η, hη, hη4, hJ⟩ : ∃ η > 0, η < 1 / 4 ∧ ∀ v ∈ Icc (v₀ - η) (v₀ + η),
      (ContDiffAt ℝ ∞ L v ∧ E (L v) = x v) ∧ 0 < deriv y v₀ * deriv y v ∧ b < (L v).1 ∧
        x v ∈ O := by
    refine ⟨min (ε / 2) (1 / 8), by positivity, by linarith [min_le_right (ε / 2) (1 / 8 : ℝ)],
      fun v hv => hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2, min_le_left (ε / 2) (1 / 8 : ℝ)]
  have heq : EqOn y (fun v => (L v).2) (Icc (v₀ - η) (v₀ + η)) := fun v hv => by
    simp only [hy, ← (hJ v hv).1.2, hE.bandHeight_apply]
  refine ⟨L, η, hη, hη4, hL0,
    fun v hv => ⟨(hJ v hv).1.1.continuousAt, (hJ v hv).1.2, (hJ v hv).2.2⟩, ?_⟩
  have hdv : ∀ v ∈ Icc (v₀ - η) (v₀ + η), DifferentiableAt ℝ y v := fun v hv =>
    (hE.contDiffAt_height_comp x (by rw [← (hJ v hv).1.2]; exact mem_range_self _)).differentiableAt
      (by simp)
  have hcont : ContinuousOn y (Icc (v₀ - η) (v₀ + η)) := fun v hv =>
    (hdv v hv).continuousAt.continuousWithinAt
  rcases hD0.lt_or_gt with hneg | hpos
  · refine .inr ((strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun v hv => ?_).congr heq)
    exact neg_of_mul_pos_right (mul_comm (deriv y v₀) _ ▸ (hJ v (interior_subset hv)).2.1) hneg.le
  · refine .inl ((strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun v hv => ?_).congr heq)
    exact pos_of_mul_pos_right (hJ v (interior_subset hv)).2.1 hpos.le

/-- Where two curves cross only inside a short interval of the first, in the same or the opposite
order on both, surgery at the outermost crossings gives a curve of the outer arcs. -/
lemma exists_surgery_outer (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) {ψ : ℝ → ℝ} {v₀ η p q : ℝ} (hη : η < 1 / 4)
    (hψ : StrictMonoOn ψ (Icc (v₀ - η) (v₀ + η)) ∨ StrictAntiOn ψ (Icc (v₀ - η) (v₀ + η)))
    (hψ0 : v₀ ∈ Icc (v₀ - η) (v₀ + η) → ψ v₀ = 0)
    (hcross : ∀ s t, a s = b t → ∃ z ∈ Icc (v₀ - η) (v₀ + η),
      a z = b t ∧ ∃ m : ℤ, t = ψ z + m)
    (hsmall : ∀ z ∈ Icc (v₀ - η) (v₀ + η), a z ∈ b.range → |ψ z| < 1 / 4 ∧ b (ψ z) = a z)
    (hp : p ∈ Icc (v₀ - η) (v₀ + η)) (hpv : p < v₀) (hpb : a p ∈ b.range)
    (hq : q ∈ Icc (v₀ - η) (v₀ + η)) (hqv : v₀ < q) (hqb : a q ∈ b.range)
    {K : Set F} (hK : IsClosed K) (hKoff : ∀ z ∈ Icc (v₀ - η) (v₀ + η), a z ∈ b.range → a z ∉ K) :
    ∃ (γ : SimpleClosedCurve (𝓡 2) F) (u v φ₀ φ₁ : ℝ), γ.range ⊆ U ∧
      v₀ - η ≤ u ∧ u < v₀ ∧ v₀ < v ∧ v ≤ v₀ + η ∧
      (∀ z, z = u ∨ z = v → a z ∈ b.range ∧ |ψ z| < 1 / 4) ∧
      φ₀ < 0 ∧ 0 < φ₁ ∧ (φ₀ = ψ u ∧ φ₁ = ψ v ∨ φ₀ = ψ v ∧ φ₁ = ψ u) ∧
      γ.range ∩ K = (a.toFun '' Ioo v (u + 1) ∪ b.toFun '' Ioo φ₁ (φ₀ + 1)) ∩ K ∧
      ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g := by
  set J := Icc (v₀ - η) (v₀ + η)
  set Z := J ∩ a.toFun ⁻¹' b.range with hZ
  have hfin : Z.Finite := finite_crossings o ht.symm _ _
  obtain ⟨u, hu, humin⟩ := Z.exists_min_image id hfin ⟨p, hp, hpb⟩
  obtain ⟨v, hv, hvmax⟩ := Z.exists_max_image id hfin ⟨q, hq, hqb⟩
  have hu0 : u < v₀ := lt_of_le_of_lt (humin p ⟨hp, hpb⟩) hpv
  have hv0 : v₀ < v := hqv.trans_le (hvmax q ⟨hq, hqb⟩)
  have hv₀J : v₀ ∈ J := ⟨by linarith [hu.1.1], by linarith [hv.1.2]⟩
  have h00 := hψ0 hv₀J
  obtain ⟨φ₀, φ₁, hφ, h0, h1, hbet⟩ : ∃ φ₀ φ₁, (φ₀ = ψ u ∧ φ₁ = ψ v ∨ φ₀ = ψ v ∧ φ₁ = ψ u) ∧
      φ₀ < 0 ∧ 0 < φ₁ ∧ ∀ z ∈ Z, ψ z ∈ Icc φ₀ φ₁ := by
    rcases hψ with h | h
    · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h00 ▸ h hu.1 hv₀J hu0, h00 ▸ h hv₀J hv.1 hv0, fun z hz =>
        ⟨h.monotoneOn hu.1 hz.1 (humin z hz), h.monotoneOn hz.1 hv.1 (hvmax z hz)⟩⟩
    · exact ⟨_, _, .inr ⟨rfl, rfl⟩, h00 ▸ h hv₀J hv.1 hv0, h00 ▸ h hu.1 hv₀J hu0, fun z hz =>
        ⟨h.antitoneOn hz.1 hv.1 (hvmax z hz), h.antitoneOn hu.1 hz.1 (humin z hz)⟩⟩
  have hsu := hsmall u hu.1 hu.2
  have hsv := hsmall v hv.1 hv.2
  have hφs : -(1 / 4) < φ₀ ∧ φ₁ < 1 / 4 := by
    rcases hφ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [(abs_lt.1 hsu.1).1, (abs_lt.1 hsu.1).2, (abs_lt.1 hsv.1).1,
        (abs_lt.1 hsv.1).2]
  have hfree : ∀ t ∈ Ioo φ₁ (φ₀ + 1), b t ∉ a.range := fun t ht ⟨s, hs⟩ => by
    obtain ⟨z, hz, hzb, m, hm⟩ := hcross s t hs
    obtain ⟨h₁, h₂⟩ := hbet z ⟨hz, t, hzb.symm⟩
    exact false_of_pos_of_lt_one (m := m) (by linarith [ht.1]) (by linarith [ht.2])
  have hper : a (u + 1) = a u := a.periodic u
  have hends : a v = b φ₁ ∧ a (u + 1) = b (φ₀ + 1) ∨ a v = b (φ₀ + 1) ∧ a (u + 1) = b φ₁ := by
    rw [hper, show b (φ₀ + 1) = b φ₀ from b.periodic φ₀, ← hsu.2, ← hsv.2]
    rcases hφ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery_inter o hU ha hb ht
    (show v < u + 1 by linarith [hu.1.1, hv.1.2]) (show u + 1 < v + 1 by linarith)
    (show φ₁ < φ₀ + 1 by linarith) (show φ₀ + 1 < φ₁ + 1 by linarith) hends hfree hK
    (hKoff v hv.1 hv.2) (by rw [hper]; exact hKoff u hu.1 hu.2)
  refine ⟨γ, u, v, φ₀, φ₁, hγU, hu.1.1, hu0, hv0, hv.1.2, ?_, h0, h1, hφ, hγK, hγt⟩
  rintro z (rfl | rfl)
  · exact ⟨hu.2, hsu.1⟩
  · exact ⟨hv.2, hsv.1⟩

/-- A curve missing `a` whose crossing `c t₁` with a dual `c` of `a` is joined to `a` by an arc of
`c` free of it and of further curves `g i` gives, slid over `a`, a curve missing `a` which crosses
`c` fewer times, crosses each `g i` as often as the curve and `a` together, and meets those which
miss `a` in the same points. -/
theorem exists_slide (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a c x : SimpleClosedCurve (𝓡 2) F} {ι : Type*} [Finite ι]
    {g : ι → SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hc : c.range ⊆ U)
    (hx : x.range ⊆ U) (h0 : a 0 = c 0) (hac : a.IsTransverse c)
    (h1 : ∀ s t, a s = c t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m)
    (hax : Disjoint a.range x.range) (hag : ∀ i, a.IsTransverse (g i))
    (hxc : x.IsTransverse c) (hxg : ∀ i, x.IsTransverse (g i)) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (hq : c t₁ ∈ x.range) (hfree : ∀ t ∈ Ioo 0 t₁, c t ∉ x.range)
    (hgfree : ∀ i, ∀ t ∈ Icc 0 t₁, c t ∉ (g i).range) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧ Disjoint a.range γ.range ∧
      γ.IsTransverse c ∧ (γ.range ∩ c.range).ncard < (x.range ∩ c.range).ncard ∧
      ∀ i, γ.IsTransverse (g i) ∧
        (γ.range ∩ (g i).range).ncard =
          (x.range ∩ (g i).range).ncard + (a.range ∩ (g i).range).ncard ∧
        (Disjoint a.range (g i).range → γ.range ∩ (g i).range = x.range ∩ (g i).range) := by
  obtain ⟨e, w, hes, hfib, hcore, heU⟩ := exists_isFibredBand o h0 hac (fun s t h => (h1 s t h).1)
    hU hc
  obtain ⟨e', w', δ, hδ, hfib', hcore', heU', hswap⟩ := exists_isFibredBand_swap o hes hfib hcore
    (fun s t h => (h1 t s h.symm).2) hU ha
  set σ := squeezeLine w with hσ
  set σ' := squeezeLine w' with hσ'
  have hσm : StrictMono σ := strictMono_squeezeLine hfib.band.pos
  have hσ'm : StrictMono σ' := strictMono_squeezeLine hfib'.band.pos
  obtain ⟨hE, hEr⟩ := hfib.band.isBand_squeezeLine
  obtain ⟨hA, hAr⟩ := hfib'.band.isBand_squeezeLine
  set E : ℝ × ℝ → F := fun q => e (q.1, σ q.2)
  set A : ℝ × ℝ → F := fun q => e' (q.1, σ' q.2)
  have hE0 : ∀ t, E (t, 0) = c t := fun t => by
    change e (t, σ 0) = c t
    rw [hσ, squeezeLine_zero, hcore]
  have hA0 : ∀ t, A (t, 0) = a t := fun t => by
    change e' (t, σ' 0) = a t
    rw [hσ', squeezeLine_zero, hcore']
  have hEc : hE.parallel 0 = c := SimpleClosedCurve.ext_toFun (funext hE0)
  have hAa : hA.parallel 0 = a := SimpleClosedCurve.ext_toFun (funext hA0)
  have hstrip : ∀ s, |σ s| < w := abs_squeezeLine_lt hfib.band.pos
  have hwlt := hfib.width_lt
  -- the crossing in the coordinates of the band
  obtain ⟨v₀, hv₀⟩ := hq
  obtain ⟨L, η, hη, hη4, hL0, hJ, hmono⟩ := hE.exists_height_window (hEc.symm ▸ hxc.symm)
    ((hE0 t₁).trans hv₀.symm) (half_lt_self ht₁.1)
    (isClosed_iUnion_of_finite fun i => (g i).isCompact_range.isClosed).isOpen_compl
    (show x v₀ ∉ ⋃ i, (g i).range by
      rw [hv₀, mem_iUnion, not_exists]
      exact fun i => hgfree i t₁ ⟨ht₁.1.le, le_rfl⟩)
  set J := Icc (v₀ - η) (v₀ + η)
  set y := fun v => (L v).2
  have hy₀ : y v₀ = 0 := by simp only [y, hL0]
  have hv₀J : v₀ ∈ J := ⟨by linarith, by linarith⟩
  have hlJ : v₀ - η ∈ J := ⟨le_rfl, by linarith⟩
  have hrJ : v₀ + η ∈ J := ⟨by linarith, le_rfl⟩
  have hne : ∀ v ∈ J, v ≠ v₀ → y v ≠ 0 := fun v hv hne h =>
    hne ((hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn) hv hv₀J (h.trans hy₀.symm))
  -- a window about the arc
  set K₀ := x.toFun '' Icc (v₀ + η) (v₀ - η + 1) ∪ ⋃ i, (g i).range
  have hK₀c : IsClosed K₀ :=
    (isCompact_Icc.image x.contMDiff_toFun.continuous).isClosed.union
      (isClosed_iUnion_of_finite fun i => (g i).isCompact_range.isClosed)
  have hrep : ∀ z ∈ x.range, z ∉ K₀ → ∃ v ∈ J, x v = z := fun z ⟨s, hs⟩ hz => by
    obtain ⟨v, hv, hvs⟩ := x.periodic.exists_mem_Ico one_pos s (v₀ - η)
    by_cases h : v ≤ v₀ + η
    · exact ⟨v, ⟨hv.1, h⟩, hvs.symm.trans hs⟩
    · exact absurd (.inl ⟨v, ⟨(not_le.1 h).le, hv.2.le⟩, hvs.symm.trans hs⟩) hz
  have hct₁ : c t₁ ∉ K₀ := by
    rintro (⟨v, hv, hvc⟩ | h)
    · obtain ⟨m, hm⟩ := x.injective_mod v₀ v (hv₀.trans hvc.symm)
      exact false_of_pos_of_lt_one (m := m) (by linarith [hv.1]) (by linarith [hv.2])
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hgfree i t₁ ⟨ht₁.1.le, le_rfl⟩ hi
  obtain ⟨d, hd, hd1, harc⟩ : ∃ d > 0, t₁ + d < 1 ∧ ∀ t ∈ Icc 0 (t₁ + d), c t ∉ K₀ := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      (c.contMDiff_toFun.continuous.continuousAt.eventually (hK₀c.isOpen_compl.mem_nhds hct₁))
    refine ⟨min (ε / 2) ((1 - t₁) / 2), lt_min (by positivity) (by linarith [ht₁.2]),
      by linarith [min_le_right (ε / 2) ((1 - t₁) / 2), ht₁.2], fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · rintro (⟨v, -, hv⟩ | h)
      · exact disjoint_left.1 hax ⟨0, h0⟩ ⟨v, hv⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hgfree i 0 ⟨le_rfl, ht₁.1.le⟩ hi
    rcases lt_or_ge t t₁ with h' | h'
    · rintro (hmem | hmem)
      · exact hfree t ⟨h, h'⟩ (image_subset_range _ _ hmem)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact hgfree i t ⟨h.le, h'.le⟩ hi
    · refine hb ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2, min_le_left (ε / 2) ((1 - t₁) / 2)]
  set δh := min δ w / 2 with hδh
  have hδh0 : 0 < δh := half_pos (lt_min hδ hfib.band.pos)
  have hδhδ : δh < δ := by linarith [min_le_left δ w, hδh]
  have hδhw : δh < w := by linarith [min_le_right δ w, hfib.band.pos, hδh]
  obtain ⟨r, ⟨hrK, hrl, hrr, hrδ⟩, hr⟩ : ∃ r : ℝ,
      ((∀ s, |s| ≤ r → ∀ t ∈ Icc 0 (t₁ + d), E (t, s) ∉ K₀) ∧ r < |y (v₀ - η)| ∧
        r < |y (v₀ + η)| ∧ σ r < δh) ∧ 0 < r := by
    have hK : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (t₁ + d), E (t, s) ∉ K₀ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hcont : ContinuousAt (fun p : ℝ × ℝ => E (p.2, p.1)) (0, t) :=
        (hE.contMDiff.continuous.comp continuous_swap).continuousAt
      exact hcont.eventually (hK₀c.isOpen_compl.mem_nhds
        (show E (t, 0) ∉ K₀ by rw [hE0]; exact harc t ht))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hK
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), r < ε ∧ r < |y (v₀ - η)| ∧ r < |y (v₀ + η)| ∧ σ r < δh :=
      (gt_mem_nhds hε).and ((gt_mem_nhds (abs_pos.2 (hne _ hlJ (by linarith)))).and
        ((gt_mem_nhds (abs_pos.2 (hne _ hrJ (by linarith)))).and
          ((contDiff_squeezeLine w).continuous.continuousAt.eventually
            (gt_mem_nhds (show σ 0 < δh by rw [hσ, squeezeLine_zero]; exact hδh0)))))
    obtain ⟨r, ⟨hrε, h'⟩, hr⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, ⟨fun s hs => hb (by rw [Real.dist_eq, sub_zero]; exact hs.trans_lt hrε), h'⟩, hr⟩
  have hσr : ∀ s, |s| ≤ r → |σ s| < δh := fun s hs => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hs
    refine abs_lt.2 ⟨?_, (hσm.monotone h₂).trans_lt hrδ⟩
    have := hσm.monotone h₁
    rw [hσ, squeezeLine_neg] at this
    linarith [hrδ]
  set W₀ := E '' (Icc 0 (t₁ + d) ×ˢ Icc (-r) r)
  have hW₀K : ∀ z ∈ W₀, z ∉ K₀ := by
    rintro - ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact hrK s (abs_le.2 hs) t ht
  -- away from the crossing the first curve misses the window and its dual
  have haW : ∀ u ∈ Icc δh (1 - δh), a u ∉ W₀ ∪ c.range := fun u hu => by
    rintro (⟨⟨t, s⟩, ⟨-, hs⟩, hts⟩ | ⟨t, ht⟩)
    · exact hfib.apply_ne (hσr s (abs_le.2 hs)) hδhw.le hu hts
    · obtain ⟨m, hm⟩ := (h1 u t ht.symm).1
      exact false_of_pos_of_lt_one (m := m) (by linarith [hu.1]) (by linarith [hu.2])
  -- the height of the parallel of the first curve
  obtain ⟨s₁, ⟨hs₁b, hs₁2⟩, hs₁⟩ : ∃ s₁ : ℝ, ((∀ s, 0 < s → s ≤ 2 * s₁ →
      (∀ u ∈ Icc δh (1 - δh), e' (u, σ' s) ∉ W₀ ∪ c.range) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, e' (u, σ' s) ∉ x.range) ∧
      ((hA.parallel s).IsTransverse c ∧ ∀ i, (hA.parallel s).IsTransverse (g i) ∧
        ((hA.parallel s).range ∩ (g i).range).ncard = (a.range ∩ (g i).range).ncard) ∧ σ' s < δh ∧
          σ' s < t₁ / 2) ∧ σ' s₁ < t₁ / 2) ∧ 0 < s₁ := by
    have hcl : IsClosed (W₀ ∪ c.range) :=
      ((isCompact_Icc.prod isCompact_Icc).image hE.contMDiff.continuous).isClosed.union
        c.isCompact_range.isClosed
    have hcont : ∀ u, ContinuousAt (fun p : ℝ × ℝ => A (p.2, p.1)) (0, u) := fun u =>
      (hA.contMDiff.continuous.comp continuous_swap).continuousAt
    have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc δh (1 - δh), e' (u, σ' s) ∉ W₀ ∪ c.range :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
        (hcont u).eventually (hcl.isOpen_compl.mem_nhds
          (show A (u, 0) ∉ W₀ ∪ c.range by rw [hA0]; exact haW u hu))
    have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, e' (u, σ' s) ∉ x.range :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
        (hcont u).eventually (x.isCompact_range.isClosed.isOpen_compl.mem_nhds
          (show A (u, 0) ∉ x.range by rw [hA0]; exact disjoint_left.1 hax ⟨u, rfl⟩))
    have h₃ := ((hA.eventually_ncard_eq o (g := c) (hAa.symm ▸ hac)).mono fun s hs => hs.1).and
      (eventually_all.2 fun i => hA.eventually_ncard_eq o (g := g i) (hAa.symm ▸ hag i))
    rw [hAa] at h₃
    have hlim : ∀ b, 0 < b → ∀ᶠ s in 𝓝 (0 : ℝ), σ' s < b := fun b hb =>
      (contDiff_squeezeLine w').continuous.continuousAt.eventually
        (gt_mem_nhds (show σ' 0 < b by rw [hσ', squeezeLine_zero]; exact hb))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      (h₁.and (h₂.and (h₃.and ((hlim δh hδh0).and (hlim (t₁ / 2) (by linarith [ht₁.1]))))))
    refine ⟨ε / 4, ⟨fun s hs0 hs => hb ?_, (hb ?_).2.2.2.2⟩, by positivity⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  set ρ := σ' s₁
  have hρ0 : 0 < ρ := by
    have := hσ'm hs₁
    rwa [hσ', squeezeLine_zero] at this
  -- the push
  obtain ⟨h, f, hh, hfc, hhE, hf0, hffix, hhfix, hheight⟩ := hE.exists_push (lt_min hd hρ0)
    (min_le_right d ρ) (show ρ ≤ t₁ by linarith [hs₁2, ht₁.1])
    (by linarith [min_le_left d ρ]) (by linarith [min_le_left d ρ, min_le_right d ρ]) hr
  have hfixW : ∀ z ∉ W₀, h z = z := fun z hz => hhfix z fun hmem => hz (image_mono (prod_mono
    (Icc_subset_Icc le_rfl (by linarith [min_le_left d ρ])) subset_rfl) hmem)
  have hT : IsTwistGenerated (𝓡 2) h := .of_isotopy hh.isCompactlyIsotopicToId
  have hhW : h '' W₀ = W₀ := image_eq_of_eqOn_compl hT.bijective fun z hz => hfixW z hz
  have hha : ∀ z ∈ a.range, h z = z := fun z ⟨u, hu⟩ => by
    by_cases hz : z ∈ W₀
    · obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ := hz
      obtain ⟨u', hu', hu'u⟩ := a.periodic.exists_mem_Ico one_pos u (-δh)
      have huI : u' < δh := not_le.1 fun h' => haW u' ⟨h', by linarith [hu'.2]⟩
        (.inl ⟨(t, s), ⟨ht, hs⟩, by rw [← hu'u, hu]; exact hts⟩)
      have hmem : |u'| < w := abs_lt.2 ⟨by linarith [hu'.1], by linarith⟩
      obtain ⟨-, m, hm⟩ := hfib.band.injective_mod ((0, u') : ℝ × ℝ) hmem (t, σ s) (hstrip s)
        (by rw [hfib.fibre u' hmem, ← hu'u, hu]; exact hts.symm)
      have hm0 : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [← hts, hhE]
      congr 2
      refine hffix _ _ (.inr ⟨⟨ht.1, by linarith [ht.2]⟩, fun h' => ?_⟩)
      simp only [hm0, Int.cast_zero, add_zero] at hm
      linarith [h'.1, min_le_right d ρ]
    · exact hfixW z hz
  have hhg : ∀ i, ∀ z ∈ (g i).range, h z = z := fun i z hz =>
    hfixW z fun h => hW₀K z h (.inr (mem_iUnion.2 ⟨i, hz⟩))
  have hhc : ∀ z, h z ∈ c.range → z ∈ c.range := fun z hz => by
    rw [← hEc, hE.mem_range_parallel_iff] at hz ⊢
    have hzE := (hheight z).1.1 hz.1
    exact ⟨hzE, ((hheight z).2 hzE).symm.trans hz.2⟩
  obtain ⟨x', hx', -⟩ := x.exists_map hT
  have hx'v : ∀ v, x' v = h (x v) := congrFun hx'
  have hx'U : x'.range ⊆ U := by
    rw [SimpleClosedCurve.range, hx', range_comp, ← image_eq_of_eqOn_compl hT.bijective (U := U)
      fun z hz => hh.apply_of_notMem fun h' => hz (hEr.trans_subset heU h')]
    exact image_mono hx
  have hx'c : x'.IsTransverse c :=
    (hEc ▸ hE.isTransverse_parallel_map hheight hx' (hEc.symm ▸ hxc.symm)).symm
  have hx'g : ∀ i, x'.IsTransverse (g i) := fun i =>
    (hxg i).map hT hx' (funext fun t => (hhg i _ ⟨t, rfl⟩).symm)
  have hx'a : Disjoint a.range x'.range := disjoint_left.2 fun z hz ⟨v, hv⟩ => by
    rw [← hv, hx'v] at hz
    exact disjoint_left.1 hax (hT.bijective.1 (hha _ hz) ▸ hz) ⟨v, rfl⟩
  -- the parallel
  obtain ⟨s₀, hs₀I, -, hs₀x⟩ := hA.exists_isTransverse_parallel (fun _ : Unit => x')
    (show s₁ < 2 * s₁ by linarith) finite_empty
  obtain ⟨hlong, hbx, ⟨hbc, hbg⟩, hτδ, hτt⟩ := hs₁b s₀ (hs₁.trans hs₀I.1) hs₀I.2.le
  set τ := σ' s₀
  set b := hA.parallel s₀
  have hρτ : ρ < τ := hσ'm hs₀I.1
  have hbsq : ∀ u, |u| < δ → b u = e (τ, u) := fun u hu =>
    hswap u τ hu (by rw [abs_of_pos (hρ0.trans hρτ)]; linarith)
  have hbU : b.range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, s₀), rfl⟩ : b.range ⊆ range A).trans (hAr.trans_subset heU')
  have hba : Disjoint a.range b.range := hAa ▸ hA.disjoint_parallel (hs₁.trans hs₀I.1).ne
  have hbx' : Disjoint b.range x.range := disjoint_left.2 fun z ⟨u, hu⟩ => by
    obtain ⟨u', hu', he⟩ := b.periodic.exists_mem_Ico₀ one_pos u
    rw [← hu, he]
    exact hbx u' (Ico_subset_Icc_self hu')
  have hbchit : ∀ t, b t ∈ c.range → ∃ m : ℤ, t = m := fun t ⟨k, hk⟩ => by
    obtain ⟨t', ht', htt⟩ := b.periodic.exists_mem_Ico one_pos t (-δh)
    have ht'δ : t' < δh := not_le.1 fun h' =>
      hlong t' ⟨h', by linarith [ht'.2]⟩ (.inr ⟨k, hk.trans htt⟩)
    rw [htt, hbsq t' (abs_lt.2 ⟨by linarith [ht'.1], by linarith⟩), ← hcore] at hk
    obtain ⟨h₀, -⟩ := hfib.band.injective_mod _ (mk_zero_mem_strip hfib.band.pos k) (τ, t')
      (show |t'| < w from abs_lt.2 ⟨by linarith [ht'.1], by linarith⟩) hk
    obtain ⟨m, hm⟩ : ∃ m : ℤ, t = t' + m := b.injective_mod t' t htt.symm
    exact ⟨m, by rw [hm, show t' = 0 from h₀.symm, zero_add]⟩
  -- the crossings of the pushed curve with the parallel
  have hwin : ∀ v, x' v ∈ b.range → ∃ v' ∈ J, x v' = x v ∧ |y v'| ≤ r ∧ x' v ∈ W₀ := by
    intro v hv
    have hxW : x v ∈ W₀ := by_contra fun hn => by
      rw [hx'v, hfixW _ hn] at hv
      exact disjoint_left.1 hbx' hv ⟨v, rfl⟩
    obtain ⟨v', hv', hvv⟩ := hrep (x v) ⟨v, rfl⟩ (hW₀K _ hxW)
    have hbW : x' v ∈ W₀ := hx'v v ▸ hhW ▸ mem_image_of_mem h hxW
    refine ⟨v', hv', hvv, ?_, hbW⟩
    obtain ⟨⟨t', s'⟩, ⟨-, hs'⟩, hts'⟩ := hxW
    rw [← hvv, ← (hJ v' hv').2.1] at hts'
    rw [show y v' = s' from (hE.injective_mod _ _ hts').1.symm]
    exact abs_le.2 hs'
  have hcross : ∀ v u, x' v = b u → ∃ v' ∈ J, x' v' = b u ∧ ∃ m : ℤ, u = σ (y v') + m := by
    intro v u huv
    obtain ⟨v', hv', hvv, -, hW⟩ := hwin v ⟨u, huv.symm⟩
    have huv' : x' v' = b u := by rw [hx'v, hvv, ← hx'v, huv]
    refine ⟨v', hv', huv', ?_⟩
    obtain ⟨u', hu', huu⟩ := b.periodic.exists_mem_Ico one_pos u (-δh)
    have hu'δ : u' < δh := not_le.1 fun h' =>
      hlong u' ⟨h', by linarith [hu'.2]⟩ (.inl (show b u' ∈ W₀ by rw [← huu, ← huv]; exact hW))
    have hu'δ' : |u'| < δ ∧ |u'| < w := by
      constructor <;> rw [abs_lt] <;> constructor <;> linarith [hu'.1]
    have hpt : e (f (L v'), σ (y v')) = e (τ, u') := by
      rw [← hbsq u' hu'δ'.1, ← huu, ← huv', hx'v, ← (hJ v' hv').2.1, hhE]
    have hu'σ : σ (y v') = u' := (hfib.band.injective_mod _ (hstrip _) _ hu'δ'.2 hpt).1
    obtain ⟨m, hm⟩ : ∃ m : ℤ, u = u' + m := b.injective_mod u' u huu.symm
    exact ⟨m, by rw [hu'σ, hm]⟩
  have hsmall : ∀ z ∈ J, x' z ∈ b.range →
      |σ (y z)| < δh ∧ b (σ (y z)) = x' z := by
    intro z hz hzb
    obtain ⟨z', hz', hzz, hr', -⟩ := hwin z hzb
    obtain ⟨k, hk⟩ := x.injective_mod z z' hzz.symm
    obtain rfl : z' = z := by
      have hk0 : k = 0 := int_eq_zero_of_abs_lt (abs_lt.2
        ⟨by linarith [hz'.1, hz.2], by linarith [hz'.2, hz.1]⟩)
      rw [hk, hk0, Int.cast_zero, add_zero]
    refine ⟨hσr _ hr', ?_⟩
    obtain ⟨t, ht⟩ := hzb
    obtain ⟨z'', hz'', hzz'', m, hm⟩ := hcross z' t ht.symm
    obtain ⟨k, hk⟩ := x'.injective_mod z' z'' (ht.symm.trans hzz''.symm)
    obtain rfl : z'' = z' := by
      have hk0 : k = 0 := int_eq_zero_of_abs_lt (abs_lt.2
        ⟨by linarith [hz''.1, hz'.2], by linarith [hz''.2, hz'.1]⟩)
      rw [hk, hk0, Int.cast_zero, add_zero]
    rw [← ht, hm]
    exact (by simpa using (b.periodic.int_mul m (σ (y z''))).symm)
  have hend : ∀ v ∈ J, r ≤ |y v| → τ < f (L v) := fun v hv hle => by
    rw [show f (L v) = (L v).1 from hffix (L v).1 (L v).2 (.inl hle)]
    exact hτt.trans (hJ v hv).2.2.1
  have hzero : ∀ v ∈ J, f (L v) = τ → x' v ∈ b.range := fun v hv hv' => by
    have hyr : |y v| < r := not_le.1 fun hle => (hend v hv hle).ne' hv'
    refine ⟨σ (y v), ?_⟩
    rw [hbsq _ ((hσr _ hyr.le).trans hδhδ), hx'v, ← (hJ v hv).2.1, hhE, hv']
  have hF₀ : f (L v₀) < τ := by rw [hL0, hf0]; exact hρτ
  have hFc : ContinuousOn (fun v => f (L v)) J := fun v hv =>
    (hfc.continuousAt.comp (hJ v hv).1).continuousWithinAt
  obtain ⟨p, hp, hpτ⟩ := intermediate_value_Icc' (show v₀ - η ≤ v₀ by linarith)
    (hFc.mono (Icc_subset_Icc le_rfl (by linarith)))
    ⟨hF₀.le, (hend _ hlJ hrl.le).le⟩
  obtain ⟨q, hq, hqτ⟩ := intermediate_value_Icc (show v₀ ≤ v₀ + η by linarith)
    (hFc.mono (Icc_subset_Icc (by linarith) le_rfl))
    ⟨hF₀.le, (hend _ hrJ hrr.le).le⟩
  have hv₀b : x' v₀ ∉ b.range := fun hmem => by
    obtain ⟨hsm, hb0⟩ := hsmall v₀ hv₀J hmem
    rw [hy₀, show σ 0 = 0 by rw [hσ, squeezeLine_zero],
      hbsq 0 (by simpa using hδ), hx'v, ← (hJ v₀ hv₀J).2.1, hL0, hhE, hf0] at hb0
    change e (τ, 0) = e (ρ, σ 0) at hb0
    rw [hσ, squeezeLine_zero] at hb0
    obtain ⟨-, m, hm⟩ := hfib.band.injective_mod _ (mk_zero_mem_strip hfib.band.pos τ) _
      (mk_zero_mem_strip hfib.band.pos ρ) hb0
    have hm0 : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2
      ⟨by linarith [ht₁.2], by linarith⟩)
    simp only [hm0, Int.cast_zero, add_zero] at hm
    linarith
  have hKoff : ∀ z ∈ J, x' z ∈ b.range → x' z ∉ a.range ∪ c.range ∪ ⋃ i, (g i).range := by
    intro z hz hzb
    obtain ⟨hsm, hzψ⟩ := hsmall z hz hzb
    rintro ((hza | hzc) | hzg)
    · exact disjoint_left.1 hba hza hzb
    · obtain ⟨m, hm⟩ := hbchit _ (hzψ.symm ▸ hzc)
      have hm0 : m = 0 := int_eq_zero_of_abs_lt (by rw [← hm]; linarith)
      rw [hm0, Int.cast_zero] at hm
      have hy0 : y z = 0 := hσm.injective (by rw [hm, hσ, squeezeLine_zero])
      exact hv₀b ((by_contra fun hne' => hne z hz hne' hy0 : z = v₀) ▸ hzb)
    · obtain ⟨-, -, -, -, hW⟩ := hwin z hzb
      exact hW₀K _ hW (.inr hzg)
  obtain ⟨γ, u, v, φ₀, φ₁, hγU, hu, hu0, hv0, hv, hends, hφ₀, hφ₁, hφ, hγK, hγt⟩ :=
    exists_surgery_outer o hU hx'U hbU (hs₀x ()).symm hη4 (ψ := fun z => σ (y z))
      (hmono.imp (fun h => fun s hs t ht hst => hσm (h hs ht hst))
        fun h => fun s hs t ht hst => hσm (h hs ht hst))
      (fun _ => by rw [hy₀, hσ, squeezeLine_zero]) hcross
      (fun z hz hzb => ⟨by linarith [(hsmall z hz hzb).1], (hsmall z hz hzb).2⟩)
      ⟨hp.1, by linarith [hp.2]⟩ (hp.2.lt_of_ne fun h' => hF₀.ne (h' ▸ hpτ))
      (hzero p ⟨hp.1, by linarith [hp.2]⟩ hpτ)
      ⟨by linarith [hq.1], hq.2⟩ (hq.1.lt_of_ne' fun h' => hF₀.ne (h' ▸ hqτ))
      (hzero q ⟨by linarith [hq.1], hq.2⟩ hqτ)
      (K := a.range ∪ c.range ∪ ⋃ i, (g i).range)
      ((a.isCompact_range.isClosed.union c.isCompact_range.isClosed).union
        (isClosed_iUnion_of_finite fun i => (g i).isCompact_range.isClosed)) hKoff
  have hres : ∀ z, z ∈ a.range ∪ c.range ∪ ⋃ i, (g i).range → z ∈ γ.range →
      (∃ t ∈ Ioo v (u + 1), x' t = z) ∨ ∃ t ∈ Ioo φ₁ (φ₀ + 1), b t = z := fun z hz hzγ => by
    rcases (hγK.subset ⟨hzγ, hz⟩).1 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl ⟨t, ht, rfl⟩
    · exact .inr ⟨t, ht, rfl⟩
  have hgK : ∀ i, (g i).range ⊆ a.range ∪ c.range ∪ ⋃ i, (g i).range := fun i =>
    (subset_iUnion (fun i => (g i).range) i).trans subset_union_right
  have hoff : ∀ i, ∀ s ∈ J, x s ∉ (g i).range := fun i s hs h =>
    (hJ s hs).2.2.2 (mem_iUnion.2 ⟨i, h⟩)
  -- the short arc of the parallel stays in the window
  have hshort : ∀ i t, φ₀ ≤ t → t ≤ φ₁ → b t ∉ (g i).range := fun i t ht₀ ht₁' hmem => by
    have hbd : ∀ z, z = u ∨ z = v → σ (-r) ≤ σ (y z) ∧ σ (y z) ≤ σ r := fun z hz => by
      have hzJ : z ∈ J := by rcases hz with rfl | rfl <;> constructor <;> linarith
      obtain ⟨z', hz', hzz, hr', -⟩ := hwin z (hends z hz).1
      obtain ⟨k, hk⟩ := x.injective_mod z z' hzz.symm
      have hk0 : k = 0 := int_eq_zero_of_abs_lt (abs_lt.2
        ⟨by linarith [hz'.1, hzJ.2], by linarith [hz'.2, hzJ.1]⟩)
      rw [hk0, Int.cast_zero, add_zero] at hk
      obtain ⟨h₁, h₂⟩ := abs_le.1 (hk ▸ hr')
      exact ⟨hσm.monotone h₁, hσm.monotone h₂⟩
    have htr : σ (-r) ≤ t ∧ t ≤ σ r := by
      rcases hφ with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> constructor <;>
        linarith [hbd u (.inl rfl), hbd v (.inr rfl)]
    have hσr' := abs_lt.1 (hσr r (abs_of_pos hr).le)
    rw [hσ, squeezeLine_neg, ← hσ] at htr
    have htw : |t| < w := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨z, hz⟩ : ∃ z, σ z = t := ⟨_, squeezeLine_tan hfib.band.pos htw⟩
    have hzr : |z| ≤ r := abs_le.2
      ⟨hσm.le_iff_le.1 (by rw [hz, hσ, squeezeLine_neg, ← hσ]; exact htr.1),
        hσm.le_iff_le.1 (hz ▸ htr.2)⟩
    rw [hbsq t (abs_lt.2 ⟨by linarith, by linarith⟩), ← hz] at hmem
    exact hW₀K _ ⟨(τ, z), ⟨⟨by linarith, by linarith [ht₁.1]⟩, abs_le.1 hzr⟩, rfl⟩
      (.inr (mem_iUnion.2 ⟨i, hmem⟩))
  have hsplit : ∀ i, γ.range ∩ (g i).range =
      x.range ∩ (g i).range ∪ b.range ∩ (g i).range := fun i => by
    ext z
    constructor
    · rintro ⟨hzγ, hzg⟩
      rcases hres z (hgK i hzg) hzγ with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
      · rw [hx'v] at hzg ⊢
        exact .inl ⟨⟨t, hT.bijective.1 (hhg i _ hzg).symm⟩, hzg⟩
      · exact .inr ⟨⟨t, rfl⟩, hzg⟩
    · rintro (⟨⟨t, rfl⟩, hzg⟩ | ⟨⟨t, rfl⟩, hzg⟩)
      · obtain ⟨t', ht', htt⟩ := x.periodic.exists_mem_Ico one_pos t v
        rw [htt] at hzg ⊢
        have ht'u : t' < u + 1 := not_le.1 fun hle => hoff i (t' - 1)
          ⟨by linarith, by linarith [ht'.2]⟩ (by rwa [x.periodic.sub_eq])
        have ht'v : v < t' := lt_of_le_of_ne ht'.1 fun h' =>
          hoff i v ⟨by linarith, hv⟩ (h' ▸ hzg)
        refine ⟨(hγK.superset ⟨.inl ⟨t', ⟨ht'v, ht'u⟩, ?_⟩, hgK i hzg⟩).1, hzg⟩
        rw [hx'v, hhg i _ hzg]
      · obtain ⟨t', ht', htt⟩ := b.periodic.exists_mem_Ico one_pos t φ₀
        rw [htt] at hzg ⊢
        have hlt : φ₁ < t' := not_le.1 fun hle => hshort i t' ht'.1 hle hzg
        exact ⟨(hγK.superset ⟨.inr ⟨t', ⟨hlt, ht'.2⟩, rfl⟩, hgK i hzg⟩).1, hzg⟩
  refine ⟨γ, hγU, disjoint_left.2 fun z hza hzγ => ?_,
    hγt c (subset_union_right.trans subset_union_left) hx'c hbc, ?_, fun i =>
      ⟨hγt (g i) (hgK i) (hx'g i) (hbg i).1, ?_, fun hd => ?_⟩⟩
  · rcases hres z (.inl (.inl hza)) hzγ with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
    · exact disjoint_left.1 hx'a hza ⟨t, rfl⟩
    · exact disjoint_left.1 hba hza ⟨t, rfl⟩
  · have hfin := finite_inter_range o hxc
    have hsub : γ.range ∩ c.range ⊆ h '' ((x.range ∩ c.range) \ {c t₁}) := by
      rintro z ⟨hzγ, hzc⟩
      rcases hres z (.inl (.inr hzc)) hzγ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [hx'v] at hzc ⊢
        refine ⟨x t, ⟨⟨⟨t, rfl⟩, hhc _ hzc⟩, fun h' => ?_⟩, rfl⟩
        obtain ⟨m, hm⟩ := x.injective_mod v₀ t (hv₀.trans h'.symm)
        exact false_of_pos_of_lt_one (m := m) (by linarith [ht.1]) (by linarith [ht.2])
      · obtain ⟨m, hm⟩ := hbchit t hzc
        exact (false_of_pos_of_lt_one (m := m) (by linarith [ht.1]) (by linarith [ht.2])).elim
    refine ((ncard_le_ncard hsub ((hfin.subset sdiff_subset).image h)).trans
      (ncard_image_le (hfin.subset sdiff_subset))).trans_lt ?_
    exact ncard_sdiff_singleton_lt_of_mem ⟨⟨v₀, hv₀⟩, ⟨t₁, rfl⟩⟩ hfin
  · rw [hsplit, ncard_union_eq (hbx'.symm.mono inter_subset_left inter_subset_left)
      (finite_inter_range o (hxg i)) (finite_inter_range o (hbg i).1), (hbg i).2]
  · have hb0 : b.range ∩ (g i).range = ∅ := (ncard_eq_zero (finite_inter_range o (hbg i).1)).1
      (by rw [(hbg i).2, hd.inter_eq, ncard_empty])
    rw [hsplit, hb0, union_empty]

end Canon
