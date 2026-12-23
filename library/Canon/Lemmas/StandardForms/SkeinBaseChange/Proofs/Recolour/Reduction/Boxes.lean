/-
Small boxes at the middles of the ribbons of loose data.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Profiles

/-!
# Boxes at the middles of ribbons

Loose data have disjoint boxes at the points of parameter `1 / 2` of their ribbons. The axis of
a box runs along its ribbon at constant speed, in a prescribed sense, with the first coordinate
direction along the framing, and the box meets nothing else of the data.

## Main definitions

* `StandardForms.SkeinBaseChange.MiddleBoxes`: such boxes.

## Main results

* `StandardForms.SkeinBaseChange.exists_middleBoxes`: they exist.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- **Coordinates round a point of a framed curve.** -/
theorem exists_frameChart {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    {s₀ σ : ℝ} (hσ : σ ≠ 0) (h : LinearIndependent ℝ ![deriv γ s₀, ν s₀]) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∃ e : Set (ℝ × ℝ × ℝ), ContDiff ℝ ∞ Φ ∧ e ∈ 𝓝 0 ∧
      InjOn Φ e ∧ (∀ p ∈ e, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
        (fderiv ℝ Φ p (0, 0, 1))) ∧
      (∀ u, Φ (0, 0, u) = γ (s₀ + σ * u)) ∧
      ∀ u, fderiv ℝ Φ (0, 0, u) (1, 0, 0) = ν (s₀ + σ * u) := by
  obtain ⟨b, hb⟩ : ∃ b, 0 < det3 (ν s₀) b (σ • deriv γ s₀) := by
    have hi : LinearIndependent ℝ ![σ • deriv γ s₀, ν s₀] := by
      refine LinearIndependent.pair_iff.2 fun a c hac => ?_
      obtain ⟨ha, hc⟩ := LinearIndependent.pair_iff.1 h (a * σ) c (by rw [← hac, smul_smul])
      exact ⟨(mul_eq_zero.1 ha).resolve_right hσ, hc⟩
    refine ⟨cross3 (σ • deriv γ s₀) (ν s₀), lt_of_lt_of_eq (det3_cross3_pos hi) ?_⟩
    simp only [det3]
    ring
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => γ (s₀ + σ * p.2.2) + p.1 • ν (s₀ + σ * p.2.2) + p.2.1 • b with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := by
    rw [hΦ]
    fun_prop
  have hΦd : Differentiable ℝ Φ := hΦc.differentiable (by simp)
  have haxis : ∀ u, Φ (0, 0, u) = γ (s₀ + σ * u) := fun u => by simp [hΦ]
  have hline : ∀ (u : ℝ) (v w : ℝ × ℝ × ℝ),
      HasDerivAt (fun t : ℝ => Φ ((0, 0, u) + t • v)) w 0 → fderiv ℝ Φ (0, 0, u) v = w :=
    fun u v w hw => by
      have h1 : HasDerivAt (fun t : ℝ => ((0 : ℝ), (0 : ℝ), u) + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((0 : ℝ), (0 : ℝ), u)
      have h2 := (hΦd (((0 : ℝ), (0 : ℝ), u) + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h1
      rw [zero_smul, add_zero] at h2
      exact h2.unique hw
  have hν1 : ∀ u, fderiv ℝ Φ (0, 0, u) (1, 0, 0) = ν (s₀ + σ * u) := fun u => hline _ _ _ (by
    simpa [hΦ] using ((hasDerivAt_id (0 : ℝ)).smul_const (ν (s₀ + σ * u))).const_add
      (γ (s₀ + σ * u)))
  have hb2 : fderiv ℝ Φ (0, 0, 0) (0, 1, 0) = b := hline _ _ _ (by
    simpa [hΦ] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (γ s₀))
  have hv3 : fderiv ℝ Φ (0, 0, 0) (0, 0, 1) = σ • deriv γ s₀ := hline _ _ _ (by
    have ha : HasDerivAt (fun t : ℝ => s₀ + σ * t) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s₀
    have hg := (hγ.differentiable (by simp) (s₀ + σ * 0)).hasDerivAt.scomp (0 : ℝ) ha
    simpa [hΦ, Function.comp_def] using hg)
  have hdet : 0 < det3 (fderiv ℝ Φ 0 (1, 0, 0)) (fderiv ℝ Φ 0 (0, 1, 0))
      (fderiv ℝ Φ 0 (0, 0, 1)) := by
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, hν1, hb2, hv3]
    simpa using hb
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (LinearEquiv.ofBijective
    (fderiv ℝ Φ 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (bijective_fderiv_of_det3_pos hdet)).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt Φ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) 0 :=
    hΦc.contDiffAt.hasStrictFDerivAt' (hΦd 0).hasFDerivAt (by simp)
  have hv : ∀ v, Continuous fun p => fderiv ℝ Φ p v := fun v =>
    (hΦc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < det3 (fderiv ℝ Φ p (1, 0, 0))
      (fderiv ℝ Φ p (0, 1, 0)) (fderiv ℝ Φ p (0, 0, 1)) := by
    have := hv (1, 0, 0)
    have := hv (0, 1, 0)
    have := hv (0, 0, 1)
    exact continuousAt_const.eventually_lt (by unfold det3; fun_prop) hdet
  refine ⟨Φ, (hstrict.toOpenPartialHomeomorph Φ).source ∩ {p | 0 < det3 (fderiv ℝ Φ p (1, 0, 0))
      (fderiv ℝ Φ p (0, 1, 0)) (fderiv ℝ Φ p (0, 0, 1))}, hΦc, inter_mem
    ((hstrict.toOpenPartialHomeomorph Φ).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source) hdev, ?_, fun p hp => hp.2, haxis, hν1⟩
  intro p hp q hq hpq
  refine (hstrict.toOpenPartialHomeomorph Φ).injOn hp.1 hq.1 ?_
  rwa [hstrict.toOpenPartialHomeomorph_coe]

/-- The parameter of a ribbon at a height of a box of size `η` at its middle, run through
forwards when `σ` is true. -/
def middleParam (η : ℝ) (σ : Bool) (t : ℝ) : ℝ :=
  1 / 2 + outward σ * (η * (t - 1 / 2))

/-- The map of space with `g` in each coordinate. -/
def coordMap (g : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g p.1, g p.2.1, g p.2.2)

/-- The differential of a coordinatewise map. -/
theorem hasFDerivAt_coordMap {g : ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ × ℝ) :
    ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (coordMap g) A p ∧
      ∀ v, A v = (deriv g p.1 * v.1, deriv g p.2.1 * v.2.1, deriv g p.2.2 * v.2.2) :=
  ⟨_, ((hg p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
    (((hg p.2.1).hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.1) p
      (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
    ((hg p.2.2).hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.2) p
      (hasFDerivAt_snd.comp p hasFDerivAt_snd))), fun v => by simp⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Boxes at the middles of the ribbons** of the data `S` in the set `N`: the axis of the box
of the ribbon `r` is the ribbon near its parameter `1 / 2`, run through forwards when `sgn r`. -/
structure MiddleBoxes (S : Shape C) (sgn : Fin S.graph.ribbons → Bool)
    (N : Set (ℝ × ℝ × ℝ)) where
  /-- The boxes. -/
  box : Fin S.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The length of parameters of a ribbon in its box. -/
  size : ℝ
  size_pos : 0 < size
  size_le : size ≤ 1 / 8
  isBoxes : IsBoxes box
  range_box : ∀ r, range (box r) ⊆ N
  box_axis : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 2,
    box r (1 / 2, 1 / 2, t) = S.strand r (middleParam size (sgn r) t)
  box_framing : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 2, fderiv ℝ (box r) (1 / 2, 1 / 2, t) (1, 0, 0) =
    size • S.framing r (middleParam size (sgn r) t)
  eq_of_mem : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, S.strand r' s ∈ box r '' Icc 0 1 →
    r' = r ∧ |s - 1 / 2| ≤ size / 2
  plaque_notMem : ∀ r c, ∀ q ∈ unitSquare, S.plaque c q ∉ box r '' Icc 0 1

/-- The velocity of the axis of a box. -/
theorem MiddleBoxes.box_velocity {S : Shape C} {sgn : Fin S.graph.ribbons → Bool}
    {N : Set (ℝ × ℝ × ℝ)} (B : MiddleBoxes S sgn N) {r : Fin S.graph.ribbons}
    (hS : Differentiable ℝ (S.strand r)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    fderiv ℝ (B.box r) (1 / 2, 1 / 2, t) (0, 0, 1) =
      (outward (sgn r) * B.size) • deriv (S.strand r) (middleParam B.size (sgn r) t) := by
  have h1 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
  have h2 := ((B.isBoxes.differentiable r) _).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (middleParam B.size (sgn r)) (outward (sgn r) * B.size) t := by
    unfold middleParam
    exact (((((hasDerivAt_id t).sub_const (1 / 2)).const_mul B.size).const_mul
      (outward (sgn r))).const_add (1 / 2)).congr_deriv (by ring)
  refine h2.unique (((hS _).hasDerivAt.scomp t h3).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact B.box_axis r u hu

/-- **Boxes at the middles exist.** -/
theorem exists_middleBoxes {S : Shape C} (hS : S.IsLoose) (sgn : Fin S.graph.ribbons → Bool)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hSN : shapePoints S ⊆ N) :
    Nonempty (MiddleBoxes S sgn N) := by
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  choose Φ e hΦ he hinj hdet haxis hframe using fun r => exists_frameChart
    (hS.strand_contDiff r) (hS.framing_contDiff r)
    (σ := outward (sgn r)) (by cases sgn r <;> simp [outward])
    (hS.framing_independent r (1 / 2) hh)
  set P : Fin S.graph.ribbons → ℝ × ℝ × ℝ := fun r => S.strand r (1 / 2) with hP
  have hPinj : ∀ r r', r ≠ r' → 0 < dist (P r) (P r') := fun r r' hne =>
    dist_pos.2 fun h => hne (hS.strand_injective r r' _ hh _ hh h).1
  have hΦ0 : ∀ r, Φ r 0 = P r := fun r => by
    have h := haxis r 0
    rw [mul_zero, add_zero] at h
    exact h
  have hsq : ∀ r c, ∀ q ∈ unitSquare, P r ≠ S.plaque c q := by
    intro r c q hq h
    obtain ⟨e', top, -, hl, -⟩ := hS.strand_plaque r c (1 / 2) hh q hq h
    cases e' <;> simp [level] at hl
  have hev : ∀ r, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), p ∈ e r ∧ Φ r p ∈ N ∧
      (∀ r', r ≠ r' → dist (Φ r p) (P r) < dist (P r) (P r') / 2) ∧
      (∀ r', r' ≠ r → ∀ s ∈ Icc (0 : ℝ) 1, Φ r p ≠ S.strand r' s) ∧
      ∀ c, ∀ q ∈ unitSquare, Φ r p ≠ S.plaque c q := by
    intro r
    have hc : ContinuousAt (Φ r) 0 := (hΦ r).continuous.continuousAt
    refine (Filter.Eventually.and (he r) ?_)
    refine ((hc.eventually_mem (hN.mem_nhds (hΦ0 r ▸ hSN (strand_mem_shapePoints r hh))))).and
      ((eventually_all.2 fun r' => ?_).and ((eventually_all.2 fun r' => ?_).and
        (eventually_all.2 fun c => ?_)))
    · by_cases hne : r = r'
      · exact Eventually.of_forall fun _ h => absurd hne h
      · have h2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), dist (Φ r p) (P r) < dist (P r) (P r') / 2 := by
          have := (hc.eventually_mem (ball_mem_nhds (Φ r 0) (half_pos (hPinj r r' hne))))
          filter_upwards [this] with p hp
          rwa [mem_ball, hΦ0] at hp
        exact h2.mono fun p hp _ => hp
    · by_cases hne : r' = r
      · exact Eventually.of_forall fun _ h => absurd hne h
      · have hcl : IsClosed (S.strand r' '' Icc 0 1) :=
          (isCompact_Icc.image (hS.strand_contDiff r').continuous).isClosed
        refine (hc.eventually_mem (hcl.isOpen_compl.mem_nhds ?_)).mono fun p hp _ s hs h =>
          hp ⟨s, hs, h.symm⟩
        rintro ⟨s, hs, h⟩
        exact hne (hS.strand_injective r' r _ hs _ hh (h.trans (hΦ0 r))).1
    · have hcl : IsClosed (S.plaque c '' unitSquare) :=
        ((isCompact_Icc.prod isCompact_Icc).image (hS.plaque_contDiff c).continuous).isClosed
      refine (hc.eventually_mem (hcl.isOpen_compl.mem_nhds ?_)).mono fun p hp q hq h =>
        hp ⟨q, hq, h.symm⟩
      rintro ⟨q, hq, h⟩
      exact hsq r c q hq ((hΦ0 r).symm.trans h.symm)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hev)
  set η := min (ρ / 3) (1 / 8) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : 3 * η ≤ ρ := by linarith [min_le_left (ρ / 3) (1 / 8)]
  -- a ribbon near its middle is the axis, and the rest of it stays away
  have hfar : ∀ r, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, η ≤ |s - 1 / 2| → Φ r p ≠ S.strand r s := by
    intro r
    have hcl : IsClosed (S.strand r '' (Icc 0 1 ∩ {s | η ≤ |s - 1 / 2|})) :=
      ((isCompact_Icc.inter_right (isClosed_le continuous_const
        (by fun_prop))).image (hS.strand_contDiff r).continuous).isClosed
    refine ((hΦ r).continuous.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds ?_)).mono
      fun p hp s hs hs' h => hp ⟨s, ⟨hs, hs'⟩, h.symm⟩
    rintro ⟨s, ⟨hs, hs'⟩, h⟩
    rw [mem_ofPred_eq] at hs'
    rcases (hS.strand_injective r r _ hs _ hh (h.trans (hΦ0 r))).2 with rfl | ⟨-, h1⟩
    · simp at hs'
      linarith
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h1 | h1 <;> linarith [hs.1, hs.2]
  obtain ⟨ρ', hρ', hball'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hfar)
  set ξ := min η (ρ' / 3) with hξ
  have hξ0 : 0 < ξ := lt_min hη0 (by linarith)
  have hξη : ξ ≤ η := min_le_left _ _
  have hξρ : 3 * ξ ≤ ρ' := by linarith [min_le_right η (ρ' / 3)]
  obtain ⟨g, hg, hgd, hgaff, hgbd⟩ := exists_boundedProfile (m := ξ) (k := -(ξ / 2)) (a := -1)
    (b := 2) hξ0 (by norm_num) hξ0
  have hgmem : ∀ p, coordMap g p ∈ ball (0 : ℝ × ℝ × ℝ) (3 * ξ) := fun p => by
    have hb : ∀ t, |g t| < 3 * ξ := fun t => abs_lt.2
      ⟨by linarith [(hgbd t).1], by linarith [(hgbd t).2]⟩
    simp only [mem_ball, dist_zero_right, coordMap, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hb _, hb _, hb _⟩
  have hgρ : ∀ p, coordMap g p ∈ ball (0 : ℝ × ℝ × ℝ) ρ := fun p =>
    ball_subset_ball (by linarith) (hgmem p)
  have hgρ' : ∀ p, coordMap g p ∈ ball (0 : ℝ × ℝ × ℝ) ρ' := fun p =>
    ball_subset_ball hξρ (hgmem p)
  have hgc : ContDiff ℝ ∞ (coordMap g) := by
    unfold coordMap
    fun_prop
  have hginj : Function.Injective (coordMap g) := fun p q h => by
    have hi := (strictMono_of_deriv_pos hgd).injective
    simp only [coordMap, Prod.mk.injEq] at h
    exact Prod.ext (hi h.1) (Prod.ext (hi h.2.1) (hi h.2.2))
  have hgval : ∀ t ∈ Icc (-1 : ℝ) 2, g t = ξ * (t - 1 / 2) := fun t ht => by
    rw [hgaff t ht]; ring
  have hgc' : g (1 / 2) = 0 := by rw [hgval _ (by norm_num)]; ring
  have hgderiv : deriv g (1 / 2) = ξ := by
    have h1 : HasDerivAt (fun t : ℝ => ξ * (t - 1 / 2)) ξ (1 / 2) := by
      exact (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul ξ).congr_deriv (mul_one ξ)
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 2 by
      norm_num)] with t ht using hgval t ht
  have haxisg : ∀ t ∈ Icc (-1 : ℝ) 2,
      coordMap g (1 / 2, 1 / 2, t) = (0, 0, ξ * (t - 1 / 2)) := fun t ht => by
    simp only [coordMap, hgc', hgval t ht]
  have hfd : ∀ r p v, fderiv ℝ (Φ r ∘ coordMap g) p v = fderiv ℝ (Φ r) (coordMap g p)
      (deriv g p.1 * v.1, deriv g p.2.1 * v.2.1, deriv g p.2.2 * v.2.2) := fun r p v => by
    obtain ⟨A, hA, hAv⟩ := hasFDerivAt_coordMap (hg.differentiable (by simp)) p
    rw [(((hΦ r).differentiable (by simp) _).hasFDerivAt.comp p hA).fderiv, ← hAv]
    rfl
  refine ⟨{
    box := fun r => Φ r ∘ coordMap g
    size := ξ
    size_pos := hξ0
    size_le := hξη.trans (min_le_right _ _)
    isBoxes := ⟨fun r => (hΦ r).comp hgc, fun r p => ?_,
      fun r p _ q _ h => hginj (hinj r (hball _ (hgρ p) r).1 (hball _ (hgρ q) r).1 h),
      fun r r' hne => ?_⟩
    range_box := fun r => ?_
    box_axis := fun r t ht => ?_
    box_framing := fun r t ht => ?_
    eq_of_mem := fun r r' s hs => ?_
    plaque_notMem := fun r c q hq => ?_ }⟩
  · rw [hfd, hfd, hfd]
    have e1 : ∀ a b c : ℝ, ((a, b, c) : ℝ × ℝ × ℝ) =
        a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := fun a b c => by simp
    simp only [mul_one, mul_zero]
    rw [e1 (deriv g p.1), e1 0 (deriv g p.2.1), e1 0 0 (deriv g p.2.2)]
    simp only [zero_smul, add_zero, zero_add, map_smul]
    refine lt_of_lt_of_eq (mul_pos (mul_pos (mul_pos (hgd p.1) (hgd p.2.1)) (hgd p.2.2))
      (hdet r _ (hball _ (hgρ p) r).1)) ?_
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    have h1 := (hball _ (hgρ p) r).2.2.1 r' hne
    have h2 := (hball _ (hgρ q) r').2.2.1 r hne.symm
    simp only [Function.comp_apply] at hq
    rw [hq, dist_comm (P r') (P r)] at h2
    have := dist_triangle_left (P r) (P r') (Φ r (coordMap g p))
    linarith
  · rintro _ ⟨p, rfl⟩
    exact (hball _ (hgρ p) r).2.1
  · simp only [Function.comp_apply, haxisg t ht, haxis, middleParam]
  · rw [hfd, haxisg t ht, hgderiv]
    have e1 : ((ξ * 1, ξ * 0, deriv g t * 0) : ℝ × ℝ × ℝ) = ξ • (1, 0, 0) := by simp
    rw [e1, map_smul, hframe, middleParam]
  · rintro ⟨p, hp, hps⟩
    simp only [Function.comp_apply] at hps
    obtain rfl : r' = r := by
      by_contra hne
      exact (hball _ (hgρ p) r).2.2.2.1 r' hne s hs hps
    refine ⟨rfl, ?_⟩
    have hlt : |s - 1 / 2| < η := by
      by_contra hge
      exact hball' _ (hgρ' p) r' s hs (not_lt.1 hge) hps
    have hu : outward (sgn r') * (s - 1 / 2) ∈ Ioo (-η) η := by
      rw [abs_lt] at hlt
      cases sgn r' <;> simp [outward] <;> constructor <;> linarith [hlt.1, hlt.2]
    have hax : ((0 : ℝ), (0 : ℝ), outward (sgn r') * (s - 1 / 2)) ∈
        ball (0 : ℝ × ℝ × ℝ) ρ := by
      simp only [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_zero]
      exact ⟨hρ, hρ, abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hval : Φ r' (0, 0, outward (sgn r') * (s - 1 / 2)) = S.strand r' s := by
      rw [haxis, ← mul_assoc, RibbonGraphB.outward_mul_self, one_mul, add_sub_cancel]
    have heq := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2)
      (hinj r' (hball _ (hgρ p) r').1 (hball _ hax r').1 (hps.trans hval.symm))
    simp only [coordMap] at heq
    obtain ⟨-, -, h0, h1⟩ := mem_Icc_space_iff.1 hp
    rw [hgval p.2.2 ⟨by linarith, by linarith⟩] at heq
    have hab : |outward (sgn r') * (s - 1 / 2)| = |s - 1 / 2| := by
      cases sgn r' <;> simp [outward, abs_sub_comm]
    rw [← hab, ← heq, abs_le]
    constructor <;> nlinarith
  · rintro ⟨p, -, hps⟩
    exact (hball _ (hgρ p) r).2.2.2.2 c q hq hps

end StandardForms.SkeinBaseChange

end
