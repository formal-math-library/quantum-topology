/-
The two sides of a surface along the boundary torus of a 3-manifold.
-/
import Canon.Lemmas.Published5.Sides
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Surfaces that meet a boundary torus in parallel circles

The boundary of a properly embedded surface in a 3-manifold with a boundary torus may consist of
circles `{z} × S¹`.  These circles are isolated.  A function that tells the two sides of the surface
apart has different signs before and after each of them, at all of its points in the same way.

## Main results

* `Published5.eventually_eq_zero_of_mem`: the circles are isolated.
* `Published5.exists_sign_eq`: the signs before and after a circle.
* `Published5.changesSign_of_sign_eq`: if the signs differ, the function tells the sides apart.
* `Published5.exists_meridian_circles`, `Published5.forall_frequently`: the same for the set of its
  zeros.
-/

open Metric Set Topology TopManifold

namespace Published5

variable {X : Type*} [TopologicalSpace X] {S : Set X} {Z : Set Circle} {h : X → ℝ}
  (τ : Circle × Circle ≃ₜ boundary 3 X)

/-- Around each of the circles in which a surface meets a boundary torus there is no other one. -/
theorem eventually_eq_zero_of_mem (hS : IsProperSubmanifold 3 2 S)
    (hZ : ∀ z w, (τ (z, w) : X) ∈ S ↔ z ∈ Z) {z : Circle} (hz : z ∈ Z) :
    ∀ᶠ s in 𝓝 (0 : ℝ), z * Circle.exp s ∈ Z → s = 0 := by
  let g : ℝ × ℝ → X := fun q => τ (z * Circle.exp q.1, Circle.exp q.2)
  have hg : Continuous g := by fun_prop
  have hg0 : g (0, 0) = τ (z, 1) := by simp [g]
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_chart_of_isProperSubmanifold hS ((hZ z 1).2 hz)
  rw [← hg0] at hxΦ
  -- a point of the surface on the boundary is determined by the middle coordinate
  have key : ∀ x ∈ Φ.source, ∀ y ∈ Φ.source, x ∈ S ∩ boundary 3 X → y ∈ S ∩ boundary 3 X →
      (Φ x).1 1 = (Φ y).1 1 → x = y := by
    intro x hx y hy hx' hy' h1
    refine Φ.injOn hx hy (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · exact ((mem_boundary_iff_of_mem_source Φ hx).1 hx'.2).trans
        ((mem_boundary_iff_of_mem_source Φ hy).1 hy'.2).symm
    · exact h1
    · exact ((hΦ x hx).1 hx'.1).trans ((hΦ y hy).1 hy'.1).symm
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt (Φ.open_source.mem_nhds hxΦ))
  have hsource : ∀ s t : ℝ, |s| < δ → |t| < δ → g (s, t) ∈ Φ.source := fun s t hs ht =>
    hδΦ (by simpa [Prod.dist_eq] using ⟨hs, ht⟩)
  obtain ⟨r, hr, hrδ, hrπ⟩ : ∃ r > 0, r < δ ∧ r < Real.pi :=
    ⟨min δ Real.pi / 2, half_pos (lt_min hδ Real.pi_pos),
      (half_lt_self (lt_min hδ Real.pi_pos)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hδ Real.pi_pos)).trans_le (min_le_right _ _)⟩
  have habs : ∀ t ∈ Icc (-r) r, |t| < δ := fun t ht => (abs_le.2 ht).trans_lt hrδ
  have hc : Continuous fun v : EuclideanHalfSpace 3 => v.1 1 := by fun_prop
  have hmem : ∀ s t : ℝ, z * Circle.exp s ∈ Z → g (s, t) ∈ S ∩ boundary 3 X := fun s t hs =>
    ⟨(hZ _ _).2 hs, (τ _).2⟩
  let k : ℝ → ℝ := fun t => (Φ (g (0, t))).1 1
  have hk : ContinuousOn k (Icc (-r) r) := hc.comp_continuousOn (Φ.continuousOn.comp
    (by fun_prop) fun t ht => hsource 0 t (by simpa using hδ) (habs t ht))
  have hkinj : InjOn k (Icc (-r) r) := fun t ht t' ht' h1 => by
    have h2 := key _ (hsource 0 t (by simpa using hδ) (habs t ht)) _
      (hsource 0 t' (by simpa using hδ) (habs t' ht')) (hmem 0 t (by simpa using hz))
      (hmem 0 t' (by simpa using hz)) h1
    have h3 : Circle.exp t = Circle.exp t' := congrArg Prod.snd (τ.injective (Subtype.ext h2))
    rw [← Circle.arg_exp (x := t) (by linarith [ht.1]) (by linarith [ht.2]), h3,
      Circle.arg_exp (by linarith [ht'.1]) (by linarith [ht'.2])]
  -- the circle fills a neighbourhood in the boundary of the surface
  have hfill : k '' Icc (-r) r ∈ 𝓝 (k 0) := by
    have hr1 : -r ∈ Icc (-r) r := left_mem_Icc.2 (by linarith)
    have hr2 : r ∈ Icc (-r) r := right_mem_Icc.2 (by linarith)
    have hr0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    rcases hk.strictMonoOn_of_injOn_Icc' (by linarith) hkinj with hm | hm
    · exact Filter.mem_of_superset (Icc_mem_nhds (hm hr1 hr0 (by linarith)) (hm hr0 hr2 hr))
        (intermediate_value_Icc (by linarith) hk)
    · exact Filter.mem_of_superset (Icc_mem_nhds (hm hr0 hr2 hr) (hm hr1 hr0 (by linarith)))
        (intermediate_value_Icc' (by linarith) hk)
  have hcont : ContinuousAt (fun s : ℝ => (Φ (g (s, 0))).1 1) 0 :=
    hc.continuousAt.comp ((Φ.continuousAt hxΦ).comp (f := fun s : ℝ => g (s, 0)) (by fun_prop))
  have hball : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min δ Real.pi := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ Real.pi_pos)] with s hs
    simpa using hs
  filter_upwards [hcont hfill, hball] with s ⟨t, ht, hts⟩ hs hsZ
  have h2 := key _ (hsource 0 t (by simpa using hδ) (habs t ht)) _
    (hsource s 0 (hs.trans_le (min_le_left _ _)) (by simpa using hδ)) (hmem 0 t (by simpa using hz))
    (hmem s 0 hsZ) hts
  have h3 : z * Circle.exp 0 = z * Circle.exp s := congrArg Prod.fst (τ.injective (Subtype.ext h2))
  have h4 := abs_lt.1 (hs.trans_le (min_le_right _ _))
  rw [← Circle.arg_exp h4.1 h4.2.le, ← mul_left_cancel h3,
    Circle.arg_exp (neg_lt_zero.2 Real.pi_pos) Real.pi_pos.le]

/-- The translations of the circle near a point are the exponentials of small numbers. -/
theorem map_mul_circleExp (z : Circle) : Filter.map (fun s => z * Circle.exp s) (𝓝 0) = 𝓝 z := by
  have h1 : Filter.map Circle.exp (𝓝 0) = 𝓝 1 := by
    rw [isLocalHomeomorph_circleExp.map_nhds_eq, Circle.exp_zero]
  have h2 : Filter.map (fun y => z * y) (𝓝 1) = 𝓝 z := by
    rw [map_mul_left_nhds, mul_one]
  rw [← h2, ← h1, Filter.map_map]
  rfl

/-- A function that tells the two sides of a surface apart has one sign before each of the circles
in which the surface meets a boundary torus, and the other sign after it. -/
theorem exists_sign_eq (hS : IsProperSubmanifold 3 2 S) (hZ : ∀ z w, (τ (z, w) : X) ∈ S ↔ z ∈ Z)
    (h0 : ∀ x, h x = 0 ↔ x ∈ S) (hc : ∀ᶠ x in 𝓝ˢ S, ContinuousAt h x)
    (hch : ∀ x ∈ S, ChangesSign h x) {z : Circle} (hz : z ∈ Z) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w,
      SignType.sign (h (τ (z * Circle.exp s, w))) = SignType.sign (c * s) := by
  have hcont : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ (univ : Set Circle),
      ContinuousAt h (τ (z * Circle.exp s, w)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
    have h1 : Continuous fun q : ℝ × Circle => (τ (z * Circle.exp q.1, q.2) : X) := by fun_prop
    refine (h1.tendsto' (0, w) (τ (z, w) : X) (by simp)).eventually ?_
    exact eventually_nhdsSet_iff_forall.1 hc _ ((hZ z w).2 hz)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.and (eventually_eq_zero_of_mem τ hS hZ hz))
  simp only [mem_univ, true_imp_iff, Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo (-ε) ε → (0 : ℝ) ∉ I →
      (∀ s ∈ I, ∀ w, 0 < h (τ (z * Circle.exp s, w))) ∨ ∀ s ∈ I, ∀ w,
        h (τ (z * Circle.exp s, w)) < 0 := by
    intro I hI hIε hI0
    have h1 : Continuous fun q : ℝ × Circle => (τ (z * Circle.exp q.1, q.2) : X) := by fun_prop
    have h2 := forall_pos_or_forall_neg (h := h)
      ((hI.prod isPreconnected_univ).image _ h1.continuousOn)
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact (hball _ (hIε hq.1)).1 _)
      (by
        rintro _ ⟨q, hq, rfl⟩ h3
        exact hI0 ((hball _ (hIε hq.1)).2 ((hZ _ _).1 ((h0 _).1 h3)) ▸ hq.1))
    exact h2.imp (fun h3 s hs w => h3 _ ⟨(s, w), ⟨hs, mem_univ _⟩, rfl⟩)
      fun h3 s hs w => h3 _ ⟨(s, w), ⟨hs, mem_univ _⟩, rfl⟩
  -- both signs occur on the torus near a point of the circle
  have hboth : ∀ σ : SignType, ∃ s ∈ Ioo (-ε) ε, ∃ w,
      SignType.sign (h (τ (z * Circle.exp s, w))) = σ := by
    intro σ
    have hx : (τ (z, 1) : X) ∈ S := (hZ z 1).2 hz
    obtain ⟨U, ρ, hU, hxU, hUN, hUS, hρ, hρ'⟩ :=
      exists_side hS hx (eventually_nhdsSet_iff_forall.1 hc _ hx)
    have hfreq : ∃ᶠ y in 𝓝 (τ (z, 1) : X), SignType.sign (h y) = σ ∧ y ∈ boundary 3 X := by
      rcases sign_eq_or_eq_neg_or hU hUS hρ h0 hUN with h1 | h1 | h1
      · exact ((hρ' _ ⟨hxU, hx⟩ σ).and_eventually (hU.mem_nhds hxU)).mono fun y hy =>
          ⟨(h1 y hy.2).trans hy.1.1, hy.1.2 (τ _).2⟩
      · exact ((hρ' _ ⟨hxU, hx⟩ (-σ)).and_eventually (hU.mem_nhds hxU)).mono fun y hy =>
          ⟨(h1 y hy.2).trans (by rw [hy.1.1, neg_neg]), hy.1.2 (τ _).2⟩
      · exact absurd (hch _ hx) (h1 _ hxU)
    have hnear : ∀ᶠ p in 𝓝 (τ (z, 1)), ∃ s ∈ Ioo (-ε) ε, (τ.symm p).1 = z * Circle.exp s := by
      have h1 : ∀ᶠ y in 𝓝 z, ∃ s ∈ Ioo (-ε) ε, y = z * Circle.exp s := by
        rw [← map_mul_circleExp z, Filter.eventually_map]
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with s hs
        exact ⟨s, hs, rfl⟩
      have h2 : Continuous fun p => (τ.symm p).1 := by fun_prop
      exact (h2.tendsto' (τ (z, 1)) z (by simp)).eventually h1
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hnear
    obtain ⟨y, ⟨hy, hyb⟩, hy'⟩ := (hfreq.and_eventually hnear).exists
    obtain ⟨s, hs, hsy⟩ := hy' ⟨y, hyb⟩ rfl
    refine ⟨s, hs, (τ.symm ⟨y, hyb⟩).2, ?_⟩
    rw [← hsy, Prod.mk.eta, τ.apply_symm_apply]
    exact hy
  have hzero : ∀ w, h (τ (z * Circle.exp 0, w)) = 0 := fun w =>
    (h0 _).2 ((hZ _ _).2 (by rwa [Circle.exp_zero, mul_one]))
  have hpos := hside (Ioo 0 ε) isPreconnected_Ioo (Ioo_subset_Ioo_left (by linarith)) fun h1 =>
    lt_irrefl _ h1.1
  have hneg :=
    hside (Ioo (-ε) 0) isPreconnected_Ioo (Ioo_subset_Ioo_right hε.le) fun h1 => lt_irrefl _ h1.2
  have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-ε) ε := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
  rcases hpos with hpos | hpos <;> rcases hneg with hneg | hneg
  · obtain ⟨s, hs, w, hw⟩ := hboth (-1)
    rcases lt_trichotomy s 0 with h1 | rfl | h1
    · rw [sign_pos (hneg s ⟨hs.1, h1⟩ w)] at hw
      exact absurd hw (by decide)
    · rw [hzero, sign_zero] at hw
      exact absurd hw (by decide)
    · rw [sign_pos (hpos s ⟨h1, hs.2⟩ w)] at hw
      exact absurd hw (by decide)
  · refine ⟨1, one_ne_zero, ?_⟩
    filter_upwards [hnhds] with s hs w
    rw [one_mul]
    rcases lt_trichotomy s 0 with h1 | rfl | h1
    · rw [sign_neg (hneg s ⟨hs.1, h1⟩ w), sign_neg h1]
    · rw [hzero]
    · rw [sign_pos (hpos s ⟨h1, hs.2⟩ w), sign_pos h1]
  · refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    filter_upwards [hnhds] with s hs w
    rw [neg_one_mul, Left.sign_neg]
    rcases lt_trichotomy s 0 with h1 | rfl | h1
    · rw [sign_pos (hneg s ⟨hs.1, h1⟩ w), sign_neg h1, neg_neg]
    · rw [hzero, sign_zero, neg_zero]
    · rw [sign_neg (hpos s ⟨h1, hs.2⟩ w), sign_pos h1]
  · obtain ⟨s, hs, w, hw⟩ := hboth 1
    rcases lt_trichotomy s 0 with h1 | rfl | h1
    · rw [sign_neg (hneg s ⟨hs.1, h1⟩ w)] at hw
      exact absurd hw (by decide)
    · rw [hzero, sign_zero] at hw
      exact absurd hw (by decide)
    · rw [sign_neg (hpos s ⟨h1, hs.2⟩ w)] at hw
      exact absurd hw (by decide)

/-- A function with different signs before and after a boundary circle changes its sign there. -/
theorem changesSign_of_sign_eq {z w : Circle} {c : ℝ} (hc0 : c ≠ 0)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), SignType.sign (h (τ (z * Circle.exp s, w))) = SignType.sign (c * s)) :
    ChangesSign h (τ (z, w)) := by
  intro σ
  have h1 : Filter.Tendsto (fun ε : ℝ => (τ (z * Circle.exp (σ * c * ε), w) : X)) (𝓝[>] 0)
      (𝓝 (τ (z, w))) := by
    have h2 : Continuous fun ε : ℝ => (τ (z * Circle.exp (σ * c * ε), w) : X) := by fun_prop
    exact (h2.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun ε : ℝ => σ * c * ε) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun ε : ℝ => (σ : ℝ) * c * ε := by fun_prop
    exact (h3.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine h1.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [h2.eventually hc, self_mem_nhdsWithin] with ε hε hε0
  have h3 : c * ((σ : ℝ) * c * ε) = σ * (c * c * ε) := by ring
  rw [hε, h3, sign_mul, sign_pos (mul_pos (mul_self_pos.2 hc0) hε0), mul_one]
  cases σ <;> simp

variable {τ}

/-- A function on the exterior of a knot may change its sign along the knot across its zeros on the
boundary torus.  These zeros then form meridians. -/
theorem exists_meridian_circles {M : Type*} {ν : Circle × ℂ → M} {E : X → M}
    (hE : Function.Injective E)
    (hτ : ∀ p, E (τ p) = ν (p.1, p.2)) (hne : ∃ p, h (τ p) = 0)
    (hcross : ∀ p, h (τ p) = 0 → ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w,
      SignType.sign (h (τ (p.1 * Circle.exp s, w))) = SignType.sign (c * s)) :
    ∃ Z : Set Circle, Z.Nonempty ∧ ∀ x,
      x ∈ {x | h x = 0} ∩ boundary 3 X ↔ ∃ z ∈ Z, ∃ w : Circle, E x = ν (z, w) := by
  have h0 : ∀ z w w', h (τ (z, w)) = 0 → h (τ (z, w')) = 0 := by
    intro z w w' hz
    obtain ⟨c, -, hc⟩ := hcross _ hz
    simpa [sign_eq_zero_iff] using hc.self_of_nhds w'
  obtain ⟨p, hp⟩ := hne
  refine ⟨{z | h (τ (z, 1)) = 0}, ⟨p.1, h0 _ _ _ hp⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨⟨z, w⟩, hzw⟩ := τ.surjective ⟨x, hb⟩
    obtain rfl : (τ (z, w) : X) = x := congrArg Subtype.val hzw
    exact ⟨z, h0 _ _ _ hx, w, hτ _⟩
  · rintro ⟨z, hz, w, hx⟩
    obtain rfl : (τ (z, w) : X) = x := hE ((hτ _).trans hx.symm)
    exact ⟨h0 _ _ _ hz, (τ _).2⟩

/-- A function that changes its sign at one point of the boundary torus changes it everywhere on the
surface of its zeros. -/
theorem forall_frequently (hS : IsProperSubmanifold 3 2 {x | h x = 0})
    (hS' : IsPreconnected {x | h x = 0}) (hcont : ∀ᶠ x in 𝓝ˢ {x | h x = 0}, ContinuousAt h x)
    (hne : ∃ p, h (τ p) = 0)
    (hcross : ∀ p, h (τ p) = 0 → ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w,
      SignType.sign (h (τ (p.1 * Circle.exp s, w))) = SignType.sign (c * s)) :
    ∀ x ∈ {x | h x = 0}, (∃ᶠ y in 𝓝 x, 0 < h y) ∧ ∃ᶠ y in 𝓝 x, h y < 0 := by
  intro x hx
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, hc0, hc⟩ := hcross p hp
  have h1 := forall_changesSign hS hS' (fun _ => Iff.rfl) hcont hp
    (changesSign_of_sign_eq τ hc0 (hc.mono fun s hs => hs p.2)) x hx
  exact ⟨(h1 1).mono fun _ => sign_eq_one_iff.1, (h1 (-1)).mono fun _ => sign_eq_neg_one_iff.1⟩

end Published5
