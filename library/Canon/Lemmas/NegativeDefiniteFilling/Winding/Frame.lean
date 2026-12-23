/-
Surgery frames with pushed lower circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Push

/-!
# Frames with pushed lower circles

The lower circles of a surgery frame pushed `a` times round the annulus parallel to the meridian
are again those of a frame, with the same bands and coordinates and the cross of width `w`, at
each of the basepoints `(u i, r / 2)` of the annulus, where the climbing half of the push has made
`i` turns.

## Main definitions

* `FloerAnalysis.Winding.pushPoint`: the basepoints.
* `FloerAnalysis.Winding.IsPush.frame`: the frames.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Winding

open Surgery
open BP (curveVelocity_congr)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {a : ℕ} {w : ℝ}

/-- The basepoint in the annulus at which the push has made `i` turns, at the height `r / 2`. -/
def pushPoint (F : TriangleFrame S t) (w : ℝ) (a i : ℕ) : S :=
  F.torus (w * (2 + pushLevel a i), F.radius / 2)

/-- The first coordinate of a basepoint. -/
theorem pushPoint_coordinate (hw : 0 < w) {i : ℕ} (hi : i ≤ a) (ha : 0 < a) :
    w * (2 + pushLevel a i) ∈ Icc (3 / 2 * w) (2 * w) ∧
      w * (2 + pushLevel a i) / w - 2 = pushLevel a i := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := pushLevel_spec hi ha
  exact ⟨⟨by nlinarith, by nlinarith⟩, by rw [mul_div_cancel_left₀ _ hw.ne']; ring⟩

/-- The velocity of the longitude is the same in every translate. -/
theorem curveVelocity_longitude {u : ℝ} (m : ℤ) (hu : (u, (0 : ℝ)) ∈ cross F.radius)
    (hu' : (u - m, (0 : ℝ)) ∈ cross F.radius) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (u, 0) ((1 : ℝ), (0 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (u - m, 0) ((1 : ℝ), (0 : ℝ)) := by
  have h1 := curveVelocity_comp (q := fun s => (s, (0 : ℝ))) (c := fun s => F.torus (s, 0))
    ((F.torus_isLocalDiffeomorphAt _ hu).mdifferentiableAt (by simp))
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))) EventuallyEq.rfl
  have h2 := curveVelocity_comp (q := fun s => (s - (m : ℝ), (0 : ℝ)))
    (c := fun s => F.torus (s, 0)) (θ := u)
    ((F.torus_isLocalDiffeomorphAt _ hu').mdifferentiableAt (by simp))
    (((hasDerivAt_id u).sub_const (m : ℝ)).prodMk (hasDerivAt_const u (0 : ℝ)))
    (Eventually.of_forall fun s => F.torus_eq_of_sub ⟨m, by simp⟩ ⟨0, by simp⟩)
  exact h1.symm.trans h2

/-- A coordinate pushed out of the intervals of radius `δ` about the integers stays out of
smaller ones. -/
theorem exists_outward {δ η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ < 1 / 2) {a : ℝ}
    (ha : ∀ m : ℤ, η ≤ |a - m|) :
    ∃ b : ℝ, (∀ m : ℤ, δ ≤ |b - m|) ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ m : ℤ, η ≤ |a + τ * (b - a) - m|) ∧
        ∀ m : ℤ, |a - m| < δ → |a + τ * (b - a) - m| ≤ δ := by
  obtain ⟨b, hb, hpath⟩ := TriangleFrame.exists_push (hη.trans_le hηδ) hδ (a := a) fun m hm => by
    have := ha m
    rw [hm, sub_self, abs_zero] at this
    linarith
  refine ⟨b, hb, fun τ hτ => ⟨fun m => ?_, (hpath τ hτ).2⟩⟩
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  have h0 : ∀ σ ∈ Icc (0 : ℝ) 1, a + σ * (b - a) ≠ m := fun σ hσ => (hpath σ hσ).1 m
  have ha' := ha m
  have hb' := hηδ.trans (hb m)
  -- both ends are on one side of `m`
  rcases le_total (m : ℝ) a with h | h <;> rcases le_total (m : ℝ) b with h' | h'
  · rw [abs_of_nonneg (by linarith)] at ha' hb'
    nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 hτ.2)
      (sub_nonneg.2 ha')]
  · obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc' zero_le_one
      (f := fun σ : ℝ => a + σ * (b - a)) (by fun_prop)
      (show (m : ℝ) ∈ Icc (a + 1 * (b - a)) (a + 0 * (b - a)) from
        ⟨by linarith, by linarith⟩)
    exact h0 σ hσ e
  · obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc zero_le_one
      (f := fun σ : ℝ => a + σ * (b - a)) (by fun_prop)
      (show (m : ℝ) ∈ Icc (a + 0 * (b - a)) (a + 1 * (b - a)) from
        ⟨by linarith, by linarith⟩)
    exact h0 σ hσ e
  · rw [abs_of_nonpos (by linarith)] at ha' hb'
    nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 hτ.2)
      (sub_nonneg.2 ha')]

/-- A lower circle misses the square of the crossing also after a translation. -/
theorem le_abs_of_lower {k : Fin (t + 1)} {θ u v : ℝ} (hu : |u| ≤ F.radius)
    (e : F.lower k (Circle.exp θ) = F.torus (u, v)) (n : ℤ) : F.radius / 4 ≤ |v - n| := by
  by_contra hn
  rw [not_le] at hn
  refine F.lower_avoids (u, v - n) hu (by linarith [F.radius_pos])
    (mem_iUnion.2 ⟨k, Circle.exp θ, ?_⟩)
  exact e.trans (F.torus_eq_of_sub ⟨0, by simp⟩ ⟨n, by simp⟩)

namespace IsPush

variable [RiemannSurface S] (h : IsPush F a w)
include h

/-- Where a lower circle meets a point fixed nearby by the push, the pushed circle is the
circle. -/
theorem eventually_lower_eq {k : Fin (t + 1)} {θ : ℝ} {y : S}
    (hy : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → pushBand F w p ≠ y)
    (e : h.map (F.lower k (Circle.exp θ)) = y) :
    F.lower k (Circle.exp θ) = y ∧
      (fun φ => h.map (F.lower k (Circle.exp φ))) =ᶠ[𝓝 θ] fun φ => F.lower k (Circle.exp φ) := by
  have hev := h.map_eventuallyEq hy
  have he : F.lower k (Circle.exp θ) = y := h.map.injective (e.trans hev.self_of_nhds.symm)
  refine ⟨he, ?_⟩
  have hc : ContinuousAt (fun φ : ℝ => F.lower k (Circle.exp φ)) θ :=
    (((F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).continuous).continuousAt
  exact hc.eventually (he.symm ▸ hev)

/-- The basepoints are off the pushed lower circles. -/
theorem pushPoint_notMem {i : ℕ} (hi : i ≤ a) (ha : 0 < a) (k : Fin (t + 1)) (u : Circle) :
    h.map (F.lower k u) ≠ pushPoint F w a i := by
  intro e
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_pos
  obtain ⟨⟨h₁, h₂⟩, hlev⟩ := pushPoint_coordinate hw hi ha
  have hx : |w * (2 + pushLevel a i)| < F.radius := by
    rw [abs_of_pos (by linarith)]; linarith
  have hm := h.map_torus (x := (w * (2 + pushLevel a i), F.radius / 2 - i)) hx
  rw [hlev, (pushLevel_spec hi ha).2, sub_add_cancel] at hm
  have he := h.map.injective (e.trans hm.symm)
  refine F.lower_avoids (w * (2 + pushLevel a i), F.radius / 2) hx.le ?_
    (mem_iUnion.2 ⟨k, u, he.trans (F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-i, by simp⟩)⟩)
  rw [abs_of_pos (by linarith)]
  linarith

/-- The pushed circles cross the longitude. -/
theorem transverse_longitude (k : Fin (t + 1)) (θ u : ℝ)
    (e : h.map (F.lower k (Circle.exp θ)) = F.torus (u, 0)) :
    signedArea (curveVelocity (fun φ => h.map (F.lower k (Circle.exp φ))) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (u, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0 := by
  have hw := h.pos
  have hle := h.le_radius
  by_cases hy : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → pushBand F w p ≠ F.torus (u, 0)
  · obtain ⟨he, hev⟩ := h.eventually_lower_eq hy e
    rw [curveVelocity_congr hev]
    exact F.lower_transverse_longitude k θ u he
  push Not at hy
  obtain ⟨p, hp, hpe⟩ := hy
  obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ ((h.band_coordinate p.2).2 _) _
    (F.longitude_mem_cross u) hpe
  rw [clampParam_of_abs_le (hp.trans (by norm_num))] at hm
  dsimp only at hm
  obtain ⟨hp₁, hp₂⟩ := abs_le.1 hp
  set X := w * (2 + p.2) with hX
  have hXI : X ∈ Icc (3 / 2 * w) (5 / 2 * w) := ⟨by nlinarith, by nlinarith⟩
  have hXr : |X| < F.radius := by
    rw [abs_of_pos (by linarith [hXI.1])]; linarith [hXI.2]
  have hlev : X / w - 2 = p.2 := by rw [hX, mul_div_cancel_left₀ _ hw.ne']; ring
  set T := pushTurns a p.2 with hT
  have hu : u = X - m := by linarith
  have hXc : (X, (0 : ℝ)) ∈ cross F.radius := F.longitude_mem_cross X
  have eX : h.map (F.torus (X, -T)) = F.torus (X, 0) := by
    rw [h.map_torus hXr, hlev, neg_add_cancel]
  have he : F.lower k (Circle.exp θ) = F.torus (X, -T) := h.map.injective
    ((e.trans (F.torus_eq_of_sub ⟨-m, by simp [hu]⟩ ⟨0, by simp⟩)).trans eX.symm)
  obtain ⟨L, hslope, hsteep⟩ := h.steep
  obtain ⟨q, v, hq, hv, hcq, hv1, hvL⟩ := hslope k θ (X, -T)
    (by rw [abs_of_pos (by linarith [hXI.1])]; linarith [hXI.2]) he
  obtain ⟨hs₁, -⟩ := hsteep p.2 ⟨hp₁, hp₂⟩ fun j => by
    have := le_abs_of_lower hXr.le he (-j)
    rw [← abs_neg] at this
    simpa [hT, add_comm, sub_eq_add_neg] using this
  set q' : ℝ → ℝ × ℝ := fun φ => ((q φ).1, (q φ).2 + pushTurns a ((q φ).1 / w - 2))
  have h1 : HasDerivAt (fun φ => (q φ).1) v.1 θ := (hasFDerivAt_fst (p := q θ)).comp_hasDerivAt θ hv
  have h2 : HasDerivAt (fun φ => (q φ).2) v.2 θ := (hasFDerivAt_snd (p := q θ)).comp_hasDerivAt θ hv
  have hq' : HasDerivAt q' (v.1, v.2 + deriv (pushTurns a) p.2 * (v.1 / w)) θ :=
    h1.prodMk (h2.add ((hasDerivAt_pushTurns a p.2).comp_of_eq θ ((h1.div_const w).sub_const 2)
      (by rw [hq]; exact hlev.symm)))
  have hq0 : q' θ = (X, 0) := by
    simp only [q', hq, hlev]
    simp [hT]
  have hcq' : (fun φ => h.map (F.lower k (Circle.exp φ))) =ᶠ[𝓝 θ] F.torus ∘ q' := by
    have hn : ∀ᶠ φ in 𝓝 θ, |(q φ).1| < F.radius := by
      refine (continuous_abs.continuousAt.comp h1.continuousAt).eventually (eventually_lt_nhds ?_)
      simpa [hq] using hXr
    filter_upwards [hcq, hn] with φ hφ hφn
    show h.map (F.lower k (Circle.exp φ)) = _
    rw [hφ]
    exact h.map_torus hφn
  have hmd := (F.torus_isLocalDiffeomorphAt _ hXc).mdifferentiableAt (by simp)
  rw [curveVelocity_comp (hq0 ▸ hmd) hq' hcq', hq0,
    curveVelocity_longitude m (F.longitude_mem_cross u)
      (by simpa [hu] using F.longitude_mem_cross _),
    show u - m = X - 2 * m by rw [hu]; ring]
  have hper : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (X - 2 * m, 0) ((1 : ℝ), (0 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (X, 0) ((1 : ℝ), (0 : ℝ)) := by
    have := curveVelocity_longitude (F := F) (2 * m) hXc (by simpa using F.longitude_mem_cross _)
    rw [show X - ((2 * m : ℤ) : ℝ) = X - 2 * m by push_cast; ring] at this
    exact this.symm
  rw [hper]
  refine fun h0 => ?_
  have hJ := F.torus_pos _ hXc
  have := (Isotopy.signedArea_map (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (X, 0)) _ _).symm.trans h0
  rcases mul_eq_zero.1 this with h' | h'
  · have e2 : v.2 = -(deriv (pushTurns a) p.2 / w * v.1) := by
      dsimp only at h'
      rw [mul_zero, zero_sub, mul_one, neg_eq_zero] at h'
      field_simp at h' ⊢
      linarith
    rw [e2, abs_neg, abs_mul, abs_div, abs_of_pos hw] at hvL
    have : L < |deriv (pushTurns a) p.2| / w := (lt_div_iff₀ hw).2 hs₁
    nlinarith [abs_pos.2 hv1]
  · exact hJ.ne' h'

omit [RiemannSurface S] in
/-- The tunnels and the small cross are as far from the basepoints as they were. -/
theorem pushPoint_outside {i : ℕ} (hi : i ≤ a) (ha : 0 < a) :
    pushPoint F w a i ∉
      (⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (w / 2) := by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨⟨h₁, h₂⟩, -⟩ := pushPoint_coordinate hw hi ha
  have hmem : (w * (2 + pushLevel a i), F.radius / 2) ∈ cross F.radius :=
    mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos] <;> linarith⟩)
  rintro (hm | ⟨x, hx, e⟩)
  · obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hm
    simp only [mem_ofPred_eq] at hp
    exact F.band_ne_torus j p (by linarith) _ hmem hpe
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective x (mem_cross.2 ((mem_cross.1 hx).imp
      (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩)) _ hmem e
    dsimp only at hm hn
    rcases mem_cross.1 hx with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨k1, k2⟩ := abs_lt.1 hk
      have hint : |((k - m : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith
      have : k - m = 0 := by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hint)
      have hk' : (k : ℝ) = m := by exact_mod_cast sub_eq_zero.1 this
      linarith
    · obtain ⟨k1, k2⟩ := abs_lt.1 hk
      have hint : |((k - n : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith
      have : k - n = 0 := by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hint)
      have hk' : (k : ℝ) = n := by exact_mod_cast sub_eq_zero.1 this
      linarith

omit [RiemannSurface S] in
/-- The outside of the thinner cross is connected. -/
theorem isPreconnected_outside :
    IsPreconnected ((⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (w / 2))ᶜ := by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_pos
  have hr' := F.radius_lt
  have hsub : cross (F.radius / 2) ⊆ cross F.radius := fun x hx =>
    mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, h⟩ => ⟨m, by linarith⟩)
      fun ⟨m, h⟩ => ⟨m, by linarith⟩)
  have hsub' : cross (w / 2) ⊆ cross (F.radius / 2) := fun x hx =>
    mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, h⟩ => ⟨m, by linarith⟩)
      fun ⟨m, h⟩ => ⟨m, by linarith⟩)
  set O := ((⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ with hO
  set O' := ((⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (w / 2))ᶜ with hO'
  have hOO : O ⊆ O' := compl_subset_compl.2 (union_subset_union_right _ (image_mono hsub'))
  refine isPreconnected_of_forall F.base fun z hz => ?_
  by_cases hzO : z ∈ O
  · exact ⟨O, hOO, F.base_outside, hzO, F.outside_isPreconnected⟩
  rcases not_not.1 hzO with hm | ⟨x, hx, rfl⟩
  · exact absurd (Or.inl hm) hz
  have hnear : ∀ y, y ∈ cross (w / 2) → F.torus y ≠ F.torus x := fun y hy e =>
    hz (Or.inr ⟨y, hy, e⟩)
  have hx1 : ∀ m : ℤ, w / 2 ≤ |x.1 - m| := fun m =>
    le_of_not_gt fun hlt => hnear x (mem_cross.2 (Or.inl ⟨m, hlt⟩)) rfl
  have hx2 : ∀ m : ℤ, w / 2 ≤ |x.2 - m| := fun m =>
    le_of_not_gt fun hlt => hnear x (mem_cross.2 (Or.inr ⟨m, hlt⟩)) rfl
  obtain ⟨b₁, hb₁, hp₁⟩ := exists_outward (δ := F.radius / 2) (half_pos hw) (by linarith)
    (by linarith) hx1
  obtain ⟨b₂, hb₂, hp₂⟩ := exists_outward (δ := F.radius / 2) (half_pos hw) (by linarith)
    (by linarith) hx2
  set p : ℝ → ℝ × ℝ := fun τ => (x.1 + τ * (b₁ - x.1), x.2 + τ * (b₂ - x.2)) with hp
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, p τ ∈ cross F.radius := fun τ hτ =>
    mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, h⟩ => ⟨m, by linarith [(hp₁ τ hτ).2 m h]⟩)
      fun ⟨m, h⟩ => ⟨m, by linarith [(hp₂ τ hτ).2 m h]⟩)
  have hcont : ContinuousOn (fun τ => F.torus (p τ)) (Icc 0 1) := fun τ hτ =>
    ((F.torus_isLocalDiffeomorphAt _ (hmem τ hτ)).contMDiffAt.continuousAt.comp
      (by fun_prop : ContinuousAt p τ)).continuousWithinAt
  have hoff : ∀ (r₀ : ℝ), cross r₀ ⊆ cross F.radius → ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ m : ℤ, r₀ ≤ |(p τ).1 - m|) → (∀ m : ℤ, r₀ ≤ |(p τ).2 - m|) →
      F.torus (p τ) ∉ (⋃ j, F.band j '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross r₀ := by
    intro r₀ hr₀ τ hτ h1 h2
    rintro (hm | ⟨y, hy, e⟩)
    · obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 hm
      simp only [mem_ofPred_eq] at hq
      exact F.band_ne_torus j q (by linarith) _ (hmem τ hτ) hqe
    · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective y (hr₀ hy) _ (hmem τ hτ) e
      rcases mem_cross.1 hy with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine (h1 (k - m)).not_gt ?_
        push_cast
        rwa [show (p τ).1 - (k - m) = y.1 - k by linarith]
      · refine (h2 (k - n)).not_gt ?_
        push_cast
        rwa [show (p τ).2 - (k - n) = y.2 - k by linarith]
  refine ⟨(fun τ => F.torus (p τ)) '' Icc 0 1 ∪ O, union_subset ?_ hOO, Or.inr F.base_outside,
    Or.inl ⟨0, by simp, by simp [hp]⟩,
    (isPreconnected_Icc.image _ hcont).union (F.torus (p 1)) ⟨1, by simp, rfl⟩ ?_
      F.outside_isPreconnected⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hoff _ (hsub'.trans hsub) τ hτ (hp₁ τ hτ).1 (hp₂ τ hτ).1
  · refine hoff _ hsub 1 (by simp) (fun m => ?_) fun m => ?_
    · simpa [hp] using hb₁ m
    · simpa [hp] using hb₂ m

/-- A pushed lower circle is smoothly embedded. -/
theorem isSmoothEmbedding_map_comp (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (h.map ∘ F.lower k) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨h1, h2, h3⟩ :=
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (F.lower_isSmoothEmbedding k)
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨h.map.contMDiff.comp h1, h.map.injective.comp h2, fun x => ?_⟩
  rw [mfderiv_comp x (h.map.contMDiff.mdifferentiable (by simp) _)
    (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.map (F.lower k x)) ?_ (h3 x)
  rw [← h.map.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h.map.mfderivToContinuousLinearEquiv (by simp) (F.lower k x)).injective

/-- **The frame with pushed lower circles** and the basepoint at `i` turns. -/
def frame (ha : 0 < a) {i : ℕ} (hi : i ≤ a) : TriangleFrame S t :=
  { F with
    lower := fun k => h.map ∘ F.lower k
    radius := w
    base := pushPoint F w a i
    radius_pos := h.pos
    radius_lt := by linarith [h.le_radius, F.radius_lt, h.pos]
    lower_isSmoothEmbedding := fun k => h.isSmoothEmbedding_map_comp k
    lower_disjoint := fun k k' hne => by
      simpa only [range_comp] using
        (disjoint_image_iff (f := ⇑h.map) h.map.injective).2 (F.lower_disjoint hne)
    torus_isLocalDiffeomorphAt := fun x hx => F.torus_isLocalDiffeomorphAt x
      (mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩)
        fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩))
    torus_injective := fun x hx y hy => F.torus_injective x
      (mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩)
        fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩)) y
      (mem_cross.2 ((mem_cross.1 hy).imp (fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩)
        fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩))
    torus_pos := fun x hx => F.torus_pos x
      (mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩)
        fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩))
    band_ne_torus := fun j p hp x hx => F.band_ne_torus j p hp x
      (mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩)
        fun ⟨m, e⟩ => ⟨m, by linarith [h.le_radius, h.pos]⟩))
    lower_transverse_core := fun k θ j s e => by
      obtain ⟨he, hev⟩ := h.eventually_lower_eq
        (fun p _ => h.band_ne_pushBand j (p := (s, 0)) (by simp) p) e
      rw [show curveVelocity (fun φ => (h.map ∘ F.lower k) (Circle.exp φ)) θ = _ from
        curveVelocity_congr hev]
      exact F.lower_transverse_core k θ j s he
    lower_transverse_meridian := fun k θ v e => by
      obtain ⟨he, hev⟩ := h.eventually_lower_eq
        (fun p hp => h.torus_ne_pushBand (x := (0, v)) (by simp [h.pos.le]) hp) e
      rw [show curveVelocity (fun φ => (h.map ∘ F.lower k) (Circle.exp φ)) θ = _ from
        curveVelocity_congr hev]
      exact F.lower_transverse_meridian k θ v he
    lower_transverse_longitude := h.transverse_longitude
    lower_avoids := fun x hx hy hmem => by
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 hmem
      have hev := h.map_eventuallyEq fun p hp => h.torus_ne_pushBand hx hp
      refine F.lower_avoids x (by linarith [h.le_radius, h.pos])
        (by linarith [h.le_radius, h.pos]) (mem_iUnion.2 ⟨k, u, h.map.injective ?_⟩)
      exact hu.trans hev.self_of_nhds.symm
    lower_avoids_phases := fun j s hs hmem => by
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 hmem
      have hev := h.map_eventuallyEq fun p _ => h.band_ne_pushBand j (p := (s, 0)) (by simp) p
      exact F.lower_avoids_phases j s hs
        (mem_iUnion.2 ⟨k, u, h.map.injective (hu.trans hev.self_of_nhds.symm)⟩)
    lower_isPreconnected := by
      rw [show (circleSet fun k => h.map ∘ F.lower k)ᶜ = h.map '' (circleSet F.lower)ᶜ by
        rw [image_compl_eq (f := ⇑h.map) h.map.bijective]
        simp only [circleSet, image_iUnion, range_comp]]
      exact F.lower_isPreconnected.image _ h.map.continuous.continuousOn
    base_notMem := fun hm => by
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
      exact h.pushPoint_notMem hi ha k u hu
    base_outside := h.pushPoint_outside hi ha
    outside_isPreconnected := h.isPreconnected_outside }

end IsPush

end FloerAnalysis.Winding

end
