/-
Stars of the special points of a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.Continuation
import Canon.Lemmas.Surface.FlatCover.Germs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Stars of special points

The quarters of two special points meet only at equal distances from one and the same special
point, and the centre of a natural disc lies outside the stars of smaller radius. A point which lies in no star of a given radius has
a translate in one of finitely many chart discs; hence there are finitely many quarters up to
deck transformations, and every segment soon leaves the small stars.

* `Surface.FlatCover.exists_eqOn_comp_affine`: comparison of two natural maps at equal values.
* `Surface.FlatCover.OutsideStars`, `outsideStars_of_isNatural`, `exists_finite_cover`.
* `Surface.FlatCover.IsHSeg.exists_outsideStars`, `exists_finite_quarters`.
-/

open Complex Filter Topology Set Metric

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X}

/-- A smaller quarter disc lies in a larger one. -/
theorem quarterDisc_mono {s t : ℝ} (h : s ≤ t) : quarterDisc s ⊆ quarterDisc t :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le h⟩

namespace FlatCover

/-- Two natural maps with a common value differ near it by a sign and a translation, and they do
so on every preconnected set around it. -/
theorem exists_eqOn_comp_affine [T2Space X] {f F : ℂ → X} {U L : Set ℂ}
    (hf : IsNatural D.charts f U) (hF : IsNatural D.charts F L) {w z : ℂ} (hw : w ∈ U)
    (hz : z ∈ L) (h : f w = F z) :
    ∃ σ : ℤˣ, ∀ S ⊆ L, IsPreconnected S → z ∈ S →
      MapsTo (fun v => ((σ : ℤ) : ℂ) * (v - z) + w) S U →
      EqOn F (fun v => f (((σ : ℤ) : ℂ) * (v - z) + w)) S := by
  obtain ⟨e, he, σ₂, c₂, hs, hev₂⟩ := hF z hz
  obtain ⟨σ₁, c₁, hev₁⟩ := D.exists_reading hf hw he (h ▸ hs)
  refine ⟨σ₁ * σ₂, fun S hSL hS hzS hm => ?_⟩
  have hA : IsNatural D.charts
      (fun v => f ((((σ₁ * σ₂ : ℤˣ) : ℤ) : ℂ) * (v - z) + w)) S := by
    have := hf.comp_affine (U := S) (σ₁ * σ₂) (w - (((σ₁ * σ₂ : ℤˣ) : ℤ) : ℂ) * z)
      fun v hv => by
        convert hm hv using 1
        ring
    refine this.congr fun v _ => ?_
    ring_nf
  refine D.eqOn_of_eventuallyEq (hF.mono hSL) hA hS hzS ?_
  have ht : Tendsto (fun v => (((σ₁ * σ₂ : ℤˣ) : ℤ) : ℂ) * (v - z) + w) (𝓝[S] z) (𝓝[U] w) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) z w (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hm)
  have h0 : ((σ₁ : ℤ) : ℂ) * w + c₁ = ((σ₂ : ℤ) : ℂ) * z + c₂ := by
    rw [← (hev₁.self_of_nhdsWithin hw).2, ← (hev₂.self_of_nhdsWithin hz).2, h]
  filter_upwards [hev₂.filter_mono (nhdsWithin_mono z hSL), ht.eventually hev₁]
    with v ⟨hv, hv'⟩ ⟨hu, hu'⟩
  refine e.injOn hv hu ?_
  rw [hv', hu']
  push_cast
  linear_combination -((σ₂ : ℤ) : ℂ) * (v - z) * sign_mul_self σ₁ - h0

/-- A point in the source of a chart is regular. -/
theorem point_ne_of_mem_source {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) {x : X}
    (hx : x ∈ e.source) (q : D.Special) : D.point q ≠ some x :=
  fun h => D.notMem_source q x h e he hx

/-- A value of a natural map is regular. -/
theorem point_ne_of_isNatural {f : ℂ → X} {U : Set ℂ} (hf : IsNatural D.charts f U) {w : ℂ}
    (hw : w ∈ U) (q : D.Special) : D.point q ≠ some (f w) := by
  obtain ⟨e, he, -, -, hs, -⟩ := hf w hw
  exact point_ne_of_mem_source he hs q

/-- A point of a horizontal segment is regular. -/
theorem IsHSeg.point_ne {g : ℝ → X} {s : Set ℝ} (h : D.IsHSeg g s) {t : ℝ} (ht : t ∈ s)
    (q : D.Special) : D.point q ≠ some (g t) := by
  simpa using point_ne_of_isNatural h (mem_image_of_mem ofReal ht) q

/-- A translate of a regular point is regular. -/
theorem point_ne_smul {x : X} (hx : ∀ q, D.point q ≠ some x) (γ : G) (q : D.Special) :
    D.point q ≠ some (γ • x) := fun h => by
  obtain ⟨q', -, -, hp, -⟩ := D.smul_quarter γ⁻¹ q
  rw [h, Option.map_some, inv_smul_smul] at hp
  exact hx q' hp

/-- A point of a star is a point of a quarter with positive real coordinate at the same
distance. -/
theorem exists_re_pos (q : D.Special) (k : ℤ) {z : ℂ} (hz : z ∈ quarterDisc D.radius) :
    ∃ (k' : ℤ) (z' : ℂ), z' ∈ quarterDisc D.radius ∧ 0 < z'.re ∧ ‖z'‖ = ‖z‖ ∧
      D.quarter q k' z' = D.quarter q k z := by
  rcases hz.1.eq_or_lt with h | h
  · have e : z = (z.im : ℂ) * I := Complex.ext (by simp [← h]) (by simp)
    have him : 0 < z.im := hz.2.1.lt_of_ne fun h' =>
      hz.2.2.1 (Complex.ext (by simp [← h]) (by simp [← h']))
    have hn : ‖z‖ = z.im := by
      rw [e]
      simp [abs_of_pos him]
    have hlt : z.im < D.radius := hn ▸ hz.2.2.2
    refine ⟨k + 1, (z.im : ℂ), ⟨by simpa using him.le, by simp, by simp [him.ne'],
      by simpa [abs_of_pos him] using hlt⟩, by simpa using him,
      by rw [hn]; simp [abs_of_pos him], ?_⟩
    rw [← D.quarter_glue q k z.im him hlt, ← e]
  · exact ⟨k, z, hz, h, rfl, rfl⟩

/-- Stars meet only at equal distances from the same special point. -/
theorem quarter_eq_quarter {q q' : D.Special} {k k' : ℤ} {z z' : ℂ}
    (hz : z ∈ quarterDisc D.radius) (hz' : z' ∈ quarterDisc D.radius)
    (h : D.quarter q k z = D.quarter q' k' z') : q = q' ∧ ‖z‖ = ‖z'‖ := by
  obtain ⟨k₁, z₁, hm₁, hp₁, hn₁, e₁⟩ := exists_re_pos q k hz
  obtain ⟨k₂, z₂, hm₂, hp₂, hn₂, e₂⟩ := exists_re_pos q' k' hz'
  obtain ⟨hq, rfl, -⟩ := D.quarter_injective q q' k₁ k₂ z₁ z₂ hm₁ hm₂ hp₁ hp₂ (by rw [e₁, e₂, h])
  exact ⟨hq, hn₁.symm.trans hn₂⟩

/-- Quarters whose indices differ by a multiple of the period are equal. -/
theorem quarter_eq_of_dvd (q : D.Special) {k k' : ℤ} (h : (D.period q : ℤ) ∣ k' - k) :
    D.quarter q k' = D.quarter q k := by
  obtain ⟨n, hn⟩ := h
  have hp : Function.Periodic (D.quarter q) (D.period q : ℤ) := D.quarter_periodic q
  calc D.quarter q k' = D.quarter q (k + n * (D.period q : ℤ)) := by
        rw [mul_comm, ← hn, add_sub_cancel]
    _ = D.quarter q k := hp.int_mul n k

/-- A regular point which lies in no star of radius `s`. -/
def OutsideStars (D : FlatCover G X) (s : ℝ) (x : X) : Prop :=
  (∀ q, D.point q ≠ some x) ∧ ∀ q k, ∀ z ∈ quarterDisc s, D.quarter q k z ≠ x

/-- The deck transformations preserve being outside the stars. -/
theorem OutsideStars.smul {s : ℝ} {x : X} (h : D.OutsideStars s x) (hs : s ≤ D.radius) (γ : G) :
    D.OutsideStars s (γ • x) := by
  refine ⟨point_ne_smul h.1 γ, fun q k z hz e => ?_⟩
  obtain ⟨q', n, -, -, hq⟩ := D.smul_quarter γ⁻¹ q
  refine h.2 q' (k + n) z hz ?_
  rw [← hq k z (quarterDisc_mono hs hz), e, inv_smul_smul]

/-- Exchanging the foliations does not move the stars. -/
theorem outsideStars_rotate {s : ℝ} {x : X} : D.rotate.OutsideStars s x ↔ D.OutsideStars s x := by
  refine and_congr Iff.rfl ⟨fun h q k z hz => ?_, fun h q k z hz => h q (k - 1) z hz⟩
  have := h q (k + 1) z hz
  simp only [FlatCover.rotate, add_sub_cancel_right] at this
  exact this

/-- A point of a star is outside the smaller stars. -/
theorem outsideStars_quarter (q : D.Special) (k : ℤ) {z : ℂ} (hz : z ∈ quarterDisc D.radius)
    {s : ℝ} (hs : s ≤ ‖z‖) : D.OutsideStars s (D.quarter q k z) := by
  refine ⟨fun q' h => D.quarter_ne_point q k hz h rfl, fun q' k' z' hz' e => ?_⟩
  have hle : s ≤ D.radius := hs.trans hz.2.2.2.le
  obtain ⟨-, hn⟩ := quarter_eq_quarter (quarterDisc_mono hle hz') hz e
  exact absurd hz'.2.2.2 (by rw [hn]; exact hs.not_gt)

/-- On each radius the half disc is a radius of one of its two quarters. -/
theorem exists_halfMap_eq_quarter (q : D.Special) (j : ℤ) {w : ℂ}
    (hw : w ∈ halfDisc D.radius) : ∃ (k : ℤ) (z : ℂ), z ∈ quarterDisc D.radius ∧ ‖z‖ = ‖w‖ ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → D.halfMap q j (u * w) = D.quarter q k (u * z) := by
  rcases le_total 0 w.re with h | h
  · refine ⟨2 * j, w, ⟨h, hw.1, hw.2.1, hw.2.2⟩, rfl, fun u hu _ => if_pos ?_⟩
    simpa using mul_nonneg hu.le h
  · refine ⟨2 * j + 1, w / I, ⟨by simpa [div_I] using hw.1, by simpa [div_I] using h,
      div_ne_zero hw.2.1 I_ne_zero, by simpa using hw.2.2⟩, by simp, fun u hu hu1 => ?_⟩
    have hm : (u : ℂ) * w ∈ halfDisc D.radius := by
      refine ⟨by simpa using mul_nonneg hu.le hw.1, mul_ne_zero (by simpa using hu.ne') hw.2.1, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans_lt hw.2.2
    rw [D.halfMap_of_re_nonpos hm (by simpa using mul_nonpos_of_nonneg_of_nonpos hu.le h),
      mul_div_assoc]

/-- **The centre of a natural disc lies outside the stars of smaller radius.** -/
theorem outsideStars_of_isNatural [T2Space X] {f : ℂ → X} {w : ℂ} {R s : ℝ}
    (hf : IsNatural D.charts f (ball w R)) (hR : 0 < R) (hs : s ≤ R) (hs' : s ≤ D.radius) :
    D.OutsideStars s (f w) := by
  refine ⟨point_ne_of_isNatural hf (mem_ball_self hR), fun q k z hz e => ?_⟩
  obtain ⟨j, w₀, hws, e₀⟩ := D.exists_halfMap_eq q k hs' hz
  have hw₀ : w₀ ∈ halfDisc D.radius := ⟨hws.1, hws.2.1, hws.2.2.trans_le hs'⟩
  obtain ⟨k', z', hz', -, hP⟩ := exists_halfMap_eq_quarter q j hw₀
  have hwR : ‖w₀‖ < R := hws.2.2.trans_le hs
  set L := (fun u : ℝ => (u : ℂ) * w₀) '' Ioc 0 1
  have hL : L ⊆ halfDisc D.radius := image_subset_iff.2 fun u hu => by
    refine ⟨by simpa using mul_nonneg hu.1.le hw₀.1,
      mul_ne_zero (by simpa using hu.1.ne') hw₀.2.1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hw₀.2.2
  have h1 : w₀ ∈ L := ⟨1, ⟨one_pos, le_rfl⟩, by simp⟩
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hf ((D.isNatural_halfMap q j).mono hL)
    (mem_ball_self hR) h1 (e.symm.trans e₀.symm)
  have hdist : ∀ u ∈ Ioc (0 : ℝ) 1,
      ((σ : ℤ) : ℂ) * ((u : ℂ) * w₀ - w₀) + w ∈ closedBall w ‖w₀‖ := fun u hu => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_mul,
      show (u : ℂ) * w₀ - w₀ = ((u - 1 : ℝ) : ℂ) * w₀ by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2])]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simpa using mul_le_of_le_one_left (norm_nonneg w₀) (by linarith [hu.1] : -(u - 1) ≤ 1)
  have hsub : closedBall w ‖w₀‖ ⊆ ball w R := closedBall_subset_ball hwR
  have heq := hσ L Subset.rfl (isPreconnected_Ioc.image _ (by fun_prop)) h1
    (forall_mem_image.2 fun u hu => hsub (hdist u hu))
  have hlim : Tendsto (fun u : ℝ => (u : ℂ) * z') (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hquad : ∀ u ∈ Ioc (0 : ℝ) 1, (u : ℂ) * z' ∈ quarterDisc D.radius := fun u hu => by
    refine ⟨by simpa using mul_nonneg hu.1.le hz'.1, by simpa using mul_nonneg hu.1.le hz'.2.1,
      mul_ne_zero (by simpa using hu.1.ne') hz'.2.2.1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hz'.2.2.2
  have hK : IsCompact (f '' closedBall w ‖w₀‖) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hf.continuousOn.mono hsub)
  have hin : ∀ u ∈ Ioc (0 : ℝ) 1, D.quarter q k' (u * z') ∈ f '' closedBall w ‖w₀‖ :=
    fun u hu => by
      rw [← hP u hu.1 hu.2, heq (mem_image_of_mem _ hu)]
      exact mem_image_of_mem _ (hdist u hu)
  rcases hq : D.point q with _ | x
  · obtain ⟨s', hs'', hK'⟩ := D.eventually_notMem_compact q hq _ hK
    obtain ⟨u, hu, hus⟩ := (hmem.and (hlim.eventually (ball_mem_nhds 0 hs''))).exists
    exact hK' k' _ ⟨(hquad u hu).1, (hquad u hu).2.1, (hquad u hu).2.2.1,
      by simpa using hus⟩ (hin u hu)
  · have h2 := (D.tendsto_point q x hq k').comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (hmem.mono hquad))
    obtain ⟨v, hv, hvx⟩ := hK.isClosed.mem_of_tendsto h2 (hmem.mono hin)
    exact point_ne_of_isNatural hf (hsub hv) q (hvx ▸ hq)

/-- A limit of points outside stars of fixed radius is regular. -/
theorem point_ne_of_mem_closure {s : ℝ} (hs : 0 < s) {x : X}
    (hx : x ∈ closure {y | D.OutsideStars s y}) (q : D.Special) : D.point q ≠ some x := by
  intro hq
  have hpos : 0 < min s (D.radius / 2) := lt_min hs (half_pos D.radius_pos)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx _ (D.mem_nhds_point q x hq (min s (D.radius / 2))
    ⟨hpos, (min_le_right _ _).trans_lt (half_lt_self D.radius_pos)⟩)
  rcases hy with rfl | hy
  · exact hy'.1 q hq
  · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact hy'.2 q k z (quarterDisc_mono (min_le_left _ _) hz) rfl

/-- **Finitely many chart discs.** Each point outside the stars of radius `s` has a translate in
one of finitely many chart discs, which can be taken small. -/
theorem exists_finite_cover [T2Space X] {s η : ℝ} (hs : 0 < s) (hs' : s ≤ D.radius) (hη : 0 < η) :
    ∃ (T : Finset X) (e : X → OpenPartialHomeomorph X ℂ) (r : X → ℝ),
      (∀ p ∈ T, e p ∈ D.charts ∧ p ∈ (e p).source ∧ 0 < r p ∧ r p ≤ η ∧
        ball (e p p) (8 * r p) ⊆ (e p).target) ∧
      ∀ x, D.OutsideStars s x → ∃ p ∈ T, ∃ γ : G, γ • x ∈ (e p).source ∧
        e p (γ • x) ∈ ball (e p p) (r p) := by
  classical
  obtain ⟨K, hK, hKs⟩ := D.exists_compact s hs
  set K' := K ∩ closure {y | D.OutsideStars s y}
  have hloc : ∀ p : X, ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), p ∈ K' →
      e ∈ D.charts ∧ p ∈ e.source ∧ 0 < r ∧ r ≤ η ∧ ball (e p) (8 * r) ⊆ e.target := fun p => by
    by_cases hp : p ∈ K'
    · obtain ⟨e, he, hpe⟩ := D.exists_chart p (point_ne_of_mem_closure hs hp.2)
      obtain ⟨r, hr, hre⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hpe))
      exact ⟨e, min (r / 8) η, fun _ => ⟨he, hpe, lt_min (by positivity) hη, min_le_right _ _,
        (ball_subset_ball (by linarith [min_le_left (r / 8) η])).trans hre⟩⟩
    · exact ⟨⟨⟨⟨fun _ => 0, fun _ => p, ∅, ∅, by simp, by simp, by simp, by simp⟩,
        continuousOn_empty _, continuousOn_empty _⟩, isOpen_empty, isOpen_empty⟩,
        1, fun h => absurd h hp⟩
  choose e r her using hloc
  obtain ⟨T, hTK⟩ := (hK.inter_right isClosed_closure).elim_nhds_subcover'
    (fun p _ => (e p).source ∩ (e p) ⁻¹' ball (e p p) (r p))
    fun p hp => ((e p).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨(her p hp).2.1, mem_ball_self (her p hp).2.2.1⟩
  refine ⟨T.image (↑), e, r, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hp
    exact her _ p'.2
  · rcases hKs x with ⟨γ, hγ⟩ | ⟨q, k, z, -, hz, hqz⟩
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 (hTK ⟨hγ, subset_closure (hx.smul hs' γ)⟩)
      exact ⟨p, Finset.mem_image_of_mem _ hp, γ, h⟩
    · exact absurd hqz (hx.2 q k z hz)

/-- **Escape from the stars.** A horizontal segment soon leaves the small stars. -/
theorem IsHSeg.exists_outsideStars [T2Space X] {g : ℝ → X} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : 10 * ρ ≤ D.radius) (hg : D.IsHSeg g (Icc (t₀ - 5 * ρ) (t₀ + 5 * ρ))) :
    ∃ t ∈ Icc (t₀ - 5 * ρ) (t₀ + 5 * ρ), D.OutsideStars (2 * ρ) (g t) := by
  have ht₀ : t₀ ∈ Icc (t₀ - 5 * ρ) (t₀ + 5 * ρ) := ⟨by linarith, by linarith⟩
  by_cases hout : D.OutsideStars (2 * ρ) (g t₀)
  · exact ⟨t₀, ht₀, hout⟩
  obtain ⟨q, k, z, hz, hgz⟩ : ∃ q k, ∃ z ∈ quarterDisc (2 * ρ), D.quarter q k z = g t₀ := by
    by_contra! h
    exact hout ⟨hg.point_ne ht₀, h⟩
  obtain ⟨j, w₀, hws, e₀⟩ := D.exists_halfMap_eq q k (by linarith : 2 * ρ ≤ D.radius) hz
  have hw₀ : w₀ ∈ halfDisc D.radius := ⟨hws.1, hws.2.1, hws.2.2.trans_le (by linarith)⟩
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D.isNatural_halfMap q j) hg hw₀
    (mem_image_of_mem ofReal ht₀) (by simp [e₀, hgz])
  -- the direction in which the real coordinate moves away from zero
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, |v| = 4 * ρ ∧ 0 ≤ v * w₀.re := by
    rcases le_total 0 w₀.re with h | h
    · exact ⟨4 * ρ, abs_of_pos (by linarith), mul_nonneg (by linarith) h⟩
    · exact ⟨-(4 * ρ), by rw [abs_neg, abs_of_pos (by linarith)],
        mul_nonneg_of_nonpos_of_nonpos (by linarith) h⟩
  set u : ℝ → ℝ := fun a => t₀ + ((σ : ℤ) : ℝ) * (a * v)
  have hu : ∀ a ∈ Icc (0 : ℝ) 1, u a ∈ Icc (t₀ - 5 * ρ) (t₀ + 5 * ρ) := fun a ha => by
    have : |((σ : ℤ) : ℝ) * (a * v)| ≤ 5 * ρ := by
      rw [abs_mul, abs_mul, hv, abs_of_nonneg ha.1, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 σ.isUnit]
      push_cast
      nlinarith [ha.2]
    rw [abs_le] at this
    exact ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  have hA : ∀ a, ((σ : ℤ) : ℂ) * ((u a : ℂ) - t₀) + w₀ = ((a * v : ℝ) : ℂ) + w₀ := fun a => by
    simp only [u]
    push_cast
    linear_combination ((a : ℂ) * v) * sign_mul_self σ
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, ((a * v : ℝ) : ℂ) + w₀ ∈ halfDisc D.radius := fun a ha => by
    refine ⟨by simpa using hw₀.1, fun h => ?_, ?_⟩
    · have h1 : w₀.re = -(a * v) := by
        have := congrArg Complex.re h
        simp at this
        linarith
      have h2 : w₀.im = 0 := by simpa using congrArg Complex.im h
      have h3 : w₀.re = 0 := by nlinarith [mul_self_nonneg w₀.re, mul_nonneg ha.1 hv']
      exact hw₀.2.1 (Complex.ext h3 h2)
    · refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hv, abs_of_nonneg ha.1]
      nlinarith [hws.2.2, ha.2]
  have heq := hσ (ofReal '' (u '' Icc 0 1))
    (image_mono (image_subset_iff.2 hu))
    ((isPreconnected_Icc.image u (by fun_prop)).image _ continuous_ofReal.continuousOn)
    ⟨t₀, ⟨0, by simp, by simp [u]⟩, rfl⟩
    (forall_mem_image.2 (forall_mem_image.2 fun a ha => by simpa only [hA] using hmem a ha))
  refine ⟨u 1, hu 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  have h1 := heq (mem_image_of_mem _ (mem_image_of_mem u (right_mem_Icc.2 zero_le_one)))
  simp only [ofReal_re, hA] at h1
  rw [h1]
  obtain ⟨k', z', hz', hn', hP⟩ :=
    exists_halfMap_eq_quarter q j (hmem 1 ⟨zero_le_one, le_rfl⟩)
  have h11 := hP 1 one_pos le_rfl
  simp only [ofReal_one, one_mul] at h11 hn' ⊢
  rw [h11]
  refine outsideStars_quarter q k' hz' (hn' ▸ le_trans ?_ (abs_re_le_norm _))
  rw [add_re, ofReal_re]
  rcases abs_choice v with h | h <;> rw [hv] at h
  · have : 0 ≤ w₀.re := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : w₀.re ≤ 0 := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- A vertical segment soon leaves the small stars. -/
theorem IsVSeg.exists_outsideStars [T2Space X] {g : ℝ → X} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : 10 * ρ ≤ D.radius) (hg : D.IsVSeg g (Icc (t₀ - 5 * ρ) (t₀ + 5 * ρ))) :
    ∃ t ∈ Icc (t₀ - 5 * ρ) (t₀ + 5 * ρ), D.OutsideStars (2 * ρ) (g t) := by
  have h : D.rotate.IsHSeg (fun t => g (-t)) (Icc (-t₀ - 5 * ρ) (-t₀ + 5 * ρ)) :=
    isHSeg_rotate.2 (by simpa [sub_eq_add_neg, add_comm, Set.neg_Icc] using hg)
  obtain ⟨t, ht, ho⟩ := IsHSeg.exists_outsideStars (D := D.rotate) hρ hρ' h
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, outsideStars_rotate.1 ho⟩

/-- **There are finitely many quarters up to deck transformations.** -/
theorem exists_finite_quarters [T2Space X] :
    ∃ F : Set (D.Special × ℤ), F.Finite ∧ ∀ q k, ∃ γ : G, ∃ p ∈ F,
      ∀ z ∈ quarterDisc D.radius, γ • D.quarter q k z = D.quarter p.1 p.2 z := by
  classical
  set a := D.radius / 8
  have ha : 0 < a := div_pos D.radius_pos (by norm_num)
  have har : D.radius = 8 * a := by simp only [a]; ring
  set c : ℂ := (a : ℂ) + (a : ℂ) * I
  have hcre : c.re = a := by simp [c]
  have hcim : c.im = a := by simp [c]
  have hc : c ∈ quarterDisc D.radius := by
    refine ⟨by linarith, by linarith, fun h => by simp [h] at hcre; linarith, ?_⟩
    refine (norm_le_abs_re_add_abs_im c).trans_lt ?_
    rw [hcre, hcim, abs_of_pos ha]
    linarith
  obtain ⟨T, e, r, hT, hcov⟩ := exists_finite_cover (D := D) ha (by linarith)
    (show (0 : ℝ) < a / 4 by linarith)
  -- two quarters with centres in one chart disc are equal
  have key : ∀ p ∈ T, ∀ q₁ k₁ q₂ k₂,
      (D.quarter q₁ k₁ c ∈ (e p).source ∧ e p (D.quarter q₁ k₁ c) ∈ ball (e p p) (r p)) →
      (D.quarter q₂ k₂ c ∈ (e p).source ∧ e p (D.quarter q₂ k₂ c) ∈ ball (e p p) (r p)) →
      ∀ z, D.quarter q₂ k₂ z = D.quarter q₁ k₁ z := by
    rintro p hp q₁ k₁ q₂ k₂ ⟨hs₁, hb₁⟩ ⟨hs₂, hb₂⟩
    obtain ⟨he, -, hr, hrη, hsub⟩ := hT p hp
    have hI : (I : ℂ) ^ k₁ ≠ 0 := zpow_ne_zero _ I_ne_zero
    have hsub' : ball (e p (D.quarter q₁ k₁ c)) (2 * r p) ⊆ (e p).target :=
      (ball_subset_ball' (by rw [mem_ball] at hb₁; linarith)).trans hsub
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D.quarter_natural q₁ k₁)
      ((D.isNatural_symm he).mono hsub') (mem_image_of_mem _ hc)
      (mem_ball_self (by linarith : 0 < 2 * r p))
      (by rw [mul_div_cancel_left₀ _ hI, (e p).left_inv hs₁])
    set b : ℂ → ℂ := fun v => ((σ : ℤ) : ℂ) * (v - e p (D.quarter q₁ k₁ c)) / I ^ k₁ + c
    have hb : ∀ v ∈ ball (e p (D.quarter q₁ k₁ c)) (2 * r p),
        b v ∈ quarterDisc D.radius ∧ 0 < (b v).re := fun v hv => by
      have hd : ‖b v - c‖ < a := by
        simp only [b, add_sub_cancel_right, norm_div, norm_mul, norm_zpow, norm_I, one_zpow, div_one]
        rw [mem_ball, dist_eq_norm] at hv
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using hv.trans_le (by linarith)
      have h1 := (abs_re_le_norm _).trans_lt hd
      have h2 := (abs_im_le_norm _).trans_lt hd
      rw [sub_re, hcre, abs_lt] at h1
      rw [sub_im, hcim, abs_lt] at h2
      refine ⟨⟨by linarith, by linarith, fun h => by simp [h] at h1, ?_⟩, by linarith⟩
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    have hmul : ∀ v, ((σ : ℤ) : ℂ) * (v - e p (D.quarter q₁ k₁ c)) + I ^ k₁ * c =
        I ^ k₁ * b v := fun v => by
      simp only [b, mul_add, mul_div_cancel₀ _ hI]
    have heq := hσ _ Subset.rfl (convex_ball _ _).isPreconnected
      (mem_ball_self (by linarith)) fun v hv => ⟨b v, (hb v hv).1, (hmul v).symm⟩
    have h₂ : e p (D.quarter q₂ k₂ c) ∈ ball (e p (D.quarter q₁ k₁ c)) (2 * r p) := by
      rw [mem_ball] at hb₁ hb₂ ⊢
      linarith [dist_triangle_right (e p (D.quarter q₂ k₂ c)) (e p (D.quarter q₁ k₁ c)) (e p p)]
    have h := heq h₂
    simp only [(e p).left_inv hs₂, hmul, mul_div_cancel_left₀ _ hI] at h
    obtain ⟨rfl, -, hk⟩ := D.quarter_injective q₂ q₁ k₂ k₁ c _ hc (hb _ h₂).1
      (hcre.symm ▸ ha) (hb _ h₂).2 h
    exact fun z => by rw [quarter_eq_of_dvd q₂ hk]
  set P : X → Set (D.Special × ℤ) := fun p =>
    {x | D.quarter x.1 x.2 c ∈ (e p).source ∧ e p (D.quarter x.1 x.2 c) ∈ ball (e p p) (r p)}
  refine ⟨⋃ p ∈ T, if h : (P p).Nonempty then {h.some} else ∅, T.finite_toSet.biUnion fun p _ => ?_,
    fun q k => ?_⟩
  · split_ifs <;> simp
  · obtain ⟨p, hp, γ, hγ⟩ := hcov _ (outsideStars_quarter q k hc (s := a)
      (hcre ▸ re_le_norm c))
    obtain ⟨q', n, -, -, hq⟩ := D.smul_quarter γ q
    rw [hq k c hc] at hγ
    have hne : (P p).Nonempty := ⟨(q', k + n), hγ⟩
    exact ⟨γ, hne.some, mem_biUnion hp (by simp [dif_pos hne]), fun z hz =>
      (hq k z hz).trans (key p hp _ _ q' (k + n) hne.some_mem hγ z)⟩

end FlatCover

end Surface
