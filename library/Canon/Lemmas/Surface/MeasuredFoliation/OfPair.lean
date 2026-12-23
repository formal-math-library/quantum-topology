/-
The measured foliations of a pair given by natural coordinates.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.OfHeights
import Canon.Lemmas.Surface.MeasuredFoliation.Stretch
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The measured foliations of a transverse pair

A transverse pair of measured foliations, given by its natural coordinates, consists of two measured
foliations in terms of transverse arcs: the leaves of the first are the horizontal lines, those of
the second the vertical lines.

## Main definitions and results

* `Surface.TransverseMeasuredFoliations.horizontal`: the horizontal foliation.
* `Surface.TransverseMeasuredFoliations.rotate`: the pair with the two foliations exchanged.
* `Surface.TransverseMeasuredFoliations.IsStretchedBy.exists_isCarriedTo`: the measured foliations
  of a pair that is stretched by a homeomorphism.
-/

open Filter Set Topology

noncomputable section

namespace Surface

/-- Functions with the same squares near a point differ there by a sign. -/
theorem exists_eq_mul_of_sq_eq {X : Type*} [TopologicalSpace X] {u v : X → ℂ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (h : ∀ᶠ w in 𝓝 x, u w ^ 2 = v w ^ 2)
    (h0 : v x ≠ 0) : ∃ σ : ℤˣ, ∀ᶠ w in 𝓝 x, u w = ((σ : ℤ) : ℂ) * v w := by
  have key : ∃ σ : ℤˣ, u x = ((σ : ℤ) : ℂ) * v x :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 h.self_of_nhds).elim (fun h => ⟨1, by simp [h]⟩)
      fun h => ⟨-1, by simp [h]⟩
  obtain ⟨σ, hσ⟩ := key
  have hσ2 : ((σ : ℤ) : ℂ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hσ0 : ((σ : ℤ) : ℂ) ≠ 0 := fun h => by simp [h] at hσ2
  refine ⟨σ, ?_⟩
  have hne : u x + ((σ : ℤ) : ℂ) * v x ≠ 0 := by
    rw [hσ, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hσ0 h0)
  have hs : ContinuousAt (fun w => u w + ((σ : ℤ) : ℂ) * v w) x := by fun_prop
  filter_upwards [h, hs.eventually_ne hne] with w h1 h2
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right h2)
  linear_combination h1 - v w ^ 2 * hσ2

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

namespace TransverseMeasuredFoliations

variable (T : TransverseMeasuredFoliations ι)

/-- Properties near a point of the punctured surface. -/
theorem eventually_nhds_iff (T : TransverseMeasuredFoliations ι) {p : Sbar → Prop} {x : S} :
    (∀ᶠ w in 𝓝 (ι x), p w) ↔ ∀ᶠ w in 𝓝 x, p (ι w) := by
  rw [← T.isOpenEmbedding.map_nhds_eq, eventually_map]

/-- The singular points and the marked points. -/
def special : Set Sbar :=
  ι '' T.singular ∪ (range ι)ᶜ

theorem finite_special : T.special.Finite :=
  (T.finite_singular.image ι).union T.finite_punctures

/-- The other points are in the sources of natural coordinates. -/
theorem exists_chart_of_notMem {q : Sbar} (hq : q ∉ T.special) :
    ∃ x, ι x = q ∧ ∃ e ∈ T.charts, x ∈ e.source := by
  rw [special, mem_union, not_or, mem_compl_iff, not_not] at hq
  obtain ⟨hq, x, rfl⟩ := hq
  exact ⟨x, rfl, T.exists_chart x fun h => hq (mem_image_of_mem _ h)⟩

/-- The natural coordinates of the surface with the marked points: the charts that differ from the
natural coordinates of the pair by signs and constants. -/
def naturalCharts : Set (OpenPartialHomeomorph Sbar ℂ) :=
  {N | ∀ e ∈ T.charts, ∀ x ∈ e.source, ι x ∈ N.source → ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ w in 𝓝 x, N (ι w) = ((σ : ℤ) : ℂ) * e w + c}

variable {T}

theorem lift_mem_naturalCharts {e : OpenPartialHomeomorph S ℂ} (he : e ∈ T.charts) :
    e.lift_openEmbedding T.isOpenEmbedding ∈ T.naturalCharts := fun e' he' x hx hx' => by
  obtain ⟨σ, c, h⟩ :=
    T.compatible e' he' e he x ⟨hx, T.isOpenEmbedding.injective.mem_set_image.1 hx'⟩
  exact ⟨σ, c, by simpa only [OpenPartialHomeomorph.lift_openEmbedding_apply] using h⟩

/-- The imaginary parts of two natural coordinates differ by a sign and a constant. -/
theorem exists_eq_im {N N' : OpenPartialHomeomorph Sbar ℂ} (hN : N ∈ T.naturalCharts)
    (hN' : N' ∈ T.naturalCharts) {q : Sbar} (hq : q ∈ N.source ∩ N'.source) :
    ∃ (ε : ℤˣ) (d : ℝ), ∀ᶠ w in 𝓝 q, (N' w).im = (ε : ℤ) * (N w).im + d := by
  have := T.t2Space
  refine exists_eq_im_of_punctured hq.1
    (Complex.continuous_im.continuousAt.comp (N'.continuousAt hq.2)) ?_
  filter_upwards [nhdsNE_le_cofinite q T.finite_special.compl_mem_cofinite,
    nhdsWithin_le_nhds (N.open_source.mem_nhds hq.1),
    nhdsWithin_le_nhds (N'.open_source.mem_nhds hq.2)] with w hw h1 h2
  obtain ⟨x, rfl, e, he, hx⟩ := T.exists_chart_of_notMem hw
  obtain ⟨σ, c, hc⟩ := hN e he x hx h1
  obtain ⟨σ', c', hc'⟩ := hN' e he x hx h2
  refine ⟨σ' * σ, c'.im - ((σ' * σ : ℤˣ) : ℤ) * c.im, T.eventually_nhds_iff.2 ?_⟩
  filter_upwards [hc, hc'] with z hz hz'
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [hz, hz']
  simp
  linear_combination -((σ' : ℤ) : ℝ) * (e z).im * hσ

variable (T)

/-- Every point without natural coordinates is singular or marked. -/
theorem subset_special : {q | ∀ N ∈ T.naturalCharts, q ∉ N.source} ⊆ T.special :=
  fun q hq => by_contra fun hq' => by
    obtain ⟨x, rfl, e, he, hx⟩ := T.exists_chart_of_notMem hq'
    exact hq _ (lift_mem_naturalCharts he) (mem_image_of_mem ι hx)

/-- The horizontal foliation of a pair. -/
def horizontal : SingularFoliation Sbar where
  singular := {q | ∀ N ∈ T.naturalCharts, q ∉ N.source}
  charts := T.naturalCharts
  finite_singular := T.finite_special.subset T.subset_special
  disjoint_singular N hN := disjoint_left.2 fun q hq hs => hs N hN hq
  exists_chart q hq := by simpa using hq
  sameLevels N hN N' hN' q hq := by
    obtain ⟨ε, d, h⟩ := exists_eq_im hN hN' hq
    obtain ⟨g, hg⟩ := exists_isometryEquiv_eq ε d
    refine (Eventually.prod_mk h h).mono fun p hp => ?_
    dsimp only
    rw [hp.1, hp.2, ← hg, ← hg, g.injective.eq_iff]

variable {T} {q : Sbar} {p : ℕ} {h : OpenPartialHomeomorph Sbar ℂ}

/-- The relation between the natural coordinates and a coordinate at a singular point. -/
theorem exists_sq_eq (hh : ∀ e ∈ T.charts, ∀ x ∈ e.source, ι x ∈ h.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) {N : OpenPartialHomeomorph Sbar ℂ}
    (hN : N ∈ T.naturalCharts) {w : Sbar} (hw : w ∈ N.source ∩ h.source) (hws : w ∉ T.special) :
    ∃ a : ℂ, ∀ᶠ z in 𝓝 w, (N z - a) ^ 2 = h z ^ p := by
  obtain ⟨x, rfl, e, he, hx⟩ := T.exists_chart_of_notMem hws
  obtain ⟨a, ha⟩ := hh e he x hx hw.2
  obtain ⟨σ, c, hc⟩ := hN e he x hx hw.1
  refine ⟨((σ : ℤ) : ℂ) * a + c, T.eventually_nhds_iff.2 ?_⟩
  filter_upwards [ha, hc] with z h1 h2
  have hσ : ((σ : ℤ) : ℂ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [h2, ← h1]
  linear_combination (e z - a) ^ 2 * hσ

variable (T) in
/-- The imaginary parts of natural coordinates are heights of the horizontal foliation. -/
theorem hasHeights_horizontal : T.horizontal.HasHeights where
  compatible N hN N' hN' q hq := by
    obtain ⟨ε, d, h⟩ := exists_eq_im hN hN' hq
    obtain ⟨g, hg⟩ := exists_isometryEquiv_eq ε d
    exact ⟨g, by simpa only [hg] using h⟩
  exists_abs_eq q hq := by
    obtain ⟨p, h, hp, -, hqh, hq0, hh⟩ := T.prongs q (T.subset_special hq)
    have := T.t2Space
    refine ⟨fun w => √((‖h w ^ p‖ - (h w ^ p).re) / 2),
      by simp [hq0, (zero_lt_one.trans_le hp).ne'], ?_⟩
    have hfin := (T.finite_special.subset (sdiff_subset (t := {q}))).isClosed
    filter_upwards [h.open_source.mem_nhds hqh, hfin.isOpen_compl.mem_nhds fun h => h.2 rfl]
      with w hw hwq
    have hc := h.continuousAt hw
    refine ⟨by fun_prop, fun hws => by_contra fun h => hwq ⟨T.subset_special hws, h⟩,
      fun N hN hwN => ?_⟩
    obtain ⟨a, ha⟩ := exists_sq_eq hh hN ⟨hwN, hw⟩ fun hws => hwq ⟨hws, by
      rintro rfl
      exact hq N hN hwN⟩
    refine ⟨a.im, ha.mono fun z hz => ?_⟩
    rw [← Complex.sub_im, abs_im_eq_sqrt hz]

/-- The number of prongs of the horizontal foliation. -/
theorem hasProngs_horizontal (hqh : q ∈ h.source) (hq0 : h q = 0) (hh : ∀ e ∈ T.charts,
      ∀ x ∈ e.source, ι x ∈ h.source → ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) :
    T.horizontal.HasProngs q p := by
  have := T.t2Space
  have hfin := (T.finite_special.subset (sdiff_subset (t := {q}))).isClosed
  refine ⟨h.restrOpen _ hfin.isOpen_compl, ⟨hqh, fun h => h.2 rfl⟩, hq0, fun x hx hxq => ?_⟩
  have hxs : x ∉ T.special := fun h => hx.2 ⟨h, hxq⟩
  obtain ⟨N, hN, hxN⟩ := T.horizontal.exists_chart x fun h => hxs (T.subset_special h)
  obtain ⟨a, ha⟩ := exists_sq_eq hh hN ⟨hxN, hx.1⟩ hxs
  refine ⟨fun w => N w - a, ?_,
    SingularFoliation.hasLevels_of_sameLevels hN hxN (.of_forall fun p => ?_)⟩
  · filter_upwards [ha, N.open_source.mem_nhds hxN] with w hw hw'
    exact ⟨(N.continuousAt hw').sub continuousAt_const, hw⟩
  · dsimp only
    rw [Complex.sub_im, Complex.sub_im, sub_left_inj]

/-- A coordinate with two prongs at a marked point is natural. -/
theorem mem_naturalCharts_of_two (hqh : q ∈ h.source) (hq0 : h q = 0) (hq : q ∉ range ι)
    (hh : ∀ e ∈ T.charts, ∀ x ∈ e.source, ι x ∈ h.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ 2) : h ∈ T.naturalCharts := by
  intro e he x hx hxh
  obtain ⟨a, ha⟩ := hh e he x hx hxh
  have hne : e x - a ≠ 0 := fun h0 => hq ⟨x, h.injOn hxh hqh (by
    have h1 := ha.self_of_nhds
    rw [h0, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff] at h1
    rw [h1, hq0])⟩
  obtain ⟨σ, hσ⟩ := exists_eq_mul_of_sq_eq (u := h ∘ ι) (v := fun w => e w - a)
    ((h.continuousAt hxh).comp T.isOpenEmbedding.continuous.continuousAt)
    ((e.continuousAt hx).sub continuousAt_const) (ha.mono fun _ => Eq.symm) hne
  exact ⟨σ, -((σ : ℤ) : ℂ) * a, hσ.mono fun w hw => hw.trans (by ring)⟩

variable (T) in
/-- The horizontal foliation with the measure of the heights. -/
def measured : MeasuredFoliation (range ι)ᶜ :=
  .ofHeights T.horizontal T.hasHeights_horizontal fun q hq => by
    obtain ⟨p, h, hp, hp', hqh, hq0, hh⟩ := T.prongs q (T.subset_special hq)
    refine ⟨p, ?_, hasProngs_horizontal hqh hq0 hh⟩
    rcases T.subset_special hq with hs | hs
    · exact .inl (hp' hs)
    · have h2 : p ≠ 2 := by
        rintro rfl
        exact hq h (mem_naturalCharts_of_two hqh hq0 hs hh) hqh
      exact (show 3 ≤ p ∨ p = 1 by omega).imp_right fun h => ⟨h, hs⟩

/-! ### The second foliation -/

/-- A chart turned by a right angle. -/
def turn {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ) :
    OpenPartialHomeomorph X ℂ :=
  e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)

theorem turn_apply {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ) (w : X) :
    turn e w = Complex.I * e w :=
  rfl

/-- A coordinate at a singular point for the turned charts. -/
theorem exists_turn (hp : 1 ≤ p) (hqh : q ∈ h.source) (hq0 : h q = 0) (hh : ∀ e ∈ T.charts,
      ∀ x ∈ e.source, ι x ∈ h.source → ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) :
    ∃ h' : OpenPartialHomeomorph Sbar ℂ, q ∈ h'.source ∧ h' q = 0 ∧ ∀ e ∈ turn '' T.charts,
      ∀ x ∈ e.source, ι x ∈ h'.source → ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h' (ι w) ^ p := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hp
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow (zero_lt_one.trans_le hp).ne'] at hω
    exact neg_ne_zero.2 one_ne_zero hω.symm
  refine ⟨h.transHomeomorph (Homeomorph.mulLeft₀ ω hω0), hqh, ?_, ?_⟩
  · show ω * h q = 0
    rw [hq0, mul_zero]
  · rintro _ ⟨e, he, rfl⟩ x hx hx'
    obtain ⟨a, ha⟩ := hh e he x hx hx'
    refine ⟨Complex.I * a, ha.mono fun w hw => ?_⟩
    show (Complex.I * e w - _) ^ 2 = (ω * h (ι w)) ^ p
    rw [mul_pow, hω, ← hw, ← mul_sub, mul_pow, Complex.I_sq]

variable (T) in
/-- The pair with the two foliations exchanged: the coordinates are turned by a right angle. -/
def rotate : TransverseMeasuredFoliations ι where
  t2Space := T.t2Space
  isOpenEmbedding := T.isOpenEmbedding
  finite_punctures := T.finite_punctures
  singular := T.singular
  charts := turn '' T.charts
  finite_singular := T.finite_singular
  disjoint_singular := by
    rintro _ ⟨e, he, rfl⟩
    exact T.disjoint_singular e he
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := T.exists_chart x hx
    exact ⟨_, mem_image_of_mem _ he, hxe⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    obtain ⟨σ, c, h⟩ := T.compatible e he e' he' x hx
    refine ⟨σ, Complex.I * c, h.mono fun w hw => ?_⟩
    rw [turn_apply, turn_apply, hw]
    ring
  prongs q hq := by
    obtain ⟨p, h, hp, hp', hqh, hq0, hh⟩ := T.prongs q hq
    obtain ⟨h', hh'⟩ := exists_turn hp hqh hq0 hh
    exact ⟨p, h', hp, hp', hh'⟩

/-- A natural coordinate turned by a right angle is one of the exchanged pair. -/
theorem turn_mem_rotate {N : OpenPartialHomeomorph Sbar ℂ} (hN : N ∈ T.naturalCharts) :
    turn N ∈ T.rotate.naturalCharts := by
  rintro _ ⟨e, he, rfl⟩ x hx hxN
  obtain ⟨σ, c, h⟩ := hN e he x hx hxN
  refine ⟨σ, Complex.I * c, h.mono fun w hw => ?_⟩
  rw [turn_apply, turn_apply, hw]
  ring

/-- A natural coordinate of the exchanged pair turned by a right angle is one of the pair. -/
theorem turn_mem_of_rotate {N : OpenPartialHomeomorph Sbar ℂ} (hN : N ∈ T.rotate.naturalCharts) :
    turn N ∈ T.naturalCharts := fun e he x hx hxN => by
  obtain ⟨σ, c, h⟩ := hN _ (mem_image_of_mem _ he) x hx hxN
  refine ⟨-σ, Complex.I * c, h.mono fun w hw => ?_⟩
  rw [turn_apply, hw, turn_apply]
  push_cast
  linear_combination ((σ : ℤ) : ℂ) * e w * Complex.I_sq

variable (T) in
/-- The two foliations of a pair are transverse. -/
theorem isTransverseTo_rotate : T.horizontal.IsTransverseTo T.rotate.horizontal where
  singular_eq := Subset.antisymm (fun q hq N hN => hq (turn N) (turn_mem_of_rotate hN))
    fun q hq N hN => hq (turn N) (turn_mem_rotate hN)
  exists_hasProngs q hq := by
    obtain ⟨p, h, hp, -, hqh, hq0, hh⟩ := T.prongs q (T.subset_special hq)
    obtain ⟨h', hqh', hq0', hh'⟩ := exists_turn hp hqh hq0 hh
    exact ⟨p, hasProngs_horizontal hqh hq0 hh, hasProngs_horizontal (T := T.rotate) hqh' hq0' hh'⟩
  exists_chart x hx := by
    obtain ⟨N, hN, hxN⟩ := T.horizontal.exists_chart x hx
    refine ⟨N, hxN, SingularFoliation.hasLevels_im hN hxN, ?_⟩
    simpa only [turn_apply, Complex.I_mul_im] using
      SingularFoliation.hasLevels_im (F := T.rotate.horizontal) (turn_mem_rotate hN) hxN

variable {φ : S ≃ₜ S} {c : ℝ}

/-- A map that stretches a pair stretches the exchanged pair by the inverse factor. -/
theorem IsStretchedBy.rotate (h : T.IsStretchedBy φ c) : T.rotate.IsStretchedBy φ c⁻¹ := by
  refine ⟨h.1, ?_⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
  obtain ⟨σ, τ, a, b, hab⟩ := h.2 e he e' he' x hx hx'
  refine ⟨τ, σ, -b, a, hab.mono fun w hw => ?_⟩
  rw [turn_apply, turn_apply, Complex.I_mul_re, Complex.I_mul_re, Complex.I_mul_im,
    Complex.I_mul_im, hw.1, hw.2, inv_inv]
  exact ⟨by ring, rfl⟩

/-- A map that stretches a pair carries the horizontal measured foliation to itself with its measure
multiplied by the factor. -/
theorem IsStretchedBy.isCarriedTo (hc : 0 < c) (h : T.IsStretchedBy φ c) {ψ : Sbar ≃ₜ Sbar}
    (hψ : ∀ x, ψ (ι x) = ι (φ x)) : T.measured.IsCarriedTo T.measured ψ c := by
  have := T.t2Space
  refine MeasuredFoliation.isCarriedTo_of_isHeight hc T.finite_special fun x hx => ?_
  obtain ⟨x, rfl, e, he, hxe⟩ := T.exists_chart_of_notMem hx
  obtain ⟨e', he', hxe'⟩ := T.exists_chart (φ x) fun hs => by
    rw [← h.1, φ.injective.mem_set_image] at hs
    exact disjoint_left.1 (T.disjoint_singular e he) hxe hs
  refine ⟨_, MeasuredFoliation.isHeight_ofHeights (lift_mem_naturalCharts he')
    (hψ x ▸ mem_image_of_mem ι hxe'), ?_⟩
  obtain ⟨σ, τ, a, b, hab⟩ := h.2 e he e' he' x hxe hxe'
  refine (MeasuredFoliation.isHeight_ofHeights (lift_mem_naturalCharts he)
    (mem_image_of_mem ι hxe)).congr (ε := τ) (d := c * b) (T.eventually_nhds_iff.2 ?_)
  filter_upwards [hab] with w hw
  rw [hψ, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.lift_openEmbedding_apply, hw.2]
  field_simp

/-- **Measured foliations of a pair.** A pair that a map stretches consists of two transverse
measured foliations. The map carries each of them to itself, with its measure multiplied by the
factor and by the inverse factor. -/
theorem IsStretchedBy.exists_isCarriedTo (hc : 0 < c) (h : T.IsStretchedBy φ c) {ψ : Sbar ≃ₜ Sbar}
    (hψ : ∀ x, ψ (ι x) = ι (φ x)) : ∃ F G : MeasuredFoliation (range ι)ᶜ,
      F.IsTransverseTo G.toSingularFoliation ∧ F.IsCarriedTo F ψ c ∧ G.IsCarriedTo G ψ c⁻¹ :=
  ⟨T.measured, T.rotate.measured, T.isTransverseTo_rotate, h.isCarriedTo hc hψ,
    h.rotate.isCarriedTo (inv_pos.2 hc) hψ⟩

end TransverseMeasuredFoliations

end Surface
