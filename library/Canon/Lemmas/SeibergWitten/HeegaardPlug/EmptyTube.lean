/-
Limits of solutions near the short orbit of a plug.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.ExchangedZeros
import Canon.Lemmas.FloerAnalysis.SheetCurves.PolynomialOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# The tube about the short orbit

If the limit of the zeros of a sequence of solutions is empty outside the plug, no curve of it can
come near the short orbit from there. So close to this orbit the limit consists of the orbit alone,
with the same multiplicity at all times, if this holds far down.

## Main results

* `SeibergWitten.HeegaardPlug.eq_zero_of_isolated`: isolated parts of the limit are empty.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.short_zero_eq`: the multiplicity is constant.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.short_eq`: there is nothing else.
-/

open Complex Filter FloerAnalysis Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- A point of a line tends to another one. -/
private theorem tendsto_sub_mul {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    Tendsto (fun t : ℝ => w - t * z) (𝓝[>] 0) (𝓝[≠] w) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _
    (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [hz] using (mem_Ioi.1 ht).ne'

/-- Each point of the tube about the short orbit has coordinates at a time between `0` and `1`. -/
theorem PlugField.exists_tubeMap_eq {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (Z : ℂ)
    {w : ℂ} (hw : ‖w‖ < F.short.radius) : ∃ Z' w' : ℂ, Z'.re = Z.re ∧ Z'.im ∈ Icc 0 1 ∧
      ‖w'‖ = ‖w‖ ∧ F.tubeMap (I * Z', w') = F.tubeMap (I * Z, w) := by
  set ν := F.short.rotation 0 with hν
  have hn (t : ℝ) (w : ℂ) : ‖exp (t * I) * w‖ = ‖w‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h1 (Z w : ℂ) : F.tubeMap (I * Z, w) =
      (Z.re, F.short (Z.im, exp ((Z.im * ν : ℝ) * I) * w)) := by
    simp [PlugField.tubeMap, hν]
  refine ⟨Z - ⌊Z.im⌋ * I, exp ((⌊Z.im⌋ * ν : ℝ) * I) * w, by simp,
    ⟨by simp, by simpa using (Int.fract_lt_one Z.im).le⟩, hn _ _, ?_⟩
  rw [h1, h1]
  refine Prod.ext (by simp) ((F.short.eq_iff _ _ ?_ ?_).2 ⟨?_, ⌊Z.im⌋, ?_⟩)
  · change ‖exp _ * (exp _ * w)‖ < _
    rwa [hn, hn]
  · change ‖exp _ * w‖ < _
    rwa [hn]
  · change exp _ * (exp _ * w) = exp _ * w
    rw [← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, ← add_mul]
    simp
  · simp [F.short_period]

variable {P : PathSequence o} {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ}
  {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

section Planes

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}

/-- The planes near the short orbit. -/
theorem HasPolynomials.tubeMap_mem_plane_iff (hf : HasPolynomials F B E k δ η k₀ f) {σ Z w : ℂ}
    (hw : ‖w‖ < F.short.radius) : F.tubeMap (I * Z, w) ∈ F.plane σ ↔
      exp (2 * π * Z / T) * w / k₀ = exp (2 * π * σ / T) := by
  have h1 : (F.tubeMap (I * Z, w)).1 = Z.re := by simp [PlugField.tubeMap]
  change exp (2 * π / T * (F.tubeMap (I * Z, w)).1) * _ = _ ↔ _
  rw [h1, div_mul_eq_mul_div, hf.winding_tubeMap Z w hw, div_mul_eq_mul_div]

/-- Above, the polynomials are monic of degree `k`. -/
theorem HasPolynomials.monic_exp (hf : HasPolynomials F B E k δ η k₀ f) {Z : ℂ}
    (hZ : 0 < Z.re) :
    (f (exp (-(2 * π * Z)))).Monic ∧ (f (exp (-(2 * π * Z)))).natDegree = k := by
  refine hf.monic _ ?_
  rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
  have : (2 * π * Z : ℂ).re = 2 * π * Z.re := by simp
  rw [neg_re, this]
  have := Real.pi_pos
  nlinarith

/-- Above, the multiplicities of the limit near the short orbit are those of roots. -/
theorem HasPolynomials.short_eq_rootMultiplicity (hf : HasPolynomials F B E k δ η k₀ f)
    {Z w : ℂ} (hZ : 0 < Z.re) (hw : ‖w‖ < F.short.radius / 2) :
    E (I * Z) w =
      (f (exp (-(2 * π * Z)))).rootMultiplicity (exp (2 * π * Z / T) / k₀ * w) := by
  set e := exp (2 * π * Z / T) / k₀ with he
  have he0 : e ≠ 0 := div_ne_zero (exp_ne_zero _) hf.ne_zero
  have h1 : HasDerivAt (fun w => e * w) e w := by simpa using (hasDerivAt_id w).const_mul e
  rw [hf.short_eq Z w hZ hw, ← analyticOrderAt_eval (hf.monic_exp hZ).1.ne_zero,
    ← analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => (f (exp (-(2 * π * Z)))).eval z)
      (g := fun w => e * w) (by fun_prop) (by rwa [h1.deriv])]
  simp only [Function.comp_def, he, div_mul_eq_mul_div]

/-- If the limit contains the short orbit `k` times, it has no other points near it above. -/
theorem HasPolynomials.short_eq_zero (hf : HasPolynomials F B E k δ η k₀ f) {Z w : ℂ}
    (hZ : 0 < Z.re) (hk : E (I * Z) 0 = k) (h0 : w ≠ 0) (hw : ‖w‖ < F.short.radius / 2) :
    E (I * Z) w = 0 := by
  obtain ⟨h1, h2⟩ := hf.monic_exp hZ
  have h3 : f (exp (-(2 * π * Z))) = Polynomial.X ^ k := by
    have h4 := hf.short_eq_rootMultiplicity hZ (w := 0)
      (by simpa using half_pos F.short.radius_pos)
    rw [hk, mul_zero, Nat.cast_inj] at h4
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_X_pow k) h1 ?_
      (by simp [h2])
    simpa [← h4] using (f (exp (-(2 * π * Z)))).pow_rootMultiplicity_dvd 0
  rw [hf.short_eq_rootMultiplicity hZ hw, h3, Nat.cast_eq_zero,
    Polynomial.rootMultiplicity_eq_zero]
  simp [hf.ne_zero, h0]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {D : ℝ}
  (hf : HasPolynomials F B E k δ η k₀ f) (hT : 6 < T)
  (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.IsSteadyAt D (F.backMap q).2 ∧
    P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q)
  (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
    P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
include hf hT hB hE

/-- If the limit has no points on a plane outside the plug, it has none there near the short
orbit. -/
theorem HasPolynomials.short_eq_zero_of_back {σ Z w : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2))
    (h0 : ∀ w, B (2 + I * σ) w = 0) (hw : ‖w‖ < F.short.radius)
    (he : exp (2 * π * σ / T) = exp (2 * π * Z / T) * w / k₀) : E (I * Z) w = 0 := by
  have h1 := (hf.tubeMap_mem_plane_iff hw).2 he.symm
  rw [F.plane_eq_range hT hσ] at h1
  obtain ⟨w', hw'⟩ := h1
  obtain ⟨h2, h3, h4⟩ := hB (2 + I * σ, w') (by
    rw [F.back_source]
    have h2 : 2 - (2 + I * σ).re = σ.im := by simp
    exact ⟨by rw [h2]; constructor <;> linarith [hσ.1, hσ.2],
      fun h => absurd hσ.1 (by simpa [h2] using h)⟩)
  obtain ⟨h5, h6, h7⟩ := hE (I * Z, w) hw
  refine (h7.eq_zero_iff h5 h6.map_nhds).2 ?_
  rw [← hw']
  exact (h4.eq_zero_iff h2 h3.map_nhds).1 (h0 w')

/-- If the limit is empty on some planes outside the plug, no other points of it tend to the short
orbit. -/
theorem HasPolynomials.eventually_short_eq_zero {α β : ℝ} (hαβ : α < β) (hα : 5 / 2 ≤ α)
    (hβ : β ≤ T + 1 / 2) (h0 : ∀ σ : ℂ, σ.im ∈ Ioo α β → ∀ w, B (2 + I * σ) w = 0) (ζ₀ : ℂ) :
    ∀ᶠ x in 𝓝 (ζ₀, (0 : ℂ)), x.2 ≠ 0 → E x.1 x.2 = 0 := by
  have hr := F.short.radius_pos
  have h1 := (hE (ζ₀, 0) (by simpa using hr)).2.2.isSheetCurveAt
  have hO : {ζ : ℂ | |ζ.re - ζ₀.re| < (β - α) / 2} ∈ 𝓝 ζ₀ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hαβ)
  refine ((h1.eventually_exists_ne_zero_or hO).resolve_left fun h2 => ?_).1
  set e : ℂ := k₀ * exp (2 * π / T * ((ζ₀.re + (α + β) / 2 : ℝ) * I)) with he
  have he0 : e ≠ 0 := mul_ne_zero hf.ne_zero (exp_ne_zero _)
  have h3 : Tendsto (fun s : ℝ => (s : ℂ) * e) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _
      (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero (ofReal_ne_zero.2 (mem_Ioi.1 hs).ne') he0
  obtain ⟨s, ⟨⟨ζ, hζ, h4⟩, h5⟩, h6⟩ := ((h3.eventually (h2.and (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds 0 hr)))).and self_mem_nhdsWithin).exists
  have hζ' := abs_lt.1 (show |ζ.re - ζ₀.re| < (β - α) / 2 from hζ)
  have h7 : I * (-I * ζ) = ζ := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have h8 : (-I * ζ + ((T / (2 * π) * Real.log s : ℝ) +
      (ζ₀.re + (α + β) / 2 : ℝ) * I)).im ∈ Ioo α β := by
    simp only [neg_mul, add_im, neg_im, I_mul_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    constructor <;> linarith
  refine h4 (h7 ▸ hf.short_eq_zero_of_back hT hB hE ⟨hα.trans_lt h8.1, h8.2.trans_le hβ⟩ (h0 _ h8)
    (by simpa using h5) ?_)
  have h9 : (2 * π * (-I * ζ + ((T / (2 * π) * Real.log s : ℝ) +
      (ζ₀.re + (α + β) / 2 : ℝ) * I)) / T : ℂ) = 2 * π * (-I * ζ) / T + (Real.log s : ℝ) +
        2 * π / T * ((ζ₀.re + (α + β) / 2 : ℝ) * I) := by
    have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    push_cast
    field_simp
    ring
  rw [h9, exp_add, exp_add, ← ofReal_exp, Real.exp_log h6, he]
  field_simp [hf.ne_zero]

omit hf hT hB in
/-- **Isolated parts of the limit near the short orbit**: let the set `X` be open and closed in the
set of zeros near the short orbit. If no zeros in `X` tend to this orbit, and there are none at
early and at late times, then there are none at all. -/
theorem eq_zero_of_isolated {r : ℝ} (hr : r < F.short.radius) {X : Set (ℝ × M)}
    (hX : ∀ x : ℂ × ℂ, x.2 ≠ 0 → ‖x.2‖ ≤ r → E x.1 x.2 ≠ 0 → ∀ᶠ y in 𝓝 x, E y.1 y.2 ≠ 0 →
      (F.tubeMap y ∈ X ↔ F.tubeMap x ∈ X))
    (h0 : ∀ ζ, ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), x.2 ≠ 0 → F.tubeMap x ∈ X → E x.1 x.2 = 0) {S₁ : ℝ}
    (h1 : ∀ x : ℂ × ℂ, S₁ < |x.1.im| → x.2 ≠ 0 → ‖x.2‖ ≤ r → F.tubeMap x ∈ X → E x.1 x.2 = 0)
    {x : ℂ × ℂ} (hx0 : x.2 ≠ 0) (hx : ‖x.2‖ ≤ r) (hxX : F.tubeMap x ∈ X) : E x.1 x.2 = 0 := by
  by_contra hx1
  let Γ : Set (ℂ × ℂ) := {x | x.2 ≠ 0 ∧ ‖x.2‖ ≤ r ∧ F.tubeMap x ∈ X ∧ E x.1 x.2 ≠ 0}
  let V : Set (ℂ × ℂ) := Γ ∩ (Icc (-1) 0 ×ℂ Icc (-S₁) S₁) ×ˢ closedBall 0 r
  have hs {x : ℂ × ℂ} (hx : ‖x.2‖ ≤ r) : IsSheetCurveAt E x :=
    (hE x (hx.trans_lt hr)).2.2.isSheetCurveAt
  have hV : IsCompact V := by
    have hK : IsCompact ((Icc (-1) 0 ×ℂ Icc (-S₁) S₁) ×ˢ closedBall (0 : ℂ) r) :=
      (isCompact_Icc.reProdIm isCompact_Icc).prod (isCompact_closedBall 0 r)
    refine hK.of_isClosed_subset (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
      inter_subset_right
    by_cases hxK : x ∈ (Icc (-1) 0 ×ℂ Icc (-S₁) S₁) ×ˢ closedBall (0 : ℂ) r
    · have hxr := mem_closedBall_zero_iff.1 hxK.2
      obtain ⟨ζ, w⟩ := x
      obtain rfl | hw0 := eq_or_ne w 0
      · filter_upwards [h0 ζ] with y hy hy' using hy'.1.2.2.2 (hy hy'.1.1 hy'.1.2.2.1)
      by_cases hw : E ζ w = 0
      · filter_upwards [(hs hxr).eventually_eq_zero hw] with y hy hy' using hy'.1.2.2.2 hy
      · filter_upwards [hX (ζ, w) hw0 hxr hw] with y hy hy'
        exact hx ⟨⟨hw0, hxr, (hy hy'.1.2.2.2).1 hy'.1.2.2.1, hw⟩, hxK⟩
    · exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy hy' => hy hy'.2
  -- each zero in `X` has coordinates in a compact set
  have h2 {x : ℂ × ℂ} (hx : x ∈ Γ) : ∃ y ∈ V, y.1.im = x.1.im ∧ ‖y.2‖ = ‖x.2‖ := by
    obtain ⟨hx0, hxr, hxX, hxE⟩ := hx
    obtain ⟨Z, w, h2, h3, h4, h5⟩ := F.exists_tubeMap_eq (-I * x.1) (hxr.trans_lt hr)
    have h6 : I * (-I * x.1) = x.1 := by linear_combination -x.1 * I_mul_I
    rw [h6] at h5
    have h7 : ‖w‖ ≤ r := h4 ▸ hxr
    have h8 : (I * Z).im = x.1.im := by simpa using h2
    refine ⟨(I * Z, w), ⟨⟨norm_ne_zero_iff.1 (h4 ▸ norm_ne_zero_iff.2 hx0), h7, h5 ▸ hxX,
      fun h9 => hxE ?_⟩, ⟨⟨by simpa using h3.2, by simpa using h3.1⟩, ?_⟩,
        mem_closedBall_zero_iff.2 h7⟩, h8, h4⟩
    · obtain ⟨h10, h11, h12⟩ := hE (I * Z, w) (h7.trans_lt hr)
      obtain ⟨h13, h14, h15⟩ := hE x (hxr.trans_lt hr)
      exact (h15.eq_zero_iff h13 h14.map_nhds).2 (h5 ▸ (h12.eq_zero_iff h10 h11.map_nhds).1 h9)
    · change (I * Z).im ∈ Icc (-S₁) S₁
      rw [h8]
      exact abs_le.1 (not_lt.1 fun h9 => hxE (h1 x h9 hx0 hxr hxX))
  -- the one that is nearest to the short orbit, and the lowest one
  obtain ⟨x₀, hx₀, -⟩ := h2 ⟨hx0, hx, hxX, hx1⟩
  obtain ⟨x₁, hx₁, hm₁⟩ := hV.exists_isMinOn ⟨x₀, hx₀⟩ (f := fun x => ‖x.2‖) (by fun_prop)
  obtain ⟨x₂, hx₂, hm₂⟩ := (hV.inter_right (t := {x : ℂ × ℂ | ‖x.2‖ = ‖x₁.2‖}) (isClosed_eq
    (by fun_prop) continuous_const)).exists_isMinOn ⟨x₁, hx₁, rfl⟩ (f := fun x => x.1.im)
      (by fun_prop)
  obtain ⟨h3, h4, h5, h6⟩ := hx₂.1.1
  obtain ⟨O, hO, O', hO', hOX⟩ := mem_nhds_prod_iff.1 (hX x₂ h3 h4 h6)
  obtain h7 | ⟨-, h7 | h7⟩ := (hs h4).eventually_exists_ne_zero_or hO
  · obtain ⟨t, ⟨⟨ζ, hζ, h9⟩, h8⟩, ht⟩ := (((tendsto_sub_mul h3 x₂.2).eventually
      (h7.and (mem_nhdsWithin_of_mem_nhds hO'))).and (Ioo_mem_nhdsGT one_pos)).exists
    have h10 : ‖x₂.2 - t * x₂.2‖ = (1 - t) * ‖x₂.2‖ := by
      rw [← one_sub_mul, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2.le)]
    have h11 : 0 < ‖x₂.2‖ := norm_pos_iff.2 h3
    have h12 : 0 < ‖x₂.2 - t * x₂.2‖ := h10 ▸ mul_pos (sub_pos.2 ht.2) h11
    have h13 : ‖x₂.2 - t * x₂.2‖ < ‖x₂.2‖ := h10 ▸ mul_lt_of_lt_one_left h11 (by linarith [ht.1])
    obtain ⟨x, hx, -, hx'⟩ := h2 (x := (ζ, x₂.2 - t * x₂.2)) ⟨norm_pos_iff.1 h12, h13.le.trans h4,
      (hOX (mk_mem_prod hζ h8) h9).2 h5, h9⟩
    exact ((hm₁ hx).trans_eq hx').not_gt (h13.trans_eq hx₂.2)
  · obtain ⟨t, ⟨h8, h9⟩, ht⟩ := (((tendsto_sub_mul I_ne_zero x₂.1).mono_right
      nhdsWithin_le_nhds |>.eventually (h7.and hO)).and self_mem_nhdsWithin).exists
    obtain ⟨x, hx, hx', hx2⟩ := h2 (x := (x₂.1 - t * I, x₂.2)) ⟨h3, h4,
      (hOX (mk_mem_prod h9 (mem_of_mem_nhds hO')) h8).2 h5, h8⟩
    have h10 := (hm₂ ⟨hx, hx2.trans hx₂.2⟩).trans_eq hx'
    simp only [sub_im, mul_I_im, ofReal_re] at h10
    exact h10.not_gt (sub_lt_self _ ht)
  · exact h6 h7

end Planes

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ}

/-- Points of the limit near the short orbit are limits of points with small spinors. -/
theorem IsPlugSequence.short_eq_zero_iff (h : IsPlugSequence F A D P)
    (hL : HasLimit P (F 0) N B E) {q : ℂ × ℂ} (hq : ‖q.2‖ < (F 0).short.radius) :
    E q.1 q.2 = 0 ↔ ∀ᶠ z in atTop ×ˢ 𝓝 ((F 0).tubeMap q), z.2 ∉ P.smallSet z.1 :=
  (hL.short q hq).eq_zero_iff (h.isSteadyAt_tubeMap hq) (h.isBoxAt_tubeMap hq).map_nhds

/-- If the limit is empty outside the plug, no other points of it tend to the short orbit. -/
theorem IsPlugSequence.eventually_short_eq_zero (h : IsPlugSequence F A D P) (hT : 6 < T)
    (hL : HasLimit P (F 0) N B E) (hf : HasPolynomials (F 0) B E k δ η k₀ f)
    (hB : ∀ ζ : ℂ, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ w, B ζ w = 0) (ζ₀ : ℂ) :
    ∀ᶠ x in 𝓝 (ζ₀, (0 : ℂ)), x.2 ≠ 0 → E x.1 x.2 = 0 :=
  hf.eventually_short_eq_zero hT
    (fun q hq => ⟨h.isSteadyAt (.inl (.inr ((F 0).back.map_source hq))), h.isBoxAt_backMap hq,
      hL.back q hq⟩)
    (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩)
    (by linarith : 5 / 2 < T + 1 / 2) le_rfl le_rfl (fun σ hσ => hB _ (by simpa using hσ)) ζ₀

/-- If the limit is empty outside the plug, it contains the short orbit always equally often. -/
theorem IsPlugSequence.short_zero_eq (h : IsPlugSequence F A D P) (hT : 6 < T)
    (hL : HasLimit P (F 0) N B E) (hf : HasPolynomials (F 0) B E k δ η k₀ f)
    (hB : ∀ ζ : ℂ, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ w, B ζ w = 0) (ζ ζ' : ℂ) :
    E ζ 0 = E ζ' 0 := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun ζ => E ζ 0)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun ζ => ?_) ζ ζ'
  exact (hL.short (ζ, 0) (by simpa using (F 0).short.radius_pos)).isSheetCurveAt.eventually_eq
    (h.eventually_short_eq_zero hT hL hf hB ζ)

/-- If the limit is empty outside the plug and there is nothing but the short orbit near it far
down, then there is never anything else close to it. -/
theorem IsPlugSequence.short_eq_zero (h : IsPlugSequence F A D P) (hT : 6 < T)
    (hL : HasLimit P (F 0) N B E) (hf : HasPolynomials (F 0) B E k δ η k₀ f)
    (hB : ∀ ζ : ℂ, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ w, B ζ w = 0) {S₁ r : ℝ}
    (hr : r < (F 0).short.radius / 2)
    (h1 : ∀ Z w : ℂ, Z.re < -S₁ → w ≠ 0 → ‖w‖ ≤ r → E (I * Z) w = 0)
    (hk : ∀ ζ, E ζ 0 = k) (ζ : ℂ) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ r) : E ζ w = 0 := by
  refine eq_zero_of_isolated (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq,
    hL.short q hq⟩) (hr.trans (half_lt_self (F 0).short.radius_pos)) (X := univ) (x := (ζ, w))
      (fun x _ _ _ => .of_forall fun y _ => .rfl)
        (fun ζ => (h.eventually_short_eq_zero hT hL hf hB ζ).mono fun x hx hx0 _ => hx hx0)
          (S₁ := max S₁ 0) (fun x hx hx0 hxr _ => ?_) hw0 hw trivial
  have h2 : I * (-I * x.1) = x.1 := by linear_combination -x.1 * I_mul_I
  have h3 : (-I * x.1).re = x.1.im := by simp
  rw [← h2]
  obtain h4 | h4 := lt_abs.1 hx
  · exact hf.short_eq_zero (h3 ▸ (le_max_right _ _).trans_lt h4) (hk _) hx0 (hxr.trans_lt hr)
  · exact h1 _ _ (h3 ▸ by linarith [le_max_left S₁ 0]) hx0 hxr

/-- **The short orbit**: if the limit is empty outside the plug and there is nothing but the short
orbit near it far down, then there is never anything else. -/
theorem IsPlugSequence.short_eq (h : IsPlugSequence F A D P) (hT : 6 < T)
    (hL : HasLimit P (F 0) N B E) (hf : HasPolynomials (F 0) B E k δ η k₀ f)
    (hB : ∀ ζ : ℂ, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ w, B ζ w = 0) {S₁ : ℝ}
    (h1 : ∀ Z w : ℂ, Z.re < -S₁ → ‖w‖ ≤ (F 0).short.radius / 2 →
      E (I * Z) w = if w = 0 then (k : ℕ∞) else 0) (ζ : ℂ) {w : ℂ}
    (hw : ‖w‖ ≤ (F 0).short.radius / 2) : E ζ w = if w = 0 then (k : ℕ∞) else 0 := by
  have hr0 : 0 < (F 0).short.radius / 2 := half_pos (F 0).short.radius_pos
  have hZ : ((-S₁ - 1 : ℝ) : ℂ).re < -S₁ := by simp
  have hk (ζ : ℂ) : E ζ 0 = k := by
    rw [h.short_zero_eq hT hL hf hB ζ (I * (-S₁ - 1 : ℝ)), h1 _ _ hZ (by simpa using hr0.le),
      if_pos rfl]
  split_ifs with hw0
  · rw [hw0, hk]
  have key (ζ : ℂ) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < (F 0).short.radius / 2) : E ζ w = 0 :=
    h.short_eq_zero hT hL hf hB hw (fun Z w' hZ hw0 hw' => by
      rw [h1 Z w' hZ (hw'.trans hw.le), if_neg hw0]) hk ζ hw0 le_rfl
  obtain hw' | hw' := hw.lt_or_eq
  · exact key ζ hw0 hw'
  -- lines at the boundary would go on far down
  have hs (ζ : ℂ) : IsSheetCurveAt E (ζ, w) :=
    (hL.short (ζ, w) (hw.trans_lt (half_lt_self (F 0).short.radius_pos))).isSheetCurveAt
  have h2 : IsClopen {ζ | E ζ w = 0} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ζ hζ => ?_),
      isOpen_iff_mem_nhds.2 fun ζ hζ => ?_⟩
    · obtain h3 | ⟨-, h3 | h3⟩ := (hs ζ).eventually_exists_ne_zero_or univ_mem
      · obtain ⟨t, ⟨ζ', -, h4⟩, ht⟩ := (((tendsto_sub_mul hw0 w).eventually h3).and
          (Ioo_mem_nhdsGT one_pos)).exists
        rw [← one_sub_mul] at h4
        have h5 : ‖(1 - t : ℂ)‖ = 1 - t := by
          rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le)]
        refine (h4 (key ζ' (mul_ne_zero ?_ hw0) ?_)).elim
        · exact norm_pos_iff.1 (h5 ▸ sub_pos.2 ht.2)
        · rw [norm_mul, h5, hw']
          exact mul_lt_of_lt_one_left hr0 (by linarith [ht.1])
      · exact h3
      · exact (hζ h3).elim
    · exact (Continuous.prodMk_left w).continuousAt.eventually ((hs ζ).eventually_eq_zero hζ)
  have h3 : I * (-S₁ - 1 : ℝ) ∈ {ζ | E ζ w = 0} := (h1 _ w hZ hw).trans (if_neg hw0)
  exact (h2.eq_univ ⟨_, h3⟩).ge (mem_univ ζ)

end SeibergWitten.HeegaardPlug
