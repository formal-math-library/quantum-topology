import Canon.Other.Proofs.Lemmas.Knot.Framing.ParallelWidth
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.ThinPush
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingBand

/-!
# Crossing sites that fill a band

In a wide site two components run straight along the two sides of the band of size `1/16` at the
origin, with the framings of a crossing site, and nothing else meets the cube of that band. A wide
site is a crossing site of radius `1/64`, and thin pushes of its lower component meet smaller
bands only along the lower side.

## Main results

* `Canon.SpatialFramedLink.WideSite.crossingSite`
* `Canon.SpatialFramedLink.WideSite.exists_isThinWidth`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open BandAxes

namespace SpatialFramedLink

variable {L : SpatialFramedLink} {i j : Fin L.numComponents}

/-- Component `i` runs straight over component `j` along the two sides of the band of size `1/16`
at the origin, with horizontal framings, and nothing else meets the cube of that band. -/
structure WideSite (L : SpatialFramedLink) (i j : Fin L.numComponents) : Prop where
  ne : i ≠ j
  upper_eq : ∀ s, |s| ≤ 1 / 8 →
    L.curve i (1 / 8 + s) = !₂[s, s, 1] ∧ L.framing i (1 / 8 + s) = !₂[1, -1, 0]
  lower_eq : ∀ s, |s| ≤ 1 / 8 →
    L.curve j (1 / 8 + s) = !₂[-s, s, -1] ∧ L.framing j (1 / 8 + s) = !₂[-1, -1, 0]
  clear : ∀ k t, L.curve k t ∈ crossingBand 0 (1 / 16) '' bandCube →
    ∃ s, |s| ≤ 1 / 8 ∧ ∃ m : ℤ, t = 1 / 8 + s + m ∧ (k = i ∨ k = j)

/-- The pushes of component `j` by at most `σ` embed an annulus which meets the cube of the band
of size `1/32` at the origin only along the lower side, and the square of the band of size `1/16`
only at the component itself. -/
structure IsThinWidth (L : SpatialFramedLink) (j : Fin L.numComponents) (σ : ℝ) : Prop where
  pos : 0 < σ
  independent : ∀ a, |a| ≤ σ → ∀ t,
    LinearIndependent ℝ ![deriv (L.pushOff j a) t, L.framing j t]
  injective : ∀ a b, |a| ≤ σ → |b| ≤ σ → ∀ t u, L.pushOff j a t = L.pushOff j b u →
    a = b ∧ ∃ m : ℤ, u = t + m
  ne_curve : ∀ k, k ≠ j → ∀ a, |a| ≤ σ → ∀ t u, L.pushOff j a t ≠ L.curve k u
  lower : ∀ a, |a| ≤ σ → ∀ t, L.pushOff j a t ∈ crossingBand 0 (1 / 32) '' bandCube →
    ∃ s, |s| ≤ 1 / 8 ∧ ∃ m : ℤ, t = 1 / 8 + s + m
  notMem_square : ∀ a, |a| ≤ σ → a ≠ 0 → ∀ t,
    L.pushOff j a t ∉ crossingBand 0 (1 / 16) '' bandSquare

namespace WideSite

variable (h : L.WideSite i j) {κ ε : ℝ}

include h

/-- A point of the upper side in the coordinates of a moved band. -/
lemma upper_band (hκ : 0 < κ) {s : ℝ} (hs : |s| ≤ 1 / 8) (m : ℤ) :
    crossingBand (-ε, -ε) κ !₂[-1, (s + ε) / κ, 0] = L.curve i (1 / 8 + s + m) := by
  have hp := (L.periodic i).int_mul m (1 / 8 + s)
  rw [mul_one] at hp
  rw [hp, (h.upper_eq s hs).1, crossingBand_upper _ _ (by simp)]
  ext k
  fin_cases k <;> simp [mul_div_cancel₀ _ hκ.ne']

/-- A point of a pushed lower side in the coordinates of a moved band. -/
lemma lower_band (hκ : 0 < κ) {s : ℝ} (hs : |s| ≤ 1 / 8) (m : ℤ) (a : ℝ) :
    crossingBand (-ε, -ε) κ !₂[1, -s / κ, (a - ε) / (2 * κ / 5)] =
      L.pushOff j a (1 / 8 + s + m) := by
  have hp := (L.periodic_pushOff j a).int_mul m (1 / 8 + s)
  rw [mul_one] at hp
  rw [hp, pushOff, (h.lower_eq s hs).1, (h.lower_eq s hs).2, crossingBand_lower _ _ (by simp)]
  ext k
  fin_cases k <;>
    simp [mul_div_cancel₀ _ hκ.ne', mul_div_cancel₀ _ (show (2 * κ / 5) ≠ 0 by positivity)] <;>
    ring

omit h in
/-- A moved band in a larger one at the origin. -/
lemma mem_band {κ' : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε) (hle : κ + 3 * ε ≤ κ') {q : E3}
    (hq : q ∈ bandCube) :
    crossingBand (-ε, -ε) κ q ∈ crossingBand 0 κ' '' bandCube := by
  obtain ⟨q', hq', -, e⟩ := exists_crossingBand_eq 0 hκ hε hle hq
  exact ⟨q', hq', by simpa using e⟩

/-- Where component `i` meets the cube of a moved band. -/
lemma band_upper (hκ : 0 < κ) (hε : 0 ≤ ε) (hle : κ + 3 * ε ≤ 1 / 16) {q : E3}
    (hq : q ∈ bandCube) {t : ℝ} (e : crossingBand (-ε, -ε) κ q = L.curve i t) :
    q ∈ bandSide (-1) := by
  obtain ⟨s, hs, m, rfl, -⟩ := h.clear i t (e ▸ mem_band hκ hε hle hq)
  have hq' := (isBandChart_crossingBand hκ).injective (e.trans (h.upper_band hκ hs m).symm)
  refine ⟨?_, hq 1, ?_⟩ <;> simp [hq']

/-- The components other than `i` and `j` miss the cube of a moved band. -/
lemma band_other (hκ : 0 < κ) (hε : 0 ≤ ε) (hle : κ + 3 * ε ≤ 1 / 16) {k : Fin L.numComponents}
    (hki : k ≠ i) (hkj : k ≠ j) {q : E3} (hq : q ∈ bandCube) (t : ℝ) :
    crossingBand (-ε, -ε) κ q ≠ L.curve k t := fun e => by
  obtain ⟨s, -, m, -, hk⟩ := h.clear k t (e ▸ mem_band hκ hε hle hq)
  exact hk.elim hki hkj

/-- The height of a push of component `j` in the cube of a small moved band. -/
lemma band_lower {σ : ℝ} (hσ : L.IsThinWidth j σ) (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hle : κ + 3 * ε ≤ 1 / 32) {a : ℝ} (ha : |a| ≤ σ) {q : E3} (hq : q ∈ bandCube) {t : ℝ}
    (e : crossingBand (-ε, -ε) κ q = L.pushOff j a t) :
    q 0 = 1 ∧ q 2 = (a - ε) / (2 * κ / 5) := by
  obtain ⟨s, hs, m, rfl⟩ := hσ.lower a ha t (e ▸ mem_band hκ hε hle hq)
  have hq' := (isBandChart_crossingBand hκ).injective (e.trans (h.lower_band hκ hs m a).symm)
  constructor <;> simp [hq']

/-- Where component `j` meets the cube of a band at the origin. -/
lemma band_lower_zero (hκ : 0 < κ) (hle : κ ≤ 1 / 16) {q : E3} (hq : q ∈ bandCube) {t : ℝ}
    (e : crossingBand 0 κ q = L.curve j t) : q ∈ bandSide 1 := by
  have e' : crossingBand (-(0 : ℝ), -(0 : ℝ)) κ q = L.curve j t := by
    rwa [neg_zero, Prod.mk_zero_zero]
  obtain ⟨s, hs, m, rfl, -⟩ :=
    h.clear j t (e' ▸ mem_band hκ le_rfl (by linarith) hq)
  have hq' := (isBandChart_crossingBand hκ).injective
    (e'.trans (show L.curve j (1 / 8 + s + m) = L.pushOff j 0 (1 / 8 + s + m) by simp [pushOff])
      |>.trans (h.lower_band hκ hs m 0).symm)
  refine ⟨?_, hq 1, ?_⟩ <;> simp [hq']

/-- The lower component runs along the lower side of the band at the origin. -/
lemma preimage_lower :
    crossingBand 0 (1 / 16) ⁻¹' range (L.curve j) ∩ bandCube = bandSide 1 := by
  ext q
  refine ⟨fun ⟨⟨t, ht⟩, hq⟩ => h.band_lower_zero (by norm_num) le_rfl hq ht.symm,
    fun ⟨h0, h1, h2⟩ => ?_⟩
  refine ⟨⟨1 / 8 + -(q 1 / 16) + (0 : ℤ), ?_⟩, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩
  have hq : q = !₂[1, -(-(q 1 / 16)) / (1 / 16), (0 - 0) / (2 * (1 / 16) / 5)] := by
    ext k
    fin_cases k <;> simp [h0, h2]
  have := h.lower_band (κ := 1 / 16) (ε := 0) (by norm_num)
    (s := -(q 1 / 16)) (by rw [abs_neg, abs_div]; linarith) 0 0
  rw [← hq, neg_zero, Prod.mk_zero_zero] at this
  rw [this]
  simp [pushOff]

/-- The framing of the lower component along the lower side of the band at the origin. -/
lemma framing_lower {q : E3} (hq : q ∈ bandSquare) {t : ℝ}
    (e : crossingBand 0 (1 / 16) q = L.curve j t) :
    L.framing j t = (40 : ℝ) • Skein.Slide.chartVertical (crossingBand 0 (1 / 16)) q := by
  have hq0 : q 0 = 1 := (h.band_lower_zero (by norm_num) le_rfl hq.1 e).1
  obtain ⟨s, hs, m, rfl, -⟩ := h.clear j t ⟨q, hq.1, e⟩
  have hp := (L.isFraming j).periodic.int_mul m (1 / 8 + s)
  rw [mul_one] at hp
  rw [hp, (h.lower_eq s hs).2, chartVertical_crossingBand (by norm_num), hq0,
    turn_of_ge (by norm_num), smul_smul]
  norm_num

/-- A wide site is a crossing site. -/
def crossingSite : L.CrossingSite i j 0 (1 / 64) where
  upper := 1 / 8
  lower := 1 / 8
  ne := h.ne
  pos := by norm_num
  upper_eq s hs := by simpa using h.upper_eq s (hs.trans (by norm_num))
  lower_eq s hs := by simpa using h.lower_eq s (hs.trans (by norm_num))
  clear k t ht hz := by
    rw [sub_zero] at ht
    obtain ⟨hx, hy⟩ := norm_prod_le_iff.1 ht
    change |L.curve k t 0| ≤ 1 / 64 at hx
    change |L.curve k t 1| ≤ 1 / 64 at hy
    set x := L.curve k t
    set c := turn (-x 2)
    have hc := abs_le.1 (abs_turn_le (-x 2))
    have hx' := abs_le.1 hx
    have hy' := abs_le.1 hy
    have hb : ∀ {u : ℝ}, |u| ≤ 1 / 32 → |u / (1 + c ^ 2)| ≤ 1 / 32 := fun {u} hu => by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + c ^ 2)]
      exact (div_le_self (abs_nonneg u) (by nlinarith [sq_nonneg c])).trans hu
    have hu : |x 0 + c * x 1| ≤ 1 / 32 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hv : |c * x 0 - x 1| ≤ 1 / 32 := by
      rw [abs_le]
      constructor <;> nlinarith
    obtain ⟨s, hs, m, hm, hk⟩ := h.clear k t ⟨!₂[-x 2, 16 * ((x 0 + c * x 1) / (1 + c ^ 2)),
      40 * ((c * x 0 - x 1) / (1 + c ^ 2))], fun l => by
        have h1 := hb hu
        have h2 := hb hv
        fin_cases l <;> simp [abs_mul] <;> linarith,
      crossingBand_eq_iff.2 ⟨by simp [x], by simp [c, x], by simp [c, x]; ring⟩⟩
    have hs' : |s| ≤ 1 / 64 := by
      have hper : L.curve k t = L.curve k (1 / 8 + s) := by
        rw [hm]
        simpa using (L.periodic k).int_mul m (1 / 8 + s)
      rcases hk with rfl | rfl
      · change |L.curve k t 0| ≤ 1 / 64 at hx
        rw [hper, (h.upper_eq s hs).1] at hx
        simpa using hx
      · change |L.curve k t 0| ≤ 1 / 64 at hx
        rw [hper, (h.lower_eq s hs).1] at hx
        simpa using hx
    rcases hk with rfl | rfl
    exacts [⟨s, hs', m, .inl ⟨rfl, hm⟩⟩, ⟨s, hs', m, .inr ⟨rfl, hm⟩⟩]

/-- The pushes of the lower component are thin for all small widths. -/
theorem exists_isThinWidth : ∃ σ, L.IsThinWidth j σ := by
  have hsimple : IsSimpleLoop (L.curve j) :=
    ⟨(L.smooth j).continuous, L.periodic j, fun s t e => (L.eq_imp j j s t e).2⟩
  have hfract : ∀ a t, L.pushOff j a (Int.fract t) = L.pushOff j a t := fun a t => by
    have := (L.periodic_pushOff j a).sub_int_mul_eq (⌊t⌋) (x := t)
    rwa [mul_one] at this
  have hcont : Continuous fun z : ℝ × ℝ => L.pushOff j z.1 z.2 :=
    (L.contDiff_uncurry_pushOff j).continuous
  have hne : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ k, k ≠ j → ∀ t u, L.pushOff j a t ≠ L.curve k u := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact .of_forall fun a h => (h hk).elim
    have key : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        L.pushOff j a w.1 ≠ L.curve k w.2 := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w _ => ?_
      refine (((hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
        ((L.smooth k).continuous.comp (continuous_snd.comp continuous_snd))).continuousAt
        |>.eventually_ne (x := ((0 : ℝ), w)) (y := 0) ?_).mono fun z hz e => hz (sub_eq_zero.2 e)
      exact sub_ne_zero.2 fun e => hk (L.eq_imp j k w.1 w.2
        (by simpa [pushOff] using e)).1.symm
    filter_upwards [key] with a ha _ t u e
    refine ha (Int.fract t, Int.fract u) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ ?_
    rw [hfract, e]
    have := (L.periodic k).sub_int_mul_eq (⌊u⌋) (x := u)
    rw [mul_one] at this
    exact this.symm
  have hlow : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t, L.pushOff j a t ∈ crossingBand 0 (1 / 32) '' bandCube →
      ∃ s, |s| ≤ 1 / 8 ∧ ∃ m : ℤ, t = 1 / 8 + s + m := by
    have key : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        L.pushOff j a t ∈ crossingBand 0 (1 / 32) '' bandCube →
          ∃ s, |s| ≤ 1 / 8 ∧ ∃ m : ℤ, t = 1 / 8 + s + m := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      by_cases hm : L.curve j t ∈ crossingBand 0 (1 / 32) '' bandCube
      swap
      · have hclosed : IsClosed (crossingBand 0 (1 / 32) '' bandCube) :=
          (isCompact_bandCube.image (isBandChart_crossingBand (by norm_num)).smooth.continuous)
            |>.isClosed
        filter_upwards [(hcont.continuousAt (x := ((0 : ℝ), t))).eventually_mem
          (hclosed.isOpen_compl.mem_nhds (by simpa [pushOff] using hm))] with z hz hz'
        exact absurd hz' hz
      obtain ⟨q, hq, e⟩ := hm
      obtain ⟨q', hq', -, e'⟩ := exists_crossingBand_eq 0 (κ := 1 / 32) (κ' := 1 / 16) (ε := 0)
        (by norm_num) le_rfl (by norm_num) hq
      obtain ⟨s, hs, m, hm, -⟩ := h.clear j t ⟨q', hq', by
        rw [e', ← e]; congr 2 <;> simp⟩
      have hq1 : q = !₂[1, -s / (1 / 32), (0 - 0) / (2 * (1 / 32) / 5)] := by
        refine (isBandChart_crossingBand (p := 0) (by norm_num : (0 : ℝ) < 1 / 32)).injective
          (e.trans ?_)
        have := h.lower_band (κ := 1 / 32) (ε := 0) (by norm_num) hs m 0
        rw [neg_zero, Prod.mk_zero_zero] at this
        rw [this, hm]
        simp [pushOff]
      have hs' : |s| ≤ 1 / 16 := by
        have := hq 1
        simp [hq1, abs_mul] at this
        linarith
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 16))] with z hz _
      refine ⟨s + (z.2 - t), ?_, m, by rw [hm]; ring⟩
      rw [Metric.mem_ball, Real.dist_eq] at hz
      exact (abs_add_le _ _).trans (by linarith)
    filter_upwards [key] with a ha t ht
    obtain ⟨s, hs, m, e⟩ := ha (Int.fract t) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (by rwa [hfract])
    exact ⟨s, hs, m + ⌊t⌋, by push_cast; rw [Int.fract] at e; linarith⟩
  have hsquare : ∀ᶠ a in 𝓝 (0 : ℝ), a ≠ 0 → ∀ t,
      L.pushOff j a t ∉ crossingBand 0 (1 / 16) '' bandSquare := by
    have hφ := isBandChart_crossingBand (p := 0) (κ := 1 / 16) (by norm_num)
    have := hφ.eventually_push_notMem_square hsimple ((L.smooth j).of_le (by simp))
      (L.deriv_ne_zero j) h.preimage_lower (isCompact_singleton (x := ()))
      (U := fun z => L.framing j z.2.2)
      (fun _ _ t => ((L.isFraming j).smooth.continuous.comp (by fun_prop)).continuousAt)
      (fun _ _ t => (L.isFraming j).periodic t) (fun _ _ t q hq e => ?_)
    · filter_upwards [this] with a ha ha0 t
      exact ha ha0 () rfl t
    · refine ⟨‖fderiv ℝ (crossingBand 0 (1 / 16)) q (EuclideanSpace.single 2 1)‖ * 40,
        mul_ne_zero (norm_ne_zero_iff.2 (hφ.vertical_ne q)) (by norm_num), ?_⟩
      rw [IsBandChart.vertical, smul_smul, mul_assoc, mul_comm (40 : ℝ), ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (hφ.vertical_ne q)), one_mul]
      exact h.framing_lower hq e
  obtain ⟨η, hη, hinj⟩ := Metric.eventually_nhds_iff.1 (L.eventually_pushOff_injective j)
  obtain ⟨ν, hν, hall⟩ := Metric.eventually_nhds_iff.1
    ((L.eventually_linearIndependent_pushOff j).and (hne.and (hlow.and hsquare)))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min η ν / 2 := ⟨_, rfl⟩
  have hpos : 0 < σ := hσ ▸ half_pos (lt_min hη hν)
  have hlt : ∀ {a}, |a| ≤ σ → dist a (0 : ℝ) < ν := fun {a} ha => by
    rw [Real.dist_eq, sub_zero]
    linarith [min_le_right η ν, lt_min hη hν]
  exact ⟨σ, hpos, fun a ha => (hall (hlt ha)).1, fun a b ha hb => hinj (y := (a, b)) (by
      rw [Prod.dist_eq]
      simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
      exact max_lt (by linarith [min_le_left η ν]) (by linarith [min_le_left η ν])),
    fun k hk a ha => (hall (hlt ha)).2.1 k hk, fun a ha => (hall (hlt ha)).2.2.1,
    fun a ha => (hall (hlt ha)).2.2.2⟩

end WideSite

end SpatialFramedLink

end Canon

end
