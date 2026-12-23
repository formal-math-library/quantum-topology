import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking

/-!
# The framing numbers of a band sum with given caps

The winding of a function along a band sum is the sum of the windings along the two curves, both
with positive sign. So the framing number of the band sum is the sum of the two framing numbers
and twice the linking number.

## Main results

* `Canon.AreSpliceable.eq_add_of_hasLogShift`: the winding along a spliced curve.
* `Canon.Skein.Slide.SlideData.IsSumLink.framingNumber_eq`: the framing number of the band sum.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology Real

namespace Canon

/-- The winding along a spliced curve is the sum of the windings along the two curves, for a
function with a logarithm on a set containing the caps and the short arcs between them. -/
theorem AreSpliceable.eq_add_of_hasLogShift {X : Type*} [TopologicalSpace X] {a b c d : ℝ → X}
    (h : AreSpliceable a b c d) (ha : Continuous a) (hb : Continuous b)
    (hs : Continuous (bandSplice a b c d)) {g Λ : X → ℂ} {Q : Set X} (hΛ : ContinuousOn Λ Q)
    (heΛ : ∀ x ∈ Q, Complex.exp (Λ x) = g x)
    (qa : ∀ u ∈ Icc (1 / 16 : ℝ) (3 / 16), a u ∈ Q)
    (qb : ∀ u ∈ Icc (1 / 16 : ℝ) (3 / 16), b u ∈ Q)
    (qc : ∀ u ∈ Icc (0 : ℝ) (1 / 16), c u ∈ Q) (qd : ∀ u ∈ Icc (0 : ℝ) (1 / 16), d u ∈ Q)
    {k₁ k₂ k : ℤ} (w₁ : HasLogShift (fun t => g (a t)) k₁)
    (w₂ : HasLogShift (fun t => g (b t)) k₂)
    (w : HasLogShift (fun t => g (bandSplice a b c d t)) k) : k = k₁ + k₂ := by
  obtain ⟨θ₁, hθ₁, e₁, p₁⟩ := w₁
  obtain ⟨θ₂, hθ₂, e₂, p₂⟩ := w₂
  obtain ⟨θ, hθ, e, p⟩ := w
  simp only at e e₁ e₂
  set s := bandSplice a b c d
  have hraw : ∀ t ∈ Ico (0 : ℝ) 1, s t = spliceRaw a b c d (15 / 8 * t) := fun t ht =>
    periodicContinuation_eq one_pos _ ht
  have sa : ∀ t ∈ Icc (0 : ℝ) (7 / 15), s t = a (15 / 8 * t + 3 / 16) := fun t ⟨t0, t1⟩ => by
    rw [hraw t ⟨t0, by linarith⟩, spliceRaw, if_pos (by linarith)]
  have sc : ∀ t ∈ Icc (7 / 15 : ℝ) (1 / 2), s t = c (15 / 8 * t - 7 / 8) := fun t ⟨t0, t1⟩ => by
    rcases t0.eq_or_lt with rfl | t0
    · rw [sa _ ⟨by norm_num, le_rfl⟩, show (15 / 8 * (7 / 15) + 3 / 16 : ℝ) = 1 / 16 + 0 + 1 by
        norm_num, h.periodic_left, h.left_cap 0 (by norm_num)]
      norm_num
    · rw [hraw t ⟨by linarith, by linarith⟩, spliceRaw, if_neg (by linarith),
        if_pos (by linarith)]
  have sb : ∀ t ∈ Icc (1 / 2 : ℝ) (29 / 30), s t = b (15 / 8 * t - 3 / 4) := fun t ⟨t0, t1⟩ => by
    rcases t0.eq_or_lt with rfl | t0
    · rw [sc _ ⟨by norm_num, le_rfl⟩, show (15 / 8 * (1 / 2) - 7 / 8 : ℝ) = 1 / 16 + 0 by norm_num,
        h.cap_right 0 (by norm_num)]
      norm_num
    · rw [hraw t ⟨by linarith, by linarith⟩, spliceRaw, if_neg (by linarith),
        if_neg (by linarith), if_pos (by linarith)]
  have sd : ∀ t ∈ Icc (29 / 30 : ℝ) 1, s t = d (15 / 8 * t - 29 / 16) := fun t ⟨t0, t1⟩ => by
    rcases t0.eq_or_lt with rfl | t0
    · rw [sb _ ⟨by norm_num, le_rfl⟩, show (15 / 8 * (29 / 30) - 3 / 4 : ℝ) = 1 / 16 + 0 + 1 by
        norm_num, h.periodic_right, h.right_cap 0 (by norm_num)]
      norm_num
    rcases t1.eq_or_lt with rfl | t1
    · rw [show s 1 = s 0 by simpa using bandSplice_periodic (a := a) (b := b) (c := c) (d := d) 0,
        sa 0 ⟨le_rfl, by norm_num⟩, show (15 / 8 * 1 - 29 / 16 : ℝ) = 1 / 16 + 0 by norm_num,
        h.cap_left 0 (by norm_num)]
      norm_num
    · rw [hraw t ⟨by linarith, t1⟩, spliceRaw, if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith)]
  -- outside the set the logarithms grow alike
  have along : ∀ {f : ℝ → X} {η : ℝ → ℂ}, Continuous η → (∀ t, Complex.exp (η t) = g (f t)) →
      ∀ {o x y : ℝ}, x ≤ y → (∀ t ∈ Icc x y, s t = f (15 / 8 * t + o)) →
      θ y - θ x = η (15 / 8 * y + o) - η (15 / 8 * x + o) := by
    intro f η hη eη o x y hxy hf
    have hd : Continuous fun t => θ t - η (15 / 8 * t + o) := hθ.sub (hη.comp (by fun_prop))
    have := eqOn_const_of_exp_eq (c := 1) isPreconnected_Icc (hd.continuousOn (s := Icc x y))
      (fun t ht => by
        rw [Complex.exp_sub, e, eη, hf t ht, div_self]
        exact eη _ ▸ Complex.exp_ne_zero _)
      x (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy)
    linear_combination -this
  have A := along hθ₁ e₁ (o := 3 / 16) (x := 0) (y := 7 / 15) (by norm_num) sa
  have B := along hθ₂ e₂ (o := -(3 / 4)) (x := 1 / 2) (y := 29 / 30) (by norm_num) sb
  -- the rest lies in the set
  have Za : logExcess Λ a θ₁ (1 / 16) (3 / 16) = 0 :=
    logExcess_eq_zero (h := g) ha hθ₁ e₁ hΛ heΛ (by norm_num) qa
  have Zb : logExcess Λ b θ₂ (1 / 16) (3 / 16) = 0 :=
    logExcess_eq_zero (h := g) hb hθ₂ e₂ hΛ heΛ (by norm_num) qb
  have Zc : logExcess Λ s θ (7 / 15) (1 / 2) = 0 :=
    logExcess_eq_zero (h := g) hs hθ e hΛ heΛ (by norm_num) fun t ht => by
      rw [sc t ht]; exact qc _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have Zd : logExcess Λ s θ (29 / 30) 1 = 0 :=
    logExcess_eq_zero (h := g) hs hθ e hΛ heΛ (by norm_num) fun t ht => by
      rw [sd t ht]; exact qd _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have v₁ : s (7 / 15) = a (1 / 16) := by
    rw [sa _ ⟨by norm_num, le_rfl⟩, show (15 / 8 * (7 / 15) + 3 / 16 : ℝ) = 1 / 16 + 1 by norm_num,
      h.periodic_left]
  have v₂ : s (1 / 2) = b (3 / 16) := by rw [sb _ ⟨le_rfl, by norm_num⟩]; norm_num
  have v₃ : s (29 / 30) = b (1 / 16) := by
    rw [sb _ ⟨by norm_num, le_rfl⟩, show (15 / 8 * (29 / 30) - 3 / 4 : ℝ) = 1 / 16 + 1 by norm_num,
      h.periodic_right]
  have v₄ : s 1 = a (3 / 16) := by
    rw [show s 1 = s 0 by simpa using bandSplice_periodic (a := a) (b := b) (c := c) (d := d) 0,
      sa 0 ⟨le_rfl, by norm_num⟩]
    norm_num
  rw [show (15 / 8 * (7 / 15) + 3 / 16 : ℝ) = 1 / 16 + 1 by norm_num, p₁,
    show (15 / 8 * 0 + 3 / 16 : ℝ) = 3 / 16 by norm_num] at A
  rw [show (15 / 8 * (29 / 30) + -(3 / 4) : ℝ) = 1 / 16 + 1 by norm_num, p₂,
    show (15 / 8 * (1 / 2) + -(3 / 4) : ℝ) = 3 / 16 by norm_num] at B
  have tot : θ 1 = θ 0 + k * (2 * π * Complex.I) := by simpa using p 0
  simp only [logExcess, v₁, v₂, v₃, v₄] at Za Zb Zc Zd
  refine Int.cast_injective (α := ℂ)
    (mul_right_cancel₀ (b := 2 * π * Complex.I) (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_)
  push_cast
  linear_combination A + B + Zc + Zd - Za - Zb - tot

namespace Skein.Slide.SlideData

variable {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)

open SpatialFramedLink

/-- The chart of a band is a band chart. -/
lemma isBandChart : IsBandChart D.φ := ⟨D.smooth_chart, D.injective_chart, D.injective_fderiv⟩

/-- The first curve runs through the cube along the side `x = -1`. -/
lemma preimage_range_a : D.φ ⁻¹' range D.a ∩ bandCube = bandSide (-1) := by
  ext q
  refine ⟨fun ⟨⟨t, ht⟩, hq⟩ => D.cube_a t q hq ht.symm, fun ⟨h0, h1, h2⟩ =>
    ⟨⟨(q 1 + 2) / 16, ?_⟩, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩⟩
  rw [(D.side_a _ ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩).1]
  congr 1
  ext k
  fin_cases k <;> simp [h0, h2]
  ring

/-- The second curve runs through the cube along the side `x = 1`. -/
lemma preimage_range_b : D.φ ⁻¹' range D.b ∩ bandCube = bandSide 1 := by
  ext q
  refine ⟨fun ⟨⟨t, ht⟩, hq⟩ => D.cube_b t q hq ht.symm, fun ⟨h0, h1, h2⟩ =>
    ⟨⟨(2 - q 1) / 16, ?_⟩, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩⟩
  rw [(D.side_b _ ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h1).1]⟩).1]
  congr 1
  ext k
  fin_cases k <;> simp [h0, h2]
  ring

/-- A point of the plane of the band with small coordinates is in the middle square. -/
lemma mem_bandSquare_side {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ bandSquare :=
  ⟨fun k => by fin_cases k <;> simp [hx, hy], by simp⟩

variable {c d : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A cap lies in the middle square of the band up to its end. -/
lemma _root_.Canon.IsBandCap.mem_bandSquare (hc : IsBandCap c) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 16)) : c u ∈ bandSquare ∧ -c u ∈ bandSquare := by
  suffices c u ∈ bandCube ∧ -c u ∈ bandCube from
    ⟨⟨this.1, hc.apply_two u⟩, ⟨this.2, by simp [hc.apply_two]⟩⟩
  rcases hu.2.eq_or_lt with rfl | h
  · rw [hc.eq_of_ge _ (by norm_num)]
    constructor <;> intro k <;> fin_cases k <;> norm_num
  · exact hc.mem_cube ⟨hu.1, h⟩

variable (hc : IsBandCap c) (hd : IsBandCap d)
include hc hd

/-- The winding along the band sum is the sum of those along the two curves. -/
theorem addsWindings_sumCurve : AddsWindings D.φ D.a D.b (D.sumCurve c d) 1 1 := by
  intro h h0 hcont k₁ k₂ k w₁ w₂ w
  obtain ⟨Λ, hΛ, heΛ⟩ := D.isBandChart.exists_log h0 hcont
  have hk : k = k₁ + k₂ :=
    (D.areSpliceable hc hd).eq_add_of_hasLogShift (g := fun p => h p.1) (Λ := fun p => Λ p.1)
      (Q := Prod.fst ⁻¹' (D.φ '' bandSquare))
      (D.smooth_a.prodMk D.smooth_va).continuous (D.smooth_b.prodMk D.smooth_vb).continuous
      (D.contDiff_sumBand hc hd).continuous
      (hΛ.comp continuous_fst.continuousOn fun p hp => hp) (fun p hp => heΛ p.1 hp)
      (fun u ⟨u0, u1⟩ => ⟨_, mem_bandSquare_side (by norm_num)
          (abs_le.2 ⟨by linarith, by linarith⟩),
        (D.side_a u ⟨by linarith, by linarith⟩).1.symm⟩)
      (fun u ⟨u0, u1⟩ => ⟨_, mem_bandSquare_side (by norm_num)
          (abs_le.2 ⟨by linarith, by linarith⟩),
        (D.side_b u ⟨by linarith, by linarith⟩).1.symm⟩)
      (fun u hu => ⟨c u, (hc.mem_bandSquare hu).1, rfl⟩)
      (fun u hu => ⟨-d u, (hd.mem_bandSquare hu).2, rfl⟩)
      w₁ w₂ w
  simpa using hk

/-- The band sum with its two summands, in the chart of the band. -/
theorem isBandSum (h₁ : IsFramedLoop D.a (unitField D.va))
    (h₂ : IsFramedLoop D.b (unitField D.vb))
    (h : IsFramedLoop (D.sumCurve c d) (unitField (D.sumFraming c d))) :
    IsBandSum D.φ D.a (unitField D.va) D.b (unitField D.vb) (D.sumCurve c d)
      (unitField (D.sumFraming c d)) := by
  have unit : ∀ {v : ℝ → EuclideanSpace ℝ (Fin 3)} {t q}, v t = chartVertical D.φ q →
      unitField v t = D.isBandChart.vertical q := fun e => by
    simp [unitField, IsBandChart.vertical, e, chartVertical]
  refine
    { chart := D.isBandChart
      loop₁ := h₁
      loop₂ := h₂
      loop := h
      side₁ := D.preimage_range_a
      side₂ := D.preimage_range_b
      disjoint := disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => D.a_ne_b s t (hs.trans ht.symm)
      inside := ?_
      outside := ?_
      vertical₁ := fun t q hq e => unit (D.framing_a_eq hq.1 e)
      vertical₂ := fun t q hq e => unit (D.framing_b_eq hq.1 e)
      vertical := ?_
      keeps₁ := ?_
      keeps₂ := ?_ }
  · rintro q ⟨⟨t, ht⟩, hq⟩
    rcases D.sum_cases hc hd t with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [hu.apply_eq] at ht
    · exact (D.cube_left hq hu.1 ht.symm).2.1
    · show q 2 = 0
      rw [← D.injective_chart ht]
      simp [hc.apply_two]
    · exact (D.cube_right hq hu.1 ht.symm).2.1
    · show q 2 = 0
      rw [← D.injective_chart ht]
      simp [hd.apply_two]
  · exact D.range_sumCurve_diff hc hd fun q hq _ => mem_image_of_mem _ hq
  · intro t q hq e
    refine unit ?_
    rcases D.sum_cases hc hd t with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rw [hu.apply_eq] at e <;> rw [hu.2.2.2]
    · exact D.framing_a_eq hq.1 e
    · rw [D.injective_chart e]
    · exact D.framing_b_eq hq.1 e
    · rw [D.injective_chart e]
  · intro t s ht e
    refine unitField_eq_of_smul ⟨1, one_pos, ?_⟩
    rcases D.sum_cases hc hd t with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rw [hu.apply_eq] at e ht <;> rw [hu.2.2.2, one_smul]
    · obtain ⟨k, rfl⟩ := D.injective_a u s e
      rw [← mul_one (k : ℝ), D.periodic_va.int_mul k u]
    · exact absurd ⟨_, (hc.mem_cube hu.1).1, rfl⟩ ht
    · exact absurd e.symm (D.a_ne_b s u)
    · exact absurd ⟨_, (hd.mem_cube hu.1).2, rfl⟩ ht
  · intro t s ht e
    refine unitField_eq_of_smul ⟨1, one_pos, ?_⟩
    rcases D.sum_cases hc hd t with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rw [hu.apply_eq] at e ht <;> rw [hu.2.2.2, one_smul]
    · exact absurd e (D.a_ne_b u s)
    · exact absurd ⟨_, (hc.mem_cube hu.1).1, rfl⟩ ht
    · obtain ⟨-, k, rfl⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
        (left_mem_Icc.2 D.width_pos.le) u s (by simpa using e)
      rw [← mul_one (k : ℝ), D.periodic_vb.int_mul k u]
    · exact absurd ⟨_, (hd.mem_cube hu.1).2, rfl⟩ ht

variable {D} {L M : SpatialFramedLink} {i j : Fin L.numComponents}
  {e : Fin L.numComponents ≃ Fin M.numComponents}

/-- The framing number of a band sum of two components is the sum of theirs and twice their
linking number. -/
theorem IsSumLink.framingNumber_eq (h : D.IsSumLink L i j c d M e)
    (ha : D.a = L.curve i) (hva : D.va = L.framing i) (hb : D.b = L.curve j)
    (hvb : D.vb = L.framing j) : M.framingNumber (e i) =
      L.framingNumber i + L.framingNumber j + 2 * L.linkingMatrix i j := by
  have H := D.isBandSum hc hd (by rw [ha, hva]; exact L.isFramedLoop i)
    (by rw [hb, hvb]; exact L.isFramedLoop j)
    (by rw [← h.curve_sum, ← h.framing_sum]; exact M.isFramedLoop (e i))
  have hdis : AreDisjointLoops D.a D.b := by
    rw [ha, hb]; exact L.toLink.areDisjointLoops h.ne
  have hk := H.pushOffLinking_eq (D.addsWindings_sumCurve hc hd) hdis
    (k₁ := L.framingNumber i) (k₂ := L.framingNumber j) (k := M.framingNumber (e i))
    (by rw [ha, hva]; exact L.hasPushOffLinking_unitField i)
    (by rw [hb, hvb]; exact L.hasPushOffLinking_unitField j)
    (by rw [← h.curve_sum, ← h.framing_sum]; exact M.hasPushOffLinking_unitField (e i))
  have hl : linkingNumber hdis = L.linkingMatrix i j := by
    rw [linkingMatrix, dif_neg h.ne]
    simp only [Link.linkingNumber, linkingNumber, ha, hb]
  simpa [hl] using hk

omit hc hd in
/-- The other components keep their framing numbers, also the one lowered across the annulus. -/
theorem IsSumLink.framingNumber_eq_of_ne (h : D.IsSumLink L i j c d M e) (hb : D.b = L.curve j)
    (hvb : D.vb = L.framing j) {k : Fin L.numComponents} (hki : k ≠ i) :
    M.framingNumber (e k) = L.framingNumber k := by
  refine M.framingNumber_eq_of_hasPushOffLinking (e k) ?_
  rcases eq_or_ne k j with rfl | hkj
  · have hmem : ∀ w, Real.smoothTransition w * D.width ∈ Icc 0 D.width := fun w =>
      ⟨mul_nonneg (Real.smoothTransition.nonneg w) D.width_pos.le,
        mul_le_of_le_one_left D.width_pos.le (Real.smoothTransition.le_one w)⟩
    have := HasPushOffLinking.of_family
      (Γ := fun w t => D.b t - (Real.smoothTransition w * D.width) • D.vb t)
      (W := fun _ => D.vb)
      ((D.smooth_b.comp contDiff_snd).sub
        (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
          (D.smooth_vb.comp contDiff_snd)))
      (D.smooth_vb.comp contDiff_snd)
      (fun w t => by simp only [D.periodic_b t, D.periodic_vb t])
      (fun w s t e => (D.injective_annulus _ (hmem w) _ (hmem w) s t e).2)
      (fun w t => (D.independent_b _ (hmem w) t).ne_zero 0)
      (fun w => ⟨D.smooth_vb, D.periodic_vb, fun t c e => by
        have := (LinearIndependent.pair_iff.1 (D.independent_b _ (hmem w) t) c (-1)
          (by rw [e]; module)).2
        norm_num at this⟩)
      (k := L.framingNumber k)
      (by simpa [hb, hvb] using L.hasPushOffLinking_framingNumber k)
    rw [h.curve_over, h.framing_over]
    simpa using this
  · rw [h.curve_of_ne k hki hkj, h.framing_of_ne k hki hkj]
    exact L.hasPushOffLinking_framingNumber k

end Skein.Slide.SlideData

end Canon

end
