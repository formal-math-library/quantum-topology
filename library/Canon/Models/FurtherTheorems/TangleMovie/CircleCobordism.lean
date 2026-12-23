/-
The product of a strand with the interval, and beside it a surface of revolution.
-/
import Canon.Models.FurtherTheorems.TangleMovie.FlatSurface
import Canon.Models.FurtherTheorems.TangleMovie.Strand

/-!
# Circles that grow and shrink beside a strand

For a smooth function `q` of the time, the cobordism `circleCobordism q` is the product of a
vertical strand with the interval together with a surface of revolution beside it: at the time `t`
it shows the strand and the round circle of squared radius `q t`, which is empty if `q t` is
negative.  With different functions `q` this is the birth of a circle, its death, a sphere, or the
product of the circle with the interval.
-/

open Set
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- The equation of the strand times the interval and of the surface of revolution with the squared
radius `q`. -/
noncomputable def circleFun (q : ℝ → ℝ) (P : ℝ × ℝ × ℝ) : ℝ :=
  (P.1 - 1) * ((P.1 - 3) ^ 2 + (P.2.1 - 1 / 2) ^ 2 - q P.2.2)

/-- A smooth function of the time, at most `1/8`, with regular zeros: the squared radius of a
circle that may be born and may die. -/
structure IsSquaredRadius (q : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ q
  le : ∀ t, q t ≤ 1 / 8
  deriv_ne_zero : ∀ t, q t = 0 → deriv q t ≠ 0

variable {q : ℝ → ℝ} (hq : IsSquaredRadius q)

theorem mem_flatSurface_circleFun (p : (ℝ × ℝ × ℝ) × ℝ) :
    p ∈ flatSurface (circleFun q) ↔
      p.1.2.1 = 0 ∧ (p.1.1 = 1 ∨ (p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 = q p.2) := by
  show _ ∧ (p.1.1 - 1) * ((p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 - q p.2) = 0 ↔ _
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

include hq

theorem contDiff_circleFun : ContDiff ℝ ∞ (circleFun q) := by
  have h := hq.contDiff
  unfold circleFun
  fun_prop

theorem gradient3_circleFun (P : ℝ × ℝ × ℝ) : gradient3 (circleFun q) P =
    ((P.1 - 3) ^ 2 + (P.2.1 - 1 / 2) ^ 2 - q P.2.2 + (P.1 - 1) * (2 * (P.1 - 3)),
      (P.1 - 1) * (2 * (P.2.1 - 1 / 2)), -((P.1 - 1) * deriv q P.2.2)) := by
  have hx : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) P :=
    hasFDerivAt_fst
  have hz : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hasFDerivAt_fst hasFDerivAt_snd
  have ht : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hasFDerivAt_snd hasFDerivAt_snd
  have hqd : HasDerivAt q (deriv q P.2.2) P.2.2 :=
    (hq.contDiff.differentiable (by simp) _).hasDerivAt
  have h := (hx.sub_const 1).mul ((((hx.sub_const 3).pow 2).add ((hz.sub_const (1 / 2)).pow 2)).sub
    (hqd.comp_hasFDerivAt P ht))
  have h' : fderiv ℝ (circleFun q) P = _ := h.fderiv
  rw [gradient3, h']
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp; ring

theorem fderiv_circleFun_ne_zero {P : ℝ × ℝ × ℝ} (h : circleFun q P = 0) :
    fderiv ℝ (circleFun q) P ≠ 0 := by
  intro h0
  have hg : gradient3 (circleFun q) P = 0 := by
    rw [gradient3, h0]
    rfl
  rw [gradient3_circleFun hq] at hg
  obtain ⟨h1, h23⟩ := Prod.ext_iff.1 hg
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h23
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  rcases mul_eq_zero.1 h with h | h
  · have hx : P.1 = 1 := by linarith
    have := hq.le P.2.2
    rw [hx] at h1
    nlinarith [sq_nonneg (P.2.1 - 1 / 2)]
  · rw [h, zero_add] at h1
    have hx : P.1 - 1 ≠ 0 := by
      intro hx
      have := hq.le P.2.2
      have hx' : P.1 = 1 := by linarith
      rw [hx'] at h
      nlinarith [sq_nonneg (P.2.1 - 1 / 2)]
    have h1' := (mul_eq_zero.1 h1).resolve_left hx
    have h2' := (mul_eq_zero.1 h2).resolve_left hx
    have h3' := (mul_eq_zero.1 (neg_eq_zero.1 h3)).resolve_left hx
    refine hq.deriv_ne_zero _ ?_ h3'
    have e1 : P.1 - 3 = 0 := by linarith
    have e2 : P.2.1 - 1 / 2 = 0 := by linarith
    rw [e1, e2] at h
    linarith

omit hq in
/-- At the time `t` the circle of squared radius `q t` is there or not, as in `strandTangle l`. -/
def ShowsCircle (q : ℝ → ℝ) (l : ℕ) (t : ℝ) : Prop := l = 0 ∧ q t < 0 ∨ l = 1 ∧ q t = 1 / 16

/-- The level of the surface at a time at which it shows `strandTangle l`. -/
theorem isLevel_circleFun {l : ℕ} (hl : l ≤ 1) {t : ℝ} (h : ShowsCircle q l t) :
    IsLevel 4 1 (flatSurface (circleFun q)) (flatCoframe (circleFun q)) (strandTangle l hl) t := by
  refine ⟨rfl, rfl, hasStraightEnds_strandTangle, fun x => ?_, fun i s => ?_⟩
  · rw [mem_flatSurface_circleFun, mem_longCarrier_strandTangle]
    refine and_congr_right fun _ => or_congr_right ?_
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨fun h' => ?_, fun h' => absurd h'.1 (by norm_num)⟩
      nlinarith [sq_nonneg (x.1 - 3), sq_nonneg (x.2.2 - 1 / 2)]
    · show _ = q t ↔ _
      rw [h]
      simp
  · rw [wedge_flatCoframe, gradient3_circleFun hq]
    rcases i with i | j
    · have hd : deriv ((strandTangle l hl).curve (Sum.inl i)) s = (0, 0, 1) := by
        show deriv (TangleB.Curve.strand 1 1 false) s = _
        rw [TangleB.Curve.deriv_strand]
        simp
      have hc : (strandTangle l hl).curve (Sum.inl i) s = (1, 0, s) := strandTangle_arc i s
      rw [hd, hc]
      have := hq.le t
      simp only [det3, flatCoord_apply]
      nlinarith [sq_nonneg (s - 1 / 2)]
    · have hd : deriv ((strandTangle l hl).curve (Sum.inr j)) s = _ :=
        TangleB.Curve.deriv_circle 3 (1 / 2) (1 / 4) s
      have hc : (strandTangle l hl).curve (Sum.inr j) s =
          TangleB.Curve.circle 3 (1 / 2) (1 / 4) s := rfl
      have hqt : q t = 1 / 16 := by
        rcases h with ⟨rfl, -⟩ | h
        · exact j.elim0
        · exact h.2
      rw [hd, hc]
      have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
      have h2 := Real.neg_one_le_cos (2 * Real.pi * s)
      simp only [det3, flatCoord_apply, TangleB.Curve.circle_fst, TangleB.Curve.circle_snd_snd, hqt,
        Prod.fst_zero, Prod.snd_zero]
      generalize Real.cos (2 * Real.pi * s) = C at h1 h2 ⊢
      generalize Real.sin (2 * Real.pi * s) = D at h1 ⊢
      have h3 : (0 : ℝ) < Real.pi * (2 + C / 4) * (1 / 4) := by
        have := Real.pi_pos
        have : 0 < 2 + C / 4 := by linarith
        positivity
      refine h3.trans_eq ?_
      linear_combination (-(Real.pi * (2 + C / 4) * (1 / 4)) - (1 / 32) * Real.pi * C) * h1

omit hq in
/-- The circles beside the strand lie in the open box. -/
theorem mem_openBox_of_circle {x : ℝ × ℝ × ℝ} (hy : x.2.1 = 0)
    (h : (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 ≤ 1 / 8) : x ∈ TangleB.openBox 4 1 := by
  have h1 : |x.1 - 3| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    nlinarith [sq_nonneg (x.2.2 - 1 / 2)]
  have h2 : |x.2.2 - 1 / 2| < 1 / 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    nlinarith [sq_nonneg (x.1 - 3)]
  rw [abs_lt] at h1 h2
  show 0 < x.1 ∧ x.1 < 4 ∧ -1 < x.2.1 ∧ x.2.1 < 1 ∧ 0 < x.2.2 ∧ x.2.2 < 1
  rw [hy]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The product of a strand with the interval and beside it the surface of revolution with squared
radius `q`. -/
noncomputable def circleCobordism (l₀ l₁ : ℕ) (hl₀ : l₀ ≤ 1) (hl₁ : l₁ ≤ 1)
    (h₀ : ∃ δ > 0, ∀ t < δ, ShowsCircle q l₀ t) (h₁ : ∃ δ > 0, ∀ t > 1 - δ, ShowsCircle q l₁ t) :
    TangleCobordism (strandTangle l₀ hl₀) (strandTangle l₁ hl₁) where
  carrier := flatSurface (circleFun q)
  coframe := flatCoframe (circleFun q)
  isClosed' := isClosed_flatSurface (contDiff_circleFun hq).continuous
  exists_chart' _ hp := exists_isPositiveChart_flatSurface (contDiff_circleFun hq) hp
    (fderiv_circleFun_ne_zero hq hp.2)
  side' := by
    refine ⟨{x | x.2.1 = 0 ∧ (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 ≤ 1 / 8}, ?_, ?_, fun x hx t => ?_⟩
    · exact fun x hx => mem_openBox_of_circle hx.1 hx.2
    · have hc : Continuous fun x : ℝ × ℝ × ℝ => (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 := by fun_prop
      refine ((isCompact_Icc (a := (0 : ℝ)) (b := 4)).prod
        ((isCompact_singleton (x := (0 : ℝ))).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).of_isClosed_subset
        ((isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
          (isClosed_le hc continuous_const)) ?_
      rintro x ⟨hy, h⟩
      obtain ⟨h1, h2, -, -, h3, h4⟩ := mem_openBox_of_circle hy h
      exact ⟨⟨h1.le, h2.le⟩, hy, h3.le, h4.le⟩
    · rw [mem_flatSurface_circleFun, mem_longCarrier_strandTangle]
      refine and_congr_right fun hy => or_congr_right ⟨fun h => ?_, fun h => ?_⟩
      · exact (hx ⟨hy, h.le.trans (hq.le t)⟩).elim
      · exact (hx ⟨hy, h.2.le.trans (by norm_num)⟩).elim
  bottom' := h₀.imp fun _ h => ⟨h.1, fun t ht => isLevel_circleFun hq hl₀ (h.2 t ht)⟩
  top' := h₁.imp fun _ h => ⟨h.1, fun t ht => isLevel_circleFun hq hl₁ (h.2 t ht)⟩

end FurtherTheorems.TangleMovie
