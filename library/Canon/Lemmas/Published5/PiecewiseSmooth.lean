import Canon.KZ.Holonomy
import Canon.Lemmas.KZ.HolonomyFormula.Representative

/-!
# Piecewise smooth paths and curves

The curves `FlatTransport.IsCurve` along which forms can be integrated: piecewise smooth paths are
curves, an affine change of the parameter and two curves one after the other give a curve.

## Main results

* `KZ.IsPiecewiseSmooth.isCurve`: piecewise smooth paths are curves.
* `FlatTransport.IsCurve.comp_affine`, `FlatTransport.IsCurve.trans`: operations on curves.
-/

open Set MeasureTheory

namespace FlatTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℝ → E} {a b : ℝ}

/-- A path that agrees with a curve on its interval is a curve. -/
theorem IsCurve.congr (h : IsCurve c a b) {d : ℝ → E} (e : ∀ t ∈ Icc a b, d t = c t) :
    IsCurve d a b := by
  have hn : ∀ t ∈ Ioo a b, d =ᶠ[nhds t] c := fun t ht =>
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) e
  obtain ⟨S, hS, hd⟩ := h.differentiableAt
  refine ⟨h.le, h.continuousOn.congr e, ⟨S, hS, fun t ht =>
    (hn t ht.1).differentiableAt_iff.2 (hd t ht)⟩, h.integrable.congr_ae ?_⟩
  rw [uIoc_of_le h.le, ← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hn t ht).deriv_eq.symm

/-- An affine change of the parameter of a curve. -/
theorem IsCurve.comp_affine (h : IsCurve c a b) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    IsCurve (fun t => c (u * t + v)) ((a - v) / u) ((b - v) / u) := by
  have hl : ∀ t, (a - v) / u ≤ t ↔ a ≤ u * t + v := fun t => by
    rw [div_le_iff₀' hu, sub_le_iff_le_add]
  have hr : ∀ t, t ≤ (b - v) / u ↔ u * t + v ≤ b := fun t => by
    rw [le_div_iff₀' hu, le_sub_iff_add_le]
  have hl' : ∀ t, (a - v) / u < t ↔ a < u * t + v := fun t => by
    rw [div_lt_iff₀' hu, sub_lt_iff_lt_add]
  have hr' : ∀ t, t < (b - v) / u ↔ u * t + v < b := fun t => by
    rw [lt_div_iff₀' hu, lt_sub_iff_add_lt]
  obtain ⟨S, hS, hd⟩ := h.differentiableAt
  refine ⟨div_le_div_of_nonneg_right (sub_le_sub_right h.le v) hu.le,
    h.continuousOn.comp (by fun_prop) fun t ht => ⟨(hl t).1 ht.1, (hr t).1 ht.2⟩,
    ⟨(fun t => u * t + v) ⁻¹' S, hS.preimage fun s t e => ?_, fun t ht => ?_⟩, ?_⟩
  · exact mul_left_cancel₀ hu.ne' (add_right_cancel e)
  · exact (hd _ ⟨⟨(hl' t).1 ht.1.1, (hr' t).1 ht.1.2⟩, ht.2⟩).comp t (by fun_prop)
  · have h1 : deriv (fun t => c (u * t + v)) = fun t => u • deriv c (u * t + v) :=
      funext fun t => by
        rw [deriv_comp_mul_left u (fun s => c (s + v)), deriv_comp_add_const]
    rw [h1]
    exact ((h.integrable.comp_add_right v).comp_mul_left (c := u)).smul u

/-- Two curves one after the other are a curve. -/
theorem IsCurve.trans {d : ℝ} (h : IsCurve c a b) (h' : IsCurve c b d) : IsCurve c a d := by
  obtain ⟨S, hS, hd⟩ := h.differentiableAt
  obtain ⟨S', hS', hd'⟩ := h'.differentiableAt
  refine ⟨h.le.trans h'.le, ?_, ⟨S ∪ S' ∪ {b}, (hS.union hS').union (countable_singleton b),
    fun t ht => ?_⟩, h.integrable.trans h'.integrable⟩
  · rw [← Icc_union_Icc_eq_Icc h.le h'.le]
    exact h.continuousOn.union_of_isClosed h'.continuousOn isClosed_Icc isClosed_Icc
  · simp only [mem_sdiff, mem_union, mem_singleton_iff, not_or] at ht
    rcases lt_or_gt_of_ne ht.2.2 with hb | hb
    · exact hd t ⟨⟨ht.1.1, hb⟩, ht.2.1.1⟩
    · exact hd' t ⟨⟨hb, ht.1.2⟩, ht.2.1.2⟩

end FlatTransport

/-- A piecewise smooth path is a curve along which forms can be integrated. -/
theorem KZ.IsPiecewiseSmooth.isCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ → E} {a b : ℝ} (h : KZ.IsPiecewiseSmooth c a b) : FlatTransport.IsCurve c a b := by
  obtain ⟨N, τ, hτ, rfl, rfl, hc⟩ := h
  have key : ∀ i : Fin (N + 1), FlatTransport.IsCurve c (τ 0) (τ i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      refine ⟨le_rfl, ?_, ⟨∅, countable_empty, fun t ht => absurd ht.1 (by simp)⟩, by simp⟩
      rw [Icc_self]
      exact continuousOn_singleton _ _
    | succ i ih =>
      refine ih.trans ?_
      have h1 := FlatTransport.isCurve_of_contDiffOn_pieces (c := c)
        (τ := fun j => if j = 0 then τ i.castSucc else τ i.succ) (N := 1) (monotone_nat_of_le_succ
          fun j => ?_) (by simpa using (hc i).continuousOn) fun j hj => ?_
      · simpa using h1
      · rcases j with _ | j
        · simpa using hτ (Fin.castSucc_lt_succ).le
        · simp
      · obtain rfl : j = 0 := by omega
        simpa using (hc i).of_le (by exact_mod_cast le_top)
  exact key (Fin.last N)
