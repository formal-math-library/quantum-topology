/-
The cobordism swept out by a smooth family of tangles.
-/
import Canon.Models.FurtherTheorems.TangleMovie.LongTangle
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The trace of a smooth family of tangles

A smooth family of tangles with straight ends, which moves only inside the box and only at times of
a compact part of `(0, 1)`, sweeps out a cobordism.  The constant family gives the product of a
tangle with the interval.

## Main definitions

* `FurtherTheorems.TangleMovie.IsMotion`: the smooth families of tangles that sweep out a cobordism.
* `FurtherTheorems.TangleMovie.TangleCobordism.ofMotion`: the cobordism.
* `FurtherTheorems.TangleMovie.TangleCobordism.product`: the product of a tangle with the interval.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- A continuous map, at most a constant smaller than the norm on a closed set, maps this set onto
a closed set. -/
theorem isClosed_image_of_norm_le {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) {C : Set E} (hC : IsClosed C) {c : ℝ}
    (h : ∀ q ∈ C, ‖q‖ ≤ ‖f q‖ + c) : IsClosed (f '' C) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p p₀ hp hlim
  choose q hqC hq using hp
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto p hlim).exists_norm_le
  have hb : Bornology.IsBounded (range q) := by
    refine isBounded_iff_forall_norm_le.2 ⟨R + c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := hR (p n) (mem_range_self n)
    rw [← hq n] at this
    linarith [h (q n) (hqC n)]
  obtain ⟨x, -, φ, hφ, hx⟩ := tendsto_subseq_of_bounded hb (fun n => mem_range_self n)
  refine ⟨x, hC.mem_of_tendsto hx (Eventually.of_forall fun n => hqC _),
    tendsto_nhds_unique ((hf.tendsto x).comp hx) ?_⟩
  exact (hlim.comp hφ.tendsto_atTop).congr fun n => (hq (φ n)).symm

variable {k l : ℕ}

section TraceMap

variable {Φ : ℝ → TangleB k l}

/-- The map `(s, τ) ↦ (Φ τ s, τ)` that sweeps out the trace of one curve of a family of tangles. -/
def traceMap (Φ : ℝ → TangleB k l) (i : Fin k ⊕ Fin l) (q : ℝ × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((Φ q.2).curve i q.1, q.2)

/-- The curves of a smooth family of tangles depend smoothly on the time and the parameter. -/
theorem contDiff_family (hΦ : TangleB.IsSmoothFamily Φ) (i : Fin k ⊕ Fin l) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (Φ q.2).curve i q.1 := by
  cases i with
  | inl i => exact (hΦ.2.2.1 i).comp (contDiff_snd.prodMk contDiff_fst)
  | inr j => exact (hΦ.2.2.2 j).comp (contDiff_snd.prodMk contDiff_fst)

theorem contDiff_traceMap (hΦ : TangleB.IsSmoothFamily Φ) (i : Fin k ⊕ Fin l) :
    ContDiff ℝ ∞ (traceMap Φ i) :=
  (contDiff_family hΦ i).prodMk contDiff_snd

theorem fderiv_traceMap (hΦ : TangleB.IsSmoothFamily Φ) (i : Fin k ⊕ Fin l) (q : ℝ × ℝ) :
    fderiv ℝ (traceMap Φ i) q = (fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2).curve i q.1) q).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
  (((contDiff_family hΦ i).differentiable (by simp) q).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv

/-- The derivative of the trace in the direction of the parameter is the velocity of the tangle. -/
theorem fderiv_traceMap_fst (hΦ : TangleB.IsSmoothFamily Φ) (i : Fin k ⊕ Fin l) (q : ℝ × ℝ) :
    fderiv ℝ (traceMap Φ i) q (1, 0) = (deriv ((Φ q.2).curve i) q.1, 0) := by
  rw [fderiv_traceMap hΦ]
  refine Prod.ext ?_ rfl
  have h1 : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (((contDiff_family hΦ i).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt
    q.1 h1).deriv.symm

/-- The parameters of a curve that suffice to reach all its points: all parameters of an arc, and
an interval of length `1` about `s₀` for a circle. -/
def window (s₀ : ℝ) (i : Fin k ⊕ Fin l) : Set ℝ :=
  Sum.elim (fun _ => univ) (fun _ => Icc (s₀ - 1 / 2) (s₀ + 1 / 2)) i

theorem isClosed_window (s₀ : ℝ) (i : Fin k ⊕ Fin l) : IsClosed (window s₀ i) := by
  cases i
  · exact isClosed_univ
  · exact isClosed_Icc

/-- Every point of a curve has a parameter in the window. -/
theorem exists_mem_window (T : TangleB k l) (s₀ : ℝ) (i : Fin k ⊕ Fin l) (s : ℝ) :
    ∃ s' ∈ window s₀ i, T.curve i s' = T.curve i s := by
  cases i with
  | inl i => exact ⟨s, mem_univ _, rfl⟩
  | inr j =>
    obtain ⟨s', hs', h⟩ := (T.circle_periodic j).exists_mem_Ico one_pos s (s₀ - 1 / 2)
    exact ⟨s', ⟨hs'.1, by linarith [hs'.2]⟩, h.symm⟩

/-- Two parameters of a window less than `1` apart give the same point only if they agree. -/
theorem eq_of_sameParam {i : Fin k ⊕ Fin l} {s t : ℝ} (h : TangleB.SameParam i s t)
    (hst : |s - t| < 1) : s = t := by
  cases i with
  | inl i => exact h
  | inr j =>
    obtain ⟨z, hz⟩ := h
    rw [hz] at hst
    have hz0 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
    rw [hz0, Int.cast_zero] at hz
    linarith

/-- The trace map is closed on closed sets of parameters in a window. -/
theorem isClosed_image_traceMap (hΦ : TangleB.IsSmoothFamily Φ)
    (hs : ∀ t, HasStraightEnds (Φ t)) (i : Fin k ⊕ Fin l) (s₀ : ℝ) {C : Set (ℝ × ℝ)}
    (hC : IsClosed C) (hsub : ∀ q ∈ C, q.1 ∈ window s₀ i) : IsClosed (traceMap Φ i '' C) := by
  refine isClosed_image_of_norm_le (c := |s₀| + 1) (contDiff_traceMap hΦ i).continuous hC
    fun q hq => ?_
  have h2 : ‖q.2‖ ≤ ‖traceMap Φ i q‖ := norm_snd_le (traceMap Φ i q)
  have h3 := norm_nonneg (traceMap Φ i q)
  have h4 := abs_nonneg s₀
  refine max_le ?_ (by linarith)
  have hw := hsub q hq
  rw [Real.norm_eq_abs]
  cases i with
  | inl i =>
    have h5 := (hs q.2).abs_le_abs_arc i q.1
    have h6 : |((Φ q.2).arc i q.1).2.2| ≤ ‖traceMap Φ (Sum.inl i) q‖ :=
      ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_fst_le (traceMap Φ (Sum.inl i) q))
    linarith
  | inr j =>
    have h5 : |q.1| ≤ |s₀| + |q.1 - s₀| := by
      have := abs_add_le s₀ (q.1 - s₀)
      rwa [add_sub_cancel] at this
    have h6 : |q.1 - s₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
    linarith

/-- The trace of a family of tangles is closed. -/
theorem isClosed_trace (hΦ : TangleB.IsSmoothFamily Φ) (hs : ∀ t, HasStraightEnds (Φ t)) :
    IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | p.1 ∈ longCarrier (Φ p.2)} := by
  have h : {p : (ℝ × ℝ × ℝ) × ℝ | p.1 ∈ longCarrier (Φ p.2)} =
      ⋃ i, traceMap Φ i '' (window 0 i ×ˢ univ) := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
      obtain ⟨s', hs', h⟩ := exists_mem_window (Φ p.2) 0 i s
      exact ⟨i, (s', p.2), ⟨hs', mem_univ _⟩, Prod.ext (h.trans hs) rfl⟩
    · rintro ⟨i, q, -, rfl⟩
      exact mem_iUnion.2 ⟨i, q.1, rfl⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_image_traceMap hΦ hs i 0
    ((isClosed_window 0 i).prod isClosed_univ) fun q hq => hq.1

/-- The trace map sends every open set of parameters in an open interval of length `1` onto a
relatively open subset of the trace. -/
theorem exists_isOpen_image_traceMap (hΦ : TangleB.IsSmoothFamily Φ)
    (hs : ∀ t, HasStraightEnds (Φ t)) (i : Fin k ⊕ Fin l) (s₀ : ℝ) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hsub : V ⊆ Ioo (s₀ - 1 / 2) (s₀ + 1 / 2) ×ˢ univ) :
    ∃ U : Set ((ℝ × ℝ × ℝ) × ℝ), IsOpen U ∧
      traceMap Φ i '' V = {p | p.1 ∈ longCarrier (Φ p.2)} ∩ U := by
  classical
  let C : Fin k ⊕ Fin l → Set (ℝ × ℝ) := fun j => {q | q.1 ∈ window s₀ j ∧ ¬ (j = i ∧ q ∈ V)}
  have hC : ∀ j, IsClosed (C j) := by
    intro j
    refine ((isClosed_window s₀ j).preimage continuous_fst).inter ?_
    have h : IsClosed {q : ℝ × ℝ | ¬ (j = i ∧ q ∈ V)} := by
      by_cases hj : j = i
      · simp only [hj, true_and]
        exact hV.isClosed_compl
      · simp [hj]
    exact h
  refine ⟨(⋃ j, traceMap Φ j '' C j)ᶜ, (isClosed_iUnion_of_finite fun j =>
    isClosed_image_traceMap hΦ hs j s₀ (hC j) fun q hq => hq.1).isOpen_compl, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨mem_iUnion.2 ⟨i, q.1, rfl⟩, fun hcon => ?_⟩
    obtain ⟨j, q', ⟨hw, hn⟩, h⟩ := mem_iUnion.1 hcon
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change (Φ q'.2).curve j q'.1 = (Φ q.2).curve i q.1 at h1
    change q'.2 = q.2 at h2
    rw [h2] at h1
    obtain ⟨hji, hsp⟩ := (hs q.2).curve_injective h1
    apply hn
    refine ⟨hji, ?_⟩
    have hqq : q'.1 = q.1 := by
      have hq1 := (hsub hq).1
      cases j with
      | inl j => exact hsp
      | inr j => exact eq_of_sameParam hsp (abs_lt.2 ⟨by linarith [hw.1, hq1.2],
          by linarith [hw.2, hq1.1]⟩)
    rwa [show q' = q from Prod.ext hqq h2]
  · rintro ⟨hp, hpU⟩
    obtain ⟨j, s, hjs⟩ := mem_iUnion.1 hp
    obtain ⟨s', hs', h⟩ := exists_mem_window (Φ p.2) s₀ j s
    have hps : traceMap Φ j (s', p.2) = p := Prod.ext (h.trans hjs) rfl
    have : j = i ∧ (s', p.2) ∈ V := by
      by_contra hcon
      exact hpU (mem_iUnion.2 ⟨j, (s', p.2), ⟨hs', hcon⟩, hps⟩)
    exact ⟨(s', p.2), this.2, this.1 ▸ hps⟩

end TraceMap

section Coframe

/-- The pair of the inner product with the vector `v` of `ℝ³` and the form of the time. -/
noncomputable def velocityCoframe (v : ℝ × ℝ × ℝ) :
    (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) :=
  ((v.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      v.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      v.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ), ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ)

/-- The pair of forms is positive on the vector `v` and every vector that moves with unit speed in
the time. -/
theorem wedge_velocityCoframe_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (a : ℝ × ℝ × ℝ) :
    0 < Knot.wedge (velocityCoframe v) (v, 0) (a, 1) := by
  have h : Knot.wedge (velocityCoframe v) (v, 0) (a, 1) = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by
    simp [Knot.wedge, velocityCoframe]
    ring
  rw [h]
  by_contra hcon
  apply hv
  have h1 := sq_nonneg v.1
  have h2 := sq_nonneg v.2.1
  have h3 := sq_nonneg v.2.2
  refine Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_) (pow_eq_zero_iff two_ne_zero |>.1 ?_)) <;>
  linarith

open Classical in
/-- The velocity of a tangle with straight ends at a point of its prolonged curves. -/
noncomputable def velocityAt (T : TangleB k l) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ i s, T.curve i s = x then deriv (T.curve h.choose) h.choose_spec.choose else 0

theorem velocityAt_curve {T : TangleB k l} (hT : HasStraightEnds T) (i : Fin k ⊕ Fin l) (s : ℝ) :
    velocityAt T (T.curve i s) = deriv (T.curve i) s := by
  have h : ∃ j t, T.curve j t = T.curve i s := ⟨i, s, rfl⟩
  rw [velocityAt, dif_pos h]
  obtain ⟨hij, hst⟩ := hT.curve_injective h.choose_spec.choose_spec
  generalize h.choose_spec.choose = t at hst ⊢
  generalize h.choose = j at hij hst ⊢
  subst hij
  cases j with
  | inl j => rw [show t = s from hst]
  | inr j =>
    obtain ⟨z, hz⟩ := hst
    have hper : Function.Periodic (deriv (T.circle j)) 1 := fun t => by
      have h : (fun x => T.circle j (x + 1)) = T.circle j := funext (T.circle_periodic j)
      rw [← deriv_comp_add_const, h]
    have := hper.int_mul z s
    rw [mul_one, add_comm, ← sub_eq_iff_eq_add.1 hz] at this
    exact this

end Coframe

section Motion

/-- The trace map, for parameters in an open interval of length `1`, parametrizes the trace
positively. -/
theorem isPositiveChart_traceMap {Φ : ℝ → TangleB k l} (hΦ : TangleB.IsSmoothFamily Φ)
    (hs : ∀ t, HasStraightEnds (Φ t)) (i : Fin k ⊕ Fin l) (s₀ : ℝ) :
    Knot.IsPositiveChart {p : (ℝ × ℝ × ℝ) × ℝ | p.1 ∈ longCarrier (Φ p.2)}
      (fun p => velocityCoframe (velocityAt (Φ p.2) p.1))
      (Ioo (s₀ - 1 / 2) (s₀ + 1 / 2) ×ˢ univ) (traceMap Φ i) := by
  refine ⟨isOpen_Ioo.prod isOpen_univ, (contDiff_traceMap hΦ i).contDiffOn, ?_,
    fun V hV hVo => exists_isOpen_image_traceMap hΦ hs i s₀ hVo hV, fun q _ => ?_⟩
  · intro q hq q' hq' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change (Φ q.2).curve i q.1 = (Φ q'.2).curve i q'.1 at h1
    change q.2 = q'.2 at h2
    rw [← h2] at h1
    refine Prod.ext (eq_of_sameParam ((hs q.2).curve_injective h1).2 (abs_lt.2 ?_)) h2
    constructor <;> linarith [hq.1.1, hq.1.2, hq'.1.1, hq'.1.2]
  · rw [fderiv_traceMap_fst hΦ, fderiv_traceMap hΦ]
    show 0 < Knot.wedge (velocityCoframe (velocityAt (Φ q.2) ((Φ q.2).curve i q.1))) _ _
    rw [velocityAt_curve (hs q.2)]
    exact wedge_velocityCoframe_pos ((hs q.2).deriv_curve_ne_zero i q.1) _

/-- The smooth family `Φ` moves the tangle `T₀`, which has straight ends, into the tangle `T₁`: it
rests before the time `δ` and after the time `1 - δ`, and always near the ends of the arcs. -/
structure IsMotion (T₀ T₁ : TangleB k l) (Φ : ℝ → TangleB k l) (δ : ℝ) : Prop where
  pos : 0 < δ
  isSmoothFamily : TangleB.IsSmoothFamily Φ
  hasStraightEnds : HasStraightEnds T₀
  before : ∀ t < δ, Φ t = T₀
  after : ∀ t > 1 - δ, Φ t = T₁
  ends : ∀ t i s, s < δ ∨ 1 - δ < s → (Φ t).arc i s = T₀.arc i s

namespace IsMotion

variable {T₀ T₁ : TangleB k l} {Φ : ℝ → TangleB k l} {δ : ℝ} (h : IsMotion T₀ T₁ Φ δ)

include h

/-- All tangles of a motion have straight ends. -/
theorem straight (t : ℝ) : HasStraightEnds (Φ t) := by
  have hδ := h.pos
  obtain ⟨η, hη, hs⟩ := h.hasStraightEnds
  have h0 : ∀ i, (Φ t).arc i 0 = T₀.arc i 0 := fun i => h.ends t i 0 (Or.inl hδ)
  have h1 : ∀ i, (Φ t).arc i 1 = T₀.arc i 1 := fun i => h.ends t i 1 (Or.inr (by linarith))
  refine ⟨min δ η, lt_min hδ hη, fun i s => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · rw [h0, h.ends t i s (Or.inl (hlt.trans_le (min_le_left _ _)))]
    exact (hs i s).1 (hlt.trans_le (min_le_right _ _))
  · rw [h1, h.ends t i s (Or.inr (by linarith [min_le_left δ η]))]
    exact (hs i s).2 (by linarith [min_le_right δ η])

/-- The box of a motion does not change. -/
theorem width_eq (t : ℝ) : (Φ t).width = T₀.width := by
  rw [← h.before 0 h.pos]
  exact h.isSmoothFamily.1 t

theorem height_eq (t : ℝ) : (Φ t).height = T₀.height := by
  rw [← h.before 0 h.pos]
  exact h.isSmoothFamily.2.1 t

/-- Every tangle of a motion is its tangle at a time of `[0, 1]`. -/
theorem exists_mem_Icc (t : ℝ) : ∃ t' ∈ Icc (0 : ℝ) 1, Φ t = Φ t' := by
  have hδ := h.pos
  rcases lt_or_ge t 0 with h0 | h0
  · exact ⟨0, by simp, (h.before t (h0.trans hδ)).trans (h.before 0 hδ).symm⟩
  rcases lt_or_ge 1 t with h1 | h1
  · exact ⟨1, by simp, (h.after t (by linarith)).trans (h.after 1 (by linarith)).symm⟩
  · exact ⟨t, ⟨h0, h1⟩, rfl⟩

end IsMotion

/-- The cobordism swept out by a motion of a tangle: its level at the time `t` is the tangle
`Φ t`, and the pair (velocity of the tangle, direction of the time) is positive. -/
noncomputable def TangleCobordism.ofMotion {T₀ T₁ : TangleB k l} {Φ : ℝ → TangleB k l} {δ : ℝ}
    (h : IsMotion T₀ T₁ Φ δ) : TangleCobordism T₀ T₁ where
  carrier := {p | p.1 ∈ longCarrier (Φ p.2)}
  coframe p := velocityCoframe (velocityAt (Φ p.2) p.1)
  isClosed' := isClosed_trace h.isSmoothFamily h.straight
  exists_chart' p hp := by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
    exact ⟨_, _, isPositiveChart_traceMap h.isSmoothFamily h.straight i s, (s, p.2),
      ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, Prod.ext hs rfl⟩
  side' := by
    have hδ := h.pos
    let I : Fin k ⊕ Fin l → Set ℝ := Sum.elim (fun _ => Icc δ (1 - δ)) (fun _ => Icc 0 1)
    have hI : ∀ i, IsCompact (I i) := by
      rintro (i | i)
      · exact isCompact_Icc
      · exact isCompact_Icc
    have key : ∀ t i s, (Φ t).curve i s ∉
        (⋃ i, (fun q : ℝ × ℝ => (Φ q.2).curve i q.1) '' (I i ×ˢ Icc 0 1)) →
        (Φ t).curve i s = T₀.curve i s := by
      intro t i s hn
      obtain ⟨t', ht', ht⟩ := h.exists_mem_Icc t
      cases i with
      | inl i =>
        refine h.ends t i s ?_
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hn (mem_iUnion.2 ⟨Sum.inl i, (s, t'), ⟨hcon, ht'⟩, by rw [ht]⟩)
      | inr j =>
        obtain ⟨s', hs', hss⟩ := exists_mem_window (Φ t) (1 / 2) (Sum.inr j) s
        have hs'' : s' ∈ Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hs'.1, hs'.2]
        refine (hn (mem_iUnion.2 ⟨Sum.inr j, (s', t'), ⟨hs'', ht'⟩, ?_⟩)).elim
        rw [← hss, ht]
    refine ⟨⋃ i, (fun q : ℝ × ℝ => (Φ q.2).curve i q.1) '' (I i ×ˢ Icc 0 1), ?_,
      isCompact_iUnion fun i => ((hI i).prod isCompact_Icc).image
        (contDiff_family h.isSmoothFamily i).continuous, fun x hx t => ?_⟩
    · refine iUnion_subset fun i => ?_
      rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      rw [← h.width_eq q.2, ← h.height_eq q.2]
      cases i with
      | inl i =>
        have hq' : q.1 ∈ Icc δ (1 - δ) := hq
        exact (Φ q.2).arc_mem_openBox i q.1 ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
      | inr j => exact (Φ q.2).circle_mem_openBox j q.1
    · constructor
      · intro hp
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨i, s, (key t i s (by rwa [hs])).symm.trans hs⟩
      · intro hp
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
        refine mem_iUnion.2 ⟨i, s, ?_⟩
        cases i with
        | inl i =>
          refine (h.ends t i s ?_).trans hs
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hx (mem_iUnion.2 ⟨Sum.inl i, (s, 0), ⟨hcon, by simp⟩, by
            rw [← hs]
            exact congrArg (fun T : TangleB k l => T.curve (Sum.inl i) s) (h.before 0 hδ)⟩)
        | inr j =>
          obtain ⟨s', hs', hss⟩ := exists_mem_window T₀ (1 / 2) (Sum.inr j) s
          have hs'' : s' ∈ Icc (0 : ℝ) 1 := by
            constructor <;> linarith [hs'.1, hs'.2]
          refine (hx (mem_iUnion.2 ⟨Sum.inr j, (s', 0), ⟨hs'', by simp⟩, ?_⟩)).elim
          rw [← hs, ← hss]
          exact congrArg (fun T : TangleB k l => T.curve (Sum.inr j) s') (h.before 0 hδ)
  bottom' := ⟨δ, h.pos, fun t ht => ⟨rfl, rfl, h.hasStraightEnds, fun x => by
    rw [← h.before t ht]
    rfl, fun i s => by
    show 0 < Knot.wedge (velocityCoframe (velocityAt (Φ t) (T₀.curve i s))) _ _
    rw [h.before t ht, velocityAt_curve h.hasStraightEnds]
    exact wedge_velocityCoframe_pos (h.hasStraightEnds.deriv_curve_ne_zero i s) _⟩⟩
  top' := ⟨δ, h.pos, fun t ht => by
    have h1 : HasStraightEnds T₁ := h.after t ht ▸ h.straight t
    refine ⟨h.after t ht ▸ h.width_eq t, h.after t ht ▸ h.height_eq t, h1, fun x => by
      rw [← h.after t ht]
      rfl, fun i s => ?_⟩
    show 0 < Knot.wedge (velocityCoframe (velocityAt (Φ t) (T₁.curve i s))) _ _
    rw [h.after t ht, velocityAt_curve h1]
    exact wedge_velocityCoframe_pos (h1.deriv_curve_ne_zero i s) _⟩

end Motion

/-- The cobordism of a motion shows the tangles of the motion. -/
theorem TangleCobordism.hasLevel_ofMotion {T₀ T₁ : TangleB k l} {Φ : ℝ → TangleB k l} {δ : ℝ}
    (h : IsMotion T₀ T₁ Φ δ) (t : ℝ) : (TangleCobordism.ofMotion h).HasLevel (Φ t) t := by
  refine ⟨h.width_eq t, h.height_eq t, h.straight t, fun x => Iff.rfl, fun i s => ?_⟩
  show 0 < Knot.wedge (velocityCoframe (velocityAt (Φ t) ((Φ t).curve i s))) _ _
  rw [velocityAt_curve (h.straight t)]
  exact wedge_velocityCoframe_pos ((h.straight t).deriv_curve_ne_zero i s) _

/-- A tangle with straight ends may rest. -/
theorem HasStraightEnds.isMotion {T : TangleB k l} (hT : HasStraightEnds T) :
    IsMotion T T (fun _ => T) 1 where
  pos := one_pos
  isSmoothFamily := ⟨fun _ => rfl, fun _ => rfl, fun i => (T.arc_contDiff i).comp contDiff_snd,
    fun j => (T.circle_contDiff j).comp contDiff_snd⟩
  hasStraightEnds := hT
  before _ _ := rfl
  after _ _ := rfl
  ends _ _ _ _ := rfl

/-- The product of a tangle with straight ends with the interval. -/
noncomputable def TangleCobordism.product {T : TangleB k l} (hT : HasStraightEnds T) :
    TangleCobordism T T :=
  TangleCobordism.ofMotion hT.isMotion

end FurtherTheorems.TangleMovie
