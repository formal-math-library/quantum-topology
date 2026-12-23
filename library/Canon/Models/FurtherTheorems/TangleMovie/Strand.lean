/-
A vertical strand with at most one round circle beside it.
-/
import Canon.Models.FurtherTheorems.TangleMovie.LongTangle
import Canon.Lemmas.Tangle.Curves

/-!
# A strand and a circle

The tangles `strandTangle l`, for `l ≤ 1`, in a box of width `4` and height `1`: a vertical strand,
directed upwards, and `l` round circles beside it, all in the plane `y = 0`.

## Main results

* `FurtherTheorems.TangleMovie.hasStraightEnds_strandTangle`.
* `FurtherTheorems.TangleMovie.crossings_eq_empty`, `hasGenericProjection_of_flat`: tangles in the
  plane `y = 0` are in general position and have diagrams without crossings.
-/

open Set

namespace FurtherTheorems.TangleMovie

section Flat

variable {k l : ℕ} {T : TangleB k l}

/-- A tangle in the plane `y = 0` has a diagram without crossings. -/
theorem crossings_eq_empty (h : ∀ i s, (T.curve i s).2.1 = 0) : T.crossings = ∅ := by
  have hc : ∀ p ∈ T.carrier, p.2.1 = 0 := by
    rintro p (hp | hp)
    · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hp
      exact h (Sum.inl i) s
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
      exact h (Sum.inr j) s
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro c ⟨p, hp, q, hq, hne, hpc, hqc⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hpc.trans hqc.symm)
  exact hne (Prod.ext h1 (Prod.ext ((hc p hp).trans (hc q hq).symm) h2))

/-- A tangle in the plane `y = 0` is in general position. -/
theorem hasGenericProjection_of_flat (h : ∀ i s, (T.curve i s).2.1 = 0) :
    T.HasGenericProjection := by
  have hc : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, TangleB.proj p = TangleB.proj q → p = q := by
    intro p hp q hq hpq
    by_contra hne
    have : TangleB.proj q ∈ T.crossings := ⟨p, hp, q, hq, hne, hpq, rfl⟩
    rw [crossings_eq_empty h] at this
    exact this
  have hj : ∀ j ∈ T.jets, ∃ i s, j = (T.curve i s, deriv (T.curve i) s) ∧
      deriv (T.curve i) s ≠ 0 ∧ j.1 ∈ T.carrier := by
    rintro j (⟨i, s, hs, rfl⟩ | ⟨i, s, rfl⟩)
    · exact ⟨Sum.inl i, s, rfl, T.arc_deriv_ne_zero i s hs,
        Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩)⟩
    · exact ⟨Sum.inr i, s, rfl, T.circle_deriv_ne_zero i s, Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)⟩
  refine ⟨fun j hjT => ?_, fun j hjT j' hjT' hne hp => ?_, fun p hp q hq r hr hpq _ =>
    Or.inl (hc p hp q hq hpq)⟩
  · obtain ⟨i, s, rfl, hd, -⟩ := hj j hjT
    intro h0
    have hd' : HasDerivAt (T.curve i) (deriv (T.curve i) s) s :=
      ((contDiff_curve T i).differentiable (by simp) s).hasDerivAt
    have h1 : HasDerivAt (fun s => (T.curve i s).2.1) (deriv (T.curve i) s).2.1 s :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd'
    have h2 : (deriv (T.curve i) s).2.1 = 0 := by
      rw [show (fun s => (T.curve i s).2.1) = fun _ => (0 : ℝ) from funext (h i)] at h1
      exact h1.unique (hasDerivAt_const s 0)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h0
    exact hd (Prod.ext h3 (Prod.ext h2 h4))
  · obtain ⟨-, -, -, -, hjc⟩ := hj j hjT
    obtain ⟨-, -, -, -, hjc'⟩ := hj j' hjT'
    exact (hne (hc _ hjc _ hjc' hp)).elim

end Flat

/-- A vertical strand over the point `1` of the bottom line, directed upwards, with `l ≤ 1` round
circles of radius `1/4` about the point `(3, 1/2)` of the plane `y = 0`, in the box of width `4` and
height `1`. -/
noncomputable def strandTangle (l : ℕ) (hl : l ≤ 1) : TangleB 1 l where
  width := 4
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc _ := TangleB.Curve.strand 1 1 false
  circle _ := TangleB.Curve.circle 3 (1 / 2) (1 / 4)
  arc_contDiff _ := TangleB.Curve.contDiff_strand 1 1 false
  circle_contDiff _ := TangleB.Curve.contDiff_circle _ _ _
  circle_periodic _ := TangleB.Curve.circle_periodic _ _ _
  arc_deriv_ne_zero _ t _ := TangleB.Curve.deriv_strand_ne_zero 1 one_ne_zero false t
  circle_deriv_ne_zero _ t := TangleB.Curve.deriv_circle_ne_zero _ _ (by norm_num) t
  arc_injective i i' _ _ _ _ h :=
    ⟨Subsingleton.elim i i', ((TangleB.Curve.strand_eq_iff one_ne_zero false).1 h).2⟩
  circle_injective j j' _ ht _ ht' h :=
    ⟨Fin.ext (by omega), TangleB.Curve.circle_injOn _ _ (by norm_num) ht ht' h⟩
  arc_ne_circle _ _ t _ t' h := by
    have h1 := (TangleB.Curve.circle_fst_mem_Icc 3 (1 / 2) (1 / 4) t').1
    rw [← h, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
    norm_num at h1
  arc_mem_openBox _ t ht := by
    have h := TangleB.Curve.strand_snd_snd_mem_Ioo 1 one_pos false ht
    exact ⟨by simp, by norm_num, by norm_num, by norm_num, h.1, h.2⟩
  circle_mem_openBox _ t := by
    have h1 := TangleB.Curve.circle_fst_mem_Icc 3 (1 / 2) (1 / 4) t
    have h2 := TangleB.Curve.circle_snd_snd_mem_Icc 3 (1 / 2) (1 / 4) t
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1 h2
    exact ⟨by linarith [h1.1], by linarith [h1.2], by simp, by simp, by linarith [h2.1],
      by linarith [h2.2]⟩
  arc_zero_mem _ := by simp [TangleB.Curve.strand, TangleB.endLines]
  arc_one_mem _ := by simp [TangleB.Curve.strand, TangleB.endLines]

variable {l : ℕ} {hl : l ≤ 1}

theorem strandTangle_arc (i : Fin 1) (s : ℝ) : (strandTangle l hl).arc i s = (1, 0, s) := by
  simp [strandTangle, TangleB.Curve.strand]

/-- The strand runs straight. -/
theorem hasStraightEnds_strandTangle : HasStraightEnds (strandTangle l hl) :=
  ⟨1, one_pos, fun i s => ⟨fun _ => by simp [strandTangle_arc, inward], fun _ => by
    simp [strandTangle_arc, inward]⟩⟩

theorem strandTangle_flat (i : Fin 1 ⊕ Fin l) (s : ℝ) :
    ((strandTangle l hl).curve i s).2.1 = 0 := by
  rcases i with i | i <;> rfl

/-- The round circles of `TangleB.Curve.circle` run counterclockwise. -/
theorem isCounterclockwise_circle (cx cz : ℝ) {r : ℝ} (hr : 0 < r) :
    IsCounterclockwise (TangleB.Curve.circle cx cz r) := by
  have h : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  refine ⟨3 / 4, fun t => ?_, ?_⟩
  · rw [TangleB.Curve.circle_snd_snd, TangleB.Curve.circle_snd_snd, h]
    nlinarith [Real.neg_one_le_sin (2 * Real.pi * t)]
  · rw [TangleB.Curve.deriv_circle, h]
    show 0 < -(2 * Real.pi * r * -1)
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hr]

/-- A point of the plane on a round circle is a point of the curve that runs round it. -/
theorem exists_circle_eq {cx cz r : ℝ} (hr : 0 < r) {x : ℝ × ℝ × ℝ} (hy : x.2.1 = 0)
    (h : (x.1 - cx) ^ 2 + (x.2.2 - cz) ^ 2 = r ^ 2) : ∃ s, TangleB.Curve.circle cx cz r s = x := by
  set z : ℂ := ⟨(x.1 - cx) / r, (x.2.2 - cz) / r⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hz, div_pow, div_pow, ← add_div, h,
      div_self (by positivity), Real.sqrt_one]
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hn, one_mul] at h1 h2
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have h3 : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by
    field_simp
  refine Prod.ext ?_ (Prod.ext hy.symm ?_)
  · rw [TangleB.Curve.circle_fst, h3, h1]
    show cx + r * ((x.1 - cx) / r) = x.1
    field_simp
    ring
  · rw [TangleB.Curve.circle_snd_snd, h3, h2]
    show cz + r * ((x.2.2 - cz) / r) = x.2.2
    field_simp
    ring

/-- The points of the prolonged strand and of the circle. -/
theorem mem_longCarrier_strandTangle (x : ℝ × ℝ × ℝ) :
    x ∈ longCarrier (strandTangle l hl) ↔
      x.2.1 = 0 ∧ (x.1 = 1 ∨ l = 1 ∧ (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 = 1 / 16) := by
  rw [longCarrier, mem_iUnion]
  constructor
  · rintro ⟨i | j, s, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · refine ⟨rfl, Or.inr ⟨hl.antisymm j.pos, ?_⟩⟩
      show (3 + 1 / 4 * Real.cos (2 * Real.pi * s) - 3) ^ 2 +
        (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s) - 1 / 2) ^ 2 = 1 / 16
      linear_combination (1 / 16) * Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  · rintro ⟨hy, hx | ⟨rfl, hx⟩⟩
    · exact ⟨Sum.inl 0, x.2.2, (strandTangle_arc 0 x.2.2).trans
        (Prod.ext hx.symm (Prod.ext hy.symm rfl))⟩
    · obtain ⟨s, hs⟩ := exists_circle_eq (cx := 3) (cz := 1 / 2) (r := 1 / 4) (by norm_num) hy
        (hx.trans (by norm_num))
      exact ⟨Sum.inr 0, s, hs⟩

/-- The strand alone is vertical. -/
theorem fst_eq_one_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ longCarrier (strandTangle 0 zero_le_one)) :
    p.1 = 1 :=
  ((mem_longCarrier_strandTangle p).1 hp).2.resolve_right fun h => absurd h.1 zero_ne_one

/-- A point of the circle beside the strand. -/
theorem mem_longCarrier_strandTangle_one :
    (13 / 4, 0, 1 / 2) ∈ longCarrier (strandTangle 1 le_rfl) :=
  (mem_longCarrier_strandTangle _).2 ⟨rfl, Or.inr ⟨rfl, by norm_num⟩⟩

end FurtherTheorems.TangleMovie
