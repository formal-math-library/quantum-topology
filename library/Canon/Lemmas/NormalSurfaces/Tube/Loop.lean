/-
The strip of a tube as a polygon.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Piece
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc

/-!
# The strip as a polygon

The disc is carried onto the strip `[0, 1] × [0, 3]` so that `a` consecutive sides follow a given
parametrisation of the bottom, one side the right end, `b` sides a parametrisation of the top
backwards and one side the left end.

## Main results

* `NormalSurfaces.exists_stripPolygon`: the map.
-/

open Set Metric Surface

namespace NormalSurfaces

/-- The border of the strip. -/
theorem mem_frontier_tubeStrip_iff {z : ℂ} : z ∈ frontier tubeStrip ↔
    z ∈ tubeStrip ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 3) := by
  rw [tubeStrip, Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro (⟨h, e | e⟩ | ⟨e | e, h⟩) <;> simp_all
  · rintro ⟨⟨h, h'⟩, e | e | e | e⟩ <;> simp_all

/-- A loop that runs along the four sides of the strip covers its border. -/
private theorem image_loop_eq_frontier {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {v w : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 1)
    (hvI : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1) (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 0) (hw1 : w 1 = 1) (hwI : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Icc (0 : ℝ) 1) {γ : ℝ → ℂ}
    (e1 : EqOn γ (fun T => ⟨v (T / A), 0⟩) (Icc 0 A))
    (e2 : EqOn γ (fun T => ⟨1, 3 * (T - A)⟩) (Icc A (A + 1)))
    (e3 : EqOn γ (fun T => ⟨w ((A + 1 + B - T) / B), 3⟩) (Icc (A + 1) (A + 1 + B)))
    (e4 : EqOn γ (fun T => ⟨0, 3 * (A + 1 + B + 1 - T)⟩) (Icc (A + 1 + B) (A + 1 + B + 1))) :
    γ '' Icc 0 (A + 1 + B + 1) = frontier tubeStrip := by
  ext z
  rw [mem_frontier_tubeStrip_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rcases le_total T A with h1 | h1
    · rw [e1 ⟨hT.1, h1⟩]
      exact ⟨⟨hvI _ ⟨div_nonneg hT.1 hA.le, (div_le_one hA).2 h1⟩, by norm_num⟩,
        Or.inr (Or.inr (Or.inl rfl))⟩
    rcases le_total T (A + 1) with h2 | h2
    · rw [e2 ⟨h1, h2⟩]
      exact ⟨⟨⟨zero_le_one, le_rfl⟩, by constructor <;> dsimp only <;> linarith⟩,
        Or.inr (Or.inl rfl)⟩
    rcases le_total T (A + 1 + B) with h3 | h3
    · rw [e3 ⟨h2, h3⟩]
      exact ⟨⟨hwI _ ⟨div_nonneg (by linarith) hB.le, (div_le_one hB).2 (by linarith)⟩,
        by norm_num⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    · rw [e4 ⟨h3, hT.2⟩]
      exact ⟨⟨⟨le_rfl, zero_le_one⟩, by constructor <;> dsimp only <;> linarith [hT.2]⟩, Or.inl rfl⟩
  · rintro ⟨⟨hre, him⟩, h | h | h | h⟩
    · refine ⟨A + 1 + B + 1 - z.im / 3, ⟨?_, ?_⟩, ?_⟩
      · linarith [him.2]
      · linarith [him.1]
      · rw [e4 ⟨by linarith [him.2], by linarith [him.1]⟩]
        exact Complex.ext h.symm (by simp; ring)
    · refine ⟨A + z.im / 3, ⟨by linarith [him.1], by linarith [him.2]⟩, ?_⟩
      rw [e2 ⟨by linarith [him.1], by linarith [him.2]⟩]
      exact Complex.ext h.symm (by simp; ring)
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hv
        (show z.re ∈ Icc (v 0) (v 1) by rwa [hv0, hv1])
      have hT : A * t ∈ Icc (0 : ℝ) A := ⟨mul_nonneg hA.le ht.1,
        by nlinarith [ht.2]⟩
      refine ⟨A * t, ⟨hT.1, by linarith [hT.2]⟩, ?_⟩
      rw [e1 hT]
      exact Complex.ext (by simp [mul_div_cancel_left₀ _ hA.ne', e]) h.symm
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hw
        (show z.re ∈ Icc (w 0) (w 1) by rwa [hw0, hw1])
      have hT : A + 1 + B - B * t ∈ Icc (A + 1 : ℝ) (A + 1 + B) :=
        ⟨by nlinarith [ht.2], by linarith [mul_nonneg hB.le ht.1]⟩
      refine ⟨A + 1 + B - B * t, ⟨by linarith [hT.1], by linarith [hT.2]⟩, ?_⟩
      rw [e3 hT]
      exact Complex.ext (by simp [mul_div_cancel_left₀ _ hB.ne', e]) h.symm

/-- A loop given continuously on each side of the strip is continuous. -/
private theorem continuousOn_loop {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {v w : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) {γ : ℝ → ℂ}
    (e1 : EqOn γ (fun T => ⟨v (T / A), 0⟩) (Icc 0 A))
    (e2 : EqOn γ (fun T => ⟨1, 3 * (T - A)⟩) (Icc A (A + 1)))
    (e3 : EqOn γ (fun T => ⟨w ((A + 1 + B - T) / B), 3⟩) (Icc (A + 1) (A + 1 + B)))
    (e4 : EqOn γ (fun T => ⟨0, 3 * (A + 1 + B + 1 - T)⟩) (Icc (A + 1 + B) (A + 1 + B + 1))) :
    ContinuousOn γ (Icc 0 (A + 1 + B + 1)) := by
  have hmk : ∀ {s : Set ℝ} {p q : ℝ → ℝ}, ContinuousOn p s → ContinuousOn q s →
      ContinuousOn (fun T => (⟨p T, q T⟩ : ℂ)) s := fun hp hq =>
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hp.prodMk hq)).congr
      fun T _ => by apply Complex.ext <;> simp
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ A + 1 + B by linarith) (by linarith),
    ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ A + 1 by linarith) (by linarith),
    ← Icc_union_Icc_eq_Icc hA.le (by linarith)]
  refine ((ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc).union_of_isClosed ?_
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed ?_
    ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
  · exact (hmk (hv.comp (by fun_prop) fun T hT => ⟨div_nonneg hT.1 hA.le,
      (div_le_one hA).2 hT.2⟩) continuousOn_const).congr e1
  · exact (hmk continuousOn_const (by fun_prop)).congr e2
  · exact (hmk (hw.comp (by fun_prop) fun T hT => ⟨div_nonneg (by linarith [hT.2]) hB.le,
      (div_le_one hB).2 (by linarith [hT.1])⟩) continuousOn_const).congr e3
  · exact (hmk continuousOn_const (by fun_prop)).congr e4

/-- A loop that runs along the four sides of the strip, strictly along the bottom and the top,
passes each point once. -/
private theorem injOn_loop {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {v w : ℝ → ℝ} (hv1 : v 1 = 1)
    (hvm : StrictMonoOn v (Icc 0 1)) (hw0 : w 0 = 0) (hwm : StrictMonoOn w (Icc 0 1)) {γ : ℝ → ℂ}
    (e1 : EqOn γ (fun T => ⟨v (T / A), 0⟩) (Icc 0 A))
    (e2 : EqOn γ (fun T => ⟨1, 3 * (T - A)⟩) (Icc A (A + 1)))
    (e3 : EqOn γ (fun T => ⟨w ((A + 1 + B - T) / B), 3⟩) (Icc (A + 1) (A + 1 + B)))
    (e4 : EqOn γ (fun T => ⟨0, 3 * (A + 1 + B + 1 - T)⟩) (Icc (A + 1 + B) (A + 1 + B + 1))) :
    InjOn γ (Ico 0 (A + 1 + B + 1)) := by
  -- the four kinds of points of the loop
  have hkind : ∀ T ∈ Ico (0 : ℝ) (A + 1 + B + 1),
      (T < A ∧ γ T = ⟨v (T / A), 0⟩ ∧ (γ T).re < 1) ∨
      (A ≤ T ∧ T < A + 1 ∧ γ T = ⟨1, 3 * (T - A)⟩) ∨
      (A + 1 ≤ T ∧ T < A + 1 + B ∧ γ T = ⟨w ((A + 1 + B - T) / B), 3⟩ ∧ 0 < (γ T).re) ∨
      (A + 1 + B ≤ T ∧ γ T = ⟨0, 3 * (A + 1 + B + 1 - T)⟩) := fun T hT => by
    rcases lt_or_ge T A with h1 | h1
    · have hr : T / A ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hT.1 hA.le, (div_le_one hA).2 h1.le⟩
      refine Or.inl ⟨h1, e1 ⟨hT.1, h1.le⟩, ?_⟩
      rw [e1 ⟨hT.1, h1.le⟩]
      exact hv1 ▸ hvm hr (right_mem_Icc.2 zero_le_one) ((div_lt_one hA).2 h1)
    rcases lt_or_ge T (A + 1) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2, e2 ⟨h1, h2.le⟩⟩)
    rcases lt_or_ge T (A + 1 + B) with h3 | h3
    · have hr : (A + 1 + B - T) / B ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hB.le, (div_le_one hB).2 (by linarith)⟩
      refine Or.inr (Or.inr (Or.inl ⟨h2, h3, e3 ⟨h2, h3.le⟩, ?_⟩))
      rw [e3 ⟨h2, h3.le⟩]
      exact hw0 ▸ hwm (left_mem_Icc.2 zero_le_one) hr (div_pos (by linarith) hB)
    · exact Or.inr (Or.inr (Or.inr ⟨h3, e4 ⟨h3, hT.2.le⟩⟩))
  intro T hT U hU h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rcases hkind T hT with ⟨p1, p, p2⟩ | ⟨p1, p2, p⟩ | ⟨p1, p2, p, p3⟩ | ⟨p1, p⟩ <;>
    rcases hkind U hU with ⟨q1, q, q2⟩ | ⟨q1, q2, q⟩ | ⟨q1, q2, q, q3⟩ | ⟨q1, q⟩ <;>
      simp only [p, q] at *
  all_goals first
    | (have := hvm.injOn ⟨div_nonneg hT.1 hA.le, (div_le_one hA).2 p1.le⟩
          ⟨div_nonneg hU.1 hA.le, (div_le_one hA).2 q1.le⟩ hre
       exact (div_left_inj' hA.ne').1 this)
    | (have := hwm.injOn ⟨div_nonneg (by linarith) hB.le, (div_le_one hB).2 (by linarith)⟩
          ⟨div_nonneg (by linarith) hB.le, (div_le_one hB).2 (by linarith)⟩ hre
       rw [div_left_inj' hB.ne'] at this
       linarith)
    | linarith [hT.1, hT.2, hU.1, hU.2]

/-- **The strip is a polygon with prescribed sides.** -/
theorem exists_stripPolygon {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) {v w : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 1)
    (hvm : StrictMonoOn v (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) (hw0 : w 0 = 0)
    (hw1 : w 1 = 1) (hwm : StrictMonoOn w (Icc 0 1)) :
    ∃ f g : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) tubeStrip ∧
      MapsTo g tubeStrip (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z) ∧ (∀ z ∈ tubeStrip, f (g z) = z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ frontier tubeStrip ↔ ‖z‖ = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (rim (a + 1 + (b + 1)) (a * t)) = ⟨v t, 0⟩ ∧
        f (rim (a + 1 + (b + 1)) (a + t)) = ⟨1, 3 * t⟩ ∧
        f (rim (a + 1 + (b + 1)) (a + 1 + b * t)) = ⟨w (1 - t), 3⟩ ∧
        f (rim (a + 1 + (b + 1)) (a + 1 + b + t)) = ⟨0, 3 * (1 - t)⟩ := by
  have hA : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hB : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hvI : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hv0 ▸ hvm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      hv1 ▸ hvm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hwI : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hw0 ▸ hwm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      hw1 ▸ hwm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  let γ : ℝ → ℂ := fun T =>
    if T ≤ a then ⟨v (T / a), 0⟩ else if T ≤ a + 1 then ⟨1, 3 * (T - a)⟩
    else if T ≤ a + 1 + b then ⟨w ((a + 1 + b - T) / b), 3⟩ else ⟨0, 3 * (a + 1 + b + 1 - T)⟩
  have e1 : EqOn γ (fun T => ⟨v (T / a), 0⟩) (Icc (0 : ℝ) a) := fun T hT => by
    simp only [γ, if_pos hT.2]
  have e2 : EqOn γ (fun T => ⟨1, 3 * (T - a)⟩) (Icc (a : ℝ) (a + 1)) := fun T hT => by
    rcases eq_or_lt_of_le hT.1 with rfl | h
    · simp [γ, div_self hA.ne', hv1]
    · simp only [γ, if_neg h.not_ge, if_pos hT.2]
  have e3 : EqOn γ (fun T => ⟨w ((a + 1 + b - T) / b), 3⟩) (Icc (a + 1 : ℝ) (a + 1 + b)) :=
    fun T hT => by
    rcases eq_or_lt_of_le hT.1 with rfl | h
    · simp [γ, div_self hB.ne', hw1]
    · simp only [γ, if_neg (show ¬T ≤ a by linarith), if_neg h.not_ge, if_pos hT.2]
  have e4 : EqOn γ (fun T => ⟨0, 3 * (a + 1 + b + 1 - T)⟩)
      (Icc (a + 1 + b : ℝ) (a + 1 + b + 1)) := fun T hT => by
    rcases eq_or_lt_of_le hT.1 with rfl | h
    · simp [γ, if_neg (show ¬(a + 1 + b : ℝ) ≤ a by linarith), hw0, hb]
    · simp only [γ, if_neg (show ¬T ≤ a by linarith), if_neg (show ¬T ≤ a + 1 by linarith),
        if_neg h.not_ge]
  have hn : ((a + 1 + (b + 1) : ℕ) : ℝ) = a + 1 + b + 1 := by push_cast; ring
  have hγc : ContinuousOn γ (Icc (0 : ℝ) (a + 1 + b + 1)) :=
    continuousOn_loop hA hB hv hw e1 e2 e3 e4
  have hend : γ 0 = γ ((a + 1 + (b + 1) : ℕ) : ℝ) := by
    rw [hn, e4 ⟨by linarith, le_rfl⟩, e1 ⟨le_rfl, hA.le⟩]
    simp [hv0]
  have hinj : InjOn γ (Ico (0 : ℝ) ((a + 1 + (b + 1) : ℕ) : ℝ)) := by
    rw [hn]
    exact injOn_loop hA hB hv1 hvm hw0 hwm e1 e2 e3 e4
  have himg : γ '' Icc (0 : ℝ) ((a + 1 + (b + 1) : ℕ) : ℝ) = frontier tubeStrip := by
    rw [hn]
    exact image_loop_eq_frontier hA hB hv hv0 hv1 hvI hw hw0 hw1 hwI e1 e2 e3 e4
  have hconv : Convex ℝ tubeStrip := fun z hz z' hz' p q hp hq hpq =>
    ⟨by simpa using convex_Icc (0 : ℝ) 1 hz.1 hz'.1 hp hq hpq,
      by simpa using convex_Icc (0 : ℝ) 3 hz.2 hz'.2 hp hq hpq⟩
  obtain ⟨f, g, hf, hfm, -, hgm, hgf, hfg, hfr, hft⟩ := exists_disc_loop hconv
    (isCompact_Icc.reProdIm isCompact_Icc)
    ⟨⟨1 / 2, 1⟩, by
      rw [tubeStrip, Complex.interior_reProdIm, interior_Icc, interior_Icc]
      constructor <;> constructor <;> norm_num⟩
    (show a + 1 + (b + 1) ≠ 0 by omega) (hn.symm ▸ hγc) hend hinj himg
  rw [hn] at hft
  refine ⟨f, g, hf, hfm, hgm, hgf, hfg, hfr, fun t ht => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h : (a : ℝ) * t ≤ a := by nlinarith [ht.2]
    have h' := mul_nonneg hA.le ht.1
    rw [hft _ ⟨h', by linarith⟩, e1 ⟨h', h⟩]
    simp [mul_div_cancel_left₀ _ hA.ne']
  · rw [hft _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      e2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp
  · have h : (b : ℝ) * t ≤ b := by nlinarith [ht.2]
    have h' := mul_nonneg hB.le ht.1
    rw [hft _ ⟨by linarith, by linarith⟩, e3 ⟨by linarith, by linarith⟩]
    apply Complex.ext
    · simp only
      congr 1
      field_simp
      ring
    · rfl
  · rw [hft _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      e4 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    apply Complex.ext
    · rfl
    · simp only
      ring

end NormalSurfaces
