/-
Whitney rectangles that break at a vertex or into two triangles.
-/
import Canon.Lemmas.Published5.QuarterTurn

/-!
# Broken Whitney rectangles

A disk and a rectangle are the limit of Whitney rectangles that break at a vertex exactly when the
disk begins or ends at the vertex of the rectangle, and two triangles are the limit of tall or flat
ones exactly when they meet in a vertex.
-/

noncomputable section

open Set Metric Filter
open HeegaardFloer (IsWhitneyDisk)
open FloerAnalysis FloerAnalysis.StripPath
open scoped unitInterval Real Topology

namespace Published5

variable {X : Type*} [TopologicalSpace X] {A B C D : Set X} {x y v w : X}

/-- The ends of the strip are in a closed set that contains an edge. -/
theorem ends_mem_of_isClosed {S : Set X} (hS : IsClosed S) {u : C(closedBall (0 : ℂ) 1, X)}
    {s : I} :
    ((∀ᶠ t in atBot, stripArc u t s ∈ S) → u bottomPoint ∈ S) ∧
      ((∀ᶠ t in atTop, stripArc u t s ∈ S) → u topPoint ∈ S) := by
  have h1 := (continuous_eval_const (F := C(I, X)) s).continuousAt.tendsto.comp
    (tendsto_stripArc_atBot u)
  have h2 := (continuous_eval_const (F := C(I, X)) s).continuousAt.tendsto.comp
    (tendsto_stripArc_atTop u)
  exact ⟨fun h => hS.mem_of_tendsto h1 h, fun h => hS.mem_of_tendsto h2 h⟩

/-- A map of the disk is a Whitney triangle exactly when it has the right values at the vertices and
on the edges of the strip. -/
theorem isWhitneyTriangle_iff_stripArc {u : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyTriangle A B C x y v u ↔ (u bottomPoint = x ∧ stripArc u 0 0 = y ∧ u topPoint = v) ∧
      (x ∈ A ∩ B ∧ v ∈ A ∩ C) ∧ (∀ t, stripArc u t 1 ∈ A) ∧ (∀ t ≤ 0, stripArc u t 0 ∈ B) ∧
        ∀ t ≥ 0, stripArc u t 0 ∈ C := by
  have h1 : IsWhitneyTriangle A B C x y v u ↔
      IsWhitneyRectangle 1 A B C C x y (stripArc u 1 0) v u := by
    constructor
    · rintro ⟨hx, hy, hv, hA, hB, hC⟩
      refine ⟨one_pos, ⟨hx, hy, fun z hz => ?_, hv⟩, hA, fun z hz hr => ⟨hB z hz hr,
        fun hi _ => hC z hz hr hi, fun hi => hC z hz hr (le_trans ?_ hi)⟩⟩
      · exact congrArg u (Subtype.ext (hz.trans (coe_stripPoint_zero 1).symm))
      · have := im_fourthVertex_le_iff.2 (zero_le_one (α := ℝ))
        rwa [← coe_stripPoint_zero 0, coe_stripPoint_zero_zero, Complex.neg_im, Complex.one_im,
          neg_zero] at this
    · rintro ⟨-, ⟨hx, hy, -, hv⟩, hA, hE⟩
      exact ⟨hx, hy, hv, hA, fun z hz hr hi => (hE z hz hr).1 hi, fun z hz hr hi =>
        (le_total _ _).elim ((hE z hz hr).2.1 hi) (hE z hz hr).2.2⟩
  rw [h1, isWhitneyRectangle_iff_stripArc]
  constructor
  · rintro ⟨-, ⟨hx, hy, -, hv⟩, hm, kA, kB, kC, kD⟩
    exact ⟨⟨hx, hy, hv⟩, hm, kA, kB, fun t ht => (le_total t 1).elim (kC t ht) (kD t)⟩
  · rintro ⟨⟨hx, hy, hv⟩, hm, kA, kB, kC⟩
    exact ⟨one_pos, ⟨hx, hy, rfl, hv⟩, hm, kA, kB, fun t ht _ => kC t ht,
      fun t ht => kC t (zero_le_one.trans ht)⟩

/-- The heights at which an edge is in a closed set are a closed set. -/
theorem isClosed_heights {S : Set X} (hS : IsClosed S) (u : C(closedBall (0 : ℂ) 1, X)) (s : I) :
    IsClosed {t | stripArc u t s ∈ S} :=
  hS.preimage ((continuous_eval_const (F := C(I, X)) s).comp (stripArc u).continuous)

section Disks

variable [T2Space X] {L R : Set X} (hL : IsClosed L) (hR : IsClosed R)
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ} {f g : C(closedBall (0 : ℂ) 1, X)}
include hL hR

/-- The lower limit is a Whitney disk when the edges are, at every height, finally in two sets. -/
theorem IsBroken.isWhitneyDisk_below (h : IsBroken u r f g) (hx : ∀ n, u n bottomPoint = x)
    (h1 : ∀ t, ∀ᶠ n in atTop, stripArc (u n) t 1 ∈ R)
    (h0 : ∀ t, ∀ᶠ n in atTop, stripArc (u n) t 0 ∈ L) : IsWhitneyDisk R L x (g bottomPoint) f := by
  have e1 : ∀ t, stripArc f t 1 ∈ R := fun t =>
    hR.mem_of_tendsto (h.tendsto_below (t := fun _ => t) tendsto_const_nhds 1) (h1 t)
  have e0 : ∀ t, stripArc f t 0 ∈ L := fun t =>
    hL.mem_of_tendsto (h.tendsto_below (t := fun _ => t) tendsto_const_nhds 0) (h0 t)
  have hb : f bottomPoint = x :=
    tendsto_nhds_unique h.tendsto_bottom (tendsto_const_nhds.congr fun n => (hx n).symm)
  refine isWhitneyDisk_of_stripArc hb h.top_eq_bottom ?_ ?_ e0 e1
  · rw [← hb]
    exact ⟨(ends_mem_of_isClosed hR).1 (Eventually.of_forall e1),
      (ends_mem_of_isClosed hL).1 (Eventually.of_forall e0)⟩
  · rw [← h.top_eq_bottom]
    exact ⟨(ends_mem_of_isClosed hR).2 (Eventually.of_forall e1),
      (ends_mem_of_isClosed hL).2 (Eventually.of_forall e0)⟩

/-- The upper limit is a Whitney disk when the edges are, at every height from the upper end,
finally in two sets. -/
theorem IsBroken.isWhitneyDisk_above (h : IsBroken u r f g) (hw : ∀ n, u n topPoint = w)
    (h1 : ∀ t, ∀ᶠ n in atTop, stripArc (u n) (t + r n) 1 ∈ R)
    (h0 : ∀ t, ∀ᶠ n in atTop, stripArc (u n) (t + r n) 0 ∈ L) :
    IsWhitneyDisk R L (f topPoint) w g := by
  have e1 : ∀ t, stripArc g t 1 ∈ R := fun t =>
    hR.mem_of_tendsto (h.tendsto_above (t := fun _ => t) tendsto_const_nhds 1) (h1 t)
  have e0 : ∀ t, stripArc g t 0 ∈ L := fun t =>
    hL.mem_of_tendsto (h.tendsto_above (t := fun _ => t) tendsto_const_nhds 0) (h0 t)
  have ht : g topPoint = w :=
    tendsto_nhds_unique h.tendsto_top (tendsto_const_nhds.congr fun n => (hw n).symm)
  refine isWhitneyDisk_of_stripArc h.top_eq_bottom.symm ht ?_ ?_ e0 e1
  · rw [h.top_eq_bottom]
    exact ⟨(ends_mem_of_isClosed hR).1 (Eventually.of_forall e1),
      (ends_mem_of_isClosed hL).1 (Eventually.of_forall e0)⟩
  · rw [← ht]
    exact ⟨(ends_mem_of_isClosed hR).2 (Eventually.of_forall e1),
      (ends_mem_of_isClosed hL).2 (Eventually.of_forall e0)⟩

end Disks

section Limit

variable [T2Space X] (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C) (hD : IsClosed D)
include hA hB hC hD

/-- A limit of Whitney rectangles off one of the vertices is a Whitney rectangle, with the same
other vertices. -/
theorem isWhitneyRectangle_of_tendsto {h : ℝ} (hh : 0 < h)
    {p : ℕ → WhitneyRectangle A B C D x y v w} (hp : Tendsto (fun n => (p n).1.1) atTop (𝓝 h))
    {q : C(closedBall (0 : ℂ) 1, X)} {e : closedBall (0 : ℂ) 1}
    (he : e = bottomPoint ∨ e = stripPoint (0, 0) ∨ e = stripPoint (h, 0) ∨ e = topPoint)
    (hq : ∀ (z : ℕ → closedBall (0 : ℂ) 1) (z₀ : closedBall (0 : ℂ) 1), Tendsto z atTop (𝓝 z₀) →
      z₀ ≠ e → Tendsto (fun n => (p n).1.2 (z n)) atTop (𝓝 (q z₀))) :
    IsWhitneyRectangle h A B C D (q bottomPoint) (stripArc q 0 0) (stripArc q h 0) (q topPoint) q ∧
      (bottomPoint ≠ e → q bottomPoint = x) ∧ (stripPoint (0, 0) ≠ e → stripArc q 0 0 = y) ∧
        (stripPoint (h, 0) ≠ e → stripArc q h 0 = v) ∧ (topPoint ≠ e → q topPoint = w) := by
  have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
  have hn : ∀ {t : ℝ} {s : I}, (s = 1 ∨ t ≠ 0 ∧ t ≠ h) → stripPoint (t, s) ≠ e := by
    rintro t s hs rfl
    rcases he with he | he | he | he
    · exact stripPoint_ne_bottomPoint _ he
    · have := stripPoint_injective he
      simp only [Prod.mk.injEq] at this
      rcases hs with rfl | hs
      · exact one_ne_zero this.2
      · exact hs.1 this.1
    · have := stripPoint_injective he
      simp only [Prod.mk.injEq] at this
      rcases hs with rfl | hs
      · exact one_ne_zero this.2
      · exact hs.2 this.1
    · exact stripPoint_ne_topPoint _ he
  have hl : ∀ {t : ℕ → ℝ} {t₀ : ℝ} {s : I}, Tendsto t atTop (𝓝 t₀) → stripPoint (t₀, s) ≠ e →
      Tendsto (fun n => stripArc (p n).1.2 (t n) s) atTop (𝓝 (stripArc q t₀ s)) := fun ht h =>
    hq _ _ ((map_continuous stripPoint).continuousAt.tendsto.comp
      (ht.prodMk_nhds tendsto_const_nhds)) h
  have kA : ∀ t, stripArc q t 1 ∈ A := fun t =>
    hA.mem_of_tendsto (hl (t := fun _ => t) tendsto_const_nhds (hn (Or.inl rfl)))
      (Eventually.of_forall fun n => (W n).2.2.2.1 t)
  have hcl : ∀ {S : Set X} {L : Set ℝ}, IsClosed S → (∀ t ∈ L, stripArc q t 0 ∈ S) →
      ∀ t ∈ closure L, stripArc q t 0 ∈ S := fun hS hL t ht =>
    closure_minimal hL (isClosed_heights hS q 0) ht
  have kB : ∀ t ≤ 0, stripArc q t 0 ∈ B := fun t ht => by
    refine hcl hB (L := Iio 0) (fun t ht => ?_) t (by rwa [closure_Iio])
    exact hB.mem_of_tendsto (hl (t := fun _ => t) tendsto_const_nhds
      (hn (Or.inr ⟨ne_of_lt ht, (lt_trans ht hh).ne⟩)))
      (Eventually.of_forall fun n => (W n).2.2.2.2.1 t (le_of_lt ht))
  have kC : ∀ t, 0 ≤ t → t ≤ h → stripArc q t 0 ∈ C := fun t ht ht' => by
    refine hcl hC (L := Ioo 0 h) (fun t ht => ?_) t (by rw [closure_Ioo hh.ne]; exact ⟨ht, ht'⟩)
    refine hC.mem_of_tendsto (hl (t := fun _ => t) tendsto_const_nhds
      (hn (Or.inr ⟨ht.1.ne', ht.2.ne⟩))) ?_
    filter_upwards [hp.eventually (eventually_gt_nhds ht.2)] with n h1 using
      (W n).2.2.2.2.2.1 t ht.1.le h1.le
  have kD : ∀ t ≥ h, stripArc q t 0 ∈ D := fun t ht => by
    refine hcl hD (L := Ioi h) (fun t ht => ?_) t (by rwa [closure_Ioi])
    refine hD.mem_of_tendsto (hl (t := fun _ => t) tendsto_const_nhds
      (hn (Or.inr ⟨(hh.trans ht).ne', ne_of_gt ht⟩))) ?_
    filter_upwards [hp.eventually (eventually_lt_nhds ht)] with n h1 using (W n).2.2.2.2.2.2 t h1.le
  refine ⟨isWhitneyRectangle_iff_stripArc.2 ⟨hh, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨⟨(ends_mem_of_isClosed hA).1 (Eventually.of_forall kA), (ends_mem_of_isClosed hB).1
      ((eventually_le_atBot 0).mono kB)⟩, (ends_mem_of_isClosed hA).2 (Eventually.of_forall kA),
      (ends_mem_of_isClosed hD).2 ((eventually_ge_atTop h).mono kD)⟩, kA, kB, kC, kD⟩,
    fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · exact tendsto_nhds_unique (hq (fun _ => bottomPoint) _ tendsto_const_nhds h1)
      (tendsto_const_nhds.congr fun n => ((W n).2.1.1).symm)
  · exact tendsto_nhds_unique (hl (t := fun _ => 0) tendsto_const_nhds h1)
      (tendsto_const_nhds.congr fun n => ((W n).2.1.2.1).symm)
  · exact tendsto_nhds_unique (hl hp h1) (tendsto_const_nhds.congr fun n => ((W n).2.1.2.2.1).symm)
  · exact tendsto_nhds_unique (hq (fun _ => topPoint) _ tendsto_const_nhds h1)
      (tendsto_const_nhds.congr fun n => ((W n).2.1.2.2.2).symm)

variable {d : C(closedBall (0 : ℂ) 1, X)} {q : ℝ × C(closedBall (0 : ℂ) 1, X)}

/-- The first vertex: a disk can break off there exactly when it ends at the first vertex of the
rectangle that is left. -/
theorem exists_breaks_first_iff (hq : 0 < q.1) :
    (∃ p : ℕ → WhitneyRectangle A B C D x y v w, Tendsto (fun n => (p n).1.1) atTop (𝓝 q.1) ∧
      ∃ r, IsBroken (fun n => translate (-r n) (p n).1.2) r d q.2) ↔
        ∃ z, IsWhitneyDisk A B x z d ∧ IsWhitneyRectangle q.1 A B C D z y v w q.2 := by
  constructor
  · rintro ⟨p, hp, r, hb⟩
    have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
    obtain ⟨h1, -, h2, h3, h4⟩ := isWhitneyRectangle_of_tendsto hA hB hC hD hq hp (q := q.2)
      (Or.inl rfl) fun z z₀ hz hz₀ => by
        have := tendsto_eval hb.2.2.1 hz fun h => hz₀ (Subtype.ext h)
        refine this.congr fun n => ?_
        have := translate_neg_translate (-r n) (p n).1.2
        rw [neg_neg] at this
        rw [this]
    rw [h2 (stripPoint_ne_bottomPoint _), h3 (stripPoint_ne_bottomPoint _),
      h4 fun h => neg_I_ne_I (congrArg Subtype.val h).symm] at h1
    refine ⟨_, hb.isWhitneyDisk_below hB hA (fun n => (translate_bottom_top _ _).1.trans
      (W n).2.1.1) (fun t => Eventually.of_forall fun n => ?_) (fun t => ?_), h1⟩
    · rw [stripArc_translate]
      exact (W n).2.2.2.1 _
    · filter_upwards [hb.1.eventually_ge_atTop t] with n hn
      rw [stripArc_translate]
      exact (W n).2.2.2.2.1 _ (by linarith)
  · rintro ⟨z, hd, hr⟩
    obtain ⟨-, ⟨hz, hy, hv, hw⟩, ⟨hzm, hwm⟩, kA, kB, kC, kD⟩ := isWhitneyRectangle_iff_stripArc.1 hr
    have hdz : d topPoint = z := hd.2.1 _ rfl
    choose u h1 h2 h3 h4 h5 using fun n : ℕ =>
      exists_glued_bottom (hdz.trans hz.symm) (r := n + 1) (by positivity)
    have hn : ∀ n : ℕ, -(((n : ℝ) + 1) / 4) < 0 := fun n => by
      rw [neg_lt_zero]
      positivity
    have hx : ∀ n, u n bottomPoint = x := fun n => (h2 n).trans (hd.1 _ rfl)
    have hm : x ∈ A ∩ B := by
      rw [← hd.1 bottomPoint rfl]
      exact ⟨(ends_mem_of_isClosed hA).1 (Eventually.of_forall fun t => (stripArc_mem hd t).2),
        (ends_mem_of_isClosed hB).1 (Eventually.of_forall fun t => (stripArc_mem hd t).1)⟩
    refine ⟨fun n => ⟨(q.1, u n), isWhitneyRectangle_iff_stripArc.2 ⟨hq, ⟨hx n, ?_, ?_,
      (h3 n).trans hw⟩, ⟨hm, hwm⟩, fun t => ?_, fun t ht => ?_, fun t ht ht' => ?_,
      fun t ht => ?_⟩⟩, tendsto_const_nhds, fun n => n + 1,
      isBroken_of_isGlued (hdz.trans hz.symm)
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) (Eventually.of_forall h1)⟩
    · rw [h4 n 0 (hn n).le, hy]
    · rw [h4 n q.1 ((hn n).le.trans hq.le), hv]
    · rcases le_total t (-(((n : ℝ) + 1) / 4)) with h | h
      · exact h5 n 1 A (hdz ▸ hzm.1) (fun t => (stripArc_mem hd t).2) (fun t _ => kA t) t h
      · rw [h4 n t h]
        exact kA t
    · rcases le_total t (-(((n : ℝ) + 1) / 4)) with h | h
      · exact h5 n 0 B (hdz ▸ hzm.2) (fun t => (stripArc_mem hd t).1)
          (fun t ht => kB t (ht.trans (hn n).le)) t h
      · rw [h4 n t h]
        exact kB t ht
    · rw [h4 n t ((hn n).le.trans ht)]
      exact kC t ht ht'
    · rw [h4 n t ((hn n).le.trans (hq.le.trans ht))]
      exact kD t ht

/-- The last vertex: a disk can break off there exactly when it begins at the last vertex of the
rectangle that is left. -/
theorem exists_breaks_fourth_iff (hq : 0 < q.1) :
    (∃ p : ℕ → WhitneyRectangle A B C D x y v w, Tendsto (fun n => (p n).1.1) atTop (𝓝 q.1) ∧
      ∃ r, IsBroken (fun n => (p n).1.2) r q.2 d) ↔
        ∃ z, IsWhitneyDisk A D z w d ∧ IsWhitneyRectangle q.1 A B C D x y v z q.2 := by
  constructor
  · rintro ⟨p, hp, r, hb⟩
    have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
    obtain ⟨h1, h2, h3, h4, -⟩ := isWhitneyRectangle_of_tendsto hA hB hC hD hq hp (q := q.2)
      (Or.inr (Or.inr (Or.inr rfl))) fun z z₀ hz hz₀ =>
        tendsto_eval hb.2.1 hz fun h => hz₀ (Subtype.ext h)
    rw [h2 fun h => neg_I_ne_I (congrArg Subtype.val h), h3 (stripPoint_ne_topPoint _),
      h4 (stripPoint_ne_topPoint _)] at h1
    refine ⟨_, hb.isWhitneyDisk_above hD hA (fun n => (W n).2.1.2.2.2)
      (fun t => Eventually.of_forall fun n => (W n).2.2.2.1 _) (fun t => ?_), h1⟩
    filter_upwards [hb.1.eventually_ge_atTop (q.1 + 1 - t),
      hp.eventually (eventually_lt_nhds (lt_add_one q.1))] with n hn hn'
    exact (W n).2.2.2.2.2.2 _ (by linarith)
  · rintro ⟨z, hd, hr⟩
    obtain ⟨-, ⟨hx, hy, hv, hz⟩, ⟨hxm, hzm⟩, kA, kB, kC, kD⟩ := isWhitneyRectangle_iff_stripArc.1 hr
    have hdz : d bottomPoint = z := hd.1 _ rfl
    choose u h1 h2 h3 h4 h5 using fun n : ℕ =>
      exists_glued_top (hz.trans hdz.symm) (r := n + 4 * q.1) (by positivity)
    have hn : ∀ n : ℕ, q.1 ≤ ((n : ℝ) + 4 * q.1) / 4 := fun n => by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw : ∀ n, u n topPoint = w := fun n => (h3 n).trans (hd.2.1 _ rfl)
    have hm : w ∈ A ∩ D := by
      rw [← hd.2.1 topPoint rfl]
      exact ⟨(ends_mem_of_isClosed hA).2 (Eventually.of_forall fun t => (stripArc_mem hd t).2),
        (ends_mem_of_isClosed hD).2 (Eventually.of_forall fun t => (stripArc_mem hd t).1)⟩
    refine ⟨fun n => ⟨(q.1, u n), isWhitneyRectangle_iff_stripArc.2 ⟨hq, ⟨(h2 n).trans hx, ?_, ?_,
      hw n⟩, ⟨hxm, hm⟩, fun t => ?_, fun t ht => ?_, fun t ht ht' => ?_,
      fun t ht => ?_⟩⟩, tendsto_const_nhds, fun n => n + 4 * q.1,
      isBroken_of_isGlued (hz.trans hdz.symm)
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) (Eventually.of_forall h1)⟩
    · rw [h4 n 0 (hq.le.trans (hn n)), hy]
    · rw [h4 n q.1 (hn n), hv]
    · rcases le_total t (((n : ℝ) + 4 * q.1) / 4) with h | h
      · rw [h4 n t h]
        exact kA t
      · exact h5 n 1 A (hz ▸ hzm.1) (fun t => (stripArc_mem hd t).2) (fun t _ => kA t) t h
    · rw [h4 n t (ht.trans (hq.le.trans (hn n)))]
      exact kB t ht
    · rw [h4 n t (ht'.trans (hn n))]
      exact kC t ht ht'
    · rcases le_total t (((n : ℝ) + 4 * q.1) / 4) with h | h
      · rw [h4 n t h]
        exact kD t ht
      · exact h5 n 0 D (hz ▸ hzm.2) (fun t => (stripArc_mem hd t).1)
          (fun t ht => kD t ((hn n).trans ht)) t h

/-- Two triangles are the limit of tall rectangles exactly when the last vertex of the first one is
the first vertex of the second one. -/
theorem exists_breaks_tall_iff {f g : C(closedBall (0 : ℂ) 1, X)} :
    (∃ p : ℕ → WhitneyRectangle A B C D x y v w,
      IsBroken (fun n => (p n).1.2) (fun n => (p n).1.1) f g) ↔
        ∃ z, IsWhitneyTriangle A B C x y z f ∧ IsWhitneyTriangle A C D z v w g := by
  constructor
  · rintro ⟨p, hb⟩
    have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
    have hh : Tendsto (fun n => (p n).1.1) atTop atTop := hb.1
    have fA : ∀ t, stripArc f t 1 ∈ A := fun t =>
      hA.mem_of_tendsto (hb.tendsto_below (t := fun _ => t) tendsto_const_nhds 1)
        (Eventually.of_forall fun n => (W n).2.2.2.1 t)
    have fB : ∀ t ≤ 0, stripArc f t 0 ∈ B := fun t ht =>
      hB.mem_of_tendsto (hb.tendsto_below (t := fun _ => t) tendsto_const_nhds 0)
        (Eventually.of_forall fun n => (W n).2.2.2.2.1 t ht)
    have fC : ∀ t ≥ 0, stripArc f t 0 ∈ C := fun t ht =>
      hC.mem_of_tendsto (hb.tendsto_below (t := fun _ => t) tendsto_const_nhds 0)
        ((hh.eventually_ge_atTop t).mono fun n hn => (W n).2.2.2.2.2.1 t ht hn)
    have gA : ∀ t, stripArc g t 1 ∈ A := fun t =>
      hA.mem_of_tendsto (hb.tendsto_above (t := fun _ => t) tendsto_const_nhds 1)
        (Eventually.of_forall fun n => (W n).2.2.2.1 _)
    have gC : ∀ t ≤ 0, stripArc g t 0 ∈ C := fun t ht =>
      hC.mem_of_tendsto (hb.tendsto_above (t := fun _ => t) tendsto_const_nhds 0)
        ((hh.eventually_ge_atTop (-t)).mono fun n hn =>
          (W n).2.2.2.2.2.1 _ (by linarith) (by linarith))
    have gD : ∀ t ≥ 0, stripArc g t 0 ∈ D := fun t ht =>
      hD.mem_of_tendsto (hb.tendsto_above (t := fun _ => t) tendsto_const_nhds 0)
        (Eventually.of_forall fun n => (W n).2.2.2.2.2.2 _ (le_add_of_nonneg_left ht))
    refine ⟨g bottomPoint, isWhitneyTriangle_iff_stripArc.2 ⟨⟨?_, ?_, hb.top_eq_bottom⟩,
      ⟨(W 0).2.2.1.1, ?_⟩, fA, fB, fC⟩, isWhitneyTriangle_iff_stripArc.2 ⟨⟨rfl, ?_, ?_⟩,
      ⟨⟨(ends_mem_of_isClosed hA).1 (Eventually.of_forall gA),
        (ends_mem_of_isClosed hC).1 ((eventually_le_atBot 0).mono gC)⟩, (W 0).2.2.1.2⟩, gA, gC, gD⟩⟩
    · exact tendsto_nhds_unique hb.tendsto_bottom
        (tendsto_const_nhds.congr fun n => ((W n).2.1.1).symm)
    · exact tendsto_nhds_unique (hb.tendsto_below (t := fun _ => 0) tendsto_const_nhds 0)
        (tendsto_const_nhds.congr fun n => ((W n).2.1.2.1).symm)
    · rw [← hb.top_eq_bottom]
      exact ⟨(ends_mem_of_isClosed hA).2 (Eventually.of_forall fA),
        (ends_mem_of_isClosed hC).2 ((eventually_ge_atTop 0).mono fC)⟩
    · exact tendsto_nhds_unique (hb.tendsto_above (t := fun _ => 0) tendsto_const_nhds 0)
        (tendsto_const_nhds.congr fun n => by rw [zero_add, (W n).2.1.2.2.1])
    · exact tendsto_nhds_unique hb.tendsto_top
        (tendsto_const_nhds.congr fun n => ((W n).2.1.2.2.2).symm)
  · rintro ⟨z, hf, hg⟩
    obtain ⟨⟨fx, fy, fz⟩, ⟨hxm, hzm⟩, fA, fB, fC⟩ := isWhitneyTriangle_iff_stripArc.1 hf
    obtain ⟨⟨gz, gv, gw⟩, ⟨-, hwm⟩, gA, gC, gD⟩ := isWhitneyTriangle_iff_stripArc.1 hg
    have hr : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
    choose u hu using fun n : ℕ => exists_isGlued (fz.trans gz.symm) (hr n)
    refine ⟨fun n => ⟨(n + 1, u n), isWhitneyRectangle_iff_stripArc.2 ⟨hr n, ⟨(hu n).1.trans fx,
      ?_, ?_, (hu n).2.1.trans gw⟩, ⟨hxm, hwm⟩, fun t => ?_, fun t ht => ?_, fun t ht ht' => ?_,
      fun t ht => ?_⟩⟩, isBroken_of_isGlued (fz.trans gz.symm)
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) (Eventually.of_forall hu)⟩
    · rw [(hu n).2.2.1 0 (half_pos (hr n)), stretch_of_le (by linarith [hr n]), fy]
    · rw [(hu n).2.2.2.1 _ (half_lt_self (hr n)), sub_self, stretch_of_le (by linarith [hr n]),
        neg_zero, gv]
    · rcases lt_trichotomy t (((n : ℝ) + 1) / 2) with h | h | h
      · rw [(hu n).2.2.1 t h]
        exact fA _
      · rw [h, (hu n).2.2.2.2, ContinuousMap.const_apply, fz]
        exact hzm.1
      · rw [(hu n).2.2.2.1 t h]
        exact gA _
    · rw [(hu n).2.2.1 t (ht.trans_lt (half_pos (hr n))), stretch_of_le (by linarith [hr n])]
      exact fB t ht
    · rcases lt_trichotomy t (((n : ℝ) + 1) / 2) with h | h | h
      · rw [(hu n).2.2.1 t h]
        exact fC _ (ht.trans (le_stretch h))
      · rw [h, (hu n).2.2.2.2, ContinuousMap.const_apply, fz]
        exact hzm.2
      · rw [(hu n).2.2.2.1 t h]
        have := le_stretch (r := (n : ℝ) + 1) (t := n + 1 - t) (by linarith)
        exact gC _ (by linarith [show t ≤ n + 1 from ht'])
    · have ht' : (n : ℝ) + 1 ≤ t := ht
      rw [(hu n).2.2.2.1 t (by linarith [hr n]), stretch_of_le (by linarith [hr n])]
      exact gD _ (by linarith)

omit [T2Space X] hA hB hC hD in
/-- When the quarter turns break at the lower end, the maps converge to the upper limit off the
point `-1`. -/
theorem tendsto_of_turned {u u' : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ}
    {g g' : C(closedBall (0 : ℂ) 1, X)} (hu : ∀ n, IsTurned (u n) (u' n)) (hg : IsTurned g g')
    (h : IsBroken (fun n => translate (-r n) (u' n)) r d g') {z : ℕ → closedBall (0 : ℂ) 1}
    {z₀ : closedBall (0 : ℂ) 1} (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : z₀ ≠ stripPoint (0, 0)) :
    Tendsto (fun n => u n (z n)) atTop (𝓝 (g z₀)) := by
  set R : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨Complex.I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩ with hR
  have h1 := tendsto_eval h.2.2.1 ((map_continuous R).continuousAt.tendsto.comp hz) fun h => hz₀
    (Subtype.ext (mul_left_cancel₀ Complex.I_ne_zero (h.trans (by
      rw [coe_stripPoint_zero_zero]; ring))))
  rw [hg z₀ (R z₀) rfl] at h1
  refine h1.congr fun n => ?_
  have := translate_neg_translate (-r n) (u' n)
  rw [neg_neg] at this
  rw [this]
  exact hu n _ _ rfl

variable {T : C(closedBall (0 : ℂ) 1, X) → C(closedBall (0 : ℂ) 1, X)} (hT : ∀ u, IsTurned u (T u))
include hT

omit [T2Space X] hA hB hC hD in
/-- A quarter turn has only one inverse. -/
theorem eq_of_isTurned {u u' : C(closedBall (0 : ℂ) 1, X)} (h : IsTurned u u') : T u = u' := by
  refine ContinuousMap.ext fun z => ?_
  set z' : closedBall (0 : ℂ) 1 :=
    ⟨-Complex.I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩ with hz'
  have hz : (z : ℂ) = Complex.I * z' := by
    rw [hz', ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hT u z' z hz, h z' z hz]

/-- The second vertex: a disk can break off there exactly when it ends at the second vertex of the
rectangle that is left. -/
theorem exists_breaks_second_iff (hq : 0 < q.1) :
    (∃ p : ℕ → WhitneyRectangle A B C D x y v w, Tendsto (fun n => (p n).1.1) atTop (𝓝 q.1) ∧
      ∃ r, IsBroken (fun n => translate (-r n) (T (p n).1.2)) r d (T q.2)) ↔
        ∃ z, IsWhitneyDisk B C y z d ∧ IsWhitneyRectangle q.1 A B C D x z v w q.2 := by
  constructor
  · rintro ⟨p, hp, r, hb⟩
    have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
    obtain ⟨h1, h2, -, h3, h4⟩ := isWhitneyRectangle_of_tendsto hA hB hC hD hq hp (q := q.2)
      (Or.inr (Or.inl rfl)) fun z z₀ hz hz₀ => tendsto_of_turned (fun n => hT _) (hT q.2) hb hz hz₀
    rw [h2 (stripPoint_ne_bottomPoint _).symm, h3 fun h => hq.ne'
      (congrArg Prod.fst (stripPoint_injective h)), h4 (stripPoint_ne_topPoint _).symm] at h1
    have hlow : ∀ t, ∀ᶠ n in atTop,
        ∃ a, 0 < a ∧ a ≤ (p n).1.1 ∧ turnHeight a = t + -r n := fun t => by
      filter_upwards [hb.1.eventually_gt_atTop t,
        hb.1.eventually_ge_atTop (t - turnHeight (q.1 / 2)),
        hp.eventually (eventually_gt_nhds (half_lt_self hq))] with n hn hn' hn''
      obtain ⟨a, ha, hat⟩ := exists_turnHeight_eq.1 (by linarith : t + -r n < 0)
      exact ⟨a, ha, ((turnHeight_le_iff ha (half_pos hq)).1 (by linarith)).trans hn''.le, hat⟩
    refine ⟨_, (hT q.2).vertices.1.1 ▸ hb.isWhitneyDisk_below hC hB
      (fun n => (translate_bottom_top _ _).1.trans ((hT _).vertices.1.1.trans (W n).2.1.2.1))
      (fun t => ?_) (fun t => ?_), h1⟩
    · filter_upwards [hlow t] with n ⟨a, ha, hah, hat⟩
      rw [stripArc_translate, ← hat, ((hT _).edges ha).1.2]
      exact (W n).2.2.2.2.1 _ (by linarith)
    · filter_upwards [hlow t] with n ⟨a, ha, hah, hat⟩
      rw [stripArc_translate, ← hat, ((hT _).edges ha).1.1]
      exact (W n).2.2.2.2.2.1 _ ha.le hah
  · rintro ⟨z, hd, hr⟩
    obtain ⟨-, ⟨hx, hz, hv, hw⟩, ⟨hxm, hwm⟩, kA, kB, kC, kD⟩ := isWhitneyRectangle_iff_stripArc.1 hr
    have hdz : d topPoint = z := hd.2.1 _ rfl
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (exists_glued_left (hT q.2) (hdz.trans hz.symm) hq)
    choose u u' h1 h2 h3 h4 h5 h6 using fun n : ℕ => hN (n + N) (by simp)
    have hy : d bottomPoint = y := hd.1 _ rfl
    have hm : y ∈ B ∩ C := by
      rw [← hy]
      exact ⟨(ends_mem_of_isClosed hB).1 (Eventually.of_forall fun t => (stripArc_mem hd t).2),
        (ends_mem_of_isClosed hC).1 (Eventually.of_forall fun t => (stripArc_mem hd t).1)⟩
    have hzm : d topPoint ∈ B ∩ C :=
      ⟨(ends_mem_of_isClosed hB).2 (Eventually.of_forall fun t => (stripArc_mem hd t).2),
        (ends_mem_of_isClosed hC).2 (Eventually.of_forall fun t => (stripArc_mem hd t).1)⟩
    have hq' : q.1 ≤ |q.1| := le_abs_self _
    refine ⟨fun n => ⟨(q.1, u n), isWhitneyRectangle_iff_stripArc.2 ⟨hq, ⟨(h3 n).2.1.trans hx,
      (h3 n).1.trans hy, ?_, (h3 n).2.2.trans hw⟩, ⟨hxm, hwm⟩, fun t => ?_, fun t ht => ?_,
      fun t ht ht' => ?_, fun t ht => ?_⟩⟩, tendsto_const_nhds, fun n => n + N, ?_⟩
    · rw [h5 n _ hq', hv]
    · rw [h4]
      exact kA t
    · rcases ht.eq_or_lt with rfl | ht
      · rw [(h3 n).1, hy]
        exact hm.1
      rcases le_total q.1 (-t) with h | h
      · rw [h5 n t (h.trans (neg_le_abs t))]
        exact kB t ht.le
      · have := ((h6 n B hzm.1).2 (fun t => (stripArc_mem hd t).2)
          (fun t ht => kB _ (neg_nonpos.2 ht.1.le))) (-t) ⟨neg_pos.2 ht, h⟩
        rwa [neg_neg] at this
    · rcases ht.eq_or_lt with rfl | ht
      · rw [(h3 n).1, hy]
        exact hm.2
      · exact ((h6 n C hzm.2).1 (fun t => (stripArc_mem hd t).1)
          (fun t ht => kC t ht.1.le ht.2)) t ⟨ht, ht'⟩
    · rw [h5 n t (le_trans ht (le_abs_self t))]
      exact kD t ht
    · simp only [eq_of_isTurned hT (h1 _)]
      exact isBroken_of_isGlued (hdz.trans (hz.symm.trans (hT q.2).vertices.1.1.symm))
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) (Eventually.of_forall h2)

omit [T2Space X] hA hB hC hD hT in
/-- Translations depend continuously on the height and the point. -/
theorem exists_tendsto_translate {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀))
    {z : ℕ → closedBall (0 : ℂ) 1} {z₀ : closedBall (0 : ℂ) 1} (hz : Tendsto z atTop (𝓝 z₀)) :
    ∃ (z' : ℕ → closedBall (0 : ℂ) 1) (z₀' : closedBall (0 : ℂ) 1), Tendsto z' atTop (𝓝 z₀') ∧
      (∀ n (u : C(closedBall (0 : ℂ) 1, X)), u (z n) = translate (h n) u (z' n)) ∧
        (∀ u : C(closedBall (0 : ℂ) 1, X), u z₀ = translate h₀ u z₀') ∧
          ∀ t s, z₀' = stripPoint (t, s) → z₀ = stripPoint (t + h₀, s) := by
  have hc : ∀ τ : ℝ, |-Real.tanh (π * τ / 2)| < 1 := fun τ => by
    rw [abs_neg]
    exact Real.abs_tanh_lt_one _
  set S : ℝ → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun τ z =>
    HeegaardFloer.diskTranslation _ (hc (-τ)) z
  have hS' : ∀ (τ : ℝ) (z), z = translate τ (ContinuousMap.id _) (S τ z) := fun τ z =>
    DFunLike.congr_fun (translate_neg_translate τ (ContinuousMap.id _)).symm z
  have hS : ∀ (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) (z), u z = translate τ u (S τ z) :=
    fun τ u z => congrArg u (hS' τ z)
  refine ⟨fun n => S (h n) (z n), S h₀ z₀, ?_, fun n u => hS _ u _, fun u => hS _ u _,
    fun t s hts => (hS' h₀ z₀).trans (by
      rw [hts]; exact DFunLike.congr_fun (stripArc_translate h₀ t (ContinuousMap.id _)) s)⟩
  refine tendsto_subtype_rng.2 ?_
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun a => Real.sinh a / Real.cosh a from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun a => (Real.cosh_pos a).ne'
  have h1 : Tendsto (fun n => ((-Real.tanh (π * -h n / 2) : ℝ) : ℂ)) atTop
      (𝓝 ((-Real.tanh (π * -h₀ / 2) : ℝ) : ℂ)) :=
    (Continuous.tendsto (by fun_prop : Continuous fun τ : ℝ =>
      ((-Real.tanh (π * -τ / 2) : ℝ) : ℂ)) h₀).comp hh
  have h2 : Tendsto (fun n => (z n : ℂ)) atTop (𝓝 (z₀ : ℂ)) :=
    (continuous_subtype_val.continuousAt.tendsto).comp hz
  exact (h2.sub (tendsto_const_nhds.mul h1)).div (tendsto_const_nhds.add
    ((tendsto_const_nhds.mul h1).mul h2))
    (HeegaardFloer.one_add_I_mul_ne_zero (hc _) (mem_closedBall_zero_iff.1 z₀.2))

/-- The third vertex: a disk can break off there exactly when it ends at the third vertex of the
rectangle that is left. -/
theorem exists_breaks_third_iff (hq : 0 < q.1) :
    (∃ p : ℕ → WhitneyRectangle A B C D x y v w, Tendsto (fun n => (p n).1.1) atTop (𝓝 q.1) ∧
      ∃ r, IsBroken (fun n => translate (-r n) (T (translate (p n).1.1 (p n).1.2))) r d
        (T (translate q.1 q.2))) ↔
        ∃ z, IsWhitneyDisk C D v z d ∧ IsWhitneyRectangle q.1 A B C D x y z w q.2 := by
  constructor
  · rintro ⟨p, hp, r, hb⟩
    have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
    obtain ⟨h1, h2, h3, -, h4⟩ := isWhitneyRectangle_of_tendsto hA hB hC hD hq hp (q := q.2)
      (Or.inr (Or.inr (Or.inl rfl))) fun z z₀ hz hz₀ => by
        obtain ⟨z', z₀', hz', e1, e2, e3⟩ := exists_tendsto_translate (X := X) hp hz
        simp only [e1, e2]
        exact tendsto_of_turned (fun n => hT _) (hT _) hb hz' fun h => hz₀
          (by rw [e3 _ _ h, zero_add])
    rw [h2 (stripPoint_ne_bottomPoint _).symm, h3 fun h => hq.ne
      (congrArg Prod.fst (stripPoint_injective h)), h4 (stripPoint_ne_topPoint _).symm] at h1
    have hlow : ∀ t, ∀ᶠ n in atTop,
        ∃ a, 0 < a ∧ a ≤ (p n).1.1 ∧ turnHeight a = t + -r n := fun t => by
      filter_upwards [hb.1.eventually_gt_atTop t,
        hb.1.eventually_ge_atTop (t - turnHeight (q.1 / 2)),
        hp.eventually (eventually_gt_nhds (half_lt_self hq))] with n hn hn' hn''
      obtain ⟨a, ha, hat⟩ := exists_turnHeight_eq.1 (by linarith : t + -r n < 0)
      exact ⟨a, ha, ((turnHeight_le_iff ha (half_pos hq)).1 (by linarith)).trans hn''.le, hat⟩
    have hz : T (translate q.1 q.2) bottomPoint = stripArc q.2 q.1 0 := by
      rw [(hT _).vertices.1.1, stripArc_translate, zero_add]
    refine ⟨_, hz ▸ hb.isWhitneyDisk_below hD hC
      (fun n => ?_) (fun t => ?_) (fun t => ?_), h1⟩
    · rw [(translate_bottom_top _ _).1, (hT _).vertices.1.1, stripArc_translate, zero_add]
      exact (W n).2.1.2.2.1
    · filter_upwards [hlow t] with n ⟨a, ha, hah, hat⟩
      rw [stripArc_translate, ← hat, ((hT _).edges ha).1.2, stripArc_translate]
      exact (W n).2.2.2.2.2.1 _ (by linarith) (by linarith)
    · filter_upwards [hlow t] with n ⟨a, ha, hah, hat⟩
      rw [stripArc_translate, ← hat, ((hT _).edges ha).1.1, stripArc_translate]
      exact (W n).2.2.2.2.2.2 _ (by linarith)
  · rintro ⟨z, hd, hr⟩
    obtain ⟨-, ⟨hx, hy, hz, hw⟩, ⟨hxm, hwm⟩, kA, kB, kC, kD⟩ := isWhitneyRectangle_iff_stripArc.1 hr
    have hdz : d topPoint = z := hd.2.1 _ rfl
    have hz' : stripArc (translate q.1 q.2) 0 0 = z := by rw [stripArc_translate, zero_add, hz]
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (exists_glued_left (hT (translate q.1 q.2)) (hdz.trans hz'.symm) hq)
    choose u u' h1 h2 h3 h4 h5 h6 using fun n : ℕ => hN (n + N) (by simp)
    have hv : d bottomPoint = v := hd.1 _ rfl
    have hm : v ∈ C ∩ D := by
      rw [← hv]
      exact ⟨(ends_mem_of_isClosed hC).1 (Eventually.of_forall fun t => (stripArc_mem hd t).2),
        (ends_mem_of_isClosed hD).1 (Eventually.of_forall fun t => (stripArc_mem hd t).1)⟩
    have hzm : d topPoint ∈ C ∩ D :=
      ⟨(ends_mem_of_isClosed hC).2 (Eventually.of_forall fun t => (stripArc_mem hd t).2),
        (ends_mem_of_isClosed hD).2 (Eventually.of_forall fun t => (stripArc_mem hd t).1)⟩
    have e1 : ∀ n t, stripArc (translate (-q.1) (u n)) t = stripArc (u n) (t - q.1) := fun n t => by
      rw [stripArc_translate, sub_eq_add_neg]
    have e2 : ∀ t, stripArc (translate q.1 q.2) (t - q.1) = stripArc q.2 t := fun t => by
      rw [stripArc_translate, sub_add_cancel]
    refine ⟨fun n => ⟨(q.1, translate (-q.1) (u n)), isWhitneyRectangle_iff_stripArc.2 ⟨hq,
      ⟨?_, ?_, ?_, ?_⟩, ⟨hxm, hwm⟩, fun t => ?_, fun t ht => ?_,
      fun t ht ht' => ?_, fun t ht => ?_⟩⟩, tendsto_const_nhds, fun n => n + N, ?_⟩
    · rw [(translate_bottom_top _ _).1, (h3 n).2.1, (translate_bottom_top _ _).1, hx]
    · rw [e1, h5 n _ (by rw [zero_sub, abs_neg]; exact le_abs_self _), e2, hy]
    · rw [e1, sub_self, (h3 n).1, hv]
    · rw [(translate_bottom_top _ _).2, (h3 n).2.2, (translate_bottom_top _ _).2, hw]
    · rw [e1, h4, e2]
      exact kA t
    · rw [e1, h5 n _ (le_trans (by linarith) (neg_le_abs _)), e2]
      exact kB t ht
    · rw [e1]
      rcases ht'.eq_or_lt with rfl | ht'
      · rw [sub_self, (h3 n).1, hv]
        exact hm.1
      · have := ((h6 n C hzm.1).2 (fun t => (stripArc_mem hd t).2) (fun t ht => by
          rw [stripArc_translate]
          exact kC _ (by linarith [ht.2]) (by linarith [ht.1]))) (q.1 - t)
            ⟨sub_pos.2 ht', by linarith⟩
        rwa [neg_sub] at this
    · rw [e1]
      rcases (show q.1 ≤ t from ht).eq_or_lt with rfl | ht'
      · rw [sub_self, (h3 n).1, hv]
        exact hm.2
      rcases le_total q.1 (t - q.1) with h | h
      · rw [h5 n _ (h.trans (le_abs_self _)), e2]
        exact kD t ht
      · exact ((h6 n D hzm.2).1 (fun t => (stripArc_mem hd t).1) (fun t ht => by
          rw [stripArc_translate]
          exact kD _ (by linarith [ht.1]))) (t - q.1) ⟨sub_pos.2 ht', h⟩
    · have e3 : ∀ n, translate q.1 (translate (-q.1) (u n)) = u n := fun n => by
        have := translate_neg_translate (-q.1) (u n)
        rwa [neg_neg] at this
      simp only [e3, eq_of_isTurned hT (h1 _)]
      exact isBroken_of_isGlued (hdz.trans (hz'.symm.trans (hT _).vertices.1.1.symm))
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) (Eventually.of_forall h2)

/-- Two triangles are the limit of flat rectangles exactly when the last vertex of the first one is
the second vertex of the second one. -/
theorem exists_breaks_flat_iff {f g : C(closedBall (0 : ℂ) 1, X)} :
    (∃ p : ℕ → WhitneyRectangle A B C D x y v w,
      IsBroken (fun n => translate (- -turnHeight (p n).1.1) (T (p n).1.2))
        (fun n => -turnHeight (p n).1.1) f (T g)) ↔
        ∃ z, IsWhitneyTriangle B C D y v z f ∧ IsWhitneyTriangle A B D x z w g := by
  constructor
  · rintro ⟨p, hb⟩
    have W := fun n => isWhitneyRectangle_iff_stripArc.1 (p n).2
    have hh : Tendsto (fun n => -turnHeight (p n).1.1) atTop atTop := hb.1
    have hlow : ∀ t, ∀ᶠ n in atTop, ∃ a, 0 < a ∧ turnHeight a = t + turnHeight (p n).1.1 ∧
        (t ≤ 0 → a ≤ (p n).1.1) ∧ (0 ≤ t → (p n).1.1 ≤ a) := fun t => by
      filter_upwards [hh.eventually_gt_atTop t] with n hn
      obtain ⟨a, ha, hat⟩ := exists_turnHeight_eq.1 (by linarith : t + turnHeight (p n).1.1 < 0)
      exact ⟨a, ha, hat, fun ht => (turnHeight_le_iff ha (W n).1).1 (by linarith),
        fun ht => (turnHeight_le_iff (W n).1 ha).1 (by linarith)⟩
    have hsmall : ∀ a > 0, ∀ᶠ n in atTop, (p n).1.1 ≤ a := fun a ha => by
      filter_upwards [hh.eventually_ge_atTop (-turnHeight a)] with n hn
      exact (turnHeight_le_iff (W n).1 ha).1 (by linarith)
    have e1 : ∀ n t, stripArc (translate (- -turnHeight (p n).1.1) (T (p n).1.2)) t =
        stripArc (T (p n).1.2) (t + turnHeight (p n).1.1) := fun n t => by
      rw [stripArc_translate, neg_neg]
    have fB : ∀ t, stripArc f t 1 ∈ B := fun t => by
      refine hB.mem_of_tendsto (hb.tendsto_below (t := fun _ => t) tendsto_const_nhds 1) ?_
      filter_upwards [hlow t] with n ⟨a, ha, hat, _⟩
      rw [e1, ← hat, ((hT _).edges ha).1.2]
      exact (W n).2.2.2.2.1 _ (by linarith)
    have fC : ∀ t ≤ 0, stripArc f t 0 ∈ C := fun t ht => by
      refine hC.mem_of_tendsto (hb.tendsto_below (t := fun _ => t) tendsto_const_nhds 0) ?_
      filter_upwards [hlow t] with n ⟨a, ha, hat, h, _⟩
      rw [e1, ← hat, ((hT _).edges ha).1.1]
      exact (W n).2.2.2.2.2.1 _ ha.le (h ht)
    have fD : ∀ t ≥ 0, stripArc f t 0 ∈ D := fun t ht => by
      refine hD.mem_of_tendsto (hb.tendsto_below (t := fun _ => t) tendsto_const_nhds 0) ?_
      filter_upwards [hlow t] with n ⟨a, ha, hat, _, h⟩
      rw [e1, ← hat, ((hT _).edges ha).1.1]
      exact (W n).2.2.2.2.2.2 _ (h ht)
    have hl : ∀ {t : ℝ} {s : I}, (s = 1 ∨ t ≠ 0) →
        Tendsto (fun n => stripArc (p n).1.2 t s) atTop (𝓝 (stripArc g t s)) := fun {t s} h =>
      tendsto_of_turned (fun n => hT _) (hT g) (by simpa only using hb)
        (z := fun _ => stripPoint (t, s)) tendsto_const_nhds fun h' => by
          have := stripPoint_injective h'
          simp only [Prod.mk.injEq] at this
          rcases h with rfl | h
          · exact one_ne_zero this.2
          · exact h this.1
    have gA : ∀ t, stripArc g t 1 ∈ A := fun t =>
      hA.mem_of_tendsto (hl (Or.inl rfl)) (Eventually.of_forall fun n => (W n).2.2.2.1 t)
    have hcl : ∀ {S : Set X} {L : Set ℝ}, IsClosed S → (∀ t ∈ L, stripArc g t 0 ∈ S) →
        ∀ t ∈ closure L, stripArc g t 0 ∈ S := fun hS hL t ht =>
      closure_minimal hL (isClosed_heights hS g 0) ht
    have gB : ∀ t ≤ 0, stripArc g t 0 ∈ B := fun t ht =>
      hcl hB (L := Iio 0) (fun t ht => hB.mem_of_tendsto (hl (Or.inr (ne_of_lt ht)))
        (Eventually.of_forall fun n => (W n).2.2.2.2.1 t (le_of_lt ht))) t (by rwa [closure_Iio])
    have gD : ∀ t ≥ 0, stripArc g t 0 ∈ D := fun t ht =>
      hcl hD (L := Ioi 0) (fun t ht => hD.mem_of_tendsto (hl (Or.inr (ne_of_gt ht)))
        ((hsmall t ht).mono fun n hn => (W n).2.2.2.2.2.2 t hn)) t (by rwa [closure_Ioi])
    have hz : f topPoint = stripArc g 0 0 := hb.top_eq_bottom.trans (hT g).vertices.1.1
    refine ⟨stripArc g 0 0, isWhitneyTriangle_iff_stripArc.2 ⟨⟨?_, ?_, hz⟩, ⟨?_, ?_⟩, fB, fC, fD⟩,
      isWhitneyTriangle_iff_stripArc.2 ⟨⟨?_, rfl, ?_⟩, (W 0).2.2.1, gA, gB, gD⟩⟩
    · exact tendsto_nhds_unique hb.tendsto_bottom (tendsto_const_nhds.congr fun n => by
        rw [(translate_bottom_top _ _).1, (hT _).vertices.1.1, (W n).2.1.2.1])
    · refine tendsto_nhds_unique (hb.tendsto_below (t := fun _ => 0) tendsto_const_nhds 0)
        (tendsto_const_nhds.congr fun n => ?_)
      rw [e1, zero_add, ((hT _).edges (W n).1).1.1, (W n).2.1.2.2.1]
    · rw [← (W 0).2.1.2.1]
      exact ⟨(W 0).2.2.2.2.1 0 le_rfl, (W 0).2.2.2.2.2.1 0 le_rfl (W 0).1.le⟩
    · exact ⟨gB 0 le_rfl, gD 0 le_rfl⟩
    · exact tendsto_nhds_unique (tendsto_of_turned (fun n => hT _) (hT g) (by simpa only using hb)
        (z := fun _ => bottomPoint) tendsto_const_nhds (stripPoint_ne_bottomPoint _).symm)
        (tendsto_const_nhds.congr fun n => ((W n).2.1.1).symm)
    · exact tendsto_nhds_unique (tendsto_of_turned (fun n => hT _) (hT g) (by simpa only using hb)
        (z := fun _ => topPoint) tendsto_const_nhds (stripPoint_ne_topPoint _).symm)
        (tendsto_const_nhds.congr fun n => ((W n).2.1.2.2.2).symm)
  · rintro ⟨z, hf, hg⟩
    obtain ⟨⟨fy, fv, fz⟩, ⟨hym, hzm⟩, fB, fC, fD⟩ := isWhitneyTriangle_iff_stripArc.1 hf
    obtain ⟨⟨gx, gz, gw⟩, ⟨hxm, hwm⟩, gA, gB, gD⟩ := isWhitneyTriangle_iff_stripArc.1 hg
    have hr : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
    have hfg : f topPoint = T g bottomPoint := fz.trans (gz.symm.trans (hT g).vertices.1.1.symm)
    choose a ha hat using fun n : ℕ => exists_turnHeight_eq.1 (neg_lt_zero.2 (hr n))
    choose G hG using fun n : ℕ => exists_isGlued hfg (hr n)
    choose u hu using fun n : ℕ => exists_isTurned (translate ((n : ℝ) + 1) (G n))
    have e1 : ∀ (n : ℕ) (t : ℝ),
        stripArc (translate ((n : ℝ) + 1) (G n)) t = stripArc (G n) (t + (n + 1)) :=
      fun n t => stripArc_translate _ _ _
    have hneg : ∀ b > 0, turnHeight b < 0 := fun b hb => exists_turnHeight_eq.2 ⟨b, hb, rfl⟩
    have up : ∀ n : ℕ, ∀ t ≥ 0, stripArc (G n) (t + (n + 1)) = stripArc (T g) t := fun n t ht => by
      have ht' : 0 ≤ t := ht
      rw [(hG n).2.2.2.1 _ (by linarith [hr n]), stretch_of_le (by linarith [hr n])]
      congr 1
      ring
    have low : ∀ n : ℕ, ∀ t ≤ 0, stripArc (G n) t = stripArc f t := fun n t ht => by
      rw [(hG n).2.2.1 _ (by linarith [hr n]), stretch_of_le (by linarith [hr n])]
    refine ⟨fun n => ⟨(a n, u n), isWhitneyRectangle_iff_stripArc.2 ⟨ha n, ⟨?_, ?_, ?_, ?_⟩,
      ⟨hxm, hwm⟩, fun t => ?_, fun t ht => ?_, fun t ht ht' => ?_, fun t ht => ?_⟩⟩, ?_⟩
    · rw [← (hu n).vertices.2.2, e1, up n 0 le_rfl, (hT g).vertices.2.2, gx]
    · rw [← (hu n).vertices.1.1, (translate_bottom_top _ _).1, (hG n).1, fy]
    · rw [← ((hu n).edges (ha n)).1.1, e1, hat, neg_add_cancel, low n 0 le_rfl, fv]
    · rw [← (hu n).vertices.2.1, e1, up n 0 le_rfl, (hT g).vertices.2.1, gw]
    · rcases lt_trichotomy t 0 with h | rfl | h
      · have h' := neg_pos.2 h
        have k1 := ((hu n).edges h').2.2
        have k2 := ((hT g).edges h').2.2
        rw [neg_neg] at k1 k2
        rw [← k1, e1, up n _ (neg_nonneg.2 (hneg _ h').le), k2]
        exact gA t
      · rw [← (hu n).vertices.1.2, (translate_bottom_top _ _).2, (hG n).2.1, (hT g).vertices.1.2]
        exact gA 0
      · rw [← ((hu n).edges h).2.1, e1, up n _ (neg_nonneg.2 (hneg _ h).le), ((hT g).edges h).2.1]
        exact gA t
    · rcases ht.eq_or_lt with rfl | ht
      · rw [← (hu n).vertices.1.1, (translate_bottom_top _ _).1, (hG n).1, fy]
        exact hym.1
      have h' := neg_pos.2 ht
      have k1 := ((hu n).edges h').1.2
      rw [neg_neg] at k1
      rw [← k1, e1]
      rcases lt_trichotomy (turnHeight (-t) + (n + 1)) (((n : ℝ) + 1) / 2) with h | h | h
      · rw [(hG n).2.2.1 _ h]
        exact fB _
      · rw [h, (hG n).2.2.2.2, ContinuousMap.const_apply, fz]
        exact hzm.1
      · rw [(hG n).2.2.2.1 _ h]
        have := le_stretch (r := (n : ℝ) + 1) (t := n + 1 - (turnHeight (-t) + (n + 1)))
          (by linarith)
        obtain ⟨b, hb, hbt⟩ := exists_turnHeight_eq.1
          (by linarith [hneg _ h'] :
            -stretch ((n : ℝ) + 1) (n + 1 - (turnHeight (-t) + (n + 1))) < 0)
        rw [← hbt, ((hT g).edges hb).1.2]
        exact gB _ (by linarith)
    · rcases ht.eq_or_lt with rfl | ht
      · rw [← (hu n).vertices.1.1, (translate_bottom_top _ _).1, (hG n).1, fy]
        exact hym.2
      have := (turnHeight_le_iff ht (ha n)).2 ht'
      rw [← ((hu n).edges ht).1.1, e1, low n _ (by linarith [hat n])]
      exact fC _ (by linarith [hat n])
    · have ht' : 0 < t := (ha n).trans_le ht
      have := (turnHeight_le_iff (ha n) ht').2 ht
      rw [← ((hu n).edges ht').1.1, e1]
      rcases lt_trichotomy (turnHeight t + (n + 1)) (((n : ℝ) + 1) / 2) with h | h | h
      · rw [(hG n).2.2.1 _ h]
        exact fD _ (le_trans (by linarith [hat n]) (le_stretch h))
      · rw [h, (hG n).2.2.2.2, ContinuousMap.const_apply, fz]
        exact hzm.2
      · rw [(hG n).2.2.2.1 _ h]
        have := le_stretch (r := (n : ℝ) + 1) (t := n + 1 - (turnHeight t + (n + 1))) (by linarith)
        obtain ⟨b, hb, hbt⟩ := exists_turnHeight_eq.1
          (by linarith [hneg _ ht'] : -stretch ((n : ℝ) + 1) (n + 1 - (turnHeight t + (n + 1))) < 0)
        rw [← hbt, ((hT g).edges hb).1.1]
        exact gD _ hb.le
    · simp only [eq_of_isTurned hT (hu _), hat, neg_neg, translate_neg_translate]
      exact isBroken_of_isGlued hfg (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        (Eventually.of_forall hG)

end Limit

end Published5

end
