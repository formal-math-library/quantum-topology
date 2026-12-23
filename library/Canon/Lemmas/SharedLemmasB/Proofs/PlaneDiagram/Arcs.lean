import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic

/-!
# Arcs of plane diagrams, read with period one

A Reidemeister move is described, for both kinds of plane diagrams, by the arcs that a round disc
contains.  For the diagrams of period one an arc is a structure, its crossings lie in its interior,
and its ends are no crossings; for the official diagrams an arc is given by its component and two
parameters.

## Main results

* `SharedLemmasB.PlaneDiagram.meetsDiscIn_toPeriodOne`: when a disc meets a diagram in given arcs.
* `SharedLemmasB.PlaneDiagram.arcSelfMeet_eq_image`, `arcMeet_eq_image`: the crossings of the arcs.
-/

noncomputable section

open Set Real
open Diagram.PlaneDiagram (OnArc InArc MeetsDisc)

namespace SharedLemmasB.PlaneDiagram

variable {n k : ℕ}

/-- The points of the closed arc, with parameters of period `2π`. -/
def OnClosed (α : Canon.DiagramArc n) : Fin n → ℝ → Prop :=
  OnArc α.component (2 * π * α.start) (2 * π * α.finish)

/-- The points of the open arc, with parameters of period `2π`. -/
def OnOpen (α : Canon.DiagramArc n) : Fin n → ℝ → Prop :=
  InArc α.component (2 * π * α.start) (2 * π * α.finish)

/-- Pairs of parameters, with period `2π` instead of one. -/
def scale (p : ℝ × ℝ) : ℝ × ℝ := (2 * π * p.1, 2 * π * p.2)

/-- Changing the period is injective on pairs of parameters. -/
theorem scale_injective : Function.Injective scale := fun p q h => by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  exact Prod.ext (mul_left_cancel₀ hp (Prod.ext_iff.1 h).1)
    (mul_left_cancel₀ hp (Prod.ext_iff.1 h).2)

variable {α β : Canon.DiagramArc n}

/-- Multiplying by `2π` keeps the closed intervals. -/
theorem two_pi_mul_mem_Icc_iff {a b t : ℝ} :
    2 * π * t ∈ Icc (2 * π * a) (2 * π * b) ↔ t ∈ Icc a b :=
  and_congr (mul_le_mul_iff_right₀ (by positivity)) (mul_le_mul_iff_right₀ (by positivity))

/-- Multiplying by `2π` keeps the open intervals. -/
theorem two_pi_mul_mem_Ioo_iff {a b t : ℝ} :
    2 * π * t ∈ Ioo (2 * π * a) (2 * π * b) ↔ t ∈ Ioo a b :=
  and_congr (mul_lt_mul_iff_right₀ (by positivity)) (mul_lt_mul_iff_right₀ (by positivity))

/-- A parameter lies on the closed arc with period `2π` exactly when it does so with period one. -/
theorem onClosed_iff {j : Fin n} {t : ℝ} : OnClosed α j (2 * π * t) ↔ α.Contains (j, t) := by
  refine and_congr_right fun _ => exists_congr fun k => ?_
  rw [show 2 * π * t + k * (2 * π) = 2 * π * (t + k) by ring, two_pi_mul_mem_Icc_iff]

/-- A parameter lies on the open arc with period `2π` exactly when it does so with period one. -/
theorem onOpen_iff {j : Fin n} {t : ℝ} : OnOpen α j (2 * π * t) ↔ α.ContainsInterior (j, t) := by
  refine and_congr_right fun _ => exists_congr fun k => ?_
  rw [show 2 * π * t + k * (2 * π) = 2 * π * (t + k) by ring, two_pi_mul_mem_Ioo_iff]

variable {D : Diagram.PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The closed round discs of the two kinds of planes agree. -/
theorem coordPair_mem_roundDisc_iff (hr : 0 ≤ r) {y : EuclideanSpace ℝ (Fin 2)} :
    coordPair y ∈ Canon.roundDisc (coordPair c) r ↔ y ∈ Metric.closedBall c r :=
  Canon.CurveFamily.mem_roundDisc_iff hr

/-- The open round discs of the two kinds of planes agree. -/
theorem coordPair_mem_openRoundDisc_iff (hr : 0 < r) {y : EuclideanSpace ℝ (Fin 2)} :
    coordPair y ∈ Canon.openRoundDisc (coordPair c) r ↔ y ∈ Metric.ball c r := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
  simp [Canon.openRoundDisc, Real.dist_eq, sq_abs, coordPair_apply]

/-- The curves of period one in terms of those of period `2π`. -/
theorem curve_toPeriodOne (j : Fin n) (t : ℝ) :
    (toPeriodOne D).curve j t = coordPair (D j (2 * π * t)) := rfl

/-- A point of the circles is at no crossing exactly when no other point has its image. -/
theorem apply_notMem_crossings_iff {i : Fin n} {s : ℝ} :
    D i s ∉ D.crossings ↔ ∀ j t, D i s = D j t → Diagram.SameParam i j s t := by
  constructor
  · intro h j t hst
    by_contra hne
    exact h ⟨i, j, s, t, rfl, hst.symm, hne⟩
  · rintro h ⟨j, l, t, u, ht, hu, hne⟩
    exact hne ((h j t ht.symm).symm.trans (h l u hu.symm))

/-- The end of one of several disjoint arcs is on no open arc. -/
theorem not_onOpen_of_end {α : Fin k → Canon.DiagramArc n}
    (hdisj : ∀ m m' j u, OnClosed (α m) j u → OnClosed (α m') j u → m = m') (m : Fin k) {t : ℝ}
    (ht : t = (α m).start ∨ t = (α m).finish) :
    ¬ ∃ m', OnOpen (α m') (α m).component (2 * π * t) := by
  rintro ⟨m', hm'⟩
  have h1 := (α m).finish_lt
  have h2 := (α m).start_lt
  have hmem : OnClosed (α m) (α m).component (2 * π * t) := by
    refine ⟨rfl, 0, ?_⟩
    rw [Int.cast_zero, zero_mul, add_zero, two_pi_mul_mem_Icc_iff]
    rcases ht with rfl | rfl
    exacts [⟨le_rfl, h2.le⟩, ⟨h2.le, le_rfl⟩]
  obtain rfl := hdisj m m' _ _ hmem hm'.onArc
  obtain ⟨-, l, hl⟩ := hm'
  rw [show 2 * π * t + l * (2 * π) = 2 * π * (t + l) by ring, two_pi_mul_mem_Ioo_iff] at hl
  have h3 : (-1 : ℝ) < l ∧ (l : ℝ) < 1 ∧ (l : ℝ) ≠ 0 := by
    rcases ht with rfl | rfl
    · exact ⟨by linarith [hl.1], by linarith [hl.2], by linarith [hl.1]⟩
    · exact ⟨by linarith [hl.1], by linarith [hl.2], fun h => by linarith [hl.2]⟩
  have h4 : -1 < l ∧ l < 1 ∧ l ≠ 0 := by exact_mod_cast h3
  omega

/-- **A round disc meets a diagram in given arcs** in the sense of the diagrams of period one
exactly when it does in the official sense, the arcs are disjoint and their ends are at no
crossings. -/
theorem meetsDiscIn_toPeriodOne {α : Fin k → Canon.DiagramArc n} :
    (toPeriodOne D).MeetsDiscIn (coordPair c) r α ↔
      0 < r ∧ D.MeetsDisc c r (fun j u => ∃ m, OnClosed (α m) j u)
          (fun j u => ∃ m, OnOpen (α m) j u) ∧
        (∀ m m' j u, OnClosed (α m) j u → OnClosed (α m') j u → m = m') ∧
        ∀ m, D (α m).component (2 * π * (α m).start) ∉ D.crossings ∧
          D (α m).component (2 * π * (α m).finish) ∉ D.crossings := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t hp
  have hC (m : Fin k) (j : Fin n) (u : ℝ) :
      OnClosed (α m) j u ↔ (α m).Contains (j, u / (2 * π)) := by
    rw [← onClosed_iff, hc]
  have hend (i : Fin n) (t : ℝ) : D i (2 * π * t) ∉ D.crossings ↔
      ∀ q : Fin n × ℝ, D i (2 * π * t) = D q.1 (2 * π * q.2) → Canon.SameParam (i, t) q := by
    rw [apply_notMem_crossings_iff]
    refine ⟨fun h q hq => Canon.CurveFamily.sameParam_iff_two_pi_mul.2 (h _ _ hq),
      fun h j u hu => ?_⟩
    have := Canon.CurveFamily.sameParam_iff_two_pi_mul.1
      (h (j, u / (2 * π)) (by dsimp only; rw [hc, hu]))
    simpa only [hc] using this
  constructor
  · rintro ⟨hr, hmem, hdisj, hends⟩
    have hclosed (j : Fin n) (u : ℝ) :
        D j u ∈ Metric.closedBall c r ↔ ∃ m, OnClosed (α m) j u := by
      have := hmem (j, u / (2 * π))
      rw [curve_toPeriodOne, hc, coordPair_mem_roundDisc_iff hr.le] at this
      exact this.trans (exists_congr fun m => (hC m j u).symm)
    have hends' (m : Fin k) (t : ℝ) (ht : t = (α m).start ∨ t = (α m).finish) :
        D (α m).component (2 * π * t) ∉ Metric.ball c r := fun h =>
      ((hends m).2 t ht).1 ((coordPair_mem_openRoundDisc_iff hr).2 h)
    refine ⟨hr, ⟨hclosed, fun j u => ⟨fun h => ?_, ?_⟩⟩, fun m m' j u hm hm' =>
      hdisj m m' _ ((hC ..).1 hm) ((hC ..).1 hm'), fun m => ⟨?_, ?_⟩⟩
    · obtain ⟨m, rfl, l, hl⟩ := (hclosed j u).1 (Metric.ball_subset_closedBall h)
      have hu : D (α m).component (u + l * (2 * π)) = D (α m).component u :=
        D.apply_eq_of_sameParam ⟨rfl, l, by ring⟩
      refine ⟨m, rfl, l, lt_of_le_of_ne hl.1 fun h' => ?_, lt_of_le_of_ne hl.2 fun h' => ?_⟩
      · exact hends' m _ (.inl rfl) (by rwa [h', hu])
      · exact hends' m _ (.inr rfl) (by rwa [← h', hu])
    · rintro ⟨m, rfl, l, hl⟩
      have hu : D (α m).component (u + l * (2 * π)) = D (α m).component u :=
        D.apply_eq_of_sameParam ⟨rfl, l, by ring⟩
      have := (hends m).1 ((u + l * (2 * π)) / (2 * π))
        (two_pi_mul_mem_Ioo_iff.1 (by rwa [hc]))
      rwa [curve_toPeriodOne, hc, hu, coordPair_mem_openRoundDisc_iff hr] at this
    · exact (hend _ _).2 fun q hq => ((hends m).2 _ (.inl rfl)).2 q (congrArg coordPair hq)
    · exact (hend _ _).2 fun q hq => ((hends m).2 _ (.inr rfl)).2 q (congrArg coordPair hq)
  · rintro ⟨hr, ⟨hclosed, hopen⟩, hdisj, hends⟩
    have hnot (m : Fin k) (t : ℝ) (ht : t = (α m).start ∨ t = (α m).finish) :
        D (α m).component (2 * π * t) ∉ Metric.ball c r := fun h =>
      not_onOpen_of_end hdisj m ht ((hopen _ _).1 h)
    refine ⟨hr, fun p => ?_, fun m m' p hm hm' => ?_,
      fun m => ⟨fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩⟩
    · exact (coordPair_mem_roundDisc_iff hr.le).trans
        ((hclosed p.1 (2 * π * p.2)).trans (exists_congr fun m => onClosed_iff))
    · exact hdisj m m' p.1 (2 * π * p.2) (onClosed_iff.2 hm) (onClosed_iff.2 hm')
    · exact (coordPair_mem_openRoundDisc_iff hr).2
        ((hopen _ _).2 ⟨m, onOpen_iff.2 ⟨rfl, 0, by simpa using ht⟩⟩)
    · exact fun h => hnot m t ht ((coordPair_mem_openRoundDisc_iff hr).1 h)
    · refine fun q hq => (hend _ _).1 ?_ q (coordPair.injective hq)
      rcases ht with rfl | rfl
      exacts [(hends m).1, (hends m).2]

variable {α : Fin k → Canon.DiagramArc n}

/-- A crossing on an arc in a round disc lies in its interior. -/
theorem mem_Ioo_of_mem_crossings (h : (toPeriodOne D).MeetsDiscIn (coordPair c) r α) {m : Fin k}
    {u : ℝ} (hu : u ∈ Icc (2 * π * (α m).start) (2 * π * (α m).finish))
    (hx : D (α m).component u ∈ D.crossings) :
    u / (2 * π) ∈ Ioo (α m).start (α m).finish := by
  have hends := (meetsDiscIn_toPeriodOne.1 h).2.2.2 m
  rw [← two_pi_mul_mem_Ioo_iff, mul_div_cancel₀ u (by positivity)]
  exact ⟨lt_of_le_of_ne hu.1 fun e => hends.1 (e ▸ hx),
    lt_of_le_of_ne hu.2 fun e => hends.2 (e ▸ hx)⟩

/-- The meetings of two arcs in a round disc are their crossings of period one, rescaled. -/
theorem arcMeet_eq_image (h : (toPeriodOne D).MeetsDiscIn (coordPair c) r α) {m m' : Fin k}
    (hm : m ≠ m') :
    D.arcMeet (α m).component (2 * π * (α m).start) (2 * π * (α m).finish)
        (α m').component (2 * π * (α m').start) (2 * π * (α m').finish) =
      scale '' (toPeriodOne D).mutualCrossings (α m) (α m') := by
  have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
  ext p
  constructor
  · rintro ⟨h1, h2, he⟩
    have hne : ¬ Diagram.SameParam (α m).component (α m').component p.1 p.2 := by
      rintro ⟨hi, l, hl⟩
      refine hm ((meetsDiscIn_toPeriodOne.1 h).2.2.1 m m' (α m).component p.1
        ⟨rfl, 0, by simpa using h1⟩ ⟨hi, -l, ?_⟩)
      rwa [show p.1 + ((-l : ℤ) : ℝ) * (2 * π) = p.2 by push_cast; linarith]
    refine ⟨(p.1 / (2 * π), p.2 / (2 * π)),
      ⟨mem_Ioo_of_mem_crossings h h1 (D.mem_crossings he hne),
        mem_Ioo_of_mem_crossings h h2 ?_, ?_⟩,
      Prod.ext (hc _) (hc _)⟩
    · exact he ▸ D.mem_crossings he hne
    · rw [curve_toPeriodOne, curve_toPeriodOne, hc, hc, he]
  · rintro ⟨q, ⟨h1, h2, he⟩, rfl⟩
    exact ⟨two_pi_mul_mem_Icc_iff.2 (Ioo_subset_Icc_self h1),
      two_pi_mul_mem_Icc_iff.2 (Ioo_subset_Icc_self h2), coordPair.injective he⟩

/-- The double points of an arc in a round disc are its crossings of period one, rescaled. -/
theorem arcSelfMeet_eq_image (h : (toPeriodOne D).MeetsDiscIn (coordPair c) r α) (m : Fin k) :
    D.arcSelfMeet (α m).component (2 * π * (α m).start) (2 * π * (α m).finish) =
      scale '' (toPeriodOne D).selfCrossings (α m) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t hp.ne'
  ext p
  constructor
  · rintro ⟨h1, h2, hlt, he⟩
    have hne : ¬ Diagram.SameParam (α m).component (α m).component p.1 p.2 := fun e =>
      hlt.ne (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc
        (by nlinarith [(α m).finish_lt]) h1 h2 e)
    refine ⟨(p.1 / (2 * π), p.2 / (2 * π)),
      ⟨(mem_Ioo_of_mem_crossings h h1 (D.mem_crossings he hne)).1, div_lt_div_of_pos_right hlt hp,
        (mem_Ioo_of_mem_crossings h h2 (he ▸ D.mem_crossings he hne)).2, ?_⟩,
      Prod.ext (hc _) (hc _)⟩
    rw [curve_toPeriodOne, curve_toPeriodOne, hc, hc, he]
  · rintro ⟨q, ⟨h1, h2, h3, he⟩, rfl⟩
    exact ⟨two_pi_mul_mem_Icc_iff.2 ⟨h1.le, (h2.trans h3).le⟩,
      two_pi_mul_mem_Icc_iff.2 ⟨(h1.trans h2).le, h3.le⟩, mul_lt_mul_of_pos_left h2 hp,
      coordPair.injective he⟩

end SharedLemmasB.PlaneDiagram
