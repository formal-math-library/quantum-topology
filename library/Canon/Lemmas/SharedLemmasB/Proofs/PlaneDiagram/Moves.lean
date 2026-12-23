import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Arcs
import Canon.Lemmas.Diagram.PlaneReindex

/-!
# The first two Reidemeister moves, read with period one

The Reidemeister moves of plane diagrams are defined twice: for the official diagrams, whose
components keep their numbers, and for the diagrams of period one, where a move may renumber them.
Up to this renumbering the moves are the same.

## Main results

* `SharedLemmasB.PlaneDiagram.isLocalChange_toPeriodOne_iff`: changes inside a disc.
* `SharedLemmasB.PlaneDiagram.isOmega1_toPeriodOne_iff`, `isOmega2_toPeriodOne_iff`.
-/

noncomputable section

open Set Real
open Diagram.PlaneDiagram (OnArc InArc MeetsDisc ChangedInDisc SlidesTriangle)

namespace SharedLemmasB.PlaneDiagram

variable {n k : ℕ} {D D' : Diagram.PlaneDiagram n} {e : Equiv.Perm (Fin n)}
  {α : Fin k → Canon.DiagramArc n}

/-- Arcs on renumbered components are arcs of the renumbered diagram. -/
theorem meetsDiscIn_map_iff {c : ℝ × ℝ} {r : ℝ} :
    (toPeriodOne D').MeetsDiscIn c r (fun m => (α m).map e) ↔
      (toPeriodOne (D'.reindex e)).MeetsDiscIn c r α := by
  have hC (m : Fin k) (j : Fin n) (t : ℝ) :
      ((α m).map e).Contains (e j, t) ↔ (α m).Contains (j, t) := by
    simp [Canon.DiagramArc.Contains, Canon.DiagramArc.map]
  have hS (i j : Fin n) (s t : ℝ) :
      Canon.SameParam (e i, s) (e j, t) ↔ Canon.SameParam (i, s) (j, t) := by
    simp [Canon.SameParam]
  constructor
  · rintro ⟨hr, hmem, hdisj, hends⟩
    refine ⟨hr, fun p => (hmem (e p.1, p.2)).trans (exists_congr fun m => hC m p.1 p.2),
      fun m m' p hm hm' => hdisj m m' (e p.1, p.2) ((hC ..).2 hm) ((hC ..).2 hm'),
      fun m => ⟨(hends m).1, fun t ht => ⟨((hends m).2 t ht).1, fun q hq => ?_⟩⟩⟩
    exact (hS ..).1 (((hends m).2 t ht).2 (e q.1, q.2) hq)
  · rintro ⟨hr, hmem, hdisj, hends⟩
    refine ⟨hr, fun p => ?_, fun m m' p hm hm' => ?_,
      fun m => ⟨(hends m).1, fun t ht => ⟨((hends m).2 t ht).1, fun q hq => ?_⟩⟩⟩
    · obtain ⟨j, t⟩ := p
      obtain ⟨j, rfl⟩ := e.surjective j
      exact (hmem (j, t)).trans (exists_congr fun m => (hC m j t).symm)
    · obtain ⟨j, t⟩ := p
      obtain ⟨j, rfl⟩ := e.surjective j
      exact hdisj m m' (j, t) ((hC ..).1 hm) ((hC ..).1 hm')
    · obtain ⟨j, u⟩ := q
      obtain ⟨j, rfl⟩ := e.surjective j
      exact (hS ..).2 (((hends m).2 t ht).2 (j, u) hq)

/-- **Changes in a disc**, read with period one. -/
theorem isLocalChange_toPeriodOne_iff :
    Canon.PlaneDiagram.IsLocalChange (toPeriodOne D) (toPeriodOne D') e α ↔
      ∃ c r, (toPeriodOne D).MeetsDiscIn (coordPair c) r α ∧
        (toPeriodOne (D'.reindex e)).MeetsDiscIn (coordPair c) r α ∧
        ChangedInDisc D (D'.reindex e) c r (fun j u => ∃ m, OnClosed (α m) j u)
          (fun j u => ∃ m, OnOpen (α m) j u) := by
  have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
  constructor
  · rintro ⟨c, r, h, h', hout⟩
    obtain ⟨c, rfl⟩ := coordPair.surjective c
    replace h' := meetsDiscIn_map_iff.1 h'
    refine ⟨c, r, h, h', fun j u hu => ?_, (meetsDiscIn_toPeriodOne.1 h).2.1,
      (meetsDiscIn_toPeriodOne.1 h').2.1⟩
    have := hout (j, u / (2 * π)) fun m hm => hu ⟨m, by rw [← hc u]; exact onOpen_iff.2 hm⟩
    change coordPair (D' (e j) (2 * π * (u / (2 * π)))) = coordPair (D j (2 * π * (u / (2 * π)))) ∧
      (D'.IsOver (e j) (2 * π * (u / (2 * π))) ↔ D.IsOver j (2 * π * (u / (2 * π)))) at this
    rw [hc] at this
    exact ⟨coordPair.injective this.1, this.2⟩
  · rintro ⟨c, r, h, h', hout, -⟩
    refine ⟨coordPair c, r, h, meetsDiscIn_map_iff.2 h', fun p hp => ?_⟩
    have := hout p.1 (2 * π * p.2) fun ⟨m, hm⟩ => hp m (onOpen_iff.1 hm)
    exact ⟨congrArg coordPair this.1, this.2⟩

/-- A change inside a round disc that meets the first diagram in disjoint arcs whose ends are at no
crossings: the disc meets both diagrams in these arcs. -/
theorem isLocalChange_of_changedInDisc {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (h : ChangedInDisc D (D'.reindex e) c r (fun j u => ∃ m, OnClosed (α m) j u)
      (fun j u => ∃ m, OnOpen (α m) j u))
    (hdisj : ∀ m m' j u, OnClosed (α m) j u → OnClosed (α m') j u → m = m')
    (hends : ∀ m, D (α m).component (2 * π * (α m).start) ∉ D.crossings ∧
      D (α m).component (2 * π * (α m).finish) ∉ D.crossings) :
    Canon.PlaneDiagram.IsLocalChange (toPeriodOne D) (toPeriodOne D') e α ∧
      (toPeriodOne D).MeetsDiscIn (coordPair c) r α ∧
        (toPeriodOne (D'.reindex e)).MeetsDiscIn (coordPair c) r α := by
  have key (m : Fin k) {t : ℝ} (ht : t = (α m).start ∨ t = (α m).finish)
      (hx : D (α m).component (2 * π * t) ∉ D.crossings) :
      D'.reindex e (α m).component (2 * π * t) ∉ (D'.reindex e).crossings := by
    have hO := not_onOpen_of_end hdisj m ht
    rw [(h.1 _ _ hO).1]
    exact fun h' => hx ((h.mem_crossings_iff fun hb => hO ((h.2.1.2 _ _).1 hb)).1 h')
  have h1 := meetsDiscIn_toPeriodOne.2 ⟨hr, h.2.1, hdisj, hends⟩
  have h2 := meetsDiscIn_toPeriodOne.2 ⟨hr, h.2.2, hdisj, fun m =>
    ⟨key m (.inl rfl) (hends m).1, key m (.inr rfl) (hends m).2⟩⟩
  exact ⟨isLocalChange_toPeriodOne_iff.2 ⟨c, r, h1, h2, h⟩, h1, h2⟩

/-- An arc shorter than a circle, with parameters of period `2π`, is an arc of period one. -/
theorem exists_arc (i : Fin n) {a b : ℝ} (h : a < b) (h' : b < a + 2 * π) :
    ∃ β : Canon.DiagramArc n, i = β.component ∧ a = 2 * π * β.start ∧ b = 2 * π * β.finish := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨⟨i, a / (2 * π), b / (2 * π), div_lt_div_of_pos_right h hp, ?_⟩, rfl,
    (mul_div_cancel₀ a hp.ne').symm, (mul_div_cancel₀ b hp.ne').symm⟩
  rw [div_add_one hp.ne']
  exact div_lt_div_of_pos_right h' hp

/-- Adding a curl agrees. -/
theorem addsCurl_toPeriodOne_iff :
    (toPeriodOne D).AddsCurl (toPeriodOne D') ↔
      ∃ (e : Equiv.Perm (Fin n)) (c : _) (r : _) (i : _) (a b s t : _),
        D.AddsKink (D'.reindex e) c r i a b s t := by
  constructor
  · rintro ⟨e, α, hloc, h0, h1⟩
    obtain ⟨c, r, h, h', hch⟩ := isLocalChange_toPeriodOne_iff.1 hloc
    obtain ⟨p, hp⟩ := encard_eq_one.1 h1
    refine ⟨e, c, r, (α 0).component, 2 * π * (α 0).start, 2 * π * (α 0).finish, 2 * π * p.1,
      2 * π * p.2, ?_, ?_, ?_⟩
    · simp only [Unique.exists_iff] at hch
      exact hch
    · exact (arcSelfMeet_eq_image h 0).trans ((congrArg (scale '' ·) h0).trans (image_empty _))
    · exact (arcSelfMeet_eq_image h' 0).trans ((congrArg (scale '' ·) hp).trans image_singleton)
  · rintro ⟨e, c, r, i, a, b, s, t, h⟩
    obtain ⟨β, rfl, rfl, rfl⟩ := exists_arc i h.left_lt_right h.lt_add_two_pi
    have hends {t : ℝ} (ht : t ∈ Icc β.start β.finish) :
        D β.component (2 * π * t) ∉ D.crossings :=
      h.1.2.1.notMem_crossings h.2.1 ((h.1.2.1.1 _ _).2
        ⟨rfl, 0, by simpa using two_pi_mul_mem_Icc_iff.2 ht⟩)
    obtain ⟨hloc, h1, h2⟩ := isLocalChange_of_changedInDisc (α := fun _ : Fin 1 => β) h.radius_pos
      (by simp only [exists_const]; exact h.1) (fun m m' _ _ _ _ => Subsingleton.elim m m')
      fun _ => ⟨hends ⟨le_rfl, β.start_lt.le⟩, hends ⟨β.start_lt.le, le_rfl⟩⟩
    refine ⟨e, _, hloc, ?_, ?_⟩
    · exact image_eq_empty.1 ((arcSelfMeet_eq_image h1 0).symm.trans h.2.1)
    · have := (arcSelfMeet_eq_image h2 0).symm.trans h.2.2
      rw [← scale_injective.encard_image]
      exact (congrArg encard this).trans (encard_singleton _)

/-- Renumbering the components and then numbering them as before gives back the diagram. -/
theorem reindex_reindex_symm (D : Diagram.PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).reindex σ.symm = D :=
  Diagram.PlaneDiagram.ext
    (fun i t => congrArg (fun j => D j t) (σ.apply_symm_apply i))
    fun i t => Iff.of_eq (congrArg (fun j => D.IsOver j t) (σ.apply_symm_apply i))

/-- **The first Reidemeister moves agree**, up to a renumbering of the components. -/
theorem isOmega1_toPeriodOne_iff :
    (toPeriodOne D).IsOmega1 (toPeriodOne D') ↔ ∃ σ, D.IsOmega1 (D'.reindex σ) := by
  rw [Canon.PlaneDiagram.IsOmega1, addsCurl_toPeriodOne_iff, addsCurl_toPeriodOne_iff]
  constructor
  · rintro (⟨σ, h⟩ | ⟨σ, c, r, i, a, b, s, t, h⟩)
    · exact ⟨σ, .inl h⟩
    · have := h.reindex σ.symm
      rw [reindex_reindex_symm] at this
      exact ⟨σ.symm, .inr ⟨_, _, _, _, _, _, _, this⟩⟩
  · rintro ⟨σ, h | ⟨c, r, i, a, b, s, t, h⟩⟩
    · exact .inl ⟨σ, h⟩
    · have := h.reindex σ.symm
      rw [reindex_reindex_symm] at this
      exact .inr ⟨σ.symm, _, _, _, _, _, _, _, this⟩

/-- Arcs without common parameters have no common points. -/
theorem not_onClosed_of_not_sameParam {β γ : Canon.DiagramArc n}
    (h : ∀ {s t}, s ∈ Icc (2 * π * β.start) (2 * π * β.finish) →
      t ∈ Icc (2 * π * γ.start) (2 * π * γ.finish) →
        ¬ Diagram.SameParam β.component γ.component s t) {l : Fin n} {u : ℝ}
    (hβ : OnClosed β l u) (hγ : OnClosed γ l u) : False := by
  obtain ⟨rfl, m, hm⟩ := hβ
  obtain ⟨hc, m', hm'⟩ := hγ
  exact h hm hm' ⟨hc, m - m', by push_cast; ring⟩

/-- Adding a bigon agrees. -/
theorem addsBigon_toPeriodOne_iff :
    (toPeriodOne D).AddsBigon (toPeriodOne D') ↔
      ∃ (e : Equiv.Perm (Fin n)) (c : _) (r : _) (i : _) (j : _) (a b a' b' : _) (p q : _),
        D.AddsBigon (D'.reindex e) c r i j a b a' b' p q := by
  constructor
  · rintro ⟨e, α, hloc, hself, h0, h2, hover⟩
    obtain ⟨c, r, h, h', hch⟩ := isLocalChange_toPeriodOne_iff.1 hloc
    simp only [Fin.exists_fin_two] at hch
    have hs (m : Fin 2) := (arcSelfMeet_eq_image h m).trans
      ((congrArg (scale '' ·) (hself m).1).trans (image_empty _))
    have hs' (m : Fin 2) := (arcSelfMeet_eq_image h' m).trans
      ((congrArg (scale '' ·) (hself m).2).trans (image_empty _))
    have key (x y : ℝ × ℝ) (hxy : x.1 < y.1)
        (hm : (toPeriodOne D').mutualCrossings ((α 0).map e) ((α 1).map e) = {x, y}) :
        D.AddsBigon (D'.reindex e) c r (α 0).component (α 1).component (2 * π * (α 0).start)
          (2 * π * (α 0).finish) (2 * π * (α 1).start) (2 * π * (α 1).finish) (scale x)
          (scale y) :=
      ⟨hch, hs 0, hs 1, (arcMeet_eq_image h (by decide)).trans
        ((congrArg (scale '' ·) h0).trans (image_empty _)), hs' 0, hs' 1,
        (arcMeet_eq_image h' (by decide)).trans ((congrArg (scale '' ·) hm).trans (image_pair ..)),
        mul_lt_mul_of_pos_left hxy (by positivity), hover x (hm ▸ .inl rfl),
        hover y (hm ▸ .inr rfl)⟩
    obtain ⟨x, y, hxy, hm⟩ := encard_eq_two.1 h2
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hlt
    · exact ⟨e, c, r, _, _, _, _, _, _, _, _, key x y hlt hm⟩
    · obtain ⟨-, hx, hx'⟩ := hm.ge (.inl rfl)
      obtain ⟨-, hy, hy'⟩ := hm.ge (.inr rfl)
      refine (SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty (hs' 1)
        (two_pi_mul_mem_Icc_iff.2 (Ioo_subset_Icc_self hx))
        (two_pi_mul_mem_Icc_iff.2 (Ioo_subset_Icc_self hy)) (fun h => hxy (Prod.ext heq
          (mul_left_cancel₀ (by positivity) h))) (coordPair.injective ?_)).elim
      exact hx'.symm.trans ((congrArg _ heq).trans hy')
    · exact ⟨e, c, r, _, _, _, _, _, _, _, _, key y x hlt (hm.trans (pair_comm ..))⟩
  · rintro ⟨e, c, r, i, j, a, b, a', b', p, q, h⟩
    have ⟨hab, hab'⟩ := h.mem_Ioo h.fst_mem_arcMeet
    obtain ⟨β, rfl, rfl, rfl⟩ := exists_arc i (hab.1.trans hab.2) h.lt_add_two_pi
    obtain ⟨γ, rfl, rfl, rfl⟩ := exists_arc j (hab'.1.trans hab'.2) h.lt_add_two_pi'
    have ⟨hch, hβ, hγ, h0, hβ', hγ', hpq, hlt, hp, hq⟩ := h
    have hdisj {l : Fin n} {u : ℝ} (hβ : OnClosed β l u) (hγ : OnClosed γ l u) : False :=
      not_onClosed_of_not_sameParam h.not_sameParam hβ hγ
    have hends (m : Fin 2) {t : ℝ} (ht : t ∈ Icc (![β, γ] m).start (![β, γ] m).finish) :
        D (![β, γ] m).component (2 * π * t) ∉ D.crossings := by
      refine h.notMem_crossings_of_mem_closedBall ((hch.2.1.1 _ _).2 ?_)
      have hm : OnClosed (![β, γ] m) (![β, γ] m).component (2 * π * t) :=
        ⟨rfl, 0, by simpa using two_pi_mul_mem_Icc_iff.2 ht⟩
      fin_cases m
      exacts [.inl hm, .inr hm]
    obtain ⟨hloc, h1, h2⟩ := isLocalChange_of_changedInDisc (α := ![β, γ]) h.radius_pos
      (by simp only [Fin.exists_fin_two]; exact hch)
      (fun m m' l u hm hm' => by
        fin_cases m <;> fin_cases m'
        exacts [rfl, (hdisj hm hm').elim, (hdisj hm' hm).elim, rfl])
      fun m => ⟨hends m ⟨le_rfl, (![β, γ] m).start_lt.le⟩,
        hends m ⟨(![β, γ] m).start_lt.le, le_rfl⟩⟩
    have h3 := (arcMeet_eq_image h1 (m := 0) (m' := 1) (by decide)).symm.trans h0
    have h4 := (arcMeet_eq_image h2 (m := 0) (m' := 1) (by decide)).symm.trans hpq
    refine ⟨e, _, hloc, fun m => ?_, image_eq_empty.1 h3, ?_, fun x hx => ?_⟩
    · have h5 := arcSelfMeet_eq_image h1 m
      have h6 := arcSelfMeet_eq_image h2 m
      fin_cases m
      · exact ⟨image_eq_empty.1 (h5.symm.trans hβ), image_eq_empty.1 (h6.symm.trans hβ')⟩
      · exact ⟨image_eq_empty.1 (h5.symm.trans hγ), image_eq_empty.1 (h6.symm.trans hγ')⟩
    · rw [← scale_injective.encard_image]
      exact (congrArg encard h4).trans (encard_pair fun e => hlt.ne (congrArg Prod.fst e))
    · obtain rfl | rfl : scale x = p ∨ scale x = q := h4.le ⟨x, hx, rfl⟩
      exacts [hp, hq]

/-- **The second Reidemeister moves agree**, up to a renumbering of the components. -/
theorem isOmega2_toPeriodOne_iff :
    (toPeriodOne D).IsOmega2 (toPeriodOne D') ↔ ∃ σ, D.IsOmega2 (D'.reindex σ) := by
  rw [Canon.PlaneDiagram.IsOmega2, addsBigon_toPeriodOne_iff, addsBigon_toPeriodOne_iff]
  constructor
  · rintro (⟨σ, h⟩ | ⟨σ, c, r, i, j, a, b, a', b', p, q, h⟩)
    · exact ⟨σ, .inl h⟩
    · have := h.reindex σ.symm
      rw [reindex_reindex_symm] at this
      exact ⟨σ.symm, .inr ⟨_, _, _, _, _, _, _, _, _, _, this⟩⟩
  · rintro ⟨σ, h | ⟨c, r, i, j, a, b, a', b', p, q, h⟩⟩
    · exact .inl ⟨σ, h⟩
    · have := h.reindex σ.symm
      rw [reindex_reindex_symm] at this
      exact .inr ⟨σ.symm, _, _, _, _, _, _, _, _, _, _, this⟩

end SharedLemmasB.PlaneDiagram
