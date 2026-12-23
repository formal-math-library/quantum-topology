import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Triangle
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.MoveTwo
import Canon.Lemmas.Skein.MarkedReidemeister.LayeredMove

/-!
# The third Reidemeister move of marked diagrams

Three arcs in a disc lie one above the other and cross each other once, and the two crossings on
each arc change their order.  For diagrams with marked pairs of opposite corners
(`Canon.MarkedDiagram.IsMoveThree`) and for diagrams with marked corners
(`Diagram.MarkedDiagram.IsMove3`) this is the same move, for a suitable choice of one corner of each
marked pair of the second diagram.

## Main results

* `Published3.Links.MarkedDiagram.isMoveThree_iff`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open SharedLemmasB.PlaneDiagram (crossingAt)
open Diagram.MarkedDiagram (OppositeOrder)

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' k : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : ℝ × ℝ → F}
  {D D₁ : Diagram.MarkedDiagram J F n} {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- The places where two arcs meet, as pairs of parameters of period `2π`. -/
def meetings (D : Diagram.MarkedDiagram J F n) (β γ : Canon.DiagramArc n) : Set (ℝ × ℝ) :=
  D.arcMeet β.component (angle β.start) (angle β.finish) γ.component (angle γ.start)
    (angle γ.finish)

/-- The given arcs have no double points, each two of them meet once, at the parameters `p`, and of
two arcs the one with the smaller index is above, read in the chart `e`. -/
structure IsLayered (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (arc : Fin k → Canon.DiagramArc n) (D : Diagram.MarkedDiagram J F n)
    (p : Fin k → Fin k → ℝ × ℝ) : Prop where
  doublePoints_eq : ∀ l, doublePoints D (arc l) = ∅
  meetings_eq : ∀ l m, l ≠ m → meetings D (arc l) (arc m) = {p l m}
  overIn : ∀ l m, l < m → D.OverIn e (arc l).component (p l m).1 (arc m).component (p l m).2

variable [IsManifold J ∞ F] [T2Space F] {arc arc' : Fin k → Canon.DiagramArc n}

/-- One crossing of two arcs, with parameters of period one and of period `2π`. -/
lemma mutualCrossings_eq_singleton_iff (h : IsWidened e arc arc' φ D) {l m : Fin k} (hlm : l ≠ m)
    {q : ℝ × ℝ} : (toPair D).mutualCrossings (arc' l) (arc' m) = {q} ↔
      meetings D (arc l) (arc m) = {(angle q.1, angle q.2)} := by
  rw [h.mutualCrossings_eq hlm]
  have hs := SharedLemmasB.PlaneDiagram.scale_surjective
  have hi := SharedLemmasB.PlaneDiagram.scale_injective
  refine Iff.trans ?_ hs.preimage_injective.eq_iff
  rw [show (angle q.1, angle q.2) = SharedLemmasB.PlaneDiagram.scale q from rfl,
    ← image_singleton, hi.preimage_image]
  exact Iff.rfl

/-- At a crossing of two arcs the window and the chart show the same arc above. -/
lemma isAboveIn_iff_overIn (h : IsWidened e arc arc' φ D) {l m : Fin k} (hlm : l ≠ m) {q : ℝ × ℝ}
    (hq : (angle q.1, angle q.2) ∈ meetings D (arc l) (arc m)) :
    (toPair D).IsAboveIn φ ((arc' l).component, q.1) ((arc' m).component, q.2) ↔
      D.OverIn e (arc l).component (angle q.1) (arc m).component (angle q.2) := by
  rw [h.component_eq, h.component_eq]
  refine h.isAboveIn_iff ((arc l).component, q.1) ((arc m).component, q.2)
    ((h.hasArcs.mem_iff _).2 ⟨l, rfl, 0, by simpa using angle_mem_Icc_iff.1 hq.1⟩) hq.2.2 ?_
  rintro ⟨h1, j, hj⟩
  change q.2 = q.1 + j at hj
  refine hlm (h.hasArcs.disjoint l m ((arc l).component, q.1)
    ⟨rfl, 0, by simpa using angle_mem_Icc_iff.1 hq.1⟩ ⟨h1, j, ?_⟩)
  exact hj ▸ angle_mem_Icc_iff.1 hq.2.1

/-- Layered arcs, in terms of a window and the marked pairs of corners. -/
lemma exists_isLayered_iff (h : IsWidened e arc arc' φ D) : (∃ p, IsLayered e arc D p) ↔
    (∀ l, (toPair D).selfCrossings (arc' l) = ∅) ∧
      (∀ l m, l ≠ m → ((toPair D).mutualCrossings (arc' l) (arc' m)).encard = 1) ∧
        ∀ l m, l < m → ∀ st ∈ (toPair D).mutualCrossings (arc' l) (arc' m),
          (toPair D).IsAboveIn φ ((arc' l).component, st.1) ((arc' m).component, st.2) := by
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    have h4 : ∀ l m, l ≠ m → (toPair D).mutualCrossings (arc' l) (arc' m) =
        {(turn (p l m).1, turn (p l m).2)} := fun l m hlm => by
      rw [mutualCrossings_eq_singleton_iff h hlm, h2 l m hlm, angle_turn, angle_turn]
    refine ⟨fun l => (h.selfCrossings_eq l).trans (h1 l), fun l m hlm => ?_, fun l m hlm q hq => ?_⟩
    · rw [h4 l m hlm, encard_singleton]
    · rw [h4 l m hlm.ne, mem_singleton_iff] at hq
      subst hq
      rw [isAboveIn_iff_overIn h hlm.ne (by simp [h2 l m hlm.ne, angle_turn]), angle_turn,
        angle_turn]
      exact h3 l m hlm
  · rintro ⟨h1, h2, h3⟩
    have h4 (l m) : ∃ q, l ≠ m → (toPair D).mutualCrossings (arc' l) (arc' m) = {q} := by
      by_cases hlm : l = m
      · exact ⟨0, fun h => (h hlm).elim⟩
      · obtain ⟨q, hq⟩ := encard_eq_one.1 (h2 l m hlm)
        exact ⟨q, fun _ => hq⟩
    choose q hq using h4
    refine ⟨fun l m => (angle (q l m).1, angle (q l m).2),
      fun l => (h.selfCrossings_eq l).symm.trans (h1 l),
      fun l m hlm => (mutualCrossings_eq_singleton_iff h hlm).1 (hq l m hlm), fun l m hlm => ?_⟩
    have h5 := (mutualCrossings_eq_singleton_iff h hlm.ne).1 (hq l m hlm.ne)
    exact (isAboveIn_iff_overIn h hlm.ne (h5 ▸ mem_singleton _)).1
      (h3 l m hlm _ (hq l m hlm.ne ▸ mem_singleton _))

/-- The inverse change of parameter keeps the order. -/
lemma turn_lt_turn_iff {s t : ℝ} : turn s < turn t ↔ s < t :=
  div_lt_div_iff_of_pos_right (by positivity)

omit [IsManifold J ∞ F] [T2Space F] in
/-- A point of the circles on two of the arcs in a disc: the arcs are the same. -/
lemma HasArcs.eq_of_sameParam (h : HasArcs e D arc) {l m : Fin k} {u v : ℝ}
    (hu : u ∈ Icc (angle (arc l).start) (angle (arc l).finish))
    (hv : v ∈ Icc (angle (arc m).start) (angle (arc m).finish))
    (huv : Diagram.SameParam (arc l).component (arc m).component u v) : l = m := by
  rw [← angle_turn u] at hu huv
  rw [← angle_turn v] at hv huv
  obtain ⟨h1, j, hj⟩ := sameParam_angle.1 huv
  change turn v = turn u + j at hj
  exact h.disjoint l m ((arc l).component, turn u) ⟨rfl, 0, by simpa using angle_mem_Icc_iff.1 hu⟩
    ⟨h1, j, hj ▸ angle_mem_Icc_iff.1 hv⟩

omit [IsManifold J ∞ F] [T2Space F] in
/-- The crossings of one of the layered arcs with two others are at different parameters. -/
lemma IsLayered.ne {p : Fin k → Fin k → ℝ × ℝ} (h : IsLayered e arc D p) (hD : HasArcs e D arc)
    {l m m' : Fin k} (hlm : l ≠ m) (hlm' : l ≠ m') (hmm' : m ≠ m') : (p l m).1 ≠ (p l m').1 := by
  intro heq
  obtain ⟨h1, h2, h3⟩ : p l m ∈ meetings D (arc l) (arc m) := h.2 l m hlm ▸ mem_singleton _
  obtain ⟨h1', h2', h3'⟩ : p l m' ∈ meetings D (arc l) (arc m') := h.2 l m' hlm' ▸ mem_singleton _
  rcases D.no_triple h3.symm (heq ▸ h3') with h4 | h4 | h4
  · exact hlm (hD.eq_of_sameParam h2 h1 h4).symm
  · exact hlm' (hD.eq_of_sameParam h1 h2' h4)
  · exact hmm' (hD.eq_of_sameParam h2 h2' h4)

/-- The crossings on each arc come in one order in the first diagram and in the other order in the
second one. -/
def IsReversed (p p' : Fin k → Fin k → ℝ × ℝ) : Prop :=
  ∀ l m m', l ≠ m → l ≠ m' → m ≠ m' → OppositeOrder (p l m).1 (p l m').1 (p' l m).1 (p' l m').1

/-- The orders of the crossings on the arcs, in terms of a window. -/
lemma isReversed_iff (h : IsWidened e arc arc' φ D) (h₁ : IsWidened e arc arc' φ D₁)
    {p p₁ : Fin k → Fin k → ℝ × ℝ} (hp : IsLayered e arc D p) (hp₁ : IsLayered e arc D₁ p₁) :
    IsReversed p p₁ ↔ ∀ l m m', l ≠ m → l ≠ m' → m ≠ m' →
      ∀ st ∈ (toPair D).mutualCrossings (arc' l) (arc' m),
      ∀ uv ∈ (toPair D).mutualCrossings (arc' l) (arc' m'),
      ∀ st' ∈ (toPair D₁).mutualCrossings (arc' l) (arc' m),
      ∀ uv' ∈ (toPair D₁).mutualCrossings (arc' l) (arc' m'), (st.1 < uv.1 ↔ uv'.1 < st'.1) := by
  have h2 {X : Diagram.MarkedDiagram J F n} (hX : IsWidened e arc arc' φ X)
      {q : Fin k → Fin k → ℝ × ℝ} (hq : IsLayered e arc X q) {l m : Fin k} (hlm : l ≠ m) :
      (toPair X).mutualCrossings (arc' l) (arc' m) = {(turn (q l m).1, turn (q l m).2)} := by
    rw [mutualCrossings_eq_singleton_iff hX hlm, hq.2 l m hlm, angle_turn, angle_turn]
  constructor
  · intro h3 l m m' hlm hlm' hmm' st hst uv huv st' hst' uv' huv'
    rw [h2 h hp hlm, mem_singleton_iff] at hst
    rw [h2 h hp hlm', mem_singleton_iff] at huv
    rw [h2 h₁ hp₁ hlm, mem_singleton_iff] at hst'
    rw [h2 h₁ hp₁ hlm', mem_singleton_iff] at huv'
    subst hst huv hst' huv'
    rw [turn_lt_turn_iff, turn_lt_turn_iff]
    rcases h3 l m m' hlm hlm' hmm' with h4 | h4
    · exact iff_of_true h4.1 h4.2
    · exact iff_of_false h4.1.not_gt h4.2.not_gt
  · intro h3 l m m' hlm hlm' hmm'
    have h4 {m m' : Fin k} (hlm : l ≠ m) (hlm' : l ≠ m') (hmm' : m ≠ m') :=
      h3 l m m' hlm hlm' hmm' _ (h2 h hp hlm ▸ mem_singleton _) _ (h2 h hp hlm' ▸ mem_singleton _) _
        (h2 h₁ hp₁ hlm ▸ mem_singleton _) _ (h2 h₁ hp₁ hlm' ▸ mem_singleton _)
    have h5 := h4 hlm hlm' hmm'
    have h6 := h4 hlm' hlm hmm'.symm
    rw [turn_lt_turn_iff, turn_lt_turn_iff] at h5 h6
    exact (lt_or_gt_of_ne (hp.ne h.hasArcs hlm hlm' hmm')).imp (fun h7 => ⟨h7, h5.1 h7⟩)
      fun h7 => ⟨h7, h6.1 h7⟩

omit [IsManifold J ∞ F] [T2Space F] in
/-- Layered arcs whose crossings change their order have different ends. -/
lemma injective_ends_of_isReversed {arc : Fin 3 → Canon.DiagramArc n} (h : IsDiscChange e arc D D₁)
    {p p₁ : Fin 3 → Fin 3 → ℝ × ℝ} (hp : IsLayered e arc D p) (hp₁ : IsLayered e arc D₁ p₁)
    (hr : IsReversed p p₁) : Injective fun x : Fin 3 × Bool =>
      D (arc x.1).component (angle (beyond (arc x.1) x.2 0)) := by
  rintro ⟨l, b⟩ ⟨m, c⟩ hbc
  change D (arc l).component (angle (beyond (arc l) b 0)) =
    D (arc m).component (angle (beyond (arc m) c 0)) at hbc
  by_cases hlm : l = m
  · subst hlm
    have h1 := @injective_ends _ _ _ _ _ _ _ _ _ _ D (arc l)
      (doublePoints_eq_empty_iff.1 (hp.1 l)) (0, b) (0, c) hbc
    exact Prod.ext rfl (Prod.ext_iff.1 h1).2
  · exfalso
    obtain ⟨m', hlm', hmm'⟩ : ∃ m', l ≠ m' ∧ m ≠ m' :=
      (by decide : ∀ l m : Fin 3, ∃ m', l ≠ m' ∧ m ≠ m') l m
    have h1 (l b) := angle_mem_Icc_iff.2 (beyond_zero_mem_Icc (arc l) b)
    have h2 : (_, _) ∈ meetings D (arc l) (arc m) := ⟨h1 l b, h1 m c, hbc⟩
    have h3 : (_, _) ∈ meetings D₁ (arc l) (arc m) := ⟨h1 l b, h1 m c,
      (h.apply_end (l, b)).trans (hbc.trans (h.apply_end (m, c)).symm)⟩
    rw [hp.2 l m hlm, mem_singleton_iff] at h2
    rw [hp₁.2 l m hlm, mem_singleton_iff] at h3
    have h4 := hr l m m' hlm hlm' hmm'
    rw [← h2, ← h3] at h4
    have h5 : p l m' ∈ meetings D (arc l) (arc m') := hp.2 l m' hlm' ▸ mem_singleton _
    have h6 : p₁ l m' ∈ meetings D₁ (arc l) (arc m') := hp₁.2 l m' hlm' ▸ mem_singleton _
    have h7 : _ ∈ Icc (2 * Real.pi * (arc l).start) (2 * Real.pi * (arc l).finish) := h5.1
    have h8 : _ ∈ Icc (2 * Real.pi * (arc l).start) (2 * Real.pi * (arc l).finish) := h6.1
    cases b <;> simp only [beyond, cond_true, cond_false, sub_zero, add_zero] at h4 <;>
      rcases h4 with h4 | h4 <;> linarith [h7.1, h7.2, h8.1, h8.2, h4.1, h4.2]

omit [IsManifold J ∞ F] [T2Space F] in
/-- The places where two arcs meet, with the arcs in the other order. -/
lemma meetings_swap {β γ : Canon.DiagramArc n} {x : ℝ × ℝ} (h : meetings D β γ = {x}) :
    meetings D γ β = {x.swap} := by
  ext q
  rw [mem_singleton_iff, ← Prod.swap_inj, Prod.swap_swap, ← mem_singleton_iff, ← h]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩

omit [IsManifold J ∞ F] [T2Space F] in
/-- The parameters of a crossing of layered arcs, with the arcs in the other order. -/
lemma IsLayered.swap {p : Fin k → Fin k → ℝ × ℝ} (h : IsLayered e arc D p) {l m : Fin k}
    (hlm : l ≠ m) : p m l = (p l m).swap := by
  rw [← singleton_eq_singleton_iff, ← h.2 m l hlm.symm]
  exact meetings_swap (h.2 l m hlm)

omit [IsManifold J ∞ F] [T2Space F] in
/-- The arcs of a triangle are layered. -/
lemma isLayered_of_isTriangle {β γ δ : Canon.DiagramArc n} {x y z : ℝ × ℝ}
    (h : D.IsTriangle e β.component γ.component δ.component (angle β.start) (angle β.finish)
      (angle γ.start) (angle γ.finish) (angle δ.start) (angle δ.finish) x y z) :
    IsLayered e ![β, γ, δ] D (crossingAt x y z) := by
  obtain ⟨-, hs1, hs2, hs3, hx, hy, hz, ox, oy, oz⟩ := h
  refine ⟨fun l => doublePoints_eq_empty_iff.2 ?_, fun l m hlm => ?_, fun l m hlm => ?_⟩
  · fin_cases l
    exacts [hs1, hs2, hs3]
  · fin_cases l <;> fin_cases m
    exacts [(hlm rfl).elim, hx, hy, meetings_swap hx, (hlm rfl).elim, hz, meetings_swap hy,
      meetings_swap hz, (hlm rfl).elim]
  · fin_cases l <;> fin_cases m <;> first | exact absurd hlm (by decide) | assumption

omit [IsManifold J ∞ F] [T2Space F] in
/-- **The third Reidemeister move** of diagrams with marked corners, in terms of three arcs on which
no end is distinguished. -/
lemma isMove3_iff : D.IsMove3 D₁ ↔ ∃ (e : _) (arc : Fin 3 → Canon.DiagramArc n) (p p₁ : _),
    IsDiscChange e arc D D₁ ∧ IsLayered e arc D p ∧ IsLayered e arc D₁ p₁ ∧ IsReversed p p₁ := by
  constructor
  · rintro ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hoff, hT, hT', h1, h2, h3⟩
    have hdisj := hT.not_onArc
    have ⟨hD, hs1, hs2, hs3, hx, hy, hz, _⟩ := hT
    replace hx : x ∈ D.arcMeet i a b j a' b' := hx ▸ mem_singleton x
    replace hy : y ∈ D.arcMeet i a b k a'' b'' := hy ▸ mem_singleton y
    replace hz : z ∈ D.arcMeet j a' b' k a'' b'' := hz ▸ mem_singleton z
    have hlt {a b s t s' t' : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
        (h : OppositeOrder s t s' t') : a < b := h.elim
      (fun h => hs.1.trans_lt (h.1.trans_le ht.2)) fun h => ht.1.trans_lt (h.1.trans_le hs.2)
    obtain ⟨β, rfl, rfl, rfl⟩ := SharedLemmasB.PlaneDiagram.exists_arc i (hlt hx.1 hy.1 h1)
      (Diagram.MarkedDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty hs1)
    obtain ⟨γ, rfl, rfl, rfl⟩ := SharedLemmasB.PlaneDiagram.exists_arc j (hlt hx.2.1 hz.1 h2)
      (Diagram.MarkedDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty hs2)
    obtain ⟨δ, rfl, rfl, rfl⟩ := SharedLemmasB.PlaneDiagram.exists_arc k (hlt hy.2.1 hz.2.1 h3)
      (Diagram.MarkedDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty hs3)
    refine ⟨e, ![β, γ, δ], crossingAt x y z, crossingAt x' y' z', isDiscChange_iff.2 ⟨he,
      fun l u hu => hoff l u (hu 0) (hu 1) (hu 2), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
      exact hD
    · simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
      exact hT'.1
    · intro m m' l u hm hm'
      obtain ⟨h4, h5, h6⟩ := hdisj l u
      fin_cases m <;> fin_cases m'
      exacts [rfl, (h4 hm hm').elim, (h5 hm hm').elim, (h4 hm' hm).elim, rfl, (h6 hm hm').elim,
        (h5 hm' hm).elim, (h6 hm' hm).elim, rfl]
    · exact isLayered_of_isTriangle hT
    · exact isLayered_of_isTriangle hT'
    · intro l m m' hlm hlm' hmm'
      fin_cases l <;> fin_cases m <;> fin_cases m' <;>
        first
        | contradiction
        | assumption
        | exact Or.symm ‹_›
  · rintro ⟨e, arc, p, p₁, h, hp, hp₁, hr⟩
    obtain ⟨he, hoff, hD, hD₁, -⟩ := isDiscChange_iff.1 h
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false] at hD hD₁
    have key {X : Diagram.MarkedDiagram J F n} {q : Fin 3 → Fin 3 → ℝ × ℝ}
        (hX : ∀ j u, X j u ∈ Diagram.MarkedDiagram.disc e ↔ _) (hq : IsLayered e arc X q) :
        X.IsTriangle e (arc 0).component (arc 1).component (arc 2).component (angle (arc 0).start)
          (angle (arc 0).finish) (angle (arc 1).start) (angle (arc 1).finish) (angle (arc 2).start)
          (angle (arc 2).finish) (q 0 1) (q 0 2) (q 1 2) :=
      ⟨hX, doublePoints_eq_empty_iff.1 (hq.1 0), doublePoints_eq_empty_iff.1 (hq.1 1),
        doublePoints_eq_empty_iff.1 (hq.1 2), hq.2 0 1 (by decide), hq.2 0 2 (by decide),
        hq.2 1 2 (by decide), hq.3 0 1 (by decide), hq.3 0 2 (by decide), hq.3 1 2 (by decide)⟩
    refine ⟨e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, fun l u h0 h1 h2 => hoff l u ?_,
      key hD hp, key hD₁ hp₁, hr 0 1 2 (by decide) (by decide) (by decide), ?_, ?_⟩
    · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
      exact ⟨h0, h1, h2, trivial⟩
    · have := hr 1 0 2 (by decide) (by decide) (by decide)
      rwa [hp.swap (l := 0) (by decide), hp₁.swap (l := 0) (by decide)] at this
    · have := hr 2 0 1 (by decide) (by decide) (by decide)
      rwa [hp.swap (l := 0) (by decide), hp₁.swap (l := 0) (by decide),
        hp.swap (l := 1) (by decide), hp₁.swap (l := 1) (by decide)] at this

/-- **The third Reidemeister moves** of diagrams with marked pairs of corners and of diagrams with
marked corners are the same, for a suitable choice of the marked corners of the second diagram. -/
theorem isMoveThree_iff : (toPair D).IsMoveThree (toPair D') σ ↔
    ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧ D.IsMove3 D₁ := by
  constructor
  · rintro ⟨φ, arc, hloc, h1, h2, h3, h4⟩
    obtain ⟨e, D₁, h₁, hch, hw, hw₁⟩ := exists_isDiscChange hloc
    have hm (l m : Fin 3) := mutualCrossings_map h₁ (arc l) (arc m)
    obtain ⟨p, hp⟩ := (exists_isLayered_iff hw).2 ⟨fun l => (h1 l).1, fun l m hlm => (h2 l m hlm).1,
      fun l m hlm => (h3 l m hlm).1⟩
    obtain ⟨p₁, hp₁⟩ := (exists_isLayered_iff hw₁).2
      ⟨fun l => (selfCrossings_map h₁ (arc l)).symm.trans (h1 l).2,
        fun l m hlm => (congrArg encard (hm l m)).symm.trans (h2 l m hlm).2,
        fun l m hlm st hst => (isAboveIn_map h₁ (_, _) (_, _)).1
          ((h3 l m hlm).2 st ((hm l m).ge hst))⟩
    exact ⟨D₁, h₁, isMove3_iff.2 ⟨e, arc, p, p₁, hch, hp, hp₁, (isReversed_iff hw hw₁ hp hp₁).2
      fun l m m' hlm hlm' hmm' st hst uv huv st' hst' uv' huv' => h4 l m m' hlm hlm' hmm' st hst uv
        huv st' ((hm l m).ge hst') uv' ((hm l m').ge huv')⟩⟩
  · rintro ⟨D₁, h₁, h⟩
    obtain ⟨e, arc, p, p₁, hch, hp, hp₁, hr⟩ := isMove3_iff.1 h
    obtain ⟨φ, arc', hloc, hw, hw₁⟩ :=
      hch.exists_isLocalChange (injective_ends_of_isReversed hch hp hp₁ hr) h₁
    have hm (l m : Fin 3) := mutualCrossings_map h₁ (arc' l) (arc' m)
    obtain ⟨h1, h2, h3⟩ := (exists_isLayered_iff hw).1 ⟨p, hp⟩
    obtain ⟨h1', h2', h3'⟩ := (exists_isLayered_iff hw₁).1 ⟨p₁, hp₁⟩
    refine ⟨φ, arc', hloc, fun l => ⟨h1 l, (selfCrossings_map h₁ (arc' l)).trans (h1' l)⟩,
      fun l m hlm => ⟨h2 l m hlm, (congrArg encard (hm l m)).trans (h2' l m hlm)⟩,
      fun l m hlm => ⟨h3 l m hlm, fun st hst => (isAboveIn_map h₁ (_, _) (_, _)).2
        (h3' l m hlm st ((hm l m).le hst))⟩, ?_⟩
    intro l m m' hlm hlm' hmm' st hst uv huv st' hst' uv' huv'
    exact (isReversed_iff hw hw₁ hp hp₁).1 hr l m m' hlm hlm' hmm' st hst uv huv st'
      ((hm l m).le hst') uv' ((hm l m').le huv')

end Published3.Links.MarkedDiagram
