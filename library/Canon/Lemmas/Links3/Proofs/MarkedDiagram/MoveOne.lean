import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Moves
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.DiscChange

/-!
# The first Reidemeister move of marked diagrams

A curl is added to a diagram with marked pairs of opposite corners (`Canon.MarkedDiagram.AddsCurl`)
exactly when it is added to the diagrams with marked corners (`Diagram.MarkedDiagram.AddsKink`), for
a suitable choice of one corner of each marked pair of the second diagram.  So the first
Reidemeister moves are the same.

## Main results

* `Published3.Links.MarkedDiagram.addsCurl_iff`: adding a curl.
* `Published3.Links.MarkedDiagram.isMoveOne_iff`: the first Reidemeister move.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' k : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : ℝ × ℝ → F}
  {arc : Fin k → Canon.DiagramArc n} {D D₁ : Diagram.MarkedDiagram J F n}
  {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- The double points of an arc, each as its pair of increasing parameters of period one. -/
def doublePoints (D : Diagram.MarkedDiagram J F n) (β : Canon.DiagramArc n) : Set (ℝ × ℝ) :=
  {st | st.1 < st.2 ∧ (angle st.1, angle st.2) ∈
    D.arcSelfMeet β.component (angle β.start) (angle β.finish)}

/-- The official double points of an arc come in two orders. -/
lemma swap_mem_arcSelfMeet {i : Fin n} {a b : ℝ} {p : ℝ × ℝ} (h : p ∈ D.arcSelfMeet i a b) :
    p.swap ∈ D.arcSelfMeet i a b := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- A double point of an arc gives one pair of increasing parameters. -/
lemma exists_mem_doublePoints {β : Canon.DiagramArc n} {p : ℝ × ℝ}
    (h : p ∈ D.arcSelfMeet β.component (angle β.start) (angle β.finish)) :
    ∃ q ∈ doublePoints D β, p = (angle q.1, angle q.2) ∨ p = (angle q.2, angle q.1) := by
  have hlt {s t : ℝ} (h : s < t) : turn s < turn t := div_lt_div_of_pos_right h (by positivity)
  rcases lt_or_gt_of_ne h.2.2.1 with h1 | h1
  · exact ⟨(turn p.1, turn p.2), ⟨hlt h1, by simpa only [angle_turn] using h⟩,
      .inl (by simp only [angle_turn])⟩
  · exact ⟨(turn p.2, turn p.1), ⟨hlt h1, by
      simp only [angle_turn]
      exact swap_mem_arcSelfMeet h⟩, .inr (by simp only [angle_turn])⟩

/-- An arc has no double points in both ways of counting them. -/
lemma doublePoints_eq_empty_iff {β : Canon.DiagramArc n} : doublePoints D β = ∅ ↔
    D.arcSelfMeet β.component (angle β.start) (angle β.finish) = ∅ := by
  constructor
  · refine fun h => eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨q, hq, -⟩ := exists_mem_doublePoints hp
    exact (h ▸ hq :)
  · exact fun h => eq_empty_of_forall_notMem fun q hq => (h ▸ hq.2 :)

/-- An arc has one double point in both ways of counting them. -/
lemma encard_doublePoints_eq_one_iff {β : Canon.DiagramArc n} : (doublePoints D β).encard = 1 ↔
    ∃ s t, D.arcSelfMeet β.component (angle β.start) (angle β.finish) = {(s, t), (t, s)} := by
  rw [encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x ∈ doublePoints D β := hx ▸ mem_singleton x
    refine ⟨angle x.1, angle x.2, subset_antisymm (fun p hp => ?_) ?_⟩
    · obtain ⟨q, hq, hpq⟩ := exists_mem_doublePoints hp
      obtain rfl : q = x := by rwa [hx] at hq
      exact hpq
    · rintro p (rfl | rfl)
      exacts [hx'.2, swap_mem_arcSelfMeet hx'.2]
  · rintro ⟨s, t, hst⟩
    obtain ⟨q, hq, -⟩ := exists_mem_doublePoints (hst ▸ mem_insert (s, t) _)
    refine ⟨q, subset_antisymm (fun p hp => ?_) (singleton_subset_iff.2 hq)⟩
    have hinj {s t : ℝ} (h : angle s = angle t) : s = t := LeftInverse.injective turn_angle h
    have h1 := hst ▸ hp.2
    have h2 := hst ▸ hq.2
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Prod.ext (hinj (h1.1.trans h2.1.symm)) (hinj (h1.2.trans h2.2.symm))
    · exact absurd hp.1 (hinj (h1.1.trans h2.2.symm) ▸ hinj (h1.2.trans h2.1.symm) ▸ hq.1.not_gt)
    · exact absurd hp.1 (hinj (h1.1.trans h2.2.symm) ▸ hinj (h1.2.trans h2.1.symm) ▸ hq.1.not_gt)
    · exact Prod.ext (hinj (h1.1.trans h2.1.symm)) (hinj (h1.2.trans h2.2.symm))

/-- A diagram and one with a kink added differ by a change on an arc in the disc. -/
lemma exists_isDiscChange_of_addsKink {i : Fin n} {a b s t : ℝ} (h : D.AddsKink D₁ e i a b s t) :
    ∃ β : Canon.DiagramArc n, IsDiscChange e (fun _ : Fin 1 => β) D D₁ ∧ i = β.component ∧
      a = angle β.start ∧ b = angle β.finish := by
  obtain ⟨he, hoff, hD, hD₁, h0, h1⟩ := h
  have hst : (s, t) ∈ D₁.arcSelfMeet i a b := h1 ▸ mem_insert _ _
  have hab : a < b := by
    rcases lt_or_gt_of_ne hst.2.2.1 with h2 | h2
    · exact hst.1.1.trans_lt (h2.trans_le hst.2.1.2)
    · exact hst.2.1.1.trans_lt (h2.trans_le hst.1.2)
  have hlt : b < a + 2 * Real.pi := by
    by_contra hcon
    have h2 : (a, a + 2 * Real.pi) ∈ D.arcSelfMeet i a b := ⟨⟨le_rfl, hab.le⟩,
      ⟨by linarith [Real.pi_pos], not_lt.1 hcon⟩, by simp [Real.pi_ne_zero], (D.periodic i a).symm⟩
    exact (h0 ▸ h2 :)
  obtain ⟨β, rfl, rfl, rfl⟩ := SharedLemmasB.PlaneDiagram.exists_arc i hab hlt
  exact ⟨β, isDiscChange_iff.2 ⟨he, fun j u hu => hoff j u (hu 0), fun j u => (hD j u).trans
    (exists_const _).symm, fun j u => (hD₁ j u).trans (exists_const _).symm,
    fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩, rfl, rfl, rfl⟩

/-- A change on an arc in a disc by which the arc gets a double point adds a kink. -/
lemma IsDiscChange.addsKink {arc : Fin 1 → Canon.DiagramArc n} (h : IsDiscChange e arc D D₁)
    {s t : ℝ}
    (h0 : D.arcSelfMeet (arc 0).component (angle (arc 0).start) (angle (arc 0).finish) = ∅)
    (h1 : D₁.arcSelfMeet (arc 0).component (angle (arc 0).start) (angle (arc 0).finish) =
      {(s, t), (t, s)}) :
    D.AddsKink D₁ e (arc 0).component (angle (arc 0).start) (angle (arc 0).finish) s t := by
  obtain ⟨he, hoff, hD, hD₁, -⟩ := isDiscChange_iff.1 h
  exact ⟨he, fun j u hu => hoff j u fun m => Subsingleton.elim 0 m ▸ hu, fun j u => (hD j u).trans
    Unique.exists_iff, fun j u => (hD₁ j u).trans Unique.exists_iff, h0, h1⟩

/-- The ends of an arc without double points are different points. -/
lemma injective_ends {β : Canon.DiagramArc n}
    (h : D.arcSelfMeet β.component (angle β.start) (angle β.finish) = ∅) :
    Injective fun x : Fin 1 × Bool => D β.component (angle (beyond β x.2 0)) := by
  have hlt : angle β.start < angle β.finish := mul_lt_mul_of_pos_left β.start_lt (by positivity)
  have hne : D β.component (angle β.start) ≠ D β.component (angle β.finish) := fun h1 =>
    eq_empty_iff_forall_notMem.1 h (angle β.start, angle β.finish)
      ⟨⟨le_rfl, hlt.le⟩, ⟨hlt.le, le_rfl⟩, hlt.ne, h1⟩
  rintro ⟨x, b⟩ ⟨y, c⟩ hbc
  obtain rfl := Subsingleton.elim x y
  cases b <;> cases c <;> simp only [beyond, cond_true, cond_false, sub_zero, add_zero] at hbc
  exacts [rfl, (hne hbc).elim, (hne hbc.symm).elim, rfl]

variable [IsManifold J ∞ F] [T2Space F]

/-- Numbering the components as before gives back an arc. -/
lemma map_map_symm (β : Canon.DiagramArc n) (σ : Fin n ≃ Fin n') : (β.map σ).map σ.symm = β := by
  simp [Canon.DiagramArc.map]

/-- A change inside a window can be read backwards. -/
lemma isLocalChange_symm {X Y : Canon.MarkedDiagram J F}
    {σ : Fin X.numComponents ≃ Fin Y.numComponents}
    {arc : Fin k → Canon.DiagramArc X.numComponents} (h : X.IsLocalChange Y φ σ arc) :
    Y.IsLocalChange X φ σ.symm fun m => (arc m).map σ := by
  have h1 : (fun m => ((arc m).map σ).map σ.symm) = arc := funext fun m => map_map_symm _ _
  have h2 : ∀ p : Fin Y.numComponents × ℝ, (∀ m, ¬ ((arc m).map σ).ContainsInterior p) →
      ∀ m, ¬ (arc m).ContainsInterior (σ.symm p.1, p.2) := fun p hp m hm =>
    hp m ⟨(σ.symm_apply_eq).1 hm.1, hm.2⟩
  refine ⟨h.2.1, h1.symm ▸ h.1, fun p hp => ?_, fun p q hp hq => ?_⟩
  · have h3 := h.2.2.1 _ (h2 p hp)
    rw [σ.apply_symm_apply] at h3
    exact h3.symm
  · have h3 := h.2.2.2 _ _ (h2 p hp) (h2 q hq)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h3
    exact h3.symm

/-- The crossings of an arc on a renumbered component. -/
lemma selfCrossings_map (h : toPair D₁ = toPair (D'.reindex σ)) (β : Canon.DiagramArc n) :
    (toPair D').selfCrossings (β.map σ) = (toPair D₁).selfCrossings β := by
  have hc := ((toPair_eq_iff _ _).1 h).1
  ext ⟨s, t⟩
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact Eq.congr (hc _ _).symm (hc _ _).symm

/-- **Adding a curl** to a diagram with marked pairs of corners is adding a kink to the diagram with
marked corners, for a suitable choice of the marked corners of the second diagram. -/
theorem addsCurl_iff : (toPair D).AddsCurl (toPair D') σ ↔
    ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧ ∃ e i a b s t, D.AddsKink D₁ e i a b s t := by
  constructor
  · rintro ⟨φ, arc, h, h0, h1⟩
    obtain ⟨e, D₁, h₁, hch, hw, hw₁⟩ := exists_isDiscChange h
    refine ⟨D₁, h₁, e, ?_⟩
    obtain ⟨s, t, hst⟩ := encard_doublePoints_eq_one_iff.1 ((congrArg encard
      ((selfCrossings_map h₁ (arc 0)).trans (hw₁.selfCrossings_eq 0))).symm.trans h1)
    exact ⟨_, _, _, s, t, hch.addsKink
      (doublePoints_eq_empty_iff.1 ((hw.selfCrossings_eq 0).symm.trans h0)) hst⟩
  · rintro ⟨D₁, h₁, e, i, a, b, s, t, h⟩
    obtain ⟨β, hch, rfl, rfl, rfl⟩ := exists_isDiscChange_of_addsKink h
    obtain ⟨-, -, -, -, h0, h1⟩ := h
    obtain ⟨φ, arc', hloc, hw, hw₁⟩ := hch.exists_isLocalChange (injective_ends h0) h₁
    exact ⟨φ, arc', hloc, (hw.selfCrossings_eq 0).trans (doublePoints_eq_empty_iff.2 h0),
      (congrArg encard ((selfCrossings_map h₁ (arc' 0)).trans (hw₁.selfCrossings_eq 0))).trans
        (encard_doublePoints_eq_one_iff.2 ⟨s, t, h1⟩)⟩

/-- **Removing a curl** from a diagram with marked pairs of corners is removing a kink from the
diagram with marked corners, for a suitable choice of the marked corners of the second diagram. -/
theorem addsCurl_symm_iff : (toPair D').AddsCurl (toPair D) σ.symm ↔
    ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧ ∃ e i a b s t, D₁.AddsKink D e i a b s t := by
  constructor
  · rintro ⟨φ, arc, h, h0, h1⟩
    have h' : (toPair D).IsLocalChange (toPair D') φ σ fun m => (arc m).map σ.symm :=
      isLocalChange_symm h
    obtain ⟨e, D₁, h₁, hch, hw, hw₁⟩ := exists_isDiscChange h'
    obtain ⟨s, t, hst⟩ := encard_doublePoints_eq_one_iff.1
      ((congrArg encard (hw.selfCrossings_eq 0)).symm.trans h1)
    refine ⟨D₁, h₁, e, _, _, _, s, t, hch.symm.addsKink (doublePoints_eq_empty_iff.1 ?_) hst⟩
    refine ((selfCrossings_map h₁ _).trans (hw₁.selfCrossings_eq 0)).symm.trans (Eq.trans ?_ h0)
    exact congrArg (toPair D').selfCrossings (map_map_symm (arc 0) σ.symm)
  · rintro ⟨D₁, h₁, e, i, a, b, s, t, h⟩
    obtain ⟨β, hch, rfl, rfl, rfl⟩ := exists_isDiscChange_of_addsKink h
    obtain ⟨-, -, -, -, h0, h1⟩ := h
    obtain ⟨φ, arc', hloc, hw, hw₁⟩ := hch.symm.exists_isLocalChange (fun x y hxy =>
      injective_ends h0 ((hch.apply_end x).symm.trans (hxy.trans (hch.apply_end y)))) h₁
    refine ⟨φ, _, isLocalChange_symm hloc, ?_, ?_⟩
    · exact ((selfCrossings_map h₁ (arc' 0)).trans (hw₁.selfCrossings_eq 0)).trans
        (doublePoints_eq_empty_iff.2 h0)
    · refine (congrArg encard ((congrArg (toPair D).selfCrossings (map_map_symm (arc' 0) σ)).trans
        (hw.selfCrossings_eq 0))).trans (encard_doublePoints_eq_one_iff.2 ⟨s, t, h1⟩)

/-- **The first Reidemeister moves** of diagrams with marked pairs of corners and of diagrams with
marked corners are the same, for a suitable choice of the marked corners of the second diagram. -/
theorem isMoveOne_iff : (toPair D).IsMoveOne (toPair D') σ ↔
    ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧ D.IsMove1 D₁ :=
  (or_congr addsCurl_iff addsCurl_symm_iff).trans
    ⟨fun h => h.elim (fun ⟨D₁, h₁, h⟩ => ⟨D₁, h₁, .inl h⟩) fun ⟨D₁, h₁, h⟩ => ⟨D₁, h₁, .inr h⟩,
      fun ⟨D₁, h₁, h⟩ => h.imp (fun h => ⟨D₁, h₁, h⟩) fun h => ⟨D₁, h₁, h⟩⟩

end Published3.Links.MarkedDiagram
