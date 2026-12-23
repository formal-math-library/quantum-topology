import Canon.Lemmas.Links3.Proofs.MarkedDiagram.BigonSigns
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.MoveOne

/-!
# The second Reidemeister move of marked diagrams

A strand is pushed over another in a diagram with marked pairs of opposite corners
(`Canon.MarkedDiagram.AddsBigon`) exactly when this is done in the diagrams with marked corners
(`Diagram.MarkedDiagram.AddsBigon`), for a suitable choice of one corner of each marked pair of the
second diagram.  The one kind of move asks that a marked corner lies between the forward velocities
at one of the two crossings, the other that the same strand is above at both; this is the same,
because the strands run across each other in opposite directions.

## Main results

* `Published3.Links.MarkedDiagram.addsBigon_iff`: pushing a strand over another.
* `Published3.Links.MarkedDiagram.exists_isMove2_iff`: the second Reidemeister move.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open SharedLemmasB.PlaneDiagram (OnClosed OnOpen onClosed_iff onOpen_iff scale scale_injective)
open Diagram.PlaneDiagram (InArc OnArc)

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : ℝ × ℝ → F}
  {arc : Fin 2 → Canon.DiagramArc n} {D D₁ : Diagram.MarkedDiagram J F n}
  {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}

/-- The meetings of two arcs of a diagram. -/
def arcsMeet (D : Diagram.MarkedDiagram J F n) (β γ : Canon.DiagramArc n) : Set (ℝ × ℝ) :=
  D.arcMeet β.component (angle β.start) (angle β.finish) γ.component (angle γ.start)
    (angle γ.finish)

/-- The double points of an arc of a diagram. -/
def arcDouble (D : Diagram.MarkedDiagram J F n) (β : Canon.DiagramArc n) : Set (ℝ × ℝ) :=
  D.arcSelfMeet β.component (angle β.start) (angle β.finish)

/-- A change on two arcs in a disc that are disjoint before and cross twice after it, the first
above the second, pushes a strand over another. -/
lemma IsDiscChange.addsBigon (h : IsDiscChange e arc D D₁) {a b : Fin 2} (hab : a ≠ b)
    (h0 : ∀ m, arcDouble D (arc m) = ∅) (h1 : ∀ m, arcDouble D₁ (arc m) = ∅)
    (h2 : arcsMeet D (arc a) (arc b) = ∅) {p q : ℝ × ℝ}
    (h3 : arcsMeet D₁ (arc a) (arc b) = {p, q}) (hpq : p ≠ q)
    (hp : D₁.OverIn e (arc a).component p.1 (arc b).component p.2)
    (hq : D₁.OverIn e (arc a).component q.1 (arc b).component q.2) :
    D.AddsBigon D₁ e (arc a).component (arc b).component (angle (arc a).start)
      (angle (arc a).finish) (angle (arc b).start) (angle (arc b).finish) p q := by
  have hex : ∀ P : Fin 2 → Prop, (∃ m, P m) ↔ P a ∨ P b := fun P => by
    fin_cases a <;> fin_cases b <;> simp [Fin.exists_fin_two, or_comm] at hab ⊢
  have hmem {X : Diagram.MarkedDiagram J F n} (hX : HasArcs e X arc) (j : Fin n) (u : ℝ) :
      X j u ∈ Diagram.MarkedDiagram.disc e ↔
        OnArc (arc a).component (angle (arc a).start) (angle (arc a).finish) j u ∨
          OnArc (arc b).component (angle (arc b).start) (angle (arc b).finish) j u := by
    have h4 := (hX.mem_iff (j, turn u)).trans ((hex _).trans
      (or_congr onClosed_iff.symm onClosed_iff.symm))
    change X j (angle (turn u)) ∈ _ ↔ OnClosed (arc a) j (angle (turn u)) ∨
      OnClosed (arc b) j (angle (turn u)) at h4
    rwa [angle_turn] at h4
  refine ⟨h.isDiscChart, fun j u ha hb => ?_, hmem h.hasArcs, hmem h.hasArcs', h0 a, h0 b, h2,
    h1 a, h1 b, h3, hpq, hp, hq⟩
  rw [← angle_turn u] at ha hb ⊢
  exact h.eq_off (j, turn u) fun m hm =>
    ((hex fun m => (arc m).ContainsInterior (j, turn u)).1 ⟨m, hm⟩).elim
      (fun hm => ha (onOpen_iff.2 hm)) fun hm => hb (onOpen_iff.2 hm)

/-- An arc without double points is shorter than a circle. -/
lemma lt_add_two_pi_of_arcSelfMeet {i : Fin n} {a b : ℝ} (h : D.arcSelfMeet i a b = ∅)
    (hab : a < b) : b < a + 2 * Real.pi := by
  by_contra hcon
  exact eq_empty_iff_forall_notMem.1 h (a, a + 2 * Real.pi) ⟨⟨le_rfl, hab.le⟩,
    ⟨by linarith [Real.pi_pos], not_lt.1 hcon⟩, by simp [Real.pi_ne_zero], (D.periodic i a).symm⟩

/-- Two arcs that meet in two points, the second without double points: the first is not a single
point. -/
lemma lt_of_arcMeet {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ} (hp : p ∈ D.arcMeet i a b j a' b')
    (hq : q ∈ D.arcMeet i a b j a' b') (hpq : p ≠ q) (h : D.arcSelfMeet j a' b' = ∅) : a < b := by
  refine lt_of_le_of_ne (hp.1.1.trans hp.1.2) fun hab => ?_
  have h1 : p.1 = q.1 := by
    have h2 := hp.1
    have h3 := hq.1
    rw [← hab, Icc_self, mem_singleton_iff] at h2 h3
    rw [h2, h3]
  exact eq_empty_iff_forall_notMem.1 h (p.2, q.2) ⟨hp.2.1, hq.2.1, fun h2 => hpq (Prod.ext h1 h2),
    hp.2.2.symm.trans ((congrArg (D i) h1).trans hq.2.2)⟩

/-- A meeting of two arcs is one of the arcs in the other order. -/
lemma swap_mem_arcMeet {i j : Fin n} {a b a' b' : ℝ} {p : ℝ × ℝ}
    (h : p ∈ D.arcMeet i a b j a' b') : p.swap ∈ D.arcMeet j a' b' i a b :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The meetings of two arcs in the other order. -/
lemma arcsMeet_swap {β γ : Canon.DiagramArc n} :
    arcsMeet D γ β = Prod.swap '' arcsMeet D β γ :=
  subset_antisymm (fun p hp => ⟨p.swap, swap_mem_arcMeet hp, p.swap_swap⟩)
    (image_subset_iff.2 fun _ hp => swap_mem_arcMeet hp)

/-- A diagram and one with a strand pushed over another differ by a change on two arcs in the
disc. -/
lemma exists_isDiscChange_of_addsBigon {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsBigon D₁ e i j a b a' b' p q) :
    ∃ β γ : Canon.DiagramArc n, IsDiscChange e ![β, γ] D D₁ ∧
      (i = β.component ∧ a = angle β.start ∧ b = angle β.finish) ∧
        j = γ.component ∧ a' = angle γ.start ∧ b' = angle γ.finish := by
  obtain ⟨he, hoff, hD, hD₁, h0, h0', h2, h1, h1', h3, hpq, -⟩ := h
  have hp : p ∈ D₁.arcMeet i a b j a' b' := h3 ▸ mem_insert _ _
  have hq : q ∈ D₁.arcMeet i a b j a' b' := h3 ▸ mem_insert_of_mem _ rfl
  have hab := lt_of_arcMeet hp hq hpq h1'
  have hab' := lt_of_arcMeet (swap_mem_arcMeet hp) (swap_mem_arcMeet hq)
    (Prod.swap_injective.ne hpq) h1
  obtain ⟨β, rfl, rfl, rfl⟩ := SharedLemmasB.PlaneDiagram.exists_arc i hab
    (lt_add_two_pi_of_arcSelfMeet h0 hab)
  obtain ⟨γ, rfl, rfl, rfl⟩ := SharedLemmasB.PlaneDiagram.exists_arc j hab'
    (lt_add_two_pi_of_arcSelfMeet h0' hab')
  have hdisj : ∀ r : Fin n × ℝ, β.Contains r → γ.Contains r → False := by
    rintro r ⟨hr, l, hl⟩ ⟨hr', l', hl'⟩
    refine eq_empty_iff_forall_notMem.1 h2 (angle (r.2 + l), angle (r.2 + l'))
      ⟨angle_mem_Icc_iff.2 hl, angle_mem_Icc_iff.2 hl', apply_congr D (sameParam_angle.2 ?_)⟩
    exact ⟨hr.symm.trans hr', l' - l, by push_cast; ring⟩
  have hmem {X : Diagram.MarkedDiagram J F n} (hX : ∀ k u, X k u ∈ Diagram.MarkedDiagram.disc e ↔
      OnArc β.component (angle β.start) (angle β.finish) k u ∨
        OnArc γ.component (angle γ.start) (angle γ.finish) k u) : HasArcs e X ![β, γ] := by
    refine ⟨fun r => (hX _ _).trans ((or_congr onClosed_iff onClosed_iff).trans
      (Fin.exists_fin_two (p := fun m => (![β, γ] m).Contains r)).symm), fun m m' r hm hm' => ?_⟩
    fin_cases m <;> fin_cases m'
    exacts [rfl, (hdisj r hm hm').elim, (hdisj r hm' hm).elim, rfl]
  exact ⟨β, γ, ⟨he, hmem hD, hmem hD₁, fun r hr => hoff _ _ (fun h => hr 0 (onOpen_iff.1 h))
    fun h => hr 1 (onOpen_iff.1 h)⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The ends of two disjoint arcs without double points are different points. -/
lemma injective_ends_of_two (h0 : ∀ m, arcDouble D (arc m) = ∅)
    (h2 : arcsMeet D (arc 0) (arc 1) = ∅) :
    Injective fun x : Fin 2 × Bool => D (arc x.1).component (angle (beyond (arc x.1) x.2 0)) := by
  have hends : ∀ m b,
      angle (beyond (arc m) b 0) ∈ Icc (angle (arc m).start) (angle (arc m).finish) := by
    intro m b
    rw [angle_mem_Icc_iff]
    cases b <;> simp [beyond, (arc m).start_lt.le]
  have hne : ∀ m b c, b ≠ c → D (arc m).component (angle (beyond (arc m) b 0)) ≠
      D (arc m).component (angle (beyond (arc m) c 0)) := fun m b c hbc h =>
    eq_empty_iff_forall_notMem.1 (h0 m) (_, _) ⟨hends m b, hends m c, fun h' => by
      have h1 := LeftInverse.injective turn_angle h'
      have h2 := (arc m).start_lt
      cases b <;> cases c <;> simp [beyond] at hbc h1
      exacts [h2.ne h1, h2.ne' h1], h⟩
  have hne' : ∀ b c, D (arc 0).component (angle (beyond (arc 0) b 0)) ≠
      D (arc 1).component (angle (beyond (arc 1) c 0)) := fun b c h =>
    eq_empty_iff_forall_notMem.1 h2 (_, _) ⟨hends 0 b, hends 1 c, h⟩
  rintro ⟨x, b⟩ ⟨y, c⟩ hbc
  fin_cases x <;> fin_cases y
  · exact Prod.ext rfl (by_contra fun h => hne 0 b c h hbc)
  · exact (hne' b c hbc).elim
  · exact (hne' c b hbc.symm).elim
  · exact Prod.ext rfl (by_contra fun h => hne 1 b c h hbc)

variable [IsManifold J ∞ F] [T2Space F]

/-- The marked pairs of corners with renumbered components. -/
lemma isMarked_map (h : toPair D₁ = toPair (D'.reindex σ)) (p q : Fin n × ℝ) :
    (toPair D').IsMarked (σ p.1, p.2) (σ q.1, q.2) ↔ (toPair D₁).IsMarked p q := by
  have hS : Canon.SameParam (σ p.1, p.2) (σ q.1, q.2) ↔ Canon.SameParam p q :=
    ⟨fun h' => ⟨σ.injective h'.1, h'.2⟩, fun h' => ⟨congrArg σ h'.1, h'.2⟩⟩
  refine (toPair_isMarked_iff D' _ _).trans (Iff.trans ?_
    (((pair_ext_iff.1 h).2 p q).trans (toPair_isMarked_iff _ p q)).symm)
  exact and_congr_left' (and_congr_right' (not_congr hS))

/-- The crossings of two arcs on renumbered components. -/
lemma mutualCrossings_map (h : toPair D₁ = toPair (D'.reindex σ)) (β γ : Canon.DiagramArc n) :
    (toPair D').mutualCrossings (β.map σ) (γ.map σ) = (toPair D₁).mutualCrossings β γ := by
  have hc := ((toPair_eq_iff _ _).1 h).1
  ext ⟨s, t⟩
  exact and_congr_right fun _ => and_congr_right fun _ => Eq.congr (hc _ _).symm (hc _ _).symm

/-- Which branch is above in a window, with renumbered components. -/
lemma isAboveIn_map (h : toPair D₁ = toPair (D'.reindex σ)) (p q : Fin n × ℝ) :
    (toPair D').IsAboveIn φ (σ p.1, p.2) (σ q.1, q.2) ↔ (toPair D₁).IsAboveIn φ p q := by
  have hc : ∀ i, (toPair D').curve (σ i) = (toPair D₁).curve i := fun i =>
    funext fun t => ((pair_ext_iff.1 h).1 i t).symm
  refine iff_congr (isMarked_map h p q) ?_
  rw [hc, hc]

variable {arc' : Fin 2 → Canon.DiagramArc n}

/-- The meetings of two arcs in a disc are their crossings in a larger window. -/
lemma IsWidened.arcsMeet_eq (h : IsWidened e arc arc' φ D) :
    arcsMeet D (arc 0) (arc 1) = scale '' (toPair D).mutualCrossings (arc' 0) (arc' 1) := by
  rw [h.mutualCrossings_eq zero_ne_one]
  refine subset_antisymm (fun p hp => ?_) (image_subset_iff.2 fun _ => id)
  have h1 : scale (turn p.1, turn p.2) = p := Prod.ext (angle_turn p.1) (angle_turn p.2)
  refine ⟨(turn p.1, turn p.2), ?_, h1⟩
  show scale (turn p.1, turn p.2) ∈ arcsMeet D (arc 0) (arc 1)
  rwa [h1]

/-- An arc in a disc has no double points exactly when it has no crossings with itself in a larger
window. -/
lemma IsWidened.arcDouble_eq_empty_iff (h : IsWidened e arc arc' φ D) (m : Fin 2) :
    arcDouble D (arc m) = ∅ ↔ (toPair D).selfCrossings (arc' m) = ∅ := by
  rw [h.selfCrossings_eq]
  exact doublePoints_eq_empty_iff.symm

/-- At a crossing of the two arcs the window and the disc have the same branch above. -/
lemma IsWidened.isAboveIn_iff_overIn (h : IsWidened e arc arc' φ D) (hD : HasArcs e D arc)
    {s : ℝ × ℝ} (hs : s ∈ (toPair D).mutualCrossings (arc' 0) (arc' 1)) :
    ((toPair D).IsAboveIn φ ((arc' 0).component, s.1) ((arc' 1).component, s.2) ↔
      D.OverIn e (arc 0).component (scale s).1 (arc 1).component (scale s).2) ∧
    (¬ (toPair D).IsAboveIn φ ((arc' 0).component, s.1) ((arc' 1).component, s.2) ↔
      D.OverIn e (arc 1).component (scale s).2 (arc 0).component (scale s).1) := by
  have h1 : scale s ∈ arcsMeet D (arc 0) (arc 1) := h.arcsMeet_eq ▸ mem_image_of_mem _ hs
  have h2 := not_sameParam_of_ne h.meetsWindowIn zero_ne_one (Ioo_subset_Icc_self hs.1)
    (Ioo_subset_Icc_self hs.2.1)
  have h3 : D (arc 0).component (scale s).1 ∈ Diagram.MarkedDiagram.disc e :=
    (hD.mem_iff ((arc 0).component, s.1)).2 ⟨0, rfl, 0, by simpa using angle_mem_Icc_iff.1 h1.1⟩
  rw [← isAboveIn_swap_iff h.meetsWindowIn zero_ne_one hs]
  rw [h.component_eq, h.component_eq] at h2 ⊢
  exact ⟨h.isAboveIn_iff ((arc 0).component, s.1) ((arc 1).component, s.2) h3 h1.2.2 h2,
    h.isAboveIn_iff ((arc 1).component, s.2) ((arc 0).component, s.1) (h1.2.2 ▸ h3) h1.2.2.symm
      fun h' => h2 h'.symm⟩

/-- A change on two arcs in a window that are disjoint before and cross twice after it, with the
same arc above, pushes a strand over another. -/
lemma IsDiscChange.exists_addsBigon (h : IsDiscChange e arc D D₁) (hw : IsWidened e arc arc φ D)
    (hw₁ : IsWidened e arc arc φ D₁) (hD : ∀ m, (toPair D).selfCrossings (arc m) = ∅)
    (hD₁ : ∀ m, (toPair D₁).selfCrossings (arc m) = ∅)
    (h0 : (toPair D).mutualCrossings (arc 0) (arc 1) = ∅) {x y : ℝ × ℝ} (hxy : x ≠ y)
    (hM : (toPair D₁).mutualCrossings (arc 0) (arc 1) = {x, y})
    (habove : (toPair D₁).IsAboveIn φ ((arc 0).component, x.1) ((arc 1).component, x.2) ↔
      (toPair D₁).IsAboveIn φ ((arc 0).component, y.1) ((arc 1).component, y.2)) :
    ∃ i j a b a' b' p q, D.AddsBigon D₁ e i j a b a' b' p q := by
  replace hD := fun m => (hw.arcDouble_eq_empty_iff m).2 (hD m)
  replace hD₁ := fun m => (hw₁.arcDouble_eq_empty_iff m).2 (hD₁ m)
  have hmeet := hw.arcsMeet_eq.trans ((congrArg (scale '' ·) h0).trans (image_empty _))
  have hmeet₁ := hw₁.arcsMeet_eq.trans ((congrArg (scale '' ·) hM).trans (image_pair _ _ _))
  have hx := hw₁.isAboveIn_iff_overIn h.hasArcs' (hM.ge (.inl rfl))
  have hy := hw₁.isAboveIn_iff_overIn h.hasArcs' (hM.ge (.inr rfl))
  by_cases hov : (toPair D₁).IsAboveIn φ ((arc 0).component, x.1) ((arc 1).component, x.2)
  · exact ⟨_, _, _, _, _, _, _, _, h.addsBigon zero_ne_one hD hD₁ hmeet hmeet₁
      (scale_injective.ne hxy) (hx.1.1 hov) (hy.1.1 (habove.1 hov))⟩
  · exact ⟨_, _, _, _, _, _, _, _, h.addsBigon one_ne_zero hD hD₁
      (arcsMeet_swap.trans ((congrArg (Prod.swap '' ·) hmeet).trans (image_empty _)))
      (arcsMeet_swap.trans ((congrArg (Prod.swap '' ·) hmeet₁).trans (image_pair _ _ _)))
      (Prod.swap_injective.ne (scale_injective.ne hxy)) (hx.2.1 hov) (hy.2.1 (mt habove.2 hov))⟩

/-- Pushing a strand over another changes a diagram in a window on two arcs that are disjoint before
and cross twice after it, with the first arc above. -/
lemma exists_isWidened_of_addsBigon {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsBigon D₁ e i j a b a' b' p q) :
    ∃ arc : Fin 2 → Canon.DiagramArc n, IsDiscChange e arc D D₁ ∧
      (Injective fun x : Fin 2 × Bool =>
        D (arc x.1).component (angle (beyond (arc x.1) x.2 0))) ∧
      ∀ φ arc', IsWidened e arc arc' φ D → IsWidened e arc arc' φ D₁ →
        (∀ m, (toPair D).selfCrossings (arc' m) = ∅) ∧
        (∀ m, (toPair D₁).selfCrossings (arc' m) = ∅) ∧
        (toPair D).mutualCrossings (arc' 0) (arc' 1) = ∅ ∧
        ((toPair D₁).mutualCrossings (arc' 0) (arc' 1)).encard = 2 ∧
        ∀ s ∈ (toPair D₁).mutualCrossings (arc' 0) (arc' 1),
          (toPair D₁).IsAboveIn φ ((arc' 0).component, s.1) ((arc' 1).component, s.2) := by
  obtain ⟨β, γ, hch, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := exists_isDiscChange_of_addsBigon h
  obtain ⟨-, -, -, -, h0, h0', h2, h1, h1', h3, hpq, hp, hq⟩ := h
  have hD : ∀ m, arcDouble D (![β, γ] m) = ∅ := Fin.forall_fin_two.2 ⟨h0, h0'⟩
  have hD₁ : ∀ m, arcDouble D₁ (![β, γ] m) = ∅ := Fin.forall_fin_two.2 ⟨h1, h1'⟩
  refine ⟨![β, γ], hch, injective_ends_of_two hD h2, fun φ arc' hw hw₁ => ?_⟩
  have hM := hw₁.arcsMeet_eq.symm.trans h3
  refine ⟨fun m => (hw.arcDouble_eq_empty_iff m).1 (hD m),
    fun m => (hw₁.arcDouble_eq_empty_iff m).1 (hD₁ m),
    image_eq_empty.1 (hw.arcsMeet_eq.symm.trans h2), ?_, fun s hs => ?_⟩
  · rw [← scale_injective.encard_image, hM, encard_pair hpq]
  · refine (hw₁.isAboveIn_iff_overIn hch.hasArcs' hs).1.2 ?_
    obtain h4 | h4 : scale s = p ∨ scale s = q := hM.le (mem_image_of_mem scale hs)
    exacts [h4 ▸ hp, h4 ▸ hq]

/-- Two different elements of a set with two elements are the whole set. -/
lemma eq_pair_of_encard_eq_two {α : Type*} {S : Set α} (hS : S.encard = 2) {s t : α} (hs : s ∈ S)
    (ht : t ∈ S) (hst : s ≠ t) : S = {s, t} :=
  ((toFinite _).eq_of_subset_of_encard_le (insert_subset hs (singleton_subset_iff.2 ht))
    (by rw [hS, encard_pair hst])).symm

/-- **Pushing a strand over another** in a diagram with marked pairs of corners is doing so in the
diagram with marked corners, for a suitable choice of the marked corners of the second diagram. -/
theorem addsBigon_iff : (toPair D).AddsBigon (toPair D') σ ↔
    ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧
      ∃ e i j a b a' b' p q, D.AddsBigon D₁ e i j a b a' b' p q := by
  constructor
  · rintro ⟨φ, arc, h, hself, h0, h2, hmark⟩
    obtain ⟨e, D₁, h₁, hch, hw, hw₁⟩ := exists_isDiscChange h
    obtain ⟨x, y, hxy, hM⟩ := encard_eq_two.1 h2
    have hmap := fun s : ℝ × ℝ => isAboveIn_map (φ := φ) h₁ ((arc 0).component, s.1)
      ((arc 1).component, s.2)
    refine ⟨D₁, h₁, e, hch.exists_addsBigon hw hw₁ (fun m => (hself m).1)
      (fun m => (selfCrossings_map h₁ _).symm.trans (hself m).2) h0 hxy
      ((mutualCrossings_map h₁ _ _).symm.trans hM) ((hmap x).symm.trans (Iff.trans ?_ (hmap y)))⟩
    exact (isMarked_iff_not_iff_isAboveIn_iff h zero_ne_one h0 hxy hM).1
      (hmark x (hM.ge (.inl rfl)) y (hM.ge (.inr rfl)) hxy)
  · rintro ⟨D₁, h₁, e, i, j, a, b, a', b', p, q, h⟩
    obtain ⟨arc, hch, hinj, key⟩ := exists_isWidened_of_addsBigon h
    obtain ⟨φ, arc', hloc, hw, hw₁⟩ := hch.exists_isLocalChange hinj h₁
    obtain ⟨hD, hD₁, h0, h2, hover⟩ := key φ arc' hw hw₁
    have hM := mutualCrossings_map h₁ (arc' 0) (arc' 1)
    have hmap := fun s : ℝ × ℝ => isAboveIn_map (φ := φ) h₁ ((arc' 0).component, s.1)
      ((arc' 1).component, s.2)
    exact ⟨φ, arc', hloc, fun m => ⟨hD m, (selfCrossings_map h₁ _).trans (hD₁ m)⟩, h0,
      (congrArg encard hM).trans h2, fun s hs t ht hst => (isMarked_iff_not_iff_isAboveIn_iff hloc
        zero_ne_one h0 hst (eq_pair_of_encard_eq_two ((congrArg encard hM).trans h2) hs ht hst)).2
          (iff_of_true ((hmap s).2 (hover s (hM.le hs))) ((hmap t).2 (hover t (hM.le ht))))⟩

/-- **Pulling a strand from another** in a diagram with marked pairs of corners is doing so in the
diagram with marked corners, for a suitable choice of the marked corners of the second diagram. -/
theorem addsBigon_symm_iff : (toPair D').AddsBigon (toPair D) σ.symm ↔
    ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧
      ∃ e i j a b a' b' p q, D₁.AddsBigon D e i j a b a' b' p q := by
  constructor
  · rintro ⟨φ, arc, h, hself, h0, h2, hmark⟩
    have h' : (toPair D).IsLocalChange (toPair D') φ σ fun m => (arc m).map σ.symm :=
      isLocalChange_symm h
    obtain ⟨e, D₁, h₁, hch, hw, hw₁⟩ := exists_isDiscChange h'
    obtain ⟨x, y, hxy, hM⟩ := encard_eq_two.1 h2
    have harc : ∀ m, ((arc m).map σ.symm).map σ = arc m := fun m => map_map_symm (arc m) σ.symm
    refine ⟨D₁, h₁, e, hch.symm.exists_addsBigon hw₁ hw (fun m => ?_) (fun m => (hself m).2) ?_
      hxy hM ((isMarked_iff_not_iff_isAboveIn_iff h zero_ne_one h0 hxy hM).1
        (hmark x (hM.ge (.inl rfl)) y (hM.ge (.inr rfl)) hxy))⟩
    · exact (selfCrossings_map h₁ _).symm.trans
        ((congrArg (toPair D').selfCrossings (harc m)).trans (hself m).1)
    · exact (mutualCrossings_map h₁ _ _).symm.trans
        ((congrArg₂ (toPair D').mutualCrossings (harc 0) (harc 1)).trans h0)
  · rintro ⟨D₁, h₁, e, i, j, a, b, a', b', p, q, h⟩
    obtain ⟨arc, hch, hinj, key⟩ := exists_isWidened_of_addsBigon h
    obtain ⟨φ, arc', hloc, hw, hw₁⟩ := hch.symm.exists_isLocalChange (fun x y hxy =>
      hinj ((hch.apply_end x).symm.trans (hxy.trans (hch.apply_end y)))) h₁
    obtain ⟨hD₁, hD, h0, h2, hover⟩ := key φ arc' hw₁ hw
    have harc : ∀ m, ((arc' m).map σ).map σ.symm = arc' m := fun m => map_map_symm (arc' m) σ
    have hM := congrArg₂ (toPair D).mutualCrossings (harc 0) (harc 1)
    have h0' := (mutualCrossings_map h₁ _ _).trans h0
    have hc : ∀ m, σ.symm ((arc' m).map σ).component = (arc' m).component := fun m =>
      σ.symm_apply_apply _
    have hover' : ∀ s ∈ (toPair D).mutualCrossings (arc' 0) (arc' 1), (toPair D).IsAboveIn φ
        (σ.symm ((arc' 0).map σ).component, s.1) (σ.symm ((arc' 1).map σ).component, s.2) :=
      fun s hs => (hc 0).symm ▸ (hc 1).symm ▸ hover s hs
    exact ⟨φ, _, isLocalChange_symm hloc, fun m => ⟨(selfCrossings_map h₁ _).trans (hD₁ m),
      (congrArg (toPair D).selfCrossings (harc m)).trans (hD m)⟩, h0',
      (congrArg encard hM).trans h2, fun s hs t ht hst => (isMarked_iff_not_iff_isAboveIn_iff
        (isLocalChange_symm hloc) zero_ne_one h0' hst
          (eq_pair_of_encard_eq_two ((congrArg encard hM).trans h2) hs ht hst)).2
            (iff_of_true (hover' s (hM.le hs)) (hover' t (hM.le ht)))⟩

/-- **The second Reidemeister moves** of diagrams with marked pairs of corners and of diagrams with
marked corners are the same, for a suitable choice of the marked corners of the second diagram. -/
theorem exists_isMove2_iff : (∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧ D.IsMove2 D₁) ↔
    (toPair D).AddsBigon (toPair D') σ ∨ (toPair D').AddsBigon (toPair D) σ.symm := by
  rw [addsBigon_iff, addsBigon_symm_iff, ← exists_or]
  exact exists_congr fun D₁ => and_or_left

/-- The first Reidemeister moves are the same in the same sense. -/
theorem exists_isMove1_iff : (∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧ D.IsMove1 D₁) ↔
    (toPair D).AddsCurl (toPair D') σ ∨ (toPair D').AddsCurl (toPair D) σ.symm :=
  isMoveOne_iff.symm

end Published3.Links.MarkedDiagram
