import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Enlarge
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.LocalChange

/-!
# Changes of a marked diagram on arcs in a disc

A Reidemeister move of marked diagrams changes the arcs that a disc contains.  For the diagrams with
marked corners the disc is that of a disc chart and nothing is asked of the ends of the arcs; for
the diagrams with marked pairs of corners it is the unit disc of a window, in which the arcs are
properly embedded, with ends away from the crossings (`Canon.MarkedDiagram.IsLocalChange`).  Each
kind of change gives one of the other kind with the same crossings, if the ends of the arcs are
different points.

## Main definitions and results

* `Published3.Links.MarkedDiagram.IsDiscChange`: a change on given arcs in the disc of a chart.
* `Published3.Links.MarkedDiagram.exists_isDiscChange`,
  `Published3.Links.MarkedDiagram.IsDiscChange.exists_isLocalChange`: the two kinds of changes.
* `Published3.Links.MarkedDiagram.IsWidened.selfCrossings_eq`, `mutualCrossings_eq`: the crossings.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open SharedLemmasB.PlaneDiagram (OnClosed OnOpen onClosed_iff onOpen_iff not_onOpen_of_end)
open Diagram.MarkedDiagram (IsDiscChart disc)

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' k : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : ℝ × ℝ → F}
  {arc arc' : Fin k → Canon.DiagramArc n} {D D' : Diagram.MarkedDiagram J F n}

/-- The diagrams `D` and `D'` are the same off the given disjoint arcs, which are all that the
closed disc of the chart `e` contains of them. -/
structure IsDiscChange (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (arc : Fin k → Canon.DiagramArc n) (D D' : Diagram.MarkedDiagram J F n) : Prop where
  isDiscChart : IsDiscChart J e
  hasArcs : HasArcs e D arc
  hasArcs' : HasArcs e D' arc
  eq_off : ∀ p : Fin n × ℝ, (∀ m, ¬ (arc m).ContainsInterior p) →
    D' p.1 (angle p.2) = D p.1 (angle p.2) ∧
      (D'.IsAhead p.1 (angle p.2) ↔ D.IsAhead p.1 (angle p.2))

/-- A change on arcs in a disc can be read backwards. -/
lemma IsDiscChange.symm (h : IsDiscChange e arc D D') : IsDiscChange e arc D' D :=
  ⟨h.isDiscChart, h.hasArcs', h.hasArcs, fun p hp =>
    ⟨(h.eq_off p hp).1.symm, (h.eq_off p hp).2.symm⟩⟩

/-- A change on arcs in a disc, with parameters of period `2π`. -/
lemma isDiscChange_iff : IsDiscChange e arc D D' ↔ IsDiscChart J e ∧
    (∀ j u, (∀ m, ¬ OnOpen (arc m) j u) →
      D' j u = D j u ∧ (D'.IsAhead j u ↔ D.IsAhead j u)) ∧
    (∀ j u, D j u ∈ disc e ↔ ∃ m, OnClosed (arc m) j u) ∧
    (∀ j u, D' j u ∈ disc e ↔ ∃ m, OnClosed (arc m) j u) ∧
    ∀ m m' j u, OnClosed (arc m) j u → OnClosed (arc m') j u → m = m' := by
  have key {P Q : Fin n → ℝ → Prop} : (∀ j u, P j u → Q j u) ↔
      ∀ p : Fin n × ℝ, P p.1 (angle p.2) → Q p.1 (angle p.2) :=
    ⟨fun h p => h _ _, fun h j u => angle_turn u ▸ h (j, turn u)⟩
  constructor
  · intro h
    have hd {X : Diagram.MarkedDiagram J F n} (hX : HasArcs e X arc) (j : Fin n) (u : ℝ) :
        X j u ∈ disc e ↔ ∃ m, OnClosed (arc m) j u := by
      have h1 := (hX.mem_iff (j, turn u)).trans (exists_congr fun m => onClosed_iff.symm)
      change X j (angle (turn u)) ∈ disc e ↔ ∃ m, OnClosed (arc m) j (angle (turn u)) at h1
      rwa [angle_turn] at h1
    exact ⟨h.isDiscChart, key.2 fun p hp => h.eq_off p fun m hm => hp m (onOpen_iff.2 hm),
      hd h.hasArcs, hd h.hasArcs', fun m m' => key.2 fun p hp hp' =>
        h.hasArcs.disjoint m m' p (onClosed_iff.1 hp) (onClosed_iff.1 hp')⟩
  · rintro ⟨he, hoff, hD, hD', hdisj⟩
    have hd {X : Diagram.MarkedDiagram J F n} (hX : ∀ j u, X j u ∈ disc e ↔
        ∃ m, OnClosed (arc m) j u) : HasArcs e X arc :=
      ⟨fun p => (hX _ _).trans (exists_congr fun m => onClosed_iff),
        fun m m' p hp hp' => hdisj m m' _ _ (onClosed_iff.2 hp) (onClosed_iff.2 hp')⟩
    exact ⟨he, hd hD, hd hD', fun p hp => hoff _ _ fun m hm => hp m (onOpen_iff.1 hm)⟩

/-- A change on arcs in a disc keeps the ends of the arcs. -/
lemma IsDiscChange.apply_end (h : IsDiscChange e arc D D') (x : Fin k × Bool) :
    D' (arc x.1).component (angle (beyond (arc x.1) x.2 0)) =
      D (arc x.1).component (angle (beyond (arc x.1) x.2 0)) := by
  refine (h.eq_off (_, _) fun m hm => not_onOpen_of_end (fun m m' j u h1 h2 => ?_) x.1 ?_
    ⟨m, onOpen_iff.2 hm⟩).1
  · rw [← angle_turn u] at h1 h2
    exact h.hasArcs.disjoint m m' (j, turn u) (onClosed_iff.1 h1) (onClosed_iff.1 h2)
  · cases x.2
    exacts [.inl (sub_zero _), .inr (add_zero _)]

variable [IsManifold J ∞ F] [T2Space F]

/-- A window that meets a diagram in given arcs: these are all that its disc contains. -/
lemma hasArcs_of_meetsWindowIn (h : IsWindowChart φ e) (hD : (toPair D).MeetsWindowIn φ arc) :
    HasArcs e D arc := ⟨fun p => h.disc_eq ▸ hD.2.1 p, hD.2.2.1⟩

/-- The arcs of a diagram in a window, with the disc of the chart of the window. -/
lemma isWidened_self (he : IsDiscChart J e) (h : IsWindowChart φ e)
    (hD : (toPair D).MeetsWindowIn φ arc) : IsWidened e arc arc φ D :=
  ⟨hasArcs_of_meetsWindowIn h hD, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl, hD,
    fun _ _ _ _ hs hs' _ => .inl ⟨hs, hs'⟩, fun _ _ hp hpq hne => isAboveIn_iff he h D
      ((Skein.SignedHeight.mem_disc_iff he.2.2).1 hp).1 hpq hne⟩

/-- Which arcs a window contains depends on the curves only. -/
lemma meetsWindowIn_congr (h : ∀ i t, D i t = D' i t) (hD : (toPair D).MeetsWindowIn φ arc) :
    (toPair D').MeetsWindowIn φ arc := by
  have h1 : D.toFun = D'.toFun := funext fun i => funext (h i)
  simpa only [Canon.MarkedDiagram.MeetsWindowIn, toPair, h1] using hD

/-- In a window no corner is marked at the ends of the arcs. -/
lemma not_isAhead_of_end (hD : (toPair D).MeetsWindowIn φ arc) {p : Fin n × ℝ}
    (hp : ∃ m, (arc m).Contains p) (hp' : ∀ m, ¬ (arc m).ContainsInterior p) :
    ¬ D.IsAhead p.1 (angle p.2) := by
  intro h
  obtain ⟨j, t, heq, hne⟩ := D.isAhead_crossing h
  obtain ⟨m, hm, l, hl⟩ := hp
  have h1 : Canon.SameParam p ((arc m).component, p.2 + l) := ⟨hm, l, rfl⟩
  refine hne ?_
  rw [← angle_turn t] at heq ⊢
  refine sameParam_angle.2 (h1.trans (((hD.2.2.2 m).2 (p.2 + l) ?_).2 (j, turn t) ?_))
  · by_contra h3
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
    exact hp' m ⟨hm, l, lt_of_le_of_ne hl.1 (Ne.symm h3.1), lt_of_le_of_ne hl.2 h3.2⟩
  · exact (apply_congr D (sameParam_angle.2 h1)).symm.trans heq

/-- **Changes of diagrams with marked pairs of corners** are changes of diagrams with marked
corners, for a suitable choice of the marked corners of the second diagram. -/
theorem exists_isDiscChange {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}
    (h : Canon.MarkedDiagram.IsLocalChange (toPair D) (toPair D') φ σ arc) :
    ∃ e D₁, toPair D₁ = toPair (D'.reindex σ) ∧ IsDiscChange e arc D D₁ ∧ IsWidened e arc arc φ D ∧
      IsWidened e arc arc φ D₁ := by
  obtain ⟨e, he, hφ⟩ := exists_isWindowChart_of_window D.finrank_eq_two' h.1.1
  obtain ⟨hD, hX, D₁, h₁, hloc⟩ := (isLocalChange_toPair_iff he hφ).1 h
  have hc := ((toPair_eq_iff _ _).1 h₁).1
  have hD₁ := meetsWindowIn_congr (fun i t => (hc i t).symm) hX
  refine ⟨e, D₁, h₁, ⟨he, hasArcs_of_meetsWindowIn hφ hD, hasArcs_of_meetsWindowIn hφ hD₁,
    fun p hp => ⟨(hc _ _).trans (h.2.2.1 p hp), ?_⟩⟩, isWidened_self he hφ hD,
    isWidened_self he hφ hD₁⟩
  by_cases hp' : ∃ m, (arc m).Contains p
  · exact iff_of_false (not_isAhead_of_end hD₁ hp' hp) (not_isAhead_of_end hD hp' hp)
  · exact (hloc.2 _ _ (.inl fun h' =>
      hp' (((hasArcs_of_meetsWindowIn hφ hD).mem_iff p).1 h'))).2

/-- **Changes of diagrams with marked corners** are changes of diagrams with marked pairs of
corners, on longer arcs in a larger disc. -/
theorem IsDiscChange.exists_isLocalChange {D₁ : Diagram.MarkedDiagram J F n}
    (h : IsDiscChange e arc D D₁) (hinj : Injective fun x : Fin k × Bool =>
      D (arc x.1).component (angle (beyond (arc x.1) x.2 0)))
    {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}
    (h₁ : toPair D₁ = toPair (D'.reindex σ)) :
    ∃ φ arc', Canon.MarkedDiagram.IsLocalChange (toPair D) (toPair D') φ σ arc' ∧
      IsWidened e arc arc' φ D ∧ IsWidened e arc arc' φ D₁ := by
  obtain ⟨φ, arc', hw⟩ := exists_isWidened h.isDiscChart h.hasArcs hinj
  have hD := hw D h.hasArcs fun _ _ => rfl
  have hD₁ := hw D₁ h.hasArcs' fun p hp => (h.eq_off p hp).1
  have hc := ((toPair_eq_iff _ _).1 h₁).1
  obtain ⟨e', he', hφ⟩ := exists_isWindowChart_of_window D.finrank_eq_two' hD.meetsWindowIn.1
  refine ⟨φ, arc', (isLocalChange_toPair_iff he' hφ).2 ⟨hD.meetsWindowIn,
    meetsWindowIn_congr hc hD₁.meetsWindowIn, D₁, h₁, he', fun i t hit => ?_⟩, hD, hD₁⟩
  rw [← angle_turn t] at hit ⊢
  refine h.eq_off (i, turn t) fun m hm => ?_
  have h2 : (arc' m).Contains (i, turn t) := by
    obtain ⟨h3, l, h4⟩ := hm
    exact ⟨h3.trans (hD.component_eq m).symm, l, (hD.start_le m).trans h4.1.le,
      h4.2.le.trans (hD.finish_le m)⟩
  exact hit.elim
    (fun h3 => h3 (((hasArcs_of_meetsWindowIn hφ hD.meetsWindowIn).mem_iff (i, turn t)).2 ⟨m, h2⟩))
    fun h3 => h3 (((hasArcs_of_meetsWindowIn hφ hD₁.meetsWindowIn).mem_iff (i, turn t)).2 ⟨m, h2⟩)

/-- The change of parameter keeps the closed intervals. -/
lemma angle_mem_Icc_iff {a b t : ℝ} : angle t ∈ Icc (angle a) (angle b) ↔ t ∈ Icc a b :=
  SharedLemmasB.PlaneDiagram.two_pi_mul_mem_Icc_iff

/-- A crossing on an arc in a window is not at its ends. -/
lemma mem_Ioo_of_crossing (h : (toPair D).MeetsWindowIn φ arc) {m : Fin k} {s : ℝ}
    (hs : s ∈ Icc (arc m).start (arc m).finish) {q : Fin n × ℝ}
    (hq : D (arc m).component (angle s) = D q.1 (angle q.2))
    (hne : ¬ Canon.SameParam ((arc m).component, s) q) : s ∈ Ioo (arc m).start (arc m).finish := by
  by_contra hcon
  refine hne (((h.2.2.2 m).2 s ?_).2 q hq)
  by_contra h1
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h1
  exact hcon ⟨lt_of_le_of_ne hs.1 (Ne.symm h1.1), lt_of_le_of_ne hs.2 h1.2⟩

namespace IsWidened

variable (h : IsWidened e arc arc' φ D)

include h

/-- The arcs in the window contain the arcs in the disc. -/
lemma mem_Icc {m : Fin k} {s : ℝ} (hs : s ∈ Icc (arc m).start (arc m).finish) :
    s ∈ Icc (arc' m).start (arc' m).finish :=
  ⟨(h.start_le m).trans hs.1, hs.2.trans (h.finish_le m)⟩

/-- **The crossings of an arc with itself.** -/
theorem selfCrossings_eq (m : Fin k) : (toPair D).selfCrossings (arc' m) =
    {st | st.1 < st.2 ∧ (angle st.1, angle st.2) ∈
      D.arcSelfMeet (arc m).component (angle (arc m).start) (angle (arc m).finish)} := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    change s < t at h2
    replace h4 : D (arc m).component (angle s) = D (arc m).component (angle t) :=
      h.component_eq m ▸ h4
    rcases h.mem_or_eq m m s t ⟨h1.le, (h2.trans h3).le⟩ ⟨(h1.trans h2).le, h3.le⟩ h4 with h5 | h5
    · exact ⟨h2, angle_mem_Icc_iff.2 h5.1, angle_mem_Icc_iff.2 h5.2,
        (mul_lt_mul_of_pos_left h2 (by positivity)).ne, h4⟩
    · exact (h2.ne h5.2).elim
  · rintro ⟨h2, h1, h3, -, h4⟩
    change s < t at h2
    replace h4 : D (arc' m).component (angle s) = D (arc' m).component (angle t) :=
      (h.component_eq m).symm ▸ h4
    have h1' := h.mem_Icc (angle_mem_Icc_iff.1 h1)
    have h3' := h.mem_Icc (angle_mem_Icc_iff.1 h3)
    have hne : ¬ Canon.SameParam ((arc' m).component, s) ((arc' m).component, t) := by
      rintro ⟨-, l, hl⟩
      change t = s + l at hl
      have h5 : (0 : ℝ) < l ∧ (l : ℝ) < 1 :=
        ⟨by linarith, by linarith [h1'.1, h3'.2, (arc' m).finish_lt]⟩
      have h6 : 0 < l ∧ l < 1 := by exact_mod_cast h5
      omega
    exact ⟨(mem_Ioo_of_crossing h.meetsWindowIn h1' (q := (_, t)) h4 hne).1, h2,
      (mem_Ioo_of_crossing h.meetsWindowIn h3' (q := (_, s)) h4.symm fun h5 => hne h5.symm).2, h4⟩

/-- **The crossings of two arcs.** -/
theorem mutualCrossings_eq {m m' : Fin k} (hm : m ≠ m') :
    (toPair D).mutualCrossings (arc' m) (arc' m') = {st | (angle st.1, angle st.2) ∈
      D.arcMeet (arc m).component (angle (arc m).start) (angle (arc m).finish)
        (arc m').component (angle (arc m').start) (angle (arc m').finish)} := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨h1, h2, h4⟩
    replace h4 : D (arc m).component (angle s) = D (arc m').component (angle t) :=
      h.component_eq m ▸ h.component_eq m' ▸ h4
    rcases h.mem_or_eq m m' s t ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ h4 with h5 | h5
    · exact ⟨angle_mem_Icc_iff.2 h5.1, angle_mem_Icc_iff.2 h5.2, h4⟩
    · exact (hm h5.1).elim
  · rintro ⟨h1, h3, h4⟩
    replace h4 : D (arc' m).component (angle s) = D (arc' m').component (angle t) :=
      (h.component_eq m).symm ▸ (h.component_eq m').symm ▸ h4
    have h1' := h.mem_Icc (angle_mem_Icc_iff.1 h1)
    have h3' := h.mem_Icc (angle_mem_Icc_iff.1 h3)
    have hne : ¬ Canon.SameParam ((arc' m).component, s) ((arc' m').component, t) := by
      rintro ⟨h5, l, hl⟩
      change t = s + l at hl
      exact hm (h.meetsWindowIn.2.2.1 m m' ((arc' m).component, s) ⟨rfl, 0, by simpa using h1'⟩
        ⟨h5, l, hl ▸ h3'⟩)
    exact ⟨mem_Ioo_of_crossing h.meetsWindowIn h1' (q := (_, t)) h4 hne,
      mem_Ioo_of_crossing h.meetsWindowIn h3' (q := (_, s)) h4.symm fun h5 => hne h5.symm, h4⟩

end IsWidened

end Published3.Links.MarkedDiagram
