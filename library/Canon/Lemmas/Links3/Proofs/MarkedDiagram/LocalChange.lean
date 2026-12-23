import Canon.Lemmas.Diagram.FramedTrade
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Window
import Canon.Published3.Diagram.LocalChange

/-!
# Local changes of marked diagrams

Two diagrams with marked pairs of opposite corners differ by a change inside a window of the surface
(`Canon.MarkedDiagram.IsLocalChange`) when the window meets both in the same disjoint arcs, outside
of which the curves and the marked pairs agree.  This is a local change in the disc of the window
(`Published3.MarkedDiagram.IsLocalChange`) of the diagrams with marked corners, in which the disc
meets both diagrams in these arcs.

## Main results

* `Published3.Links.MarkedDiagram.meetsWindowIn_map_iff`: when a window meets a diagram in given
  arcs, in terms of the disc of its chart.
* `Published3.Links.MarkedDiagram.isLocalChange_toPair_iff`: the two kinds of local changes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open SharedLemmasB.PlaneDiagram (OnClosed OnOpen onClosed_iff onOpen_iff not_onOpen_of_end)
open Diagram.MarkedDiagram (IsDiscChart disc)

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] [T2Space F] {n n' k : ℕ} {φ : ℝ × ℝ → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {α : Fin k → Canon.DiagramArc n}

/-- Arcs on renumbered components are arcs of the renumbered diagram. -/
theorem meetsWindowIn_map_iff {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'} :
    (toPair D').MeetsWindowIn φ (fun m => (α m).map σ) ↔
      (toPair (D'.reindex σ)).MeetsWindowIn φ α := by
  have hC (m : Fin k) (j : Fin n) (t : ℝ) :
      ((α m).map σ).Contains (σ j, t) ↔ (α m).Contains (j, t) := by
    simp [Canon.DiagramArc.Contains, Canon.DiagramArc.map]
  have hS (i j : Fin n) (s t : ℝ) :
      Canon.SameParam (σ i, s) (σ j, t) ↔ Canon.SameParam (i, s) (j, t) := by
    simp [Canon.SameParam]
  constructor
  · rintro ⟨hφ, hmem, hdisj, hends⟩
    refine ⟨hφ, fun p => (hmem (σ p.1, p.2)).trans (exists_congr fun m => hC m p.1 p.2),
      fun m m' p hm hm' => hdisj m m' (σ p.1, p.2) ((hC ..).2 hm) ((hC ..).2 hm'),
      fun m => ⟨(hends m).1, fun t ht => ⟨((hends m).2 t ht).1, fun q hq => ?_⟩⟩⟩
    exact (hS ..).1 (((hends m).2 t ht).2 (σ q.1, q.2) hq)
  · rintro ⟨hφ, hmem, hdisj, hends⟩
    refine ⟨hφ, fun p => ?_, fun m m' p hm hm' => ?_,
      fun m => ⟨(hends m).1, fun t ht => ⟨((hends m).2 t ht).1, fun q hq => ?_⟩⟩⟩
    · obtain ⟨j, t⟩ := p
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact (hmem (j, t)).trans (exists_congr fun m => (hC m j t).symm)
    · obtain ⟨j, t⟩ := p
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact hdisj m m' (j, t) ((hC ..).1 hm) ((hC ..).1 hm')
    · obtain ⟨j, u⟩ := q
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact (hS ..).2 (((hends m).2 t ht).2 (j, u) hq)

/-- A window meets a diagram in given arcs only if the arcs are what the disc of its chart contains
of the diagram. -/
lemma mem_disc_iff_onClosed (h : IsWindowChart φ e) {D : Diagram.MarkedDiagram J F n}
    (hD : (toPair D).MeetsWindowIn φ α) (j : Fin n) (u : ℝ) :
    D j u ∈ disc e ↔ ∃ m, OnClosed (α m) j u := by
  have h1 := hD.2.1 (j, turn u)
  change D j (angle (turn u)) ∈ _ ↔ _ at h1
  rw [angle_turn, ← h.disc_eq] at h1
  refine h1.trans (exists_congr fun m => onClosed_iff.symm.trans (iff_of_eq ?_))
  exact congrArg (OnClosed (α m) j) (angle_turn u)

omit [ChartedSpace H F] [IsManifold J ∞ F] in
/-- Two families of closed curves that agree outside given disjoint closed arcs agree outside the
open arcs. -/
lemma eq_of_not_onOpen {f g : Fin n → ℝ → F} (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i))
    (hdisj : ∀ m m' j u, OnClosed (α m) j u → OnClosed (α m') j u → m = m')
    (heq : ∀ i u, (¬ ∃ m, OnClosed (α m) i u) → f i u = g i u) {i : Fin n} {u : ℝ}
    (hu : ¬ ∃ m, OnOpen (α m) i u) : f i u = g i u := by
  have hpi := Real.pi_pos
  by_cases h1 : ∃ m, OnClosed (α m) i u
  · obtain ⟨m, hm⟩ := h1
    -- near `u` there are points on no arc
    have hother : ∀ᶠ v in 𝓝 u, ∀ m', m' ≠ m → ¬ OnClosed (α m') i v := by
      refine Filter.eventually_all.2 fun m' => ?_
      by_cases hm' : m' = m
      · exact Filter.Eventually.of_forall fun v h => (h hm').elim
      · have hcl : IsClosed {v | OnClosed (α m') i v} :=
          Diagram.PlaneDiagram.isClosed_setOf_onArc _ _ (by nlinarith [(α m').finish_lt])
        filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hm' (hdisj m' m i u h hm)] with v hv _
        exact hv
    have hfreq : ∃ᶠ v in 𝓝 u, ¬ OnClosed (α m) i v := by
      obtain ⟨hi, l, hl⟩ := hm
      have hends : u + l * (2 * Real.pi) = 2 * Real.pi * (α m).start ∨
          u + l * (2 * Real.pi) = 2 * Real.pi * (α m).finish := by
        by_contra! hne
        exact hu ⟨m, hi, l, lt_of_le_of_ne hl.1 hne.1.symm, lt_of_le_of_ne hl.2 hne.2⟩
      have hlt : 2 * Real.pi * (α m).finish < 2 * Real.pi * (α m).start + 2 * Real.pi := by
        nlinarith [(α m).finish_lt]
      have key : ∀ v, v + l * (2 * Real.pi) ∉ Icc (2 * Real.pi * (α m).start)
          (2 * Real.pi * (α m).finish) → |v - u| < 2 * Real.pi * (α m).start + 2 * Real.pi -
            2 * Real.pi * (α m).finish → ¬ OnClosed (α m) i v := by
        rintro v hv hvu ⟨-, l', hl'⟩
        have h1 := (α m).start_lt
        obtain ⟨h2, h3⟩ := abs_lt.1 hvu
        rcases lt_trichotomy l' l with h4 | rfl | h4
        · have h5 : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h4
          rcases hends with h6 | h6 <;> nlinarith [hl'.1, hl'.2]
        · exact hv hl'
        · have h5 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h4
          rcases hends with h6 | h6 <;> nlinarith [hl'.1, hl'.2]
      have hnear : ∀ᶠ v in 𝓝 u, |v - u| < 2 * Real.pi * (α m).start + 2 * Real.pi -
          2 * Real.pi * (α m).finish := Metric.ball_mem_nhds u (by linarith)
      rcases hends with h6 | h6
      · exact ((frequently_lt_nhds u).and_eventually hnear).mono fun v hv =>
          key v (fun h => by linarith [h.1, hv.1]) hv.2
      · exact ((frequently_gt_nhds u).and_eventually hnear).mono fun v hv =>
          key v (fun h => by linarith [h.2, hv.1]) hv.2
    refine (isClosed_eq (hf i) (hg i)).closure_subset (mem_closure_iff_frequently.2
      ((hfreq.and_eventually hother).mono fun v hv => heq i v ?_))
    rintro ⟨m', hm'⟩
    by_cases h : m' = m
    · exact hv.1 (h ▸ hm')
    · exact hv.2 m' h hm'
  · exact heq i u h1

omit [IsManifold J ∞ F] [T2Space F] in
/-- The diagram `D'` with the marks of the diagram `D` outside a set `K` of the surface, when the
two diagrams have the same curves outside `K`. -/
def mixMarks (D D' : Diagram.MarkedDiagram J F n) (K : Set F)
    (hK : ∀ i t, D i t ∉ K ∨ D' i t ∉ K → D' i t = D i t) : Diagram.MarkedDiagram J F n :=
  { D' with
    IsAhead := fun i t => D' i t ∈ K ∧ D'.IsAhead i t ∨ D' i t ∉ K ∧ D.IsAhead i t
    isAhead_periodic' := fun i t => by
      have h := D'.periodic i t
      exact or_congr (and_congr (by rw [← h]) (D'.isAhead_periodic i t))
        (and_congr (by rw [← h]) (D.isAhead_periodic i t))
    isAhead_crossing' := fun i s h => by
      rcases h with ⟨-, h⟩ | ⟨hs, h⟩
      · exact D'.isAhead_crossing h
      · obtain ⟨j, t, hst, hne⟩ := D.isAhead_crossing h
        have h1 := hK i s (Or.inr hs)
        exact ⟨j, t, h1.trans (hst.trans (hK j t (Or.inl (by rwa [← hst, ← h1]))).symm), hne⟩ }

/-- **Local changes.**  A change of diagrams with marked pairs of corners inside a window, on given
arcs, is a local change of diagrams with marked corners in the disc of the window, which meets both
diagrams in these arcs; of the marked pairs of the second diagram the corners have to be chosen. -/
theorem isLocalChange_toPair_iff (he : IsDiscChart J e) (h : IsWindowChart φ e)
    {D : Diagram.MarkedDiagram J F n} {D' : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'} :
    Canon.MarkedDiagram.IsLocalChange (toPair D) (toPair D') φ σ α ↔
      (toPair D).MeetsWindowIn φ α ∧ (toPair (D'.reindex σ)).MeetsWindowIn φ α ∧
        ∃ D₁, toPair D₁ = toPair (D'.reindex σ) ∧
          Published3.MarkedDiagram.IsLocalChange D D₁ e := by
  set X := D'.reindex σ with hX
  constructor
  · rintro ⟨hD, hD', hout, hmark⟩
    replace hD' := meetsWindowIn_map_iff.1 hD'
    have hO (i : Fin n) (u : ℝ) (hu : D i u ∉ disc e ∨ X i u ∉ disc e) :
        ∀ a, ¬ (α a).ContainsInterior (i, turn u) := by
      intro a ha
      have h1 : ∃ m, OnClosed (α m) i u := ⟨a, by
        have := (onOpen_iff.2 ha).onArc
        rwa [show 2 * Real.pi * turn u = u from angle_turn u] at this⟩
      exact hu.elim (fun h2 => h2 ((mem_disc_iff_onClosed h hD i u).2 h1))
        fun h2 => h2 ((mem_disc_iff_onClosed h hD' i u).2 h1)
    have hK (i : Fin n) (u : ℝ) (hu : D i u ∉ disc e ∨ X i u ∉ disc e) : X i u = D i u := by
      have h1 : D' (σ i) (angle (turn u)) = D i (angle (turn u)) :=
        hout (i, turn u) (hO i u hu)
      rwa [angle_turn] at h1
    refine ⟨hD, hD', mixMarks D X (disc e) hK, (toPair_eq_iff _ _).2 ⟨fun _ _ => rfl, ?_⟩, he,
      fun i t hit => ⟨hK i t hit, ?_⟩⟩
    · intro i j s t hst hne
      change X i s = X j t at hst
      by_cases hs : X i s ∈ disc e
      · have ht : X j t ∈ disc e := hst ▸ hs
        simp [mixMarks, hs, ht]
      · have ht : X j t ∉ disc e := hst ▸ hs
        have h1 := hmark (i, turn s) (j, turn t) (hO i s (Or.inr hs)) (hO j t (Or.inr ht))
        have h2 := (toPair_isMarked_iff D' (σ i, turn s) (σ j, turn t)).symm.trans
          (h1.trans (toPair_isMarked_iff D (i, turn s) (j, turn t)))
        have h3 : ¬ Canon.SameParam (i, turn s) (j, turn t) := fun h' => hne (by
          simpa only [angle_turn] using sameParam_angle.2 h')
        have h4 : ¬ Canon.SameParam (σ i, turn s) (σ j, turn t) := fun h' =>
          h3 ⟨σ.injective h'.1, h'.2⟩
        simp only [angle_turn] at h2
        rw [and_iff_right ⟨hst, h4⟩,
          and_iff_right ⟨(hK i s (.inr hs)).symm.trans (hst.trans (hK j t (.inr ht))), h3⟩] at h2
        change (X i s ∈ disc e ∧ X.IsAhead i s ∨ X i s ∉ disc e ∧ D.IsAhead i s ↔ X.IsAhead i s) ↔
          (X j t ∈ disc e ∧ X.IsAhead j t ∨ X j t ∉ disc e ∧ D.IsAhead j t ↔ X.IsAhead j t)
        change (X.IsAhead i s ↔ X.IsAhead j t) ↔ _ at h2
        simp only [hs, ht, false_and, false_or, not_false_eq_true, true_and]
        tauto
    · have h1 : X i t ∉ disc e := hit.elim (fun h' => by rwa [hK i t hit]) id
      exact (or_iff_right fun h' => h1 h'.1).trans (and_iff_right h1)
  · rintro ⟨hD, hX', D₁, h₁, -, hloc⟩
    obtain ⟨hc, hm⟩ := pair_ext_iff.1 h₁
    replace hc : ∀ i t, D₁ i t = X i t := fun i t => by
      have := hc i (turn t)
      change D₁ i (angle (turn t)) = X i (angle (turn t)) at this
      rwa [angle_turn] at this
    have hout : ∀ i u, (¬ ∃ m, OnOpen (α m) i u) → X i u = D i u := fun i u hu =>
      eq_of_not_onOpen (fun i => (X.contMDiff i).continuous) (fun i => (D.contMDiff i).continuous)
        (fun m m' j u h1 h2 => hD.2.2.1 m m' (j, turn u)
          (onClosed_iff.1 (by rwa [← angle_turn u] at h1))
          (onClosed_iff.1 (by rwa [← angle_turn u] at h2)))
        (fun i u hu => (hc i u).symm.trans
          (hloc i u (.inl fun h' => hu ((mem_disc_iff_onClosed h hD i u).1 h'))).1) hu
    have hout' : ∀ p : Fin n × ℝ, (∀ a, ¬ (α a).ContainsInterior p) →
        X p.1 (angle p.2) = D p.1 (angle p.2) := fun p hp =>
      hout p.1 (angle p.2) fun ⟨m, hm⟩ => hp m (onOpen_iff.1 hm)
    -- a crossing outside the open arcs lies outside the disc
    have hend : ∀ p q : Fin n × ℝ, (∀ a, ¬ (α a).ContainsInterior p) →
        D p.1 (angle p.2) = D q.1 (angle q.2) → ¬ Canon.SameParam p q →
          D p.1 (angle p.2) ∉ disc e := by
      intro p q hp hpq hne hmem
      obtain ⟨m, hm⟩ := (mem_disc_iff_onClosed h hD p.1 (angle p.2)).1 hmem
      obtain ⟨h1, l, hl⟩ := onClosed_iff.1 hm
      have h2 : Canon.SameParam p ((α m).component, p.2 + l) := ⟨h1, l, rfl⟩
      refine hne (h2.trans (((hD.2.2.2 m).2 (p.2 + l) ?_).2 q ?_))
      · by_contra h3
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
        exact hp m ⟨h1, l, lt_of_le_of_ne hl.1 (Ne.symm h3.1), lt_of_le_of_ne hl.2 h3.2⟩
      · exact (apply_congr D (sameParam_angle.2 h2)).symm.trans hpq
    refine ⟨hD, meetsWindowIn_map_iff.2 hX', hout', fun (p : Fin n × ℝ) (q : Fin n × ℝ) hp hq => ?_⟩
    have hS : Canon.SameParam (σ p.1, p.2) (σ q.1, q.2) ↔ Canon.SameParam p q :=
      ⟨fun h' => ⟨σ.injective h'.1, h'.2⟩, fun h' => ⟨congrArg σ h'.1, h'.2⟩⟩
    have h2 : (toPair D').IsMarked (σ p.1, p.2) (σ q.1, q.2) ↔ (toPair D₁).IsMarked p q :=
      ((toPair_isMarked_iff D' _ _).trans (and_congr_left' (and_congr_right' (not_congr hS)))).trans
        ((hm p q).trans (toPair_isMarked_iff X p q)).symm
    refine h2.trans ((toPair_isMarked_iff D₁ p q).trans
      (Iff.trans ?_ (toPair_isMarked_iff D p q).symm))
    rw [hc, hc, hout' p hp, hout' q hq]
    refine and_congr_right fun h3 => iff_congr (hloc _ _ (.inl (hend p q hp h3.1 h3.2))).2
      (hloc _ _ (.inl (hend q p hq h3.1.symm fun h' => h3.2 h'.symm))).2

end Published3.Links.MarkedDiagram
