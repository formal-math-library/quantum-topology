import Canon.Lemmas.WFoam.FuseComm
import Canon.Lemmas.WFoam.RelSpan.Juxt
import Canon.Lemmas.WFoam.SKTG.Plane.Criterion

/-!
# Values along the edges of a diagram

Values at the places of a diagram follow its edges when the values at the two ends of every piece
correspond to each other under an involution. Flows and the heights on the two sides of the pieces
are such values, for the change of sign and for the exchange of the two sides.

## Main definitions

* `WFoamB.SKTG.Runs`, `WFoamB.SKTG.Follows`.

## Main results

* `WFoamB.SKTG.follows_fuse`: the values on a diagram in which two edges are joined.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*} {σ : Type} {ι : α → α} {F F' : Mark → Bool → α} {u v : α}

/-- Values run along a word: `u` and `v` at the places where its edge starts and stops, and `F` at
the two sides of every mark, so that `ι` exchanges the values at the two ends of every piece. -/
def Runs (ι : α → α) (F : Mark → Bool → α) : α → List Mark → α → Prop
  | u, [], v => v = ι u
  | u, x :: t, v => F x false = ι u ∧ Runs ι F (F x true) t v

theorem forall_mem_wordLinks_iff {G : Port → α} {a b : Port} {w : List Mark} :
    (∀ l ∈ wordLinks a w b, G l.2 = ι (G l.1)) ↔
      Runs ι (fun x i => G (Sum.inl (x, i))) (G a) w (G b) := by
  induction w generalizing a with
  | nil => simp [wordLinks, Runs]
  | cons x t ih => simp [wordLinks, Runs, ← ih]

theorem runs_append (hι : Involutive ι) {w w' : List Mark} :
    Runs ι F u (w ++ w') v ↔ ∃ m, Runs ι F u w m ∧ Runs ι F (ι m) w' v := by
  induction w generalizing u with
  | nil => simp [Runs, hι u]
  | cons x t ih => simp [Runs, ih, and_assoc]

theorem runs_map {f : Mark → Mark} {w : List Mark} :
    Runs ι F u (w.map f) v ↔ Runs ι (fun x => F (f x)) u w v := by
  induction w generalizing u with
  | nil => rfl
  | cons x t ih => exact and_congr_right fun _ => ih

theorem runs_congr {w : List Mark} (h : ∀ x ∈ w, F x = F' x) :
    Runs ι F u w v ↔ Runs ι F' u w v := by
  induction w generalizing u with
  | nil => rfl
  | cons x t ih =>
    simp only [Runs]
    rw [h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem Runs.comp {β : Type*} {κ : β → β} {φ : α → β} (hφ : ∀ a, φ (ι a) = κ (φ a))
    {w : List Mark} (h : Runs ι F u w v) : Runs κ (fun x i => φ (F x i)) (φ u) w (φ v) := by
  induction w generalizing u with
  | nil => exact (congrArg φ h).trans (hφ u)
  | cons x t ih => exact ⟨(congrArg φ h.1).trans (hφ u), ih h.2⟩

theorem runs_reverse (hι : Involutive ι) {w : List Mark} :
    Runs ι F u w.reverse v ↔ Runs ι (fun x i => F x !i) v w u := by
  induction w generalizing v with
  | nil => exact ⟨fun h => ((congrArg ι h).trans (hι u)).symm,
    fun h => ((congrArg ι h).trans (hι v)).symm⟩
  | cons x t ih =>
    rw [List.reverse_cons, runs_append hι]
    simp only [Runs, ih, Bool.not_false, Bool.not_true]
    constructor
    · rintro ⟨m, h1, h2, rfl⟩
      rw [h2, hι, hι]
      exact ⟨rfl, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, (hι _).symm, by rw [h1, hι]⟩

/-- Values follow the edges and the closed components of a diagram: `F` at the two sides of the
marks, `E₀` and `E₁` at the ends where edges start and stop. -/
def Follows (ι : α → α) (F : Mark → Bool → α) (E₀ E₁ : End → α) (d : Diagram σ) : Prop :=
  (∀ s ∈ d.strands, Runs ι F (E₀ s.1) s.2.1 (E₁ s.2.2)) ∧
    ∀ w ∈ d.loops, ∃ u, Runs ι F u w (ι u)

theorem forall_mem_links_iff (hι : Involutive ι) {G : Port → α} {d : Diagram σ} :
    (∀ l ∈ links d, G l.2 = ι (G l.1)) ↔ Follows ι (fun x i => G (Sum.inl (x, i)))
      (fun e => G (Sum.inr e)) (fun e => G (Sum.inr e)) d := by
  simp only [links, List.mem_append, or_imp, forall_and, List.mem_flatMap, forall_exists_index,
    and_imp, Follows]
  refine and_congr ?_ ?_
  · rw [forall_comm]
    exact forall_congr' fun s => by
      rw [forall_comm]
      exact forall_congr' fun _ => forall_mem_wordLinks_iff
  · rw [forall_comm]
    refine forall_congr' fun w => ?_
    rw [forall_comm]
    refine forall_congr' fun _ => ?_
    rcases w with - | ⟨x, t⟩
    · simpa [Runs] using ⟨G (Sum.inr (End.cap 0))⟩
    · refine forall_mem_wordLinks_iff.trans ⟨fun h => ⟨ι (G (Sum.inl (x, false))), ?_⟩, ?_⟩
      · rw [hι]
        exact ⟨(hι _).symm, h⟩
      · rintro ⟨u, h1, h2⟩
        exact (congrArg (Runs ι _ _ t) h1).mpr h2

theorem Follows.comp {β : Type*} {κ : β → β} {φ : α → β} (hφ : ∀ a, φ (ι a) = κ (φ a))
    {E₀ E₁ : End → α} {d : Diagram σ} (h : Follows ι F E₀ E₁ d) :
    Follows κ (fun x i => φ (F x i)) (fun e => φ (E₀ e)) (fun e => φ (E₁ e)) d :=
  ⟨fun s hs => (h.1 s hs).comp hφ, fun w hw => (h.2 w hw).elim fun u hu =>
    ⟨φ u, hφ u ▸ hu.comp hφ⟩⟩

/-- Values run along a closed component whatever the point at which it starts. -/
theorem exists_runs_of_isRotated (hι : Involutive ι) {w w' : List Mark} (h : w ~r w')
    (hw : ∃ u, Runs ι F u w (ι u)) : ∃ u, Runs ι F u w' (ι u) := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨u, hu⟩ := hw
  rw [← List.take_append_drop (n % w.length) w, runs_append hι] at hu
  obtain ⟨m, h1, h2⟩ := hu
  rw [List.rotate_eq_drop_append_take_mod]
  exact ⟨ι m, (runs_append hι).2 ⟨ι u, h2, by rwa [hι, hι]⟩⟩

/-- Values follow a diagram whatever the order in which its edges are listed. -/
theorem Follows.same (hι : Involutive ι) {E₀ E₁ : End → α} {d d' : Diagram σ} (h : Same d d')
    (hd : Follows ι F E₀ E₁ d) : Follows ι F E₀ E₁ d' := by
  refine ⟨fun s hs => hd.1 s (h.2.2.2.2.1.subset hs), fun w hw => ?_⟩
  have hc := h.2.2.2.2.2
  rw [cycles_eq, cycles_eq] at hc
  obtain ⟨w', hw', e⟩ := List.mem_map.1 (hc.subset (List.mem_map_of_mem hw))
  exact exists_runs_of_isRotated hι (Cycle.coe_eq_coe.1 e) (hd.2 w' hw')

theorem follows_same (hι : Involutive ι) {E₀ E₁ : End → α} {d d' : Diagram σ} (h : Same d d') :
    Follows ι F E₀ E₁ d ↔ Follows ι F E₀ E₁ d' :=
  ⟨Follows.same hι h, Follows.same hι h.symm⟩

theorem follows_congr {E₀ E₁ E₀' E₁' : End → α} {d : Diagram σ} (hF : ∀ x ∈ d.marks, F x = F' x)
    (h₀ : ∀ e ∈ d.starts, E₀ e = E₀' e) (h₁ : ∀ e ∈ d.stops, E₁ e = E₁' e) :
    Follows ι F E₀ E₁ d ↔ Follows ι F' E₀' E₁' d := by
  refine and_congr (forall₂_congr fun s hs => ?_)
    (forall₂_congr fun w hw => exists_congr fun u => ?_)
  · rw [h₀ _ (List.mem_map_of_mem hs), h₁ _ (List.mem_map_of_mem hs),
      runs_congr fun x hx => hF x (mem_marks.2 (Or.inl ⟨s, hs, hx⟩))]
  · rw [runs_congr fun x hx => hF x (mem_marks.2 (Or.inr ⟨w, hw, hx⟩))]

/-- Values follow a diagram in which two edges are joined at `ε` exactly when they follow the
diagram before, for suitable values at `ε`. -/
theorem follows_fuse (hι : Involutive ι) {E₀ E₁ : End → α} {d : Diagram σ} {ε : End}
    (hs : d.starts.Nodup) (ht : d.stops.Nodup) (h₀ : ε ∈ d.starts) (h₁ : ε ∈ d.stops) :
    Follows ι F E₀ E₁ (fuse ε d) ↔
      ∃ m, Follows ι F (update E₀ ε m) (update E₁ ε (ι m)) d := by
  obtain ⟨x, hx, hxε⟩ := List.mem_map.1 h₁
  obtain ⟨y, hy, hyε⟩ := List.mem_map.1 h₀
  obtain ⟨R, hR⟩ := exists_perm_cons hx
  have hall : ∀ {L : List Strand}, d.strands.Perm L → ∀ {P : Strand → Prop},
      ((∀ s ∈ d.strands, P s) ↔ ∀ s ∈ L, P s) := fun {_} h {_} =>
    forall_congr' fun s => by rw [h.mem_iff]
  have hsR := (hR.map fun s : Strand => s.1).nodup_iff.1 hs
  have htR := (hR.map fun s : Strand => s.2.2).nodup_iff.1 ht
  rw [List.map_cons, List.nodup_cons] at hsR htR
  rcases List.mem_cons.1 (hR.subset hy) with rfl | hyR
  · rw [follows_same hι (same_fuse_self hs ht hR hxε hyε)]
    simp only [Follows, hall hR, List.forall_mem_cons, hxε, hyε, update_self, setLoops, setStrands,
      strands_mk, loops_mk]
    refine ⟨fun ⟨h1, ⟨u, hu⟩, h2⟩ => ⟨u, ⟨hu, fun s hs => ?_⟩, h2⟩,
      fun ⟨u, ⟨hu, h1⟩, h2⟩ => ⟨fun s hs => ?_, ⟨u, hu⟩, h2⟩⟩
    all_goals
      have e1 : s.1 ≠ ε := fun e => hsR.1 (List.mem_map.2 ⟨s, hs, e.trans hyε.symm⟩)
      have e2 : s.2.2 ≠ ε := fun e => htR.1 (List.mem_map.2 ⟨s, hs, e.trans hxε.symm⟩)
      simpa [e1, e2] using h1 s hs
  · obtain ⟨R', hR'⟩ := exists_perm_cons hyR
    have hp := hR.trans (hR'.cons x)
    have hsR' := (hR'.map fun s : Strand => s.1).nodup_iff.1 hsR.2
    have htR' := (hR'.map fun s : Strand => s.2.2).nodup_iff.1 htR.2
    rw [List.map_cons, List.nodup_cons] at hsR' htR'
    have hx1 : x.1 ≠ ε := fun e => hsR.1 (List.mem_map.2 ⟨y, hyR, hyε.trans e.symm⟩)
    have hy2 : y.2.2 ≠ ε := fun e => htR.1 (List.mem_map.2 ⟨y, hyR, e.trans hxε.symm⟩)
    have hne : ∀ s ∈ R', s.1 ≠ ε ∧ s.2.2 ≠ ε := fun s hs =>
      ⟨fun e => hsR'.1 (List.mem_map.2 ⟨s, hs, e.trans hyε.symm⟩),
        fun e => htR.1 (List.mem_map.2 ⟨s, hR'.symm.subset (List.mem_cons_of_mem _ hs),
          e.trans hxε.symm⟩)⟩
    rw [follows_same hι (same_fuse_of_perm hs ht hp hxε hyε)]
    simp only [Follows, hall hp, List.forall_mem_cons, hxε, hyε, update_self, setStrands,
      strands_mk, loops_mk, runs_append hι, update_of_ne hx1, update_of_ne hy2]
    refine ⟨fun ⟨⟨⟨m, h1, h2⟩, h3⟩, h4⟩ => ⟨ι m, ⟨by rwa [hι], h2, fun s hs => ?_⟩, h4⟩,
      fun ⟨m, ⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨ι m, h1, by rwa [hι]⟩, fun s hs => ?_⟩, h4⟩⟩
    all_goals simpa [(hne s hs).1, (hne s hs).2] using h3 s hs

/-- Values follow a diagram in which edges are joined at several ends exactly when they follow the
diagram before, for suitable values at these ends. -/
theorem follows_foldr_fuse (hι : Involutive ι) {E₀ E₁ : End → α} {d : Diagram σ} {εs : List End}
    (hn : εs.Nodup) (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (hm : ∀ ε ∈ εs, ε ∈ d.starts ∧ ε ∈ d.stops) :
    Follows ι F E₀ E₁ (εs.foldr fuse d) ↔ ∃ M : End → α,
      Follows ι F (fun e => if e ∈ εs then M e else E₀ e)
        (fun e => if e ∈ εs then ι (M e) else E₁ e) d := by
  induction εs generalizing E₀ E₁ with
  | nil => exact ⟨fun h => ⟨E₀, by simpa using h⟩, fun ⟨_, h⟩ => by simpa using h⟩
  | cons ε εs ih =>
    rw [List.nodup_cons] at hn
    have hm' := fun e he => hm e (List.mem_cons_of_mem ε he)
    have hf := mem_foldr_fuse hn.2 hs ht hm' ε
    have hε := hm ε List.mem_cons_self
    rw [List.foldr_cons, follows_fuse hι (nodup_foldr_fuse εs hs ht).1 (nodup_foldr_fuse εs hs ht).2
      (hf.1.2 ⟨hε.1, hn.1⟩) (hf.2.2 ⟨hε.2, hn.1⟩)]
    simp only [ih hn.2 hm']
    constructor
    · rintro ⟨m, M, h⟩
      refine ⟨update M ε m, ?_⟩
      convert h using 2 with e e <;> by_cases he : e = ε <;> simp [he, hn.1]
    · rintro ⟨M, h⟩
      refine ⟨M ε, M, ?_⟩
      convert h using 2 with e e <;> by_cases he : e = ε <;> simp [he, hn.1]

end WFoamB.SKTG
