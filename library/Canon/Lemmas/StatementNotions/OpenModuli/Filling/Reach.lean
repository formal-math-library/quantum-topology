/-
Filling systems are connected by adding and removing arcs.
-/
import Canon.Lemmas.FareySet.CompatibleFamily
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Toggle
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Triangulation

/-!
# Adding and removing arcs reaches every filling system

Every filling system can be enlarged to an ideal triangulation, arc by arc, and two ideal
triangulations are joined by diagonal exchanges, each of which removes one arc and adds another.  So
a set of filling systems which is closed under adding and removing one arc is empty or contains all
of them.

## Main results

* `StatementNotions.OpenModuli.mem_of_toggles`.
-/

namespace StatementNotions.OpenModuli

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- The edges of an ideal triangulation form a filling system. -/
theorem isFilling_isEdge (T : IdealTriangulation G p cusp ι) : IsFilling G {s | T.IsEdge s} :=
  isFilling_of_isLabelling ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag,
    T.not_crosses, T.finite_crosses, T.exists_crosses, T.exists_three⟩

/-- An invariant system between two filling systems is filling. -/
theorem IsFilling.of_subset {b c d : Set (Sym2 C)} (hb : IsFilling G b) (hd : IsFilling G d)
    (hbc : b ⊆ c) (hcd : c ⊆ d) (h : ∀ (g : G) (x y : C), s(x, y) ∈ c → s(g • x, g • y) ∈ c) :
    IsFilling G c where
  ne x y hs := hd.ne x y (hcd hs)
  smul_mem := h
  not_crosses s hs t ht := hd.not_crosses s (hcd hs) t (hcd ht)
  side_mem x y hxy hz := hbc (hb.side_mem x y hxy hz)
  exists_mem x := (hb.exists_mem x).imp fun _ hy => hbc hy
  finite_crosses x y := (hd.finite_crosses x y).subset fun _ hs => ⟨hcd hs.1, hs.2⟩
  finite_sees x y z hxy hyz hzx h₁ h₂ h₃ :=
    (hb.finite_sees x y z hxy hyz hzx (fun s hs => h₁ s (hbc hs)) (fun s hs => h₂ s (hbc hs))
      fun s hs => h₃ s (hbc hs)).subset fun _ hw => ⟨fun s hs => hw.1 s (hbc hs),
        fun s hs => hw.2.1 s (hbc hs), fun s hs => hw.2.2 s (hbc hs)⟩

/-- The lifts of an edge are the translates of one of them. -/
theorem mem_translates_iff (T : IdealTriangulation G p cusp ι) {u v : C} {i : ι}
    (h : T.label s(u, v) = some i) {s : Sym2 C} : s ∈ translates G u v ↔ T.label s = some i := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← h, ← T.label_smul g s(u, v), Sym2.map_mk]
  · intro hs
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i h hs
    exact ⟨g, by rw [← hg, Sym2.map_mk]⟩

section Toggles

variable {X : Set (Set (Sym2 C))}
  (hadd : ∀ b ∈ X, ∀ u v : C, u ≠ v → s(u, v) ∉ b → Sees b u v → IsSimple G u v →
    b ∪ translates G u v ∈ X)
  (hdiff : ∀ b ∈ X, ∀ u v : C, s(u, v) ∈ b → IsFilling G (b \ translates G u v) →
    b \ translates G u v ∈ X)

include hadd in
/-- Missing edges of a triangulation can be added. -/
theorem isEdge_mem_of_subset (T : IdealTriangulation G p cusp ι) {b : Set (Sym2 C)} (hb : b ∈ X)
    (h : b ⊆ {s | T.IsEdge s}) : {s | T.IsEdge s} ∈ X := by
  have := T.finite_index
  induction hn : {i | ∃ s, T.label s = some i ∧ s ∉ b}.ncard using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
    subst hn
    by_cases hs : {s | T.IsEdge s} ⊆ b
    · exact h.antisymm hs ▸ hb
    obtain ⟨s, hs, hsb⟩ := Set.not_subset.1 hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 hs
      have hsub : b ∪ translates G u v ⊆ {s | T.IsEdge s} := Set.union_subset h fun t ht =>
        T.isEdge_of_label_eq_some ((mem_translates_iff T hi).1 ht)
      refine ih _ (Set.ncard_lt_ncard
        (s := {i | ∃ s, T.label s = some i ∧ s ∉ b ∪ translates G u v})
        ⟨fun j ⟨t, ht, htb⟩ => ⟨t, ht, fun h' => htb (Or.inl h')⟩, fun hsub => ?_⟩ (Set.toFinite _))
        (hadd b hb u v hs.ne hsb (fun t ht => (show T.IsEdge t from h ht).not_crosses hs)
          fun g => ((T.isEdge_smul_iff g).2 hs).not_crosses hs) hsub rfl
      obtain ⟨t, ht, htb⟩ := hsub (a := i) ⟨s(u, v), hi, hsb⟩
      exact htb (Or.inr ((mem_translates_iff T hi).2 ht))

include hdiff in
/-- Superfluous edges of a triangulation can be removed. -/
theorem mem_of_isEdge_mem (T : IdealTriangulation G p cusp ι) {b c : Set (Sym2 C)}
    (hb : IsFilling G b) (hbc : b ⊆ c) (hc : c ∈ X) (hc' : IsFilling G c)
    (h : c ⊆ {s | T.IsEdge s}) : b ∈ X := by
  have := T.finite_index
  induction hn : {i | ∃ s, T.label s = some i ∧ s ∈ c ∧ s ∉ b}.ncard using Nat.strong_induction_on
    generalizing c with
  | _ n ih =>
    subst hn
    by_cases hs : c ⊆ b
    · exact hbc.antisymm hs ▸ hc
    obtain ⟨s, hs, hsb⟩ := Set.not_subset.1 hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 (h hs)
      have hbc' : b ⊆ c \ translates G u v := by
        rintro _ ht
        refine ⟨hbc ht, ?_⟩
        rintro ⟨g, rfl⟩
        exact hsb (by simpa using hb.smul_mem g⁻¹ _ _ ht)
      have hcf : IsFilling G (c \ translates G u v) := hb.of_subset hc' hbc' Set.sdiff_subset
        fun g x y hxy => ⟨hc'.smul_mem g x y hxy.1, fun hm => hxy.2 ((smul_mem_translates g).1 hm)⟩
      refine ih _ (Set.ncard_lt_ncard
        (s := {i | ∃ s, T.label s = some i ∧ s ∈ c \ translates G u v ∧ s ∉ b})
        ⟨fun j ⟨t, ht, htc, htb⟩ => ⟨t, ht, htc.1, htb⟩, fun hsub => ?_⟩ (Set.toFinite _)) hbc'
        (hdiff c hc u v hs hcf) hcf (Set.sdiff_subset.trans h) rfl
      obtain ⟨t, ht, htc, -⟩ := hsub (a := i) ⟨s(u, v), hi, hs, hsb⟩
      exact htc.2 ((mem_translates_iff T hi).2 ht)

include hadd hdiff in
/-- A diagonal exchange removes one arc and adds another. -/
theorem isEdge_mem_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (hT : {s | T.IsEdge s} ∈ X) : {s | T'.IsEdge s} ∈ X := by
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ u v =>
    obtain ⟨x, y, ⟨h1, h2, hxu, -, -, hvx, huv⟩, ⟨-, -, -, -, hvx', hxu', -⟩, hxy⟩ :=
      hf.exists_isLiftedSquare hs
    have hT' := isFilling_isEdge T
    have hw : IsWedge {s | T.IsEdge s} x y u v :=
      ⟨hxu, T.isEdge_comm.1 hvx, h1, h2, fun w hw hc => ?_⟩
    have h3 := hdiff _ hT u v huv (hw.isFilling_diff hT'
      (fun h => hf.label_ne_of_isEdge hxu' ((mem_translates_iff T hs).1 h))
      fun h => hf.label_ne_of_isEdge (T'.isEdge_comm.1 hvx') ((mem_translates_iff T hs).1 h))
    have h4 : ∀ s, s ∈ {s | T.IsEdge s} \ translates G u v ↔ ∃ j ≠ i, T'.label s = some j :=
      fun s => by
      rw [Set.mem_sdiff, mem_translates_iff T hs]
      constructor
      · rintro ⟨h5, h6⟩
        obtain ⟨j, hj⟩ := T.isEdge_iff_exists.1 h5
        have hji : j ≠ i := fun h7 => h6 (h7 ▸ hj)
        exact ⟨j, hji, (hf.2 s j hji).1 hj⟩
      · rintro ⟨j, hji, hj⟩
        have h5 := (hf.2 s j hji).2 hj
        exact ⟨T.isEdge_of_label_eq_some h5, fun h6 => hji (Option.some_injective _ (h5 ▸ h6))⟩
    have h5 : {s | T'.IsEdge s} = {s | T.IsEdge s} \ translates G u v ∪ translates G x y := by
      ext s
      rw [Set.mem_union, h4, mem_translates_iff T' hxy, Set.mem_ofPred_eq, T'.isEdge_iff_exists]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hji : j = i
        · exact Or.inr (hji ▸ hj)
        · exact Or.inl ⟨j, hji, hj⟩
      · rintro (⟨j, -, hj⟩ | h6)
        exacts [⟨j, hj⟩, ⟨i, h6⟩]
    have h6 := T'.isEdge_of_label_eq_some hxy
    rw [h5]
    refine hadd _ h3 x y h6.ne (fun h7 => ?_) (fun t ht => ?_) fun g =>
      ((T'.isEdge_smul_iff g).2 h6).not_crosses h6
    · obtain ⟨j, hji, hj⟩ := (h4 _).1 h7
      exact hji (Option.some_injective _ (hj ▸ hxy))
    · obtain ⟨j, -, hj⟩ := (h4 _).1 ht
      exact (T'.isEdge_of_label_eq_some hj).not_crosses h6
    · refine IsEdge.not_crosses huv hw ?_
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
      simp only [crosses_iff, hL] at *
      grind

end Toggles

/-- **A set of filling systems which is closed under adding and removing one arc** is empty or
contains all filling systems. -/
theorem mem_of_toggles (T : IdealTriangulation G p cusp ι) {X : Set (Set (Sym2 C))}
    (hX : ∀ b ∈ X, IsFilling G b) (hne : X.Nonempty)
    (hadd : ∀ b ∈ X, ∀ u v : C, u ≠ v → s(u, v) ∉ b → Sees b u v → IsSimple G u v →
      b ∪ translates G u v ∈ X)
    (hdiff : ∀ b ∈ X, ∀ u v : C, s(u, v) ∈ b → IsFilling G (b \ translates G u v) →
      b \ translates G u v ∈ X) {b : Set (Sym2 C)} (hb : IsFilling G b) : b ∈ X := by
  have := T.isFareyAction
  have key : ∀ (T : IdealTriangulation G p cusp ι) {b : Set (Sym2 C)}, IsFilling G b →
      ∃ U, Relation.ReflTransGen
        (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
        b ⊆ {s | U.IsEdge s} := fun T b hb => by
    refine T.exists_reflTransGen_forall_isEdge_of_compatible (fun s hs => ?_) fun s hs t ht g => ?_
    · induction s using Sym2.ind with
      | _ x y => exact fun h => hb.ne x y hs (by simpa using h)
    · induction t using Sym2.ind with
      | _ x y => exact hb.not_crosses s hs _ (hb.smul_mem g x y ht)
  obtain ⟨c, hc⟩ := hne
  obtain ⟨U, -, hU⟩ := key T (hX c hc)
  obtain ⟨V, hV, hbV⟩ := key U hb
  have hmem : {s | V.IsEdge s} ∈ X := by
    clear hbV
    induction hV with
    | refl => exact isEdge_mem_of_subset hadd U hc hU
    | tail _ h ih => exact h.elim fun i hi => isEdge_mem_of_isFlip hadd hdiff hi ih
  exact mem_of_isEdge_mem hdiff V hb hbV hmem (isFilling_isEdge V) subset_rfl

end StatementNotions.OpenModuli
