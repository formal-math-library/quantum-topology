import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Visit
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Functions that are constant along the arcs of a diagram

Along a component the double points cut the parameter line into edges, one for each visit of a
crossing, running from it to the next visit. A function that is locally constant off the lower
visits is given by its values at the edge-ends and on the components without crossings, and every
labelling of the edge-ends that is constant along edges and at upper strands arises from one.

## Main results

* `Canon.LinkDiagram.Visits.IsArcFunction.exists_hasEndValues`: an arc function has end values.
* `Canon.LinkDiagram.Visits.HasEndValues.edge_eq`: they agree at the two ends of each edge.
* `Canon.LinkDiagram.Visits.exists_isArcFunction`: every such labelling is attained.
* `Canon.LinkDiagram.Visits.IsArcFunction.eq_of_hasEndValues`: it is attained only once off the
  lower visits.
-/

noncomputable section

open Filter Topology Set

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

lemma exists_slot_eq (x : Fin D.numCrossings × Fin 4) :
    (∃ b, x = (x.1, D.outSlot x.1 b)) ∨ ∃ b, x = (x.1, D.inSlot x.1 b) := by
  obtain ⟨c, s⟩ := x
  cases hp : D.isPositive c
  · fin_cases s
    exacts [.inr ⟨false, rfl⟩, .inr ⟨true, by simp [inSlot, hp]⟩, .inl ⟨false, rfl⟩,
      .inl ⟨true, by simp [outSlot, hp]⟩]
  · fin_cases s
    exacts [.inr ⟨false, rfl⟩, .inl ⟨true, by simp [outSlot, hp]⟩, .inl ⟨false, rfl⟩,
      .inr ⟨true, by simp [inSlot, hp]⟩]

lemma outSlot_injective (c : Fin D.numCrossings) : Function.Injective (D.outSlot c) := by
  intro b b' h
  cases hp : D.isPositive c <;> cases b <;> cases b' <;> simp [outSlot, hp] at h ⊢

namespace Visits

variable {L : Link} {α : Type*} (V : D.Visits L)

/-- The component on which a visit lies. -/
abbrev comp (x : Fin D.numCrossings × Bool) : Fin L.numComponents := (V.strand x).1

/-- The parameter of a visit. -/
abbrev time (x : Fin D.numCrossings × Bool) : ℝ := (V.strand x).2

lemma time_mem (x : Fin D.numCrossings × Bool) : V.time x ∈ Ico (0 : ℝ) 1 :=
  ((V.mem_range _).1 ⟨x, rfl⟩).1

lemma isDoublePoint_time (x : Fin D.numCrossings × Bool) (k : ℤ) :
    L.IsDoublePoint (V.comp x, V.time x + k) :=
  (L.isDoublePoint_iff_of_eq_add_int _ _ k).2 ((V.mem_range _).1 ⟨x, rfl⟩).2

lemma eq_of_time_eq {x y : Fin D.numCrossings × Bool} {k k' : ℤ} (h : V.comp x = V.comp y)
    (ht : V.time x + k = V.time y + k') : x = y ∧ k = k' := by
  have hx := V.time_mem x
  have hy := V.time_mem y
  have hk : k = k' := by
    have h1 : ((k - k' : ℤ) : ℝ) < 1 := by push_cast; linarith [hx.1, hy.2]
    have h2 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by push_cast; linarith [hx.2, hy.1]
    have h1' : k - k' < 1 := by exact_mod_cast h1
    have h2' : -1 < k - k' := by exact_mod_cast h2
    omega
  subst hk
  exact ⟨V.injective (Prod.ext h (by simpa using ht)), rfl⟩

lemma not_isUnder_upper (c : Fin D.numCrossings) (k : ℤ) :
    ¬ V.IsUnder (V.comp (c, true)) (V.time (c, true) + k) := by
  rintro ⟨c', k', hi, ht⟩
  simpa using (V.eq_of_time_eq (x := (c, true)) (y := (c', false)) hi.symm ht).1

lemma isUnder_lower (c : Fin D.numCrossings) (k : ℤ) :
    V.IsUnder (V.comp (c, false)) (V.time (c, false) + k) :=
  ⟨c, k, rfl, rfl⟩

lemma IsUnder.isDoublePoint {i : Fin L.numComponents} {u : ℝ} (h : V.IsUnder i u) :
    L.IsDoublePoint (i, u) := by
  obtain ⟨c, k, rfl, rfl⟩ := h
  exact V.isDoublePoint_time (c, false) k

lemma IsUnder.add_int {i : Fin L.numComponents} {u : ℝ} (h : V.IsUnder i u) (k : ℤ) :
    V.IsUnder i (u + k) := by
  obtain ⟨c, m, rfl, rfl⟩ := h
  exact ⟨c, m + k, rfl, by push_cast; ring⟩

/-! ### Edges -/

/-- The visit that follows a visit along its component. -/
def nextVisit (x : Fin D.numCrossings × Bool) : Fin D.numCrossings × Bool :=
  ((V.next x.1 x.2).choose, (V.next x.1 x.2).choose_spec.choose)

lemma edge_outSlot (x : Fin D.numCrossings × Bool) :
    D.edge (x.1, D.outSlot x.1 x.2) =
      ((V.nextVisit x).1, D.inSlot (V.nextVisit x).1 (V.nextVisit x).2) :=
  (V.next x.1 x.2).choose_spec.choose_spec.1

lemma comp_nextVisit (x : Fin D.numCrossings × Bool) : V.comp (V.nextVisit x) = V.comp x :=
  (V.next x.1 x.2).choose_spec.choose_spec.2.1

/-- The time from a visit to the next one. -/
def edgeLength (x : Fin D.numCrossings × Bool) : ℝ :=
  (V.next x.1 x.2).choose_spec.choose_spec.2.2.choose

lemma edgeLength_spec (x : Fin D.numCrossings × Bool) :
    0 < V.edgeLength x ∧ V.edgeLength x ≤ 1 ∧
      (∃ k : ℤ, V.time x + V.edgeLength x = V.time (V.nextVisit x) + k) ∧
      ∀ u ∈ Ioo (V.time x) (V.time x + V.edgeLength x), ¬ L.IsDoublePoint (V.comp x, u) :=
  (V.next x.1 x.2).choose_spec.choose_spec.2.2.choose_spec

lemma not_isDoublePoint_edge (x : Fin D.numCrossings × Bool) {k : ℤ} {u : ℝ}
    (hu : u ∈ Ioo (V.time x + k) (V.time x + k + V.edgeLength x)) :
    ¬ L.IsDoublePoint (V.comp x, u) := by
  intro h
  refine (V.edgeLength_spec x).2.2.2 (u + ((-k : ℤ) : ℝ)) ?_
    ((L.isDoublePoint_iff_of_eq_add_int _ _ _).2 h)
  push_cast
  constructor <;> linarith [hu.1, hu.2]

lemma nextVisit_injective : Function.Injective V.nextVisit := by
  intro x y h
  have hx := V.edge_outSlot x
  rw [h, ← V.edge_outSlot y] at hx
  have h' := D.edge.injective hx
  obtain ⟨c, b⟩ := x
  obtain ⟨c', b'⟩ := y
  obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 h'
  exact Prod.ext rfl (D.outSlot_injective _ hb)

/-- The visit before a given one and the period shift: its edge ends there. -/
lemma exists_edge_before (x : Fin D.numCrossings × Bool) (k : ℤ) :
    ∃ y m, V.nextVisit y = x ∧ V.comp y = V.comp x ∧
      V.time y + (m : ℤ) + V.edgeLength y = V.time x + k := by
  obtain ⟨y, rfl⟩ := (Finite.injective_iff_surjective.1 V.nextVisit_injective) x
  obtain ⟨j, hj⟩ := (V.edgeLength_spec y).2.2.1
  exact ⟨y, k - j, rfl, (V.comp_nextVisit y).symm, by push_cast; linarith⟩

/-- The parameter lies on the edge that starts at the visit, its start included. -/
def OnEdge (x : Fin D.numCrossings × Bool) (i : Fin L.numComponents) (u : ℝ) : Prop :=
  V.comp x = i ∧ ∃ k : ℤ, u ∈ Ico (V.time x + k) (V.time x + k + V.edgeLength x)

lemma exists_onEdge {i : Fin L.numComponents} (hi : ∃ x, V.comp x = i) (u : ℝ) :
    ∃ x, V.OnEdge x i u := by
  classical
  obtain ⟨x, hx, hmax⟩ := (Finset.univ.filter fun x => V.comp x = i).exists_max_image
    (fun x => V.time x + ⌊u - V.time x⌋) (hi.elim fun x hx => ⟨x, by simpa using hx⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmax
  refine ⟨x, hx, ⌊u - V.time x⌋, by linarith [Int.floor_le (u - V.time x)], ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨hpos, -, ⟨j, hj⟩, -⟩ := V.edgeLength_spec x
  have hy := hmax (V.nextVisit x) ((V.comp_nextVisit x).trans hx)
  have hle : ((j + ⌊u - V.time x⌋ : ℤ) : ℝ) ≤ ⌊u - V.time (V.nextVisit x)⌋ := by
    refine Int.cast_le.2 (Int.le_floor.2 ?_)
    push_cast
    linarith
  push_cast at hle
  linarith

lemma OnEdge.unique {V : D.Visits L} {x y : Fin D.numCrossings × Bool} {i : Fin L.numComponents}
    {u : ℝ}
    (hx : V.OnEdge x i u) (hy : V.OnEdge y i u) : x = y := by
  obtain ⟨hxi, k, hk⟩ := hx
  obtain ⟨hyi, m, hm⟩ := hy
  rcases lt_trichotomy (V.time x + k) (V.time y + m) with h | h | h
  · refine absurd (V.isDoublePoint_time y m) ?_
    rw [hyi, ← hxi]
    exact V.not_isDoublePoint_edge x ⟨h, hm.1.trans_lt hk.2⟩
  · exact (V.eq_of_time_eq (hxi.trans hyi.symm) h).1
  · refine absurd (V.isDoublePoint_time x k) ?_
    rw [hxi, ← hyi]
    exact V.not_isDoublePoint_edge y ⟨h, hk.1.trans_lt hm.2⟩

lemma OnEdge.time_add (x : Fin D.numCrossings × Bool) (k : ℤ) :
    V.OnEdge x (V.comp x) (V.time x + k) :=
  ⟨rfl, k, le_rfl, by linarith [(V.edgeLength_spec x).1]⟩

lemma OnEdge.add_int {V : D.Visits L} {x : Fin D.numCrossings × Bool} {i : Fin L.numComponents}
    {u : ℝ}
    (h : V.OnEdge x i u) (k : ℤ) : V.OnEdge x i (u + k) := by
  obtain ⟨hi, m, hm⟩ := h
  exact ⟨hi, m + k, by push_cast; constructor <;> linarith [hm.1, hm.2]⟩

include V in
/-- Near every parameter no other one is a double point. -/
lemma eventually_not_isDoublePoint (i : Fin L.numComponents) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, ¬ L.IsDoublePoint (i, u) := by
  by_cases hi : ∃ x, V.comp x = i
  · obtain ⟨x, rfl, k, hk⟩ := V.exists_onEdge hi t
    rcases eq_or_lt_of_le hk.1 with h | h
    · obtain ⟨y, m, -, hy, hym⟩ := V.exists_edge_before x k
      refine mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds
        (show V.time y + m < t by linarith [(V.edgeLength_spec y).1]) hk.2)) ?_
      rintro u ⟨hut, hu⟩
      rcases lt_or_gt_of_ne (show u ≠ t from hut) with hl | hr
      · show ¬ L.IsDoublePoint (V.comp x, u)
        rw [← hy]
        exact V.not_isDoublePoint_edge y ⟨hu.1, by linarith⟩
      · exact V.not_isDoublePoint_edge x ⟨by linarith, hu.2⟩
    · exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h hk.2))
        fun u hu => V.not_isDoublePoint_edge x hu
  · refine Eventually.of_forall fun u hd => hi ?_
    obtain ⟨x, hx⟩ := (V.mem_range (i, Int.fract u)).2
      ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩,
        (L.isDoublePoint_iff_of_eq_add_int i _ ⌊u⌋).1 (by rwa [Int.fract_add_floor])⟩
    exact ⟨x, congrArg Prod.fst hx⟩

/-- The lower visits are discrete. -/
lemma eventually_not_isUnder (i : Fin L.numComponents) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, ¬ V.IsUnder i u :=
  (V.eventually_not_isDoublePoint i t).mono fun _ h hu => h hu.isDoublePoint

/-! ### Arc functions -/

variable {V} {M M' : Fin L.numComponents → ℝ → α} {g : Fin D.numCrossings × Fin 4 → α}

lemma IsArcFunction.add_int (hM : V.IsArcFunction M) (i : Fin L.numComponents) (u : ℝ) (k : ℤ) :
    M i (u + k) = M i u := by
  simpa using (hM.periodic i).int_mul k u

lemma IsArcFunction.eq_on_edge (hM : V.IsArcFunction M) (x : Fin D.numCrossings × Bool) {k : ℤ}
    {u w : ℝ} (hu : u ∈ Ioo (V.time x + k) (V.time x + k + V.edgeLength x))
    (hw : w ∈ Ioo (V.time x + k) (V.time x + k + V.edgeLength x)) :
    M (V.comp x) u = M (V.comp x) w := by
  have : PreconnectedSpace (Ioo (V.time x + k) (V.time x + k + V.edgeLength x)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hl : IsLocallyConstant fun r : Ioo (V.time x + k) (V.time x + k + V.edgeLength x) =>
      M (V.comp x) r :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun r =>
      (continuous_subtype_val.tendsto r).eventually
        (hM.eventually_eq _ _ fun h => V.not_isDoublePoint_edge x r.2 h.isDoublePoint)
  exact hl.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨w, hw⟩

/-- An arc function has end values. -/
lemma IsArcFunction.exists_hasEndValues (hM : V.IsArcFunction M) :
    ∃ g, V.HasEndValues M g := by
  classical
  have hex : ∀ c, ∃ a b : α,
      (∀ᶠ u in 𝓝[<] V.time (c, false), M (V.comp (c, false)) u = a) ∧
      ∀ᶠ u in 𝓝[>] V.time (c, false), M (V.comp (c, false)) u = b := by
    intro c
    obtain ⟨y, m, -, hy, hym⟩ := V.exists_edge_before (c, false) 0
    simp only [Int.cast_zero, add_zero] at hym
    have hl := (V.edgeLength_spec (c, false)).1
    have hl' := (V.edgeLength_spec y).1
    refine ⟨M (V.comp y) (V.time y + m + V.edgeLength y / 2),
      M (V.comp (c, false)) (V.time (c, false) + V.edgeLength (c, false) / 2), ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT (show V.time y + m < V.time (c, false) by linarith)] with u hu
      rw [← hy]
      exact hM.eq_on_edge y ⟨hu.1, by linarith [hu.2]⟩ ⟨by linarith, by linarith⟩
    · filter_upwards [Ioo_mem_nhdsGT
        (show V.time (c, false) < V.time (c, false) + V.edgeLength (c, false) by
          linarith)] with u hu
      exact hM.eq_on_edge (c, false) (k := 0) (by simpa using hu)
        (by simp only [Int.cast_zero, add_zero]; exact ⟨by linarith, by linarith⟩)
  choose a b ha hb using hex
  exact ⟨fun x => ![a x.1, M (V.comp (x.1, true)) (V.time (x.1, true)), b x.1,
      M (V.comp (x.1, true)) (V.time (x.1, true))] x.2,
    fun _ => rfl, fun _ => rfl, fun c => ha c, fun c => hb c⟩

lemma HasEndValues.upper (hg : V.HasEndValues M g) (c : Fin D.numCrossings) :
    g (c, 1) = g (c, 3) :=
  (hg.upper_left c).trans (hg.upper_right c).symm

lemma HasEndValues.outSlot_true (hg : V.HasEndValues M g) (c : Fin D.numCrossings) :
    g (c, D.outSlot c true) = M (V.comp (c, true)) (V.time (c, true)) := by
  cases hp : D.isPositive c <;> simp [outSlot, hp, hg.upper_left, hg.upper_right]

lemma HasEndValues.inSlot_true (hg : V.HasEndValues M g) (c : Fin D.numCrossings) :
    g (c, D.inSlot c true) = M (V.comp (c, true)) (V.time (c, true)) := by
  cases hp : D.isPositive c <;> simp [inSlot, hp, hg.upper_left, hg.upper_right]

/-- Just after a visit an arc function takes the value at its outgoing end. -/
lemma HasEndValues.eventually_outSlot (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (x : Fin D.numCrossings × Bool) :
    ∀ᶠ u in 𝓝[>] V.time x, M (V.comp x) u = g (x.1, D.outSlot x.1 x.2) := by
  obtain ⟨c, b⟩ := x
  cases b
  · exact hg.after c
  · rw [hg.outSlot_true c]
    exact nhdsWithin_le_nhds (hM.eventually_eq _ _ (by simpa using V.not_isUnder_upper c 0))

/-- Just before a visit an arc function takes the value at its incoming end. -/
lemma HasEndValues.eventually_inSlot (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (x : Fin D.numCrossings × Bool) :
    ∀ᶠ u in 𝓝[<] V.time x, M (V.comp x) u = g (x.1, D.inSlot x.1 x.2) := by
  obtain ⟨c, b⟩ := x
  cases b
  · exact hg.before c
  · rw [hg.inSlot_true c]
    exact nhdsWithin_le_nhds (hM.eventually_eq _ _ (by simpa using V.not_isUnder_upper c 0))

/-- Along an edge an arc function takes the value at its first end. -/
lemma HasEndValues.eq_of_mem_edge (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (x : Fin D.numCrossings × Bool) {k : ℤ} {u : ℝ}
    (hu : u ∈ Ioo (V.time x + k) (V.time x + k + V.edgeLength x)) :
    M (V.comp x) u = g (x.1, D.outSlot x.1 x.2) := by
  have hl := (V.edgeLength_spec x).1
  obtain ⟨w, hw, hw'⟩ := ((hg.eventually_outSlot hM x).and
    (Ioo_mem_nhdsGT (show V.time x < V.time x + V.edgeLength x by linarith))).exists
  rw [← hw, ← hM.add_int _ w k]
  exact hM.eq_on_edge x hu ⟨by linarith [hw'.1], by linarith [hw'.2]⟩

/-- End values agree at the two ends of each edge. -/
lemma HasEndValues.edge_eq (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (x : Fin D.numCrossings × Fin 4) : g (D.edge x) = g x := by
  have key : ∀ x : Fin D.numCrossings × Bool,
      g (D.edge (x.1, D.outSlot x.1 x.2)) = g (x.1, D.outSlot x.1 x.2) := by
    intro x
    obtain ⟨hl, -, ⟨j, hj⟩, -⟩ := V.edgeLength_spec x
    obtain ⟨w, hw, hw'⟩ := ((hg.eventually_inSlot hM (V.nextVisit x)).and
      (Ioo_mem_nhdsLT (show V.time (V.nextVisit x) - V.edgeLength x < V.time (V.nextVisit x) by
        linarith))).exists
    rw [V.edge_outSlot, ← hw, V.comp_nextVisit, ← hM.add_int _ w j]
    exact hg.eq_of_mem_edge hM x (k := 0)
      (by simp only [Int.cast_zero, add_zero]; exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩)
  rcases D.exists_slot_eq x with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb]
    exact key (x.1, b)
  · rcases D.exists_slot_eq (D.edge x) with ⟨b', hb'⟩ | ⟨b', hb'⟩
    · have := key ((D.edge x).1, b')
      simp only [← hb', D.edge_edge] at this
      exact this.symm
    · have h := D.isOutgoing_edge x
      rw [hb', D.isOutgoing_inSlot, hb, D.isOutgoing_inSlot] at h
      simp at h

/-- An arc function with given end values takes, off the lower visits, the value at the first
end of the edge. -/
lemma HasEndValues.eq_of_onEdge (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    {x : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {u : ℝ} (hx : V.OnEdge x i u)
    (hu : ¬ V.IsUnder i u) : M i u = g (x.1, D.outSlot x.1 x.2) := by
  obtain ⟨rfl, k, hk⟩ := hx
  rcases eq_or_lt_of_le hk.1 with h | h
  · subst h
    obtain ⟨c, b⟩ := x
    cases b
    · exact absurd (V.isUnder_lower c k) hu
    · rw [hM.add_int, hg.outSlot_true]
  · exact hg.eq_of_mem_edge hM x ⟨h, hk.2⟩

/-- Two arc functions with the same end values that agree on the components without crossings
agree off the lower visits. -/
lemma IsArcFunction.eq_of_hasEndValues (hM : V.IsArcFunction M) (hM' : V.IsArcFunction M')
    (hg : V.HasEndValues M g) (hg' : V.HasEndValues M' g)
    (hfree : ∀ i, (∀ x, (V.strand x).1 ≠ i) → ∀ u, M i u = M' i u) {i : Fin L.numComponents}
    {u : ℝ} (hu : ¬ V.IsUnder i u) : M i u = M' i u := by
  by_cases hi : ∃ x, V.comp x = i
  · obtain ⟨x, hx⟩ := V.exists_onEdge hi u
    rw [hg.eq_of_onEdge hM hx hu, hg'.eq_of_onEdge hM' hx hu]
  · exact hfree i (fun x hx => hi ⟨x, hx⟩) u

/-- On a component without crossings an arc function is constant. -/
lemma IsArcFunction.eq_of_free (hM : V.IsArcFunction M) {i : Fin L.numComponents}
    (hi : ∀ x, (V.strand x).1 ≠ i) (u w : ℝ) : M i u = M i w :=
  ((IsLocallyConstant.iff_eventually_eq _).2 fun r =>
    hM.eventually_eq i r fun ⟨_, _, h, _⟩ => hi _ h).apply_eq_of_preconnectedSpace u w

/-- The values at the lower visits are arbitrary. -/
lemma IsArcFunction.congr (hM : V.IsArcFunction M) (hp : ∀ i, Function.Periodic (M' i) 1)
    (h : ∀ i u, ¬ V.IsUnder i u → M' i u = M i u) : V.IsArcFunction M' := by
  refine ⟨hp, fun i t ht => ?_⟩
  have hd : ∀ᶠ u in 𝓝 t, ¬ V.IsUnder i u := by
    filter_upwards [eventually_nhdsWithin_iff.1 (V.eventually_not_isUnder i t)] with u hu
    by_cases hut : u = t
    · exact hut ▸ ht
    · exact hu hut
  filter_upwards [hM.eventually_eq i t ht, hd] with u hu hu'
  rw [h i u hu', h i t ht, hu]

/-- End values do not see the values at the lower visits. -/
lemma HasEndValues.congr (hg : V.HasEndValues M g)
    (h : ∀ i u, ¬ V.IsUnder i u → M' i u = M i u) : V.HasEndValues M' g := by
  have hu : ∀ c, ¬ V.IsUnder (V.comp (c, true)) (V.time (c, true)) := fun c => by
    simpa using V.not_isUnder_upper c 0
  refine ⟨fun c => (hg.upper_left c).trans (h _ _ (hu c)).symm,
    fun c => (hg.upper_right c).trans (h _ _ (hu c)).symm, fun c => ?_, fun c => ?_⟩
  · filter_upwards [hg.before c, (V.eventually_not_isUnder _ _).filter_mono
      (nhdsWithin_mono _ fun u hu => ne_of_lt hu)] with u h₁ h₂
    rw [h _ _ h₂, h₁]
  · filter_upwards [hg.after c, (V.eventually_not_isUnder _ _).filter_mono
      (nhdsWithin_mono _ fun u hu => ne_of_gt hu)] with u h₁ h₂
    rw [h _ _ h₂, h₁]

variable (V)

/-- Every labelling of the edge-ends that agrees along edges and at upper strands, together with
a value for each component without crossings, comes from an arc function. -/
lemma exists_isArcFunction (g : Fin D.numCrossings × Fin 4 → α)
    (hedge : ∀ x, g (D.edge x) = g x) (hupper : ∀ c, g (c, 1) = g (c, 3))
    (t : {i : Fin L.numComponents // ∀ x, (V.strand x).1 ≠ i} → α) :
    ∃ M, V.IsArcFunction M ∧ V.HasEndValues M g ∧ ∀ i u, M i.1 u = t i := by
  classical
  let M : Fin L.numComponents → ℝ → α := fun i u =>
    if h : ∃ x, V.comp x = i then
      g ((V.exists_onEdge h u).choose.1,
        D.outSlot (V.exists_onEdge h u).choose.1 (V.exists_onEdge h u).choose.2)
    else t ⟨i, fun x hx => h ⟨x, hx⟩⟩
  have val : ∀ {x i u}, V.OnEdge x i u → M i u = g (x.1, D.outSlot x.1 x.2) := by
    intro x i u hx
    have h : ∃ y, V.comp y = i := ⟨x, hx.1⟩
    simp only [M, dif_pos h]
    rw [(V.exists_onEdge h u).choose_spec.unique hx]
  have hup : ∀ c, g (c, D.outSlot c true) = g (c, 1) ∧ g (c, D.inSlot c true) = g (c, 1) := by
    intro c
    cases hp : D.isPositive c <;> simp [outSlot, inSlot, hp, hupper]
  have left : ∀ x (k : ℤ), ∃ a, a < V.time x + k ∧
      ∀ u ∈ Ioo a (V.time x + k), M (V.comp x) u = g (x.1, D.inSlot x.1 x.2) := by
    intro x k
    obtain ⟨y, m, rfl, hy, hym⟩ := V.exists_edge_before x k
    refine ⟨V.time y + m, by linarith [(V.edgeLength_spec y).1], fun u hu => ?_⟩
    rw [← V.edge_outSlot, hedge, ← hy]
    exact val ⟨rfl, m, hu.1.le, by linarith [hu.2]⟩
  refine ⟨M, ⟨fun i u => ?_, fun i u hu => ?_⟩,
    ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩, fun i u => ?_⟩
  · by_cases h : ∃ x, V.comp x = i
    · obtain ⟨x, hx⟩ := V.exists_onEdge h u
      rw [val (hx.add_int 1 |> fun h => by simpa using h), val hx]
    · simp only [M, dif_neg h]
  · by_cases h : ∃ x, V.comp x = i
    · obtain ⟨x, rfl, k, hk⟩ := V.exists_onEdge h u
      rcases eq_or_lt_of_le hk.1 with he | hlt
      · subst he
        obtain ⟨c, b⟩ := x
        cases b
        · exact absurd (V.isUnder_lower c k) hu
        obtain ⟨a, ha, hav⟩ := left (c, true) k
        filter_upwards [Ioo_mem_nhds ha hk.2] with w hw
        rw [val (OnEdge.time_add V (c, true) k)]
        rcases lt_or_ge w (V.time (c, true) + k) with hwl | hwr
        · rw [hav w ⟨hw.1, hwl⟩]
          exact (hup c).2.trans (hup c).1.symm
        · exact val ⟨rfl, k, hwr, hw.2⟩
      · filter_upwards [Ioo_mem_nhds hlt hk.2] with w hw
        rw [val ⟨rfl, k, hk⟩, val ⟨rfl, k, hw.1.le, hw.2⟩]
    · exact Eventually.of_forall fun w => by simp only [M, dif_neg h]
  · have := val (OnEdge.time_add V (c, true) 0)
    simp only [Int.cast_zero, add_zero] at this
    rw [this, (hup c).1]
  · have := val (OnEdge.time_add V (c, true) 0)
    simp only [Int.cast_zero, add_zero] at this
    rw [this, (hup c).1, hupper]
  · obtain ⟨a, ha, hav⟩ := left (c, false) 0
    simp only [Int.cast_zero, add_zero] at ha hav
    filter_upwards [Ioo_mem_nhdsLT ha] with u hu using hav u hu
  · filter_upwards [Ioo_mem_nhdsGT (show V.time (c, false) <
      V.time (c, false) + V.edgeLength (c, false) by
        linarith [(V.edgeLength_spec (c, false)).1])] with u hu
    exact val ⟨rfl, 0, by simpa using hu.1.le, by simpa using hu.2⟩
  · simp only [M, dif_neg (fun ⟨x, hx⟩ => i.2 x hx : ¬ ∃ x, V.comp x = i.1)]

end Visits

end Canon.LinkDiagram

end
