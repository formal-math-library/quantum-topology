/-
Passing a cusp of the projection of a family of tangle diagrams by a slab: the double points of
the windows that read a cap or a cup, with or without crossed legs.
-/
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.MorseNodeMarks

/-!
# The slab of a cusp

Near a cusp of the projection of a family of tangle diagrams the small windows round the cusp
read a cap or a cup (`TangleB.turnWord`) or the same with crossed legs (`TangleB.curlWord`). This
file counts the double points of the diagram in such windows.

* `TangleB.IsWordIn.not_double_of_turnWord`: a window that reads a cap or a cup contains no
  double point of the diagram.
* `TangleB.IsWordIn.exists_isCross_of_curlWord`: a window that reads a cap or a cup with crossed
  legs contains exactly one double point, a crossing of the kind `(p, !s, s)`.

The levels of a window that reads a word without marks are regular, with no double point
(`TangleB.IsStrandWord.eq_of_proj_eq`), or carry one node of the word
(`TangleB.IsWordIn.isLevelWord_or_isLayerAt`); when the slab of the node has no passive strands,
all points of the level in the window lie over the node (`TangleB.IsLayerAt.exists_isNode_of_nil`).
-/

open Set Filter CategoryTheory Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- A level of a window that reads a word without marks is regular, or it lies strictly inside
the window and carries one node, read as a slab of the word. -/
theorem IsWordIn.isLevelWord_or_isLayerAt {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' [] w) {z : ℝ}
    (hz : z ∈ Icc a' b') :
    (∃ l, T.IsLevelWord x₀ x₁ z l) ∨ ∃ s ∈ w, (a' < z ∧ z < b') ∧ T.IsLayerAt x₀ x₁ z s := by
  obtain ⟨zs, ws, -, hb, hf, rfl, hreg⟩ := h
  by_cases hzs : z ∈ zs
  · obtain ⟨ws', hws', hi⟩ := exists_of_forall₂_of_mem hf hzs
    obtain ⟨s, hs, rfl⟩ := isItemAt_nil_iff.1 hi
    exact Or.inr ⟨s, List.mem_flatten.2 ⟨[s], hws', List.mem_singleton_self s⟩, hb z hzs, hs⟩
  · exact Or.inl (hreg z hz hzs).1

/-- A regular level of a window has no double point of the diagram in the window. -/
theorem IsStrandWord.eq_of_proj_eq {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hj' : j' ∈ T.jets) (hp : proj j.1 = proj j'.1) (hx : x₀ < j.1.1 ∧ j.1.1 < x₁)
    (hz : j.1.2.2 = z) : j.1 = j'.1 := by
  obtain ⟨js, hmem, hpw, -, -⟩ := h
  have h1 : j.1.1 = j'.1.1 := (congrArg Prod.fst hp : (proj j.1).1 = (proj j'.1).1)
  have h2 : j.1.2.2 = j'.1.2.2 := (congrArg Prod.snd hp : (proj j.1).2 = (proj j'.1).2)
  have hm : j ∈ js := (hmem j).2 ⟨hj, hz, hx⟩
  have hm' : j' ∈ js := (hmem j').2 ⟨hj', h2 ▸ hz, h1 ▸ hx.1, h1 ▸ hx.2⟩
  by_contra hne
  exact fst_ne_of_pairwise_fst_lt hpw hm hm' (fun e => hne (congrArg Prod.fst e)) h1

/-- A level of a window that carries one node and nothing else: all its points in the window
lie over the node. -/
theorem IsLayerAt.exists_isNode_of_nil {T : TangleB a c} {x₀ x₁ z : ℝ} {g : Gen RibbonCat.sig}
    (h : T.IsLayerAt x₀ x₁ z ⟨[], g, []⟩) :
    ∃ x, x₀ < x ∧ x < x₁ ∧ T.IsNode (x, z) g ∧
      ∀ j ∈ T.jets, j.1.2.2 = z → x₀ < j.1.1 → j.1.1 < x₁ → proj j.1 = (x, z) := by
  obtain ⟨-, x, hx₀, hx₁, hn, hL, hR⟩ := h
  refine ⟨x, hx₀, hx₁, hn, fun j hj hjz h0 h1 => ?_⟩
  have hjx : j.1.1 = x := by
    rcases lt_trichotomy j.1.1 x with hlt | heq | hgt
    · exact absurd ⟨hj, hjz, h0, hlt⟩ (hL.not_mem_of_nil j)
    · exact heq
    · exact absurd ⟨hj, hjz, hgt, h1⟩ (hR.not_mem_of_nil j)
  exact Prod.ext hjx hjz

/-- A window that reads a cap or a cup contains no double point of the diagram. -/
theorem IsWordIn.not_double_of_turnWord {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {top s : Bool}
    (h : T.IsWordIn x₀ x₁ a' b' [] (turnWord top s)) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hj' : j' ∈ T.jets) (hp : proj j.1 = proj j'.1)
    (hx : x₀ < j.1.1 ∧ j.1.1 < x₁) (hz : j.1.2.2 ∈ Icc a' b') : j.1 = j'.1 := by
  rcases h.isLevelWord_or_isLayerAt hz with ⟨l, hl⟩ | ⟨s', hs', -, hlay⟩
  · exact hl.2.eq_of_proj_eq hj hj' hp hx rfl
  · obtain ⟨top', rfl⟩ : ∃ top' : Bool, s' = ⟨[], if top' then .cap s else .cup s, []⟩ := by
      unfold turnWord at hs'
      split_ifs at hs'
      · exact ⟨true, List.mem_singleton.1 hs'⟩
      · exact ⟨false, List.mem_singleton.1 hs'⟩
    obtain ⟨x, -, -, hn, hall⟩ := hlay.exists_isNode_of_nil
    have hq : proj j.1 = (x, j.1.2.2) := hall j hj rfl hx.1 hx.2
    have hturn : T.IsTurn (x, j.1.2.2) top' s := by
      cases top'
      · exact hn
      · exact hn
    obtain ⟨κ, t, -, -, -, -, -, -, halone⟩ := hturn
    rw [halone j hj hq, halone j' hj' (hp ▸ hq)]

/-- A window that reads a word of two slabs without marks: two levels carry one node each, and
all other levels are regular. -/
theorem IsWordIn.exists_isLayerAt_pair {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {s₁ s₂ : Slab RibbonCat.sig} (h : T.IsWordIn x₀ x₁ a' b' [] [s₁, s₂]) :
    ∃ z₁ z₂, a' < z₁ ∧ z₁ < z₂ ∧ z₂ < b' ∧ T.IsLayerAt x₀ x₁ z₁ s₁ ∧ T.IsLayerAt x₀ x₁ z₂ s₂ ∧
      ∀ z ∈ Icc a' b', z ≠ z₁ → z ≠ z₂ → ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨zs, ws, hpw, hb, hf, hw, hreg⟩ := h
  cases hf with
  | nil => simp at hw
  | cons h1 hf' =>
    obtain ⟨t₁, ht₁, rfl⟩ := isItemAt_nil_iff.1 h1
    cases hf' with
    | nil => simp at hw
    | cons h2 hf'' =>
      obtain ⟨t₂, ht₂, rfl⟩ := isItemAt_nil_iff.1 h2
      cases hf'' with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
          List.nil_append, List.cons.injEq, and_true] at hw
        obtain ⟨rfl, rfl⟩ := hw
        refine ⟨_, _, (hb _ List.mem_cons_self).1, ?_,
          (hb _ (List.mem_cons_of_mem _ List.mem_cons_self)).2, ht₁, ht₂, fun z hz h1 h2 => ?_⟩
        · exact (List.pairwise_cons.1 hpw).1 _ List.mem_cons_self
        · exact (hreg z hz (by simp [h1, h2])).1
      | cons h3 _ =>
        obtain ⟨t₃, -, rfl⟩ := isItemAt_nil_iff.1 h3
        simp at hw

/-- A window that reads a cap or a cup with crossed legs contains exactly one double
point of the diagram, a crossing of the kind `(p, !s, s)`. -/
theorem IsWordIn.exists_isCross_of_curlWord {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {top p s : Bool} (h : T.IsWordIn x₀ x₁ a' b' [] (curlWord top p s)) :
    ∃ q : ℝ × ℝ, x₀ < q.1 ∧ q.1 < x₁ ∧ a' < q.2 ∧ q.2 < b' ∧ T.IsCross q p (!s) s ∧
      ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = proj j'.1 → x₀ < j.1.1 → j.1.1 < x₁ →
        j.1.2.2 ∈ Icc a' b' → j.1 ≠ j'.1 → proj j.1 = q := by
  -- the level of the crossing and the level of the turning point
  obtain ⟨zc, zt, top', s', hzc, hlc, hlt, hreg⟩ : ∃ (zc zt : ℝ) (top' s' : Bool),
      (a' < zc ∧ zc < b') ∧ T.IsLayerAt x₀ x₁ zc ⟨[], .box (p, !s, s), []⟩ ∧
      T.IsLayerAt x₀ x₁ zt ⟨[], if top' then .cap s' else .cup s', []⟩ ∧
      ∀ z ∈ Icc a' b', z ≠ zc → z ≠ zt → ∃ l, T.IsLevelWord x₀ x₁ z l := by
    unfold curlWord at h
    split_ifs at h
    · obtain ⟨z₁, z₂, h1, h2, h3, h4, h5, h6⟩ := h.exists_isLayerAt_pair
      exact ⟨z₁, z₂, true, !s, ⟨h1, h2.trans h3⟩, h4, h5, h6⟩
    · obtain ⟨z₁, z₂, h1, h2, h3, h4, h5, h6⟩ := h.exists_isLayerAt_pair
      exact ⟨z₂, z₁, false, !s, ⟨h1.trans h2, h3⟩, h5, h4, fun z hz hc ht => h6 z hz ht hc⟩
  obtain ⟨x, hx₀, hx₁, hn, hall⟩ := hlc.exists_isNode_of_nil
  refine ⟨(x, zc), hx₀, hx₁, hzc.1, hzc.2, hn, fun j hj j' hj' hp h0 h1 hz hne => ?_⟩
  by_cases hc : j.1.2.2 = zc
  · exact hall j hj hc h0 h1
  · exfalso
    by_cases ht : j.1.2.2 = zt
    · obtain ⟨x', -, -, hn', hall'⟩ := hlt.exists_isNode_of_nil
      have hq : proj j.1 = (x', zt) := hall' j hj ht h0 h1
      have hturn : T.IsTurn (x', zt) top' s' := by
        cases top'
        · exact hn'
        · exact hn'
      obtain ⟨κ, t, -, -, -, -, -, -, halone⟩ := hturn
      exact hne ((halone j hj hq).trans (halone j' hj' (hp ▸ hq)).symm)
    · obtain ⟨l, hl⟩ := hreg _ hz hc ht
      exact hne (hl.2.eq_of_proj_eq hj hj' hp ⟨h0, h1⟩ rfl)

end TangleB
