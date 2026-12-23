/-
The covering of a gate surface by a tree of sheets over a root piece.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.GateHom

/-!
# Tree coverings of gate surfaces

Let `R` be a set of gates, closed under the pairing, of a gate surface with one sheet. The
covering belonging to the subgroup carried by the gates of `R` has a sheet for each reduced word in
the gates whose first letter is not in `R`, the empty word being the root: the gates in `R` at the
root are loops, all the other gates lead along a tree. A gate surface made of gates of `R` is the
root piece of this covering.

## Main definitions and results

* `StableMappingClass.EarleEells.GateData.tree`: the covering data.
* `StableMappingClass.EarleEells.GateData.treeProj`: the projection, a covering.
* `StableMappingClass.EarleEells.GateData.Hom.toTree`: the root piece.
-/

open Set Function

noncomputable section

namespace StableMappingClass.EarleEells.GateData

variable (D : GateData) (R : Set D.Gate)

/-- Reduced words in the gates, the last entry being the first letter, which avoids `R`. -/
def IsReduced (w : List D.Gate) : Prop :=
  w.IsChain (fun h g => h ≠ D.mate g) ∧ ∀ g, w.getLast? = some g → g ∉ R

open Classical in
/-- The word reached through a gate. -/
def step (w : List D.Gate) (g : D.Gate) : List D.Gate :=
  if w = [] ∧ g ∈ R then [] else if w.head? = some (D.mate g) then w.tail else g :: w

variable {R}

/-- The root is reduced. -/
theorem isReduced_nil : D.IsReduced R [] := ⟨List.isChain_nil, fun g h => by simp at h⟩

/-- Reaching through a loop of the root. -/
theorem step_loop {g : D.Gate} (hg : g ∈ R) : D.step R [] g = [] := if_pos ⟨rfl, hg⟩

/-- Reaching back along the tree. -/
theorem step_back {t : List D.Gate} (g : D.Gate) : D.step R (g :: t) (D.mate g) = t := by
  rw [step, if_neg (by simp), if_pos (by simp [D.mate_mate]), List.tail_cons]

/-- Reaching forth along the tree. -/
theorem step_forth {w : List D.Gate} {g : D.Gate} (hR : w = [] → g ∉ R)
    (hw : w.head? ≠ some (D.mate g)) : D.step R w g = g :: w := by
  rw [step, if_neg fun h => hR h.1 h.2, if_neg hw]

/-- Tails of reduced words are reduced. -/
theorem IsReduced.tail {g : D.Gate} {t : List D.Gate} (hw : D.IsReduced R (g :: t)) :
    D.IsReduced R t := by
  refine ⟨hw.1.tail, fun h hh => hw.2 h ?_⟩
  rw [List.getLast?_cons, hh]
  rfl

/-- Reaching through a gate keeps words reduced. -/
theorem IsReduced.step {w : List D.Gate} (hw : D.IsReduced R w) (g : D.Gate) :
    D.IsReduced R (D.step R w g) := by
  by_cases h1 : w = [] ∧ g ∈ R
  · rw [GateData.step, if_pos h1]
    exact D.isReduced_nil
  rw [GateData.step, if_neg h1]
  by_cases h2 : w.head? = some (D.mate g)
  · rw [if_pos h2]
    cases w with
    | nil => exact hw
    | cons a t => exact IsReduced.tail D hw
  rw [if_neg h2]
  refine ⟨List.isChain_cons.2 ⟨fun y hy e => h2 ?_, hw.1⟩, fun h hh => ?_⟩
  · rw [Option.mem_def.1 hy, e, D.mate_mate]
  · rw [List.getLast?_cons] at hh
    cases hl : w.getLast? with
    | none =>
      rw [hl] at hh
      obtain rfl : g = h := by simpa using hh
      exact fun hg => h1 ⟨List.getLast?_eq_none_iff.1 hl, hg⟩
    | some a =>
      rw [hl] at hh
      exact hw.2 h (by simpa [hl] using hh)

/-- Reaching through the mate undoes reaching through a gate. -/
theorem step_step (hR : ∀ g ∈ R, D.mate g ∈ R) {w : List D.Gate} (hw : D.IsReduced R w)
    (g : D.Gate) : D.step R (D.step R w g) (D.mate g) = w := by
  by_cases h1 : w = [] ∧ g ∈ R
  · obtain ⟨rfl, hg⟩ := h1
    rw [D.step_loop hg, D.step_loop (hR g hg)]
  by_cases h2 : w.head? = some (D.mate g)
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h2
    have hs : D.step R (D.mate g :: t) g = t := by
      have := D.step_back (R := R) (t := t) (D.mate g)
      rwa [D.mate_mate] at this
    rw [hs]
    refine D.step_forth (fun ht => ?_) fun ht => ?_
    · subst ht
      exact hw.2 (D.mate g) rfl
    · rw [D.mate_mate] at ht
      exact (List.isChain_cons.1 hw.1).1 g ht rfl
  · have hs : D.step R w g = g :: w := by rw [step, if_neg h1, if_neg h2]
    rw [hs, D.step_back]

variable (R)

/-- The data of the tree covering. -/
def tree [Subsingleton D.Sheet] (hR : ∀ g ∈ R, D.mate g ∈ R) : GateData where
  Sheet := {w // D.IsReduced R w}
  Gate := {w // D.IsReduced R w} × D.Gate
  sheet q := q.1
  lo q := D.lo q.2
  hi q := D.hi q.2
  mate q := (⟨D.step R q.1.1 q.2, IsReduced.step D q.1.2 q.2⟩, D.mate q.2)
  lo_lt_hi q := D.lo_lt_hi q.2
  mate_mate q := Prod.ext (Subtype.ext (D.step_step hR q.1.2 q.2)) (D.mate_mate q.2)
  mate_ne q h := D.mate_ne q.2 (congrArg Prod.snd h)
  length_mate q := D.length_mate q.2
  disjoint q q' hs hne :=
    D.disjoint q.2 q'.2 (Subsingleton.elim _ _) fun h => hne (Prod.ext hs h)

variable [Subsingleton D.Sheet] (hR : ∀ g ∈ R, D.mate g ∈ R) (j₀ : D.Sheet)

/-- The root sheet. -/
def treeRoot : (D.tree R hR).Sheet := ⟨[], D.isReduced_nil⟩

/-- The projection of the tree covering. -/
def treeProj : Hom (D.tree R hR) D where
  onSheet _ := j₀
  onGate q := q.2
  sheet_onGate _ := Subsingleton.elim _ _
  mate_onGate _ := rfl
  interval_subset _ := subset_rfl
  shift_onGate _ := rfl

/-- The projection is a covering. -/
theorem isCovering_treeProj : (D.treeProj R hR j₀).IsCovering :=
  ⟨fun _ => rfl, fun w g _ => ⟨(w, g), rfl, rfl⟩⟩

instance [Countable D.Gate] : Countable (D.tree R hR).Sheet :=
  inferInstanceAs (Countable {w // D.IsReduced R w})

instance [Countable D.Gate] : Countable (D.tree R hR).Gate :=
  inferInstanceAs (Countable ({w // D.IsReduced R w} × D.Gate))

variable {D R}
variable {D₀ : GateData} (F : Hom D₀ D) (hF : ∀ g, F.onGate g ∈ R)

/-- The root piece. -/
def Hom.toTree : Hom D₀ (D.tree R hR) where
  onSheet _ := D.treeRoot R hR
  onGate g := (D.treeRoot R hR, F.onGate g)
  sheet_onGate _ := rfl
  mate_onGate g := Prod.ext (Subtype.ext (D.step_loop (hF g))) (F.mate_onGate g)
  interval_subset g := F.interval_subset g
  shift_onGate g := F.shift_onGate g

/-- The root piece projects to the given map. -/
theorem Hom.treeProj_toTree (p : D₀.Point) :
    (D.treeProj R hR j₀).toFun ((F.toTree hR hF).toFun p) = F.toFun p := by
  rcases D₀.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩
  · rw [(F.toTree hR hF).toFun_sheetPoint hz, (D.treeProj R hR j₀).toFun_sheetPoint hz,
      F.toFun_sheetPoint hz, Subsingleton.elim (F.onSheet j)]
  · rw [(F.toTree hR hF).toFun_linePoint hx, F.toFun_linePoint hx]
    exact (D.treeProj R hR j₀).toFun_linePoint (F.interval_subset g hx)

/-- The root piece is embedded. -/
theorem Hom.injective_toTree [Subsingleton D₀.Sheet] : Injective (F.toTree hR hF).toFun :=
  (F.toTree hR hF).injective_toFun fun _ _ _ => Subsingleton.elim _ _

end StableMappingClass.EarleEells.GateData
