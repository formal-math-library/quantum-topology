/-
Segment words with a branch at a circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOfTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOrder
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeGraft

/-!
# Segment words of grafted trees

When one circle of a segment word is replaced by an arc, the word of a branch and the arc back,
the segments follow each other as the darts of the tree with the branch grafted at the leaf of
that circle.

## Main results

* `TreeShape.IsSegmentWord.leaves_eq`: the leaves are at the circles.
* `TreeShape.IsSegmentWord.graft`: **the grafted word.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

namespace TreeShape

variable {X X' : Type t} {back : X → X} {T : TreeShape} {w as cs : List X} {ι : Type t}
  {s : ι → ι} {hd : X → ι}

/-- The leaves of a tree read from the first elements of the segments are at the circles. -/
theorem IsSegmentWord.leaves_eq (h : IsSegmentWord back T w as cs) (i : ι)
    (hi : List.iterate s i (T.len 0) = w.map hd) : T.leaves s i = cs.map hd := by
  induction h generalizing i with
  | nil => rfl
  | @leaf r _ _ _ _ _ ih =>
    obtain ⟨rfl, hi⟩ := List.cons.inj hi
    exact congrArg (List.cons _) (ih _ hi)
  | @spike a r w w' as as' cs cs' A ha _ ih ih' =>
    simp only [len, List.map_cons, List.map_append] at hi
    rw [List.iterate, a.len_eq_add, List.iterate_add] at hi
    obtain ⟨rfl, hi⟩ := List.cons.inj hi
    obtain ⟨hia, hi⟩ := List.append_inj hi (by simp [ha.length])
    have e : a.last s (s (hd A)) = s^[a.len 0] (s (hd A)) := (a.iterate_len s 0 _).symm
    rw [← e, List.iterate] at hi
    simp [leaves, ih _ hia, ih' _ (List.cons.inj hi).2]

variable [DecidableEq X] [DecidableEq ι] {back' : X' → X'} {TP : TreeShape}
  {w₁ as₁ cs₁ : List X'}

/-- **The segment word of a grafted tree.** -/
theorem IsSegmentWord.graft (h : IsSegmentWord back T w as cs) (g : X → X')
    (hg : ∀ A ∈ as, g (back A) = back' (g A)) (h₁ : IsSegmentWord back' TP w₁ as₁ cs₁) {c : X}
    (A : X') (i : ι) (hi : List.iterate s i (T.len 0) = w.map hd)
    (hc : ∀ x ∈ cs, hd x = hd c → x = c) (hne : ∀ x ∈ as, x ≠ c ∧ back x ≠ c) :
    ∃ as', IsSegmentWord back' (T.graft s (hd c) TP i)
        (w.flatMap fun x => if x = c then A :: (w₁ ++ [back' A]) else [g x]) as'
        (cs.flatMap fun x => if x = c then cs₁ else [g x]) ∧
      as'.Perm (as.map g ++ (cs.filter fun x => x = c).flatMap fun _ => A :: as₁) := by
  induction h generalizing i with
  | nil => exact ⟨[], .nil, by simp⟩
  | @leaf r w as cs x hr ih =>
    obtain ⟨rfl, hi⟩ := List.cons.inj hi
    obtain ⟨as', hw', hp⟩ := ih hg _ hi (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hne
    by_cases hx : x = c
    · subst hx
      refine ⟨A :: (as₁ ++ as'), ?_, ?_⟩
      · simp only [TreeShape.graft, List.flatMap_cons, if_true, List.cons_append, List.append_assoc,
          List.nil_append]
        exact .spike h₁ hw'
      · simp only [List.filter_cons, decide_true, if_true, List.flatMap_cons]
        refine (List.Perm.cons _ (List.Perm.append_left _ hp)).trans ?_
        classical
        refine List.perm_iff_count.2 fun y => ?_
        simp only [List.count_cons, List.count_append]
        omega
    · have hx' : hd x ≠ hd c := fun e => hx (hc x List.mem_cons_self e)
      refine ⟨as', ?_, ?_⟩
      · simp only [TreeShape.graft, if_neg hx', List.flatMap_cons, if_neg hx, List.cons_append,
          List.nil_append]
        exact .leaf hw'
      · simpa [List.filter_cons, hx] using hp
  | @spike a r w w' as as' cs cs' B ha _ ih ih' =>
    simp only [len, List.map_cons, List.map_append] at hi
    rw [List.iterate, a.len_eq_add, List.iterate_add] at hi
    obtain ⟨rfl, hi⟩ := List.cons.inj hi
    obtain ⟨hia, hi⟩ := List.append_inj hi (by simp [ha.length])
    have e : a.last s (s (hd B)) = s^[a.len 0] (s (hd B)) := (a.iterate_len s 0 _).symm
    rw [← e, List.iterate] at hi
    obtain ⟨hB, hB'⟩ := hne B List.mem_cons_self
    obtain ⟨u, hu, hpu⟩ := ih
      (fun y hy => hg y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))) _ hia
      (fun y hy => hc y (List.mem_append_left _ hy))
      fun y hy => hne y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    obtain ⟨u', hu', hpu'⟩ := ih'
      (fun y hy => hg y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))) _
      (List.cons.inj hi).2 (fun y hy => hc y (List.mem_append_right _ hy))
      fun y hy => hne y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
    refine ⟨g B :: (u ++ u'), ?_, ?_⟩
    · simp only [TreeShape.graft, List.flatMap_cons, List.flatMap_append, if_neg hB, if_neg hB',
        hg B List.mem_cons_self, List.cons_append, List.nil_append]
      exact .spike hu hu'
    · classical
      refine List.perm_iff_count.2 fun y => ?_
      have h1 := List.perm_iff_count.1 hpu y
      have h2 := List.perm_iff_count.1 hpu' y
      simp only [List.map_cons, List.map_append, List.filter_append, List.flatMap_append,
        List.count_cons, List.count_append] at h1 h2 ⊢
      omega

end TreeShape

namespace IsSubdividedRim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

/-- The segments occur once. -/
theorem nodup_segs : segs.Nodup := by
  have hn : segs.flatten.Nodup := (h.segWord.perm.flatten).nodup_iff.2 h.nodup
  refine (List.nodup_flatten.1 hn).2.imp_of_mem fun {A B} hA _ hd e => ?_
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h.ne_nil A hA)
  exact hd List.mem_cons_self (e ▸ List.mem_cons_self)

/-- **A shape of the rim with the paths in any order is read from the first sides.** -/
theorem iterate_eq [Finite Rm] {Ps : List (List Rm)} (hPs : Ps.Perm (rimPaths S arcs cs))
    {σ p : Rm → Rm} {d : Rm → κ} {sgn : Rm → Bool}
    (hS : IsTreePathShape { S with sign := sgn } pair
      (Ps.map fun A => A.tail.reverse).flatten b₀ T σ p d) :
    List.iterate σ b₀ (T.len 0) = segs.map fun A => A.headD b₀ := by
  classical
  rw [← hS.word]
  show List.filter _ (List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀)) = _
  rw [h.word, ← h.filter_kept]
  refine List.filter_congr fun b _ => decide_eq_decide.2 ?_
  simp only [IsKeptSide, ((hPs.map fun A : List Rm => A.tail.reverse).flatten).mem_iff]
  rfl

end IsSubdividedRim

end ShortProofs.TuraevViroExtended
