/-
Records of a diagram in which a crossing has been turned into a virtual one.
-/
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.VirtualTangle.Virtualization

/-!
# Following strands through a virtualized crossing

When a crossing of a virtual tangle diagram is turned into a virtual one, the arcs that end there
are joined to each other straight through the crossing.

## Main results

* `Published3.VirtualTangleDiagram.isIso_virtualize`: a diagram with one crossing less, whose arcs
  run straight through the missing crossing, is a record of the diagram after crossing
  virtualization.
* `Published3.VirtualTangleDiagram.skeleton_virtualize`: the skeleton stays the same.
-/

namespace Published3.VirtualTangleDiagram

open BarNatan Sum

variable {k : ℕ} (D : VirtualTangleDiagram k) (c : Fin D.numCrossings)

/-- Going straight through the crossing `c` and along the next arc.  Other points are not moved. -/
def passThrough : ArcEnd (Fin D.numCrossings) (fun _ => 4) k →
    ArcEnd (Fin D.numCrossings) (fun _ => 4) k
  | inl q => inl q
  | inr y => if y.1 = c then D.arcs.pair (inr ⟨y.1, y.2 + 2⟩) else inr y

/-- What is put at the crossings when `c` is turned into a virtual one. -/
abbrev virtualizePiece (i : Fin D.numCrossings) : VirtualTangleDiagram 4 :=
  if i = c then virtualCrossing else singleCrossing (D.oddOver i)

variable {D c}

/-- There is no crossing at the place of a crossing that has been turned into a virtual one. -/
theorem ne_of_virtualizePiece {i : Fin D.numCrossings}
    (j : Fin (virtualizePiece D c i).numCrossings) : i ≠ c := fun h => by
  rw [virtualizePiece, if_pos h] at j
  exact j.elim0

/-- The arcs at a virtual crossing. -/
theorem virtualizePiece_pair_self (p : Fin 4) :
    (virtualizePiece D c c).arcs.pair (inl p) = inl (p + 2) := by
  rw [virtualizePiece, if_pos rfl]
  rfl

/-- The arcs at the other crossings. -/
theorem virtualizePiece_pair {i : Fin D.numCrossings}
    (j : Fin (virtualizePiece D c i).numCrossings) (p : Fin 4) :
    (virtualizePiece D c i).arcs.pair (inl p) = inr ⟨j, p⟩ := by
  have h := ne_of_virtualizePiece j
  revert j
  rw [virtualizePiece, if_neg h]
  rintro ⟨j, hj⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  rfl

/-- The over strands at the other crossings. -/
theorem virtualizePiece_oddOver {i : Fin D.numCrossings}
    (j : Fin (virtualizePiece D c i).numCrossings) :
    (virtualizePiece D c i).oddOver j = D.oddOver i := by
  have h := ne_of_virtualizePiece j
  revert j
  rw [virtualizePiece, if_neg h]
  exact fun _ => rfl

/-- The crossings that remain. -/
abbrev VirtualizeCrossing (D : VirtualTangleDiagram k) (c : Fin D.numCrossings) : Type :=
  Σ i, Fin (virtualizePiece D c i).numCrossings

/-- The place in `D` of an end of an arc of the new diagram. -/
def virtualizePlace : ArcEnd (VirtualizeCrossing D c) (fun _ => 4) k →
    ArcEnd (Fin D.numCrossings) (fun _ => 4) k :=
  Sum.map id fun y => ⟨y.1.1, y.2⟩

/-- The arcs of the new diagram run straight through the virtual crossing. -/
theorem virtualize_subst_pair {x x' : ArcEnd (VirtualizeCrossing D c) (fun _ => 4) k} {n : ℕ}
    (h : (D.passThrough c)^[n] (D.arcs.pair (virtualizePlace x)) = virtualizePlace x') :
    (D.arcs.subst fun i => (virtualizePiece D c i).arcs).pair x = x' := by
  set E := fun i => (virtualizePiece D c i).arcs
  set step := throughStep (ArcDiagram.substArc D.arcs E) ArcDiagram.substSeam
  have hs (i : Fin D.numCrossings) (p : Fin 4) :
      step (inl (inr ⟨i, p⟩)) = inr ⟨i, (E i).pair (inl p)⟩ := rfl
  have h1 : ∃ m, step^[m] (ArcDiagram.substArc D.arcs E (ArcDiagram.substIncl x)) =
      inl (D.arcs.pair (virtualizePlace x)) := by
    rcases x with q | ⟨⟨i, j⟩, p⟩
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      change step (inr ⟨i, (E i).pair (inr ⟨j, p⟩)⟩) = _
      rw [← virtualizePiece_pair j p, (E i).pair_pair]
      rfl
  have h2 (n y) : ∃ m, step^[m] (inl y) = inl ((D.passThrough c)^[n] y) := by
    induction n generalizing y with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ : ∃ m, step^[m] (inl y) = inl (D.passThrough c y) := by
        rcases y with q | ⟨i, p⟩
        · exact ⟨0, rfl⟩
        by_cases hi : i = c
        · subst hi
          refine ⟨2, ?_⟩
          rw [Function.iterate_succ_apply, hs, virtualizePiece_pair_self]
          exact congrArg inl (if_pos rfl).symm
        · exact ⟨0, congrArg inl (if_neg hi).symm⟩
      obtain ⟨m', hm'⟩ := ih (D.passThrough c y)
      exact ⟨m' + m, by rw [Function.iterate_add_apply, hm, hm', Function.iterate_succ_apply]⟩
  have h3 : ∃ m, step^[m] (inl (virtualizePlace x')) = ArcDiagram.substIncl x' := by
    rcases x' with q | ⟨⟨i, j⟩, p⟩
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      change step (inl (inr ⟨i, p⟩)) = _
      rw [hs, virtualizePiece_pair j p]
      rfl
  obtain ⟨m₁, h1⟩ := h1
  obtain ⟨m₂, h2⟩ := h2 n (D.arcs.pair (virtualizePlace x))
  obtain ⟨m₃, h3⟩ := h3
  have h4 : step^[m₃ + (m₂ + m₁)] (ArcDiagram.substArc D.arcs E (ArcDiagram.substIncl x)) =
      ArcDiagram.substIncl x' := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, h1, h2, h, h3]
  exact Function.LeftInverse.injective (ArcDiagram.substProj_substIncl x)
    ((ArcDiagram.substIncl_subst_pair _ _ _).trans
      (through_eq_of_iterate (ArcDiagram.substArc_involutive D.arcs E)
        ArcDiagram.substSeam_involutive (ArcDiagram.substSeam_substIncl x) _ h4
        (ArcDiagram.substSeam_substIncl x')))

/-- The ends of arcs of a diagram whose crossings are sent to those of another one by `e`. -/
def mapEnd {n n' : ℕ} (e : Fin n' → Fin n) :
    ArcEnd (Fin n') (fun _ => 4) k → ArcEnd (Fin n) (fun _ => 4) k :=
  Sum.map id fun y => ⟨e y.1, y.2⟩

/-- **Crossing virtualization, on records.**  A diagram `D'` whose crossings are those of `D`
except `c`, and whose arcs run through `D` straight through the crossing `c`, is a record of the
diagram in which `c` has been turned into a virtual crossing. -/
theorem isIso_virtualize {D' : VirtualTangleDiagram k}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (he : Function.Injective e)
    (hr : ∀ i, i ∈ Set.range e ↔ i ≠ c) (hl : D'.arcs.loops = (D.virtualize c).arcs.loops)
    (hp : ∀ x, ∃ n, (D.passThrough c)^[n] (D.arcs.pair (mapEnd e x)) = mapEnd e (D'.arcs.pair x))
    (ho : ∀ i, D'.oddOver i = D.oddOver (e i)) : D'.IsIso (D.virtualize c) := by
  have h1 (i) : (virtualizePiece D c (e i)).numCrossings = 1 := by
    rw [virtualizePiece, if_neg ((hr _).1 ⟨i, rfl⟩)]
    rfl
  let β : Fin D'.numCrossings ≃ VirtualizeCrossing D c :=
    Equiv.ofBijective (fun i => ⟨e i, 0, (h1 i).symm ▸ one_pos⟩)
      ⟨fun i j h => he (congrArg Sigma.fst h), by
        rintro ⟨i, j⟩
        obtain ⟨i, rfl⟩ := (hr i).2 (ne_of_virtualizePiece j)
        have hj := Nat.lt_one_iff.1 (j.2.trans_eq (h1 i))
        exact ⟨i, Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm))⟩⟩
  have h2 (x) : virtualizePlace (ArcDiagram.reindexEndSymm (ks := fun _ => 4) β.symm x) =
      mapEnd (k := k) e x := by
    rcases x with q | ⟨i, p⟩ <;> rfl
  refine isIso_of_arcs_eq_reindex (D.arcs.subst fun i => (virtualizePiece D c i).arcs) β.symm
    finSigmaFinEquiv (ArcDiagram.ext (fun x => ?_) hl) rfl fun i => ?_
  · obtain ⟨n, hn⟩ := hp x
    rw [← h2, ← h2] at hn
    exact ((congrArg (ArcDiagram.reindexEnd (ks := fun _ => 4) β.symm)
      (virtualize_subst_pair hn)).trans (ArcDiagram.reindexEnd_reindexEndSymm _ _)).symm
  · obtain ⟨i, rfl⟩ := β.surjective i
    refine (congrArg (fun i : VirtualizeCrossing D c => (virtualizePiece D c i.1).oddOver i.2)
      (finSigmaFinEquiv.symm_apply_apply (β i))).trans ?_
    rw [Equiv.symm_apply_apply, ho]
    exact virtualizePiece_oddOver (β i).2

/-- The strands run as before when a crossing is turned into a virtual one. -/
theorem skeleton_virtualize : (D.virtualize c).skeleton = D.skeleton := by
  have h (i) : (virtualizePiece D c i).skeleton = crossingSkeleton := by
    unfold virtualizePiece
    split_ifs
    · exact ArcDiagram.eq_of_pair_eq (by decide) (by decide)
    · generalize D.oddOver i = o
      exact ArcDiagram.eq_of_pair_eq (by revert o; decide) (by revert o; decide)
  refine (skeleton_wire _ _).trans ?_
  rw [funext h]
  rfl

end Published3.VirtualTangleDiagram
