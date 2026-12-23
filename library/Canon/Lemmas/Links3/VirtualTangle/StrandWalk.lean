/-
Walks along the strands of a link diagram.
-/
import Canon.Published3.Diagram.AbstractLinkKinds
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Walks along strands

The darts of a link diagram are exchanged in pairs in two ways: `e` exchanges the two ends of each
arc, and `s` the opposite darts of each crossing.  The strand through a dart is followed by going
straight on and along the next arc again and again.

## Main results

* `Published3.exists_iterate_of_eqvGen`: on the strand through a dart one meets every arc of its
  component.
* `Published3.AbstractLinkDiagram.isKnotDiagram_of_walk`: a diagram in which one strand passes all
  arcs is a knot diagram.
-/

open Function Equiv

namespace Published3

/-- A strand that is followed forwards passes every arc of its component, in one direction or the
other: the arc between `d` and `e d` is the next one after some number of steps. -/
theorem exists_iterate_of_eqvGen {X : Type*} [Finite X] {e s : X → X} (he : Involutive e)
    (hs : Involutive s) {x d : X} (h : Relation.EqvGen (fun x y => y = e x ∨ y = s x) x d) :
    ∃ i : ℕ, s ((fun y => e (s y))^[i] x) = d ∨ s ((fun y => e (s y))^[i] x) = e d := by
  let g : Perm X := (hs.toPerm s).trans (he.toPerm e)
  have hcon {x y : X} (h : g.SameCycle x y) : g.SameCycle (e x) (e y) := by
    obtain ⟨i, rfl⟩ := h
    refine ⟨-i, ?_⟩
    have h1 : (he.toPerm e) * g * (he.toPerm e)⁻¹ = g⁻¹ := by
      ext z
      simp [g, he.eq_iff]
    rw [zpow_neg, ← inv_zpow, ← h1, conj_zpow]
    simp [he x]
  let S (x : X) : Prop := g.SameCycle x d ∨ g.SameCycle x (e d)
  have h1 {x : X} (h : S x) : S (e x) :=
    h.elim (fun h => Or.inr (hcon h)) fun h => Or.inl (by simpa [he d] using hcon h)
  have h1' (x : X) : S x ↔ S (e x) := ⟨h1, fun h => he x ▸ h1 h⟩
  have h2 (x : X) : S x ↔ S (s x) := by
    have h3 : g.SameCycle x (e (s x)) := ⟨1, by simp [g]⟩
    rw [h1' (s x)]
    exact or_congr ⟨h3.symm.trans, h3.trans⟩ ⟨h3.symm.trans, h3.trans⟩
  have key {x y : X} (h : Relation.EqvGen (fun x y => y = e x ∨ y = s x) x y) : S x ↔ S y := by
    induction h with
    | rel x y h => rcases h with rfl | rfl; exacts [h1' x, h2 x]
    | refl x => rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'
  have hend {z : X} (h : g.SameCycle x z) : ∃ i : ℕ, s ((fun y => e (s y))^[i] x) = e z := by
    obtain ⟨n, hn, -, h⟩ := h.exists_pow_eq''
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨n, ?_⟩
    rw [← h, Equiv.Perm.coe_pow, iterate_succ_apply']
    exact (he _).symm
  rcases (key h).2 (Or.inl (.refl _ _)) with h | h
  · exact (hend h).imp fun _ => Or.inr
  · exact (hend h).imp fun _ hi => Or.inl (hi.trans (he d))

/-- A diagram without crossing-free circles in which the strand through the dart `d` passes all arcs
is a knot diagram. -/
theorem AbstractLinkDiagram.isKnotDiagram_of_walk (A : AbstractLinkDiagram) (hl : A.loops = 0)
    (d : Fin A.numCrossings × ZMod 4)
    (h : ∀ x, ∃ i : Fin (4 * A.numCrossings), (fun y => A.edge (y.1, y.2 + 2))^[i] d = x ∨
      A.edge ((fun y => A.edge (y.1, y.2 + 2))^[i] d) = x) : A.IsKnotDiagram := by
  have h1 (i : ℕ) : Relation.EqvGen (fun x y => y = A.edge x ∨ y = (x.1, x.2 + 2)) d
      ((fun y => A.edge (y.1, y.2 + 2))^[i] d) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.trans _ _ _ (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl)))
  have h2 (x) : Relation.EqvGen (fun x y => y = A.edge x ∨ y = (x.1, x.2 + 2)) d x := by
    obtain ⟨i, rfl | rfl⟩ := h x
    · exact h1 i
    · exact (h1 i).trans _ _ _ (.rel _ _ (Or.inl rfl))
  refine Or.inr ⟨fun h0 => (Fin.cast h0 d.1).elim0, hl, fun x y => (h2 x).symm.trans _ _ _ (h2 y)⟩

end Published3
