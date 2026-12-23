import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.PartialStates

/-!
# Partial states on the two sides of a third move

When a strand moves across the crossing of two others, the passages along each side of the triangle
are exchanged. The triangle is replaced by one on the other side of the strands, and partial states
of the two diagrams that agree away from the triangle are compared at its corners.

## Main results

* `IsFace.Flips.isFace`: the triangle after the move.
* `IsFace.Flips.loopNumbers_eq`: two partial states with equal loops.
-/

open Diagram Equiv Virtual.Arrow

namespace SharedLemmas.ArrowPolynomial

variable {D D' : PD} {a : Fin 3 → D.Dart}

/-- The permutation `π` exchanges the passages along the sides of the triangle `a`. -/
def IsFace.Flips (h : IsFace a) (π : Perm D.Dart) : Prop :=
  (∀ z, π (h.ends z) = h.ends (triangleFlip z)) ∧ ∀ d, d ∉ Set.range h.ends → π d = d

/-- The exchange of passages that a third move makes. -/
theorem IsFace.flips_trianglePerm (h : IsFace a) :
    h.Flips (D.trianglePerm (a 0) (a 1) (a 2)) := by
  have h0 : ∀ i, h.ends (i, 0) = a i := fun i => Prod.ext rfl (add_zero _)
  have h3 : ∀ i, h.ends (i, 3) = D.opp (D.rot (a i)) := fun i =>
    Prod.ext rfl ((congrArg _ (show (3 : ZMod 4) = 1 + 2 by decide)).trans (add_assoc _ _ _).symm)
  have hπ : D.trianglePerm (a 0) (a 1) (a 2) =
      swap (h.ends (0, 1)) (h.ends (1, 2)) * swap (h.ends (0, 3)) (h.ends (1, 0)) *
        swap (h.ends (1, 1)) (h.ends (2, 2)) * swap (h.ends (1, 3)) (h.ends (2, 0)) *
        swap (h.ends (2, 1)) (h.ends (0, 2)) * swap (h.ends (2, 3)) (h.ends (0, 0)) := by
    rw [h0, h0, h0, h3, h3, h3]
    rfl
  have key : ∀ z : Fin 3 × ZMod 4, swap (0, 1) (1, 2) (swap (0, 3) (1, 0) (swap (1, 1) (2, 2)
      (swap (1, 3) (2, 0) (swap (2, 1) (0, 2) (swap (2, 3) (0, 0) z))))) = triangleFlip z := by
    decide
  refine ⟨fun z => ?_, fun d hd => ?_⟩
  · simp only [hπ, Perm.mul_apply, ← h.ends.injective.map_swap, key]
  · have hne : ∀ z, d ≠ h.ends z := fun z e => hd ⟨z, e.symm⟩
    simp only [hπ, Perm.mul_apply, swap_apply_of_ne_of_ne (hne _) (hne _)]

/-- The corners of a triangle, counted from another corner. -/
theorem IsFace.rotate (h : IsFace a) (k : Fin 3) : IsFace fun i => a (i + k) where
  injective i j e := add_right_cancel (h.injective e)
  edge_rot i := by rw [h.edge_rot, add_right_comm]

/-- The exchange of passages does not depend on the first corner. -/
theorem IsFace.Flips.rotate {h : IsFace a} {π : Perm D.Dart} (hπ : h.Flips π) (k : Fin 3) :
    (h.rotate k).Flips π := by
  have hflip : ∀ (k : Fin 3) (z : Fin 3 × ZMod 4), triangleFlip (z.1 + k, z.2) =
      ((triangleFlip z).1 + k, (triangleFlip z).2) := by decide
  refine ⟨fun z => ?_, fun d hd => hπ.2 d fun ⟨z, hz⟩ => hd ⟨(z.1 - k, z.2), ?_⟩⟩
  · exact (hπ.1 (z.1 + k, z.2)).trans (congrArg _ (hflip k z))
  · rw [← hz, IsFace.ends_apply, IsFace.ends_apply, sub_add_cancel]

section Flip

variable {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {h : IsFace a} {π : Perm D.Dart}

/-- After a third move there is a triangle on the other side of the strands. -/
theorem IsFace.Flips.isFace (hπ : h.Flips π)
    (hedge : ∀ d, D'.edge (relabel e r d) = relabel e r (π (D.edge (π.symm d)))) :
    IsFace fun i => relabel e r (D.opp (a i)) where
  injective i j he := h.injective (e.injective he)
  edge_rot i := by
    have h₁ : D'.rot (relabel e r (D.opp (a i))) = relabel e r (π (a (i + 1))) := by
      have h₂ : a (i + 1) = h.ends (i + 1, 0) := Prod.ext rfl (add_zero _).symm
      have h₃ : triangleFlip (i + 1, 0) = (i, 3) := Prod.ext (add_sub_cancel_right i 1) rfl
      rw [h₂, hπ.1, h₃]
      refine Prod.ext rfl ?_
      show (a i).2 + 2 + r (a i).1 + 1 = (a i).2 + 3 + r (a i).1
      rw [add_right_comm, add_assoc (a i).2]
      rfl
    have h₄ : D.edge (a (i + 1)) = D.rot (a i) := by rw [← h.edge_rot i, D.edge_edge]
    rw [h₁, hedge, π.symm_apply_apply, h₄]
    exact congrArg _ (hπ.1 (i, 1))

/-- A partial state and one on the other side of a third move that agree away from the triangle. -/
theorem IsFace.Flips.loopNumbers_eq (hπ : h.Flips π) {o : D.Orientation} {o' : D'.Orientation}
    {t : D.Crossing → Option Bool} {t' : D'.Crossing → Option Bool} (hloops : D.loops = D'.loops)
    (hedge : ∀ d, D'.edge (relabel e r d) = relabel e r (π (D.edge (π.symm d))))
    (hover : ∀ x i, t' (e x) ≠ none → D'.isOver (e x, i + r x) = D.isOver (x, i))
    (hout : ∀ x i, o'.out (e x, i + r x) = o.out (x, i))
    (ht : ∀ x, (∀ i, (a i).1 ≠ x) → t x = t' (e x))
    (hm : FaceRel 0
      (faceData (fun i => o.out (a i)) fun i => (t (a i).1).map (D.isOver (a i) == ·))
      (flippedData (fun i => o.out (a i)) fun i => (t' (e (a i).1)).map (D.isOver (a i) == ·))) :
    loopNumbers o t = loopNumbers o' t' := by
  let ι : D.Dart ≃ D'.Dart := Equiv.prodShear e fun x => Equiv.addRight (r x)
  let s : D.Crossing → Option Bool := fun x => t' (e x)
  have hι := splice_relabel (o := o) (o' := o') (t := s) (t' := t') (fun _ => rfl) hover hout
  let δ : Perm D.Dart := π.trans ((splice s).trans π.symm)
  have hπ' : ∀ z, π.symm (h.ends z) = h.ends (triangleFlip z) := fun z => by
    rw [Equiv.symm_apply_eq, hπ.1]
    exact congrArg _ ((by decide : ∀ z, z = triangleFlip (triangleFlip z)) z)
  have hδ : Function.Involutive δ := fun z => by simp [δ, splice_involutive s _]
  have hδ' : ∀ z, δ z ≠ z := fun z hz => splice_ne s (π z) ((Equiv.symm_apply_eq _).1 hz)
  let w : D.Dart → ℤ := smoothWeight D o (splice s)
  have hloc : ∀ z, δ (h.ends z) = h.ends ((flippedData (fun i => o.out (a i)) fun i =>
      (s (a i).1).map (D.isOver (a i) == ·)).1 z) ∧ w (π (h.ends z)) =
      (flippedData (fun i => o.out (a i)) fun i => (s (a i).1).map (D.isOver (a i) == ·)).2 z :=
    fun z => by
      show π.symm (splice s (π (h.ends z))) = _ ∧ smoothWeight D o (splice s) _ = _
      rw [hπ.1, (h.splice_ends o s _).1, hπ', (h.splice_ends o s _).2]
      exact ⟨rfl, rfl⟩
  have hfar : ∀ d, d ∉ Set.range h.ends →
      splice t d = δ d ∧ smoothWeight D o (splice t) d = w (π d) := by
    intro d hd
    have h1 : t d.1 = s d.1 := ht d.1 fun i hi =>
      hd ⟨(i, d.2 - (a i).2), Prod.ext hi (add_sub_cancel _ _)⟩
    have h2 : splice t d = splice s d := by
      show (t d.1).elim _ _ = (s d.1).elim _ _
      rw [h1]
    have h3 : splice s d ∉ Set.range h.ends := fun ⟨z, hz⟩ => hd
      ⟨_, (h.splice_ends o s z).1.symm.trans (by rw [hz, splice_involutive s d])⟩
    refine ⟨?_, by simp only [w, hπ.2 d hd, smoothWeight, h2]⟩
    show _ = π.symm (splice s (π d))
    rw [h2, hπ.2 d hd, eq_comm, Equiv.symm_apply_eq, hπ.2 _ h3]
  have key := loopSums_eq_add_replicate (α := D.edgePerm) (w' := fun z => w (π z))
    D.edge_edge D.edge_ne h.edge_ends (splice_involutive t) (splice_ne t) hδ hδ' (h.splice_ends o t)
    hloc hfar hm
  have hsum : loopSums D'.edgePerm (splice t') (smoothWeight D' o' (splice t')) =
      loopSums D.edgePerm δ fun z => w (π z) := by
    refine (loopSums_of_equiv (π.trans ι) (fun d => ?_) fun d => ?_).trans
      (congrArg _ (funext fun d => (hι (π d)).2))
    · refine (hedge (π d)).trans ?_
      rw [π.symm_apply_apply]
      rfl
    · refine (hι (π d)).1.trans ?_
      show ι (splice s (π d)) = ι (π (π.symm _))
      rw [π.apply_symm_apply]
  rw [loopNumbers, loopNumbers, hsum, key, hloops, mul_zero, Multiset.replicate_zero, add_zero]

end Flip

end SharedLemmas.ArrowPolynomial
