/-
The connected pieces of a tangle code, and Euler's formula in terms of orbits.
-/
import Canon.Lemmas.Tangle.Raw.Basic
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Connected pieces of a tangle code

A code `D : TangleB.RawPD a b` is planar (`TangleB.RawPD.IsPlanar`) when the diagram drawn on the
sphere, with the outside of the strip contracted to a vertex, satisfies Euler's formula, in which
the connected pieces are counted by a search (`TangleB.RawPD.numPieces`).  This file identifies the
pieces with the orbits of the darts under the arcs and the turns about the vertices, so that
planarity becomes Euler's formula for numbers of orbits.

## Main results

* `TangleB.RawPD.rotPerm_apply_inl`, `TangleB.RawPD.rotPerm_apply_inr`: the turn about a crossing
  and about the region outside the strip.
* `TangleB.RawPD.mem_iterate_reachStep_card_iff`: the search of `TangleB.RawPD.numPieces` finds the
  classes of darts joined by arcs and turns.
* `TangleB.RawPD.numPieces_eq_numOrbits`: the connected pieces are the orbits of the darts under the
  arcs and the turns.
* `TangleB.RawPD.isPlanar_iff_euler`, `TangleB.RawPD.IsPlanar.euler`: planarity as Euler's formula
  for the numbers of orbits.
-/

open Equiv CombinatorialMapB

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-- About a crossing the turn goes from each end to the next one counterclockwise. -/
theorem rotPerm_apply_inl (x : D.Crossing × ZMod 4) :
    D.rotPerm (Sum.inl x) = Sum.inl (x.1, x.2 + 1) := by
  have h : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide
  exact congrArg (fun j => Sum.inl (x.1, j)) (h x.2)

/-- About the region outside the strip the turn goes from each end point to the one before it on
the boundary. -/
theorem rotPerm_apply_inr (p : Fin a ⊕ Fin b) :
    D.rotPerm (Sum.inr p) =
      Sum.inr ((boundaryEquiv a b).symm ((finRotate (a + b)).symm (boundaryEquiv a b p))) :=
  rfl

/-- A dart is reached from itself. -/
theorem mem_iterate_reachStep (n : ℕ) (d : D.Dart) : d ∈ D.reachStep^[n] {d} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _ ih

/-- The darts reached from a dart are joined to it by arcs and turns about the vertices. -/
theorem rel_of_mem_iterate_reachStep (n : ℕ) (d e : D.Dart) (h : e ∈ D.reachStep^[n] {d}) :
    (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) d e := by
  induction n generalizing e with
  | zero =>
    rw [Function.iterate_zero, id, Finset.mem_singleton] at h
    subst h
    exact Setoid.refl' _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    unfold reachStep at h
    simp only [Finset.mem_union, Finset.mem_image] at h
    rcases h with h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ih e h
    · exact Setoid.trans' _ (ih x hx)
        ((le_sup_left : Perm.SameCycle.setoid D.rotPerm ≤ _) ⟨1, rfl⟩)
    · exact Setoid.trans' _ (ih x hx)
        ((le_sup_right : Perm.SameCycle.setoid D.edgePerm ≤ _) ⟨1, rfl⟩)

/-- The connected pieces counted by `numPieces` are at least as many as the orbits of the darts
under the arcs and the turns about the vertices. -/
theorem numOrbits_le_numPieces :
    CombinatorialMapB.numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart)) ≤ D.numPieces := by
  classical
  rw [CombinatorialMapB.numOrbits_pair, Nat.card_eq_fintype_card]
  unfold numPieces
  have hinj : Function.Injective
      (fun q : Quotient (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) =>
        (⟨D.reachStep^[Fintype.card D.Dart] {q.out},
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
          {x // x ∈ Finset.univ.image fun d => D.reachStep^[Fintype.card D.Dart] {d}})) := by
    intro q q' h
    have h' : D.reachStep^[Fintype.card D.Dart] {q.out} =
        D.reachStep^[Fintype.card D.Dart] {q'.out} := congrArg Subtype.val h
    have h1 : q.out ∈ D.reachStep^[Fintype.card D.Dart] {q'.out} :=
      h' ▸ D.mem_iterate_reachStep _ q.out
    have h2 := D.rel_of_mem_iterate_reachStep _ _ _ h1
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound (Setoid.symm' _ h2)
  have h := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_coe] at h

/-- **Euler's formula of a planar code**, for the orbits of the turns about the vertices, of the
arcs, and of both. -/
theorem IsPlanar.euler {D : RawPD a b} (hD : D.IsPlanar) :
    CombinatorialMapB.numOrbits ({D.rotPerm} : Set (Perm D.Dart)) +
        CombinatorialMapB.numOrbits ({D.rotPerm * D.edgePerm} : Set (Perm D.Dart)) =
      CombinatorialMapB.numOrbits ({D.edgePerm} : Set (Perm D.Dart)) +
        2 * CombinatorialMapB.numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart)) := by
  have h1 := CombinatorialMapB.euler_le D.rotPerm D.edgePerm D.edge_edge D.edge_ne
  have h2 := D.numOrbits_le_numPieces
  have h3 : Diagram.numCycles D.rotPerm + Diagram.numCycles (D.rotPerm * D.edgePerm) =
      Diagram.numCycles D.edgePerm + 2 * D.numPieces := hD
  rw [Diagram.numCycles_eq_numOrbits, Diagram.numCycles_eq_numOrbits,
    Diagram.numCycles_eq_numOrbits] at h3
  omega

/-- After as many steps as there are darts, one more step along an arc or about a vertex reaches
no new dart. -/
theorem reachStep_iterate_card_eq (d : D.Dart) :
    D.reachStep (D.reachStep^[Fintype.card D.Dart] {d}) =
      D.reachStep^[Fintype.card D.Dart] {d} := by
  have key : ∀ n : ℕ, n + 1 ≤ (D.reachStep^[n] {d}).card ∨
      D.reachStep^[n + 1] {d} = D.reachStep^[n] {d} := by
    intro n
    induction n with
    | zero => exact Or.inl (by simp)
    | succ n ih =>
      rcases ih with h | h
      · by_cases hs : D.reachStep^[n + 1 + 1] {d} = D.reachStep^[n + 1] {d}
        · exact Or.inr hs
        · refine Or.inl ?_
          have hsub : D.reachStep^[n] {d} ⊂ D.reachStep^[n + 1] {d} := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun he => hs ?_⟩
            · rw [Function.iterate_succ_apply']
              exact Finset.subset_union_left
            · rw [Function.iterate_succ_apply', ← he,
                ← Function.iterate_succ_apply' D.reachStep]
              exact he.symm
          have := Finset.card_lt_card hsub
          omega
      · refine Or.inr ?_
        rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' D.reachStep]
        exact h
  rcases key (Fintype.card D.Dart) with h | h
  · have := Finset.card_le_univ (D.reachStep^[Fintype.card D.Dart] {d})
    omega
  · rw [← Function.iterate_succ_apply' D.reachStep, h]

/-- The darts that the search of `TangleB.RawPD.numPieces` reaches from a dart `d` are the darts
joined to `d` by a chain of arcs and of turns about the vertices. -/
theorem mem_iterate_reachStep_card_iff (d e : D.Dart) :
    e ∈ D.reachStep^[Fintype.card D.Dart] {d} ↔
      (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) d e := by
  refine ⟨D.rel_of_mem_iterate_reachStep _ d e, fun h => ?_⟩
  have hstep : ∀ x, x ∈ D.reachStep^[Fintype.card D.Dart] {d} →
      D.rotPerm x ∈ D.reachStep^[Fintype.card D.Dart] {d} ∧
        D.edgePerm x ∈ D.reachStep^[Fintype.card D.Dart] {d} := by
    intro x hx
    rw [← D.reachStep_iterate_card_eq d]
    unfold reachStep
    exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  have hpow : ∀ g : Perm D.Dart,
      (∀ x, x ∈ D.reachStep^[Fintype.card D.Dart] {d} →
        g x ∈ D.reachStep^[Fintype.card D.Dart] {d}) →
      ∀ x y, g.SameCycle x y → x ∈ D.reachStep^[Fintype.card D.Dart] {d} →
        y ∈ D.reachStep^[Fintype.card D.Dart] {d} := by
    intro g hg x y hxy hx
    obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hg _ (ih ⟨i, rfl⟩)
  have hiff : ∀ x y,
      (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) x y →
      (x ∈ D.reachStep^[Fintype.card D.Dart] {d} ↔
        y ∈ D.reachStep^[Fintype.card D.Dart] {d}) := by
    intro x y hxy
    rw [Setoid.sup_eq_eqvGen] at hxy
    induction hxy with
    | rel x y hr =>
      rcases hr with hr | hr
      · exact ⟨hpow _ (fun z hz => (hstep z hz).1) x y hr,
          hpow _ (fun z hz => (hstep z hz).1) y x hr.symm⟩
      · exact ⟨hpow _ (fun z hz => (hstep z hz).2) x y hr,
          hpow _ (fun z hz => (hstep z hz).2) y x hr.symm⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hiff d e h).1 (D.mem_iterate_reachStep _ d)

/-- Darts joined by arcs and turns about the vertices are in one connected piece: the search of
`TangleB.RawPD.numPieces` finds the same darts from both. -/
theorem iterate_reachStep_card_eq_of_rel {d e : D.Dart}
    (h : (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) d e) :
    D.reachStep^[Fintype.card D.Dart] {d} = D.reachStep^[Fintype.card D.Dart] {e} := by
  ext z
  rw [mem_iterate_reachStep_card_iff, mem_iterate_reachStep_card_iff]
  exact ⟨fun hz => Setoid.trans' _ (Setoid.symm' _ h) hz, fun hz => Setoid.trans' _ h hz⟩

/-- The connected pieces counted by `numPieces` are the orbits of the darts under the arcs and
the turns about the vertices. -/
theorem numPieces_eq_numOrbits :
    D.numPieces = numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart)) := by
  classical
  refine le_antisymm ?_ D.numOrbits_le_numPieces
  rw [numOrbits_pair, Nat.card_eq_fintype_card]
  unfold numPieces
  have hsub : (Finset.univ.image fun d => D.reachStep^[Fintype.card D.Dart] {d}) ⊆
      Finset.univ.image
        fun q : Quotient (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) =>
          D.reachStep^[Fintype.card D.Dart] {q.out} := by
    intro S hS
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hS
    refine Finset.mem_image.2 ⟨Quotient.mk _ d, Finset.mem_univ _, ?_⟩
    exact D.iterate_reachStep_card_eq_of_rel (Quotient.exact (Quotient.out_eq _))
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A tangle code is planar exactly when the numbers of orbits of the turns about the vertices,
of the arcs followed by the turns, of the arcs, and of both satisfy Euler's formula
`V + F = E + 2 C`. -/
theorem isPlanar_iff_euler :
    D.IsPlanar ↔ numOrbits ({D.rotPerm} : Set (Perm D.Dart)) +
        numOrbits ({D.rotPerm * D.edgePerm} : Set (Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Perm D.Dart)) +
        2 * numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart)) := by
  unfold IsPlanar
  rw [Diagram.numCycles_eq_numOrbits, Diagram.numCycles_eq_numOrbits,
    Diagram.numCycles_eq_numOrbits, D.numPieces_eq_numOrbits]

end RawPD

end TangleB
