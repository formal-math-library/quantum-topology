import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Basic
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The traversal of a knot code

From any slot of a knot code with `n` crossings the knot enters crossings at `2 * n` slots before it
returns; these are different, and the opposite ones are those by which it leaves.

## Main results

* `Canon.UnorientedDiagram.IsKnotDiagram.visit_two_mul`,
  `Canon.UnorientedDiagram.IsKnotDiagram.visit_inj`,
  `Canon.UnorientedDiagram.IsKnotDiagram.exists_visit`.
-/

namespace Canon.UnorientedDiagram

open Layout Function

variable {D : UnorientedDiagram}

/-- The crossing entered next. -/
theorem visit_succ (x : Fin D.numCrossings × Fin 4) (i : ℕ) :
    visit x (i + 1) = D.edge (D.opposite (visit x i)) := by
  rw [visit, iterate_succ_apply']
  rfl

/-- Visits compose. -/
theorem visit_add (x : Fin D.numCrossings × Fin 4) (i j : ℕ) :
    visit x (i + j) = visit (visit x j) i := by
  rw [visit, iterate_add_apply]
  rfl

/-- A knot code with crossings is one closed walk without free circles. -/
theorem IsKnotDiagram.connected (hk : D.IsKnotDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.numFreeCircles = 0 ∧ ∀ y z, generatedSetoid D.edge D.opposite y z := by
  have hk : numClassesUnder D.edge D.opposite + D.numFreeCircles = 1 := hk
  rw [numClassesUnder_eq_card_quotient D.edge.injective D.opposite_involutive.injective] at hk
  have : Nonempty (Quotient (generatedSetoid D.edge D.opposite)) := ⟨Quotient.mk _ x⟩
  have hpos : 0 < Nat.card (Quotient (generatedSetoid D.edge D.opposite)) := Nat.card_pos
  refine ⟨by omega, fun y z => ?_⟩
  have := (Nat.card_eq_one_iff_unique.1
    (show Nat.card (Quotient (generatedSetoid D.edge D.opposite)) = 1 by omega)).1
  exact Quotient.exact (Subsingleton.elim (Quotient.mk _ y) (Quotient.mk _ z))

/-- The walk never runs back along itself. -/
theorem opposite_visit_ne (x : Fin D.numCrossings × Fin 4) (i j : ℕ) :
    D.opposite (visit x i) ≠ visit x j := by
  intro h
  set f := fun y => D.edge (D.opposite y)
  have hf : Injective f := D.edge.injective.comp D.opposite_involutive.injective
  -- one step backwards from the opposite of a visit is the opposite of the next visit
  have back : ∀ y, f (D.opposite (f y)) = D.opposite y := fun y => by
    simp [f, D.opposite_involutive _, D.edge_edge]
  set s := Equiv.Perm (Fin D.numCrossings × Fin 4)
  set F : s := D.edge * ⟨D.opposite, D.opposite, D.opposite_involutive, D.opposite_involutive⟩
  have hF : ∀ y, F y = f y := fun y => rfl
  have hiter : ∀ (k : ℕ) y, (F ^ k) y = f^[k] y := fun k y => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  -- an index with the opposite of the visit again a visit, further on by a chosen amount
  obtain ⟨N, hN, hper⟩ : ∃ N, 0 < N ∧ ∀ y, f^[N] y = y :=
    ⟨orderOf F, orderOf_pos F, fun y => by rw [← hiter, pow_orderOf_eq_one]; rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, D.opposite (f^[i] x) = f^[i + m] x := by
    refine ⟨j + i * N - i, ?_⟩
    have hle : i ≤ j + i * N := (Nat.le_mul_of_pos_right i hN).trans (Nat.le_add_left _ _)
    rw [show i + (j + i * N - i) = j + i * N by omega, iterate_add_apply]
    have : ∀ k, f^[k * N] x = x := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, iterate_add_apply, hper, ih]
    rw [this i]
    exact h
  clear h
  induction m using Nat.strong_induction_on generalizing i with | _ m ih => ?_
  rcases m with _ | _ | m
  · exact absurd (congrArg Prod.snd hm) (by simp only [opposite, add_zero]; omega)
  · rw [iterate_succ_apply'] at hm
    exact D.edge_ne (D.opposite (f^[i] x)) hm.symm
  · refine ih m (by omega) (i + 1) (hf ?_)
    rw [iterate_succ_apply', back, hm, ← iterate_succ_apply' (f := f)]
    congr 2
    omega

/-- A visit of a knot code: every slot is entered or left. -/
theorem IsKnotDiagram.exists_visit' (hk : D.IsKnotDiagram) (x y : Fin D.numCrossings × Fin 4) :
    ∃ i, visit x i = y ∨ D.opposite (visit x i) = y := by
  classical
  obtain ⟨-, hall⟩ := hk.connected x
  set U : Set (Fin D.numCrossings × Fin 4) :=
    {z | ∃ i, visit x i = z ∨ D.opposite (visit x i) = z}
  have hopp : ∀ z ∈ U, D.opposite z ∈ U := by
    rintro z ⟨i, rfl | rfl⟩
    · exact ⟨i, .inr rfl⟩
    · exact ⟨i, .inl (D.opposite_involutive _).symm⟩
  have hper : ∀ z, ∃ N, 0 < N ∧ visit z N = z := fun z => by
    have hinj : Injective fun y => D.edge (D.opposite y) :=
      D.edge.injective.comp D.opposite_involutive.injective
    exact ⟨_, IsPeriodicPt.minimalPeriod_pos (n := orderOf (Equiv.ofBijective _
      (Finite.injective_iff_bijective.1 hinj))) (orderOf_pos _) (show IsPeriodicPt _ _ z by
        show (fun y => D.edge (D.opposite y))^[_] z = z
        have := congrArg (fun p : Equiv.Perm _ => p z)
          (pow_orderOf_eq_one (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)))
        rwa [← Equiv.Perm.iterate_eq_pow] at this), iterate_minimalPeriod⟩
  have hedge : ∀ z ∈ U, D.edge z ∈ U := by
    rintro z ⟨i, rfl | rfl⟩
    · obtain ⟨N, hN, hzN⟩ := hper (visit x i)
      refine ⟨N - 1 + i, .inr (D.edge.injective ?_)⟩
      rw [D.edge_edge, ← visit_succ, show N - 1 + i + 1 = N + i by omega, visit_add, hzN]
    · exact ⟨i + 1, .inl (visit_succ x i)⟩
  have key : ∀ a b, generatedSetoid D.edge D.opposite a b → (a ∈ U ↔ b ∈ U) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact ⟨hedge a, fun h => by simpa [D.edge_edge] using hedge _ h⟩
      · exact ⟨hopp a, fun h => by simpa [D.opposite_involutive _] using hopp _ h⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x y (hall x y)).1 ⟨0, .inl rfl⟩

/-- The walk closes after twice the number of crossings. -/
theorem IsKnotDiagram.minimalPeriod_visit (hk : D.IsKnotDiagram)
    (x : Fin D.numCrossings × Fin 4) :
    minimalPeriod (fun y => D.edge (D.opposite y)) x = 2 * D.numCrossings := by
  classical
  set f := fun y => D.edge (D.opposite y)
  set N := minimalPeriod f x
  have hinj : Injective f := D.edge.injective.comp D.opposite_involutive.injective
  set O : Finset (Fin D.numCrossings × Fin 4) := (Finset.range N).image fun i => f^[i] x
  have hN : 0 < N := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  have hO : O.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have hdisj : Disjoint O (O.image D.opposite) := by
    rw [Finset.disjoint_left]
    simp only [O, Finset.mem_image, Finset.mem_range]
    rintro _ ⟨j, -, rfl⟩ ⟨_, ⟨i, -, rfl⟩, h⟩
    exact opposite_visit_ne x i j h
  have hall : O ∪ O.image D.opposite = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun y => ?_
    obtain ⟨i, hi⟩ := hk.exists_visit' x y
    have hmem : visit x i ∈ O := Finset.mem_image.2
      ⟨i % N, Finset.mem_range.2 (Nat.mod_lt _ hN), iterate_mod_minimalPeriod_eq⟩
    rcases hi with rfl | rfl
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)
  have := congrArg Finset.card hall
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ D.opposite_involutive.injective,
    hO, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- After twice the number of crossings the walk is back. -/
theorem IsKnotDiagram.visit_two_mul (hk : D.IsKnotDiagram) (x : Fin D.numCrossings × Fin 4) :
    visit x (2 * D.numCrossings) = x := by
  rw [← hk.minimalPeriod_visit x]
  exact iterate_minimalPeriod

/-- Before that the entrances are different. -/
theorem IsKnotDiagram.visit_inj (hk : D.IsKnotDiagram) {x : Fin D.numCrossings × Fin 4}
    {i j : ℕ} (hi : i < 2 * D.numCrossings) (hj : j < 2 * D.numCrossings)
    (h : visit x i = visit x j) : i = j :=
  iterate_injOn_Iio_minimalPeriod (f := fun y => D.edge (D.opposite y)) (x := x)
    (by simpa [hk.minimalPeriod_visit x] using hi) (by simpa [hk.minimalPeriod_visit x] using hj) h

/-- Every slot is entered or left, once. -/
theorem IsKnotDiagram.exists_visit (hk : D.IsKnotDiagram) (x y : Fin D.numCrossings × Fin 4) :
    ∃ i < 2 * D.numCrossings, visit x i = y ∨ D.opposite (visit x i) = y := by
  obtain ⟨i, hi⟩ := hk.exists_visit' x y
  have hn : 0 < 2 * D.numCrossings := by have := x.1.isLt; omega
  refine ⟨i % (2 * D.numCrossings), Nat.mod_lt _ hn, ?_⟩
  rwa [show visit x (i % (2 * D.numCrossings)) = visit x i by
    rw [← hk.minimalPeriod_visit x]
    exact iterate_mod_minimalPeriod_eq]

end Canon.UnorientedDiagram
