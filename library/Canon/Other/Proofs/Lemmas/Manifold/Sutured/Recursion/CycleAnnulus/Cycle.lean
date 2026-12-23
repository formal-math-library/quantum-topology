import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.BandCycle

/-!
# The crossings of a cycle of bands

The bands of a cycle are disjoint. Their crossings are distinct points of the filled sutures, and
on each suture of the cycle there are two, one of each band that meets there.

## Main results

* `Canon.Sutured.IsBandCycle.ncard_crossings`
* `Canon.Sutured.IsBandCycle.component_inter_crossings`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsBandCycle

variable {O : Set SphereThree} {P : Piece SphereThree} {F : Frame O P}
  {ψ : Set SphereThree → SphereThree → ℂ} {k : ℕ} {D : Fin (k + 1) → Set SphereThree}
  {a b : Fin (k + 1) → SphereThree} {n : Fin (k + 1) → ℤ}

theorem mem_discs (h : IsBandCycle F ψ D a b n) (i : Fin (k + 1)) : D i ∈ F.discs :=
  (h.mem_bands i).1.1.1

theorem mem_freeDiscs (h : IsBandCycle F ψ D a b n) (i : Fin (k + 1)) : D i ∈ F.freeDiscs :=
  (h.mem_bands i).1.1

/-- Bands with a common point are one. -/
theorem eq_of_mem (h : IsBandCycle F ψ D a b n) {i j : Fin (k + 1)} {x : SphereThree}
    (hi : x ∈ D i) (hj : x ∈ D j) : i = j :=
  h.injective ((F.eq_of_mem_discs (h.mem_discs i) hi).symm.trans
    (F.eq_of_mem_discs (h.mem_discs j) hj))

theorem disjoint (h : IsBandCycle F ψ D a b n) : Pairwise (Disjoint on D) := fun _ _ hij =>
  disjoint_left.2 fun _ hi hj => hij (h.eq_of_mem hi hj)

theorem left_mem (h : IsBandCycle F ψ D a b n) (i : Fin (k + 1)) :
    a i ∈ D i ∧ a i ∈ P.filled :=
  have ha : a i ∈ D i ∩ P.sutures := (h.crossings i).1.ge (Or.inl rfl)
  ⟨ha.1, (h.mem_bands i).2 ha⟩

theorem right_mem (h : IsBandCycle F ψ D a b n) (i : Fin (k + 1)) :
    b i ∈ D i ∧ b i ∈ P.filled :=
  have hb : b i ∈ D i ∩ P.sutures := (h.crossings i).1.ge (Or.inr rfl)
  ⟨hb.1, (h.mem_bands i).2 hb⟩

/-- The crossings. -/
theorem mem_crossings_iff (h : IsBandCycle F ψ D a b n) {x : SphereThree} :
    x ∈ range a ∪ range b ↔ x ∈ P.sutures ∧ ∃ i, x ∈ D i := by
  refine ⟨?_, fun ⟨hs, i, hi⟩ => ?_⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨P.filled_subset (h.left_mem i).2, i, (h.left_mem i).1⟩,
      ⟨P.filled_subset (h.right_mem i).2, i, (h.right_mem i).1⟩]
  · rcases (h.crossings i).1.le ⟨hi, hs⟩ with rfl | rfl
    exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]

theorem injective_left (h : IsBandCycle F ψ D a b n) : Injective a := fun i j e =>
  h.eq_of_mem (h.left_mem i).1 (e ▸ (h.left_mem j).1)

theorem injective_right (h : IsBandCycle F ψ D a b n) : Injective b := fun i j e =>
  h.eq_of_mem (h.right_mem i).1 (e ▸ (h.right_mem j).1)

theorem left_ne_right (h : IsBandCycle F ψ D a b n) (i j : Fin (k + 1)) : a i ≠ b j := fun e => by
  obtain rfl := h.eq_of_mem (h.left_mem i).1 (e ▸ (h.right_mem j).1)
  exact (h.crossings i).2 e

/-- There are two crossings for each band. -/
theorem ncard_crossings (h : IsBandCycle F ψ D a b n) :
    (range a ∪ range b).ncard = 2 * (k + 1) := by
  have hd : Disjoint (range a) (range b) := disjoint_left.2 fun x ⟨i, hi⟩ ⟨j, hj⟩ =>
    h.left_ne_right i j (hi.trans hj.symm)
  rw [ncard_union_eq hd (finite_range a) (finite_range b),
    ncard_range_of_injective h.injective_left, ncard_range_of_injective h.injective_right,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- On the suture of a corner there are just the two crossings at the corner. -/
theorem component_inter_crossings (h : IsBandCycle F ψ D a b n) (i : Fin (k + 1)) :
    connectedComponentIn P.filled (a (i + 1)) ∩ (range a ∪ range b) = {b i, a (i + 1)} := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    · exact .inr (congrArg a (h.distinct (connectedComponentIn_eq hx).symm))
    · refine .inl (congrArg b (add_right_cancel (b := 1) (h.distinct ?_)))
      exact (connectedComponentIn_eq (h.corner j)).trans (connectedComponentIn_eq hx).symm
  · rintro x (rfl | rfl)
    exacts [⟨h.corner i, .inr ⟨i, rfl⟩⟩,
      ⟨mem_connectedComponentIn (h.left_mem _).2, .inl ⟨_, rfl⟩⟩]

end Canon.Sutured.IsBandCycle

end
