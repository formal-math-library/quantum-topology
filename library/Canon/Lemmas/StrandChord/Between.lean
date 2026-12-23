/-
Sums of the chords between two sets of strands.
-/
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# The chords between two sets of strands

The sum of the chords between the strands of a set `S` and those of a set `T` commutes with the
chords between two strands of `S`, and with those that meet neither set.  So these sums satisfy the
infinitesimal braid relations.

## Main definitions

* `StrandChord.ChordAlgebra.between`: the sum of the chords between two sets of strands.
-/

namespace StrandChord.ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι]

/-- The sum of the chords between the strands of `S` and those of `T`. -/
noncomputable def between (S T : Finset ι) : ChordAlgebra R ι :=
  ∑ a ∈ S, ∑ b ∈ T, of R ι (chord a b)

theorem between_comm (S T : Finset ι) : between R S T = between R T S :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    of_chord_symm R _ _)

theorem between_union_left {S S' : Finset ι} (h : Disjoint S S') (T : Finset ι) :
    between R (S ∪ S') T = between R S T + between R S' T :=
  Finset.sum_union h

variable {R}

/-- A chord that meets neither of two disjoint sets of strands commutes with the sum of the chords
between them. -/
theorem commute_chord_between_of_notMem {S T : Finset ι} (hST : Disjoint S T) {x y : ι}
    (hxy : x ≠ y) (hx : x ∉ S ∪ T) (hy : y ∉ S ∪ T) :
    Commute (of R ι (chord x y)) (between R S T) :=
  Commute.sum_right _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb => by
    have h : ∀ z ∉ S ∪ T, z ≠ a ∧ z ≠ b := fun z hz =>
      ⟨fun e => hz (Finset.mem_union_left _ (e ▸ ha)),
        fun e => hz (Finset.mem_union_right _ (e ▸ hb))⟩
    exact of_chord_mul_comm hxy (fun e => Finset.disjoint_left.1 hST ha (e ▸ hb)) (h x hx).1
      (h x hx).2 (h y hy).1 (h y hy).2

/-- A chord between two strands of a set commutes with the sum of the chords between this set and
another one. -/
theorem commute_chord_between {S T : Finset ι} (hST : Disjoint S T) {x y : ι} (hxy : x ≠ y)
    (hx : x ∈ S) (hy : y ∈ S) : Commute (of R ι (chord x y)) (between R S T) := by
  have hT : ∀ z ∈ S, z ∉ T := fun z hz => Finset.disjoint_left.1 hST hz
  have e : S = {x, y} ∪ S \ {x, y} := by
    rw [Finset.union_sdiff_of_subset]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [hx, Finset.mem_singleton.1 hz ▸ hy]
  rw [e, between_union_left R Finset.disjoint_sdiff]
  refine Commute.add_right ?_ (commute_chord_between_of_notMem
    (hST.mono_left Finset.sdiff_subset) hxy ?_ ?_)
  · rw [between_comm]
    refine Commute.sum_right _ _ _ fun b hb => ?_
    rw [Finset.sum_pair hxy, of_chord_symm R b x, of_chord_symm R b y]
    exact of_chord_mul_add hxy (fun e => hT x hx (e ▸ hb)) fun e => hT y hy (e ▸ hb)
  all_goals simp [hT _ hx, hT _ hy]

section Family

variable {C : κ → Finset ι} (hC : Pairwise fun i j => Disjoint (C i) (C j))

include hC

/-- A chord between two of three disjoint sets of strands commutes with the sum of the chords from
these two to the third. -/
theorem commute_chord_between_add {i j l : κ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {x y : ι}
    (hx : x ∈ C i) (hy : y ∈ C j) :
    Commute (of R ι (chord x y)) (between R (C i) (C l) + between R (C j) (C l)) := by
  rw [← between_union_left R (hC hij)]
  exact commute_chord_between (Finset.disjoint_union_left.2 ⟨hC hil, hC hjl⟩)
    (fun e => Finset.disjoint_left.1 (hC hij) hx (e ▸ hy)) (Finset.mem_union_left _ hx)
    (Finset.mem_union_right _ hy)

/-- Chords between disjoint sets of strands commute. -/
theorem commute_chord_between_of_disjoint {i j l m : κ} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) {x y : ι} (hx : x ∈ C i) (hy : y ∈ C j) :
    Commute (of R ι (chord x y)) (between R (C l) (C m)) :=
  commute_chord_between_of_notMem (hC hlm) (fun e => Finset.disjoint_left.1 (hC hij) hx (e ▸ hy))
    (by simp [Finset.disjoint_left.1 (hC hil) hx, Finset.disjoint_left.1 (hC him) hx])
    (by simp [Finset.disjoint_left.1 (hC hjl) hy, Finset.disjoint_left.1 (hC hjm) hy])

/-- The sum of the chords between two of three disjoint sets of strands commutes with the sum of the
chords from these two to the third. -/
theorem between_mul_add {i j l : κ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    between R (C i) (C j) * (between R (C i) (C l) + between R (C j) (C l)) =
      (between R (C i) (C l) + between R (C j) (C l)) * between R (C i) (C j) :=
  Commute.sum_left _ _ _ fun _ ha => Commute.sum_left _ _ _ fun _ hb =>
    commute_chord_between_add hC hij hil hjl ha hb

/-- The sums of the chords between disjoint sets of strands commute. -/
theorem between_mul_comm {i j l m : κ} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) :
    between R (C i) (C j) * between R (C l) (C m) =
      between R (C l) (C m) * between R (C i) (C j) :=
  Commute.sum_left _ _ _ fun _ ha => Commute.sum_left _ _ _ fun _ hb =>
    commute_chord_between_of_disjoint hC hij hlm hil him hjl hjm ha hb

end Family

end StrandChord.ChordAlgebra
