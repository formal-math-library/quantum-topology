import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags
import Canon.Lemmas.Links3.Proofs.NormalSurface.ProductBlock

/-!
# The rooms between parallel flat discs in the proofs and officially

The flat discs of a normal surface cut a tetrahedron into cells, and `LowDimensionalTopology.Tower.Room x` is
the type of the cells between two discs of one type.  A cell is given in the proofs by its position,
the numbers of discs of each type below it, and two slabs at the discs are left out.  With the slabs
the cells are the official product blocks.

## Main results

* `Published3.Links.Rooms.number_bijective`: a room is given by its tetrahedron, the type of its
  discs and the number of the disc below it.
* `Published3.Links.Rooms.isProductBlock_room`, `Published3.Links.Rooms.existsUnique_room`: the
  rooms are the product blocks.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate LowDimensionalTopology.Tower

namespace Published3.Links.Rooms

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- Between two neighbouring discs of one type there is a cell. -/
theorem exists_cell (hx : IsDiscNumbers x) (t : τ) (k : Fin 7) {j : ℕ} (h0 : 0 < j)
    (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ p : Position x t, (p k : ℕ) = j ∧ (cutBody (positionCuts p)).Nonempty := by
  let p : Position x t := Function.update 0 k ⟨j, hj.trans (Nat.lt_succ_self _)⟩
  have hp : (p k : ℕ) = j := by simp [p]
  have hk : IsBetween p k := ⟨hp.symm ▸ h0, hp.symm ▸ hj⟩
  obtain ⟨e, he⟩ := (by decide : ∀ k : Fin 7, ∃ e : Fin 4 × Fin 4,
    e.1 ∈ separatedCorners k ∧ e.2 ∉ separatedCorners k) k
  obtain ⟨y, hy, hlev⟩ : ∃ y ∈ room p k, discLevel x t k y = (p k : ℕ) + 1 / 4 :=
    ⟨_, edgePoint_mem_room hx hk (⟨e, he⟩, true)⟩
  obtain ⟨q, hq⟩ : ∃ q : Position x t, y ∈ cutBody (positionCuts q) :=
    exists_position (y := ⟨y, hy.1⟩) (notMem_flatBand_of_mem_room hx hk hy)
  refine ⟨q, ?_, y, hq⟩
  rw [hp] at hlev
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
  have hq0 : 0 < (q k : ℕ) := by
    by_contra h
    have h2 := hq.2 (.inr ⟨(k, false), show (q k : ℕ) < x (t, k.castLE (by norm_num)) by omega⟩)
    rw [cutForm_positionCuts q _ hq.1, if_neg Bool.false_ne_true, hlev] at h2
    have h3 : ((q k : ℕ) : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h
    linarith
  have hle : (q k : ℕ) ≤ j := by
    have h2 := hq.2 (.inr ⟨(k, true), hq0⟩)
    rw [cutForm_positionCuts q _ hq.1, if_pos rfl, hlev] at h2
    exact_mod_cast show ((q k : ℕ) : ℝ) ≤ j by linarith
  refine hle.antisymm (Nat.lt_succ_iff.1 ?_)
  have h2 := hq.2 (.inr ⟨(k, false), show (q k : ℕ) < x (t, k.castLE (by norm_num)) by omega⟩)
  rw [cutForm_positionCuts q _ hq.1, if_neg Bool.false_ne_true, hlev] at h2
  exact_mod_cast show (j : ℝ) < (q k : ℕ) + 1 by linarith

/-- The number of a room: its tetrahedron, the type of the discs that bound it and the number of the
disc below it. -/
def number (r : Room x) : ParallelCell x :=
  ⟨r.tet, r.typ, (r.pos r.typ : ℕ) - 1, Nat.sub_lt_sub_right r.between.1 r.between.2⟩

/-- A room is given by its number. -/
theorem number_bijective (hx : IsDiscNumbers x) : Function.Bijective (number (x := x)) := by
  refine ⟨fun r r' h => ?_, fun b => ?_⟩
  · obtain ⟨t, p, k, hk, hne⟩ := r
    obtain ⟨t', p', k', hk', hne'⟩ := r'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    have h1 : (p k : ℕ) - 1 = p' k - 1 := congrArg Fin.val (eq_of_heq h)
    have h2 : (p k : ℕ) = p' k := Nat.sub_one_cancel hk.1 hk'.1 h1
    obtain rfl := eq_of_between hx hk (Fin.ext h2) hne hne'
    rfl
  · obtain ⟨t, k, j, hj⟩ := b
    obtain ⟨p, hp, hne⟩ := exists_cell hx t k (Nat.succ_pos j) (Nat.add_lt_of_lt_sub hj)
    refine ⟨⟨t, p, k, ⟨hp ▸ Nat.succ_pos j, hp ▸ Nat.add_lt_of_lt_sub hj⟩, hne⟩, ?_⟩
    simp only [number, hp, Nat.succ_eq_add_one, Nat.add_sub_cancel]

/-- A cell of the proofs lies in the room with its number. -/
theorem mem_parallelSet_number (r : Room x) {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (positionCuts r.pos)) : y ∈ parallelSet 0 (number r) := by
  obtain ⟨-, h1, h2⟩ := cutBody_subset_room r.between hy
  have h0 : (((r.pos r.typ : ℕ) - 1 : ℕ) : ℝ) = (r.pos r.typ : ℕ) - 1 :=
    Nat.cast_pred r.between.1
  refine ⟨?_, ?_⟩ <;> simp only [number, h0] <;> linarith

/-- **The rooms** of the proofs are official product blocks of the tetrahedra cut along the flat
discs. -/
theorem isProductBlock_room (hx : IsDiscNumbers x) (r : Room x) :
    IsProductBlock (flatBand x r.tet {0}) (parallelSet 0 (number r)) :=
  ProductBlock.isProductBlock_parallelSet hx.isFlatCoordinates ⟨(r.tet, false), (number r).2⟩

/-- Every product block of a tetrahedron cut along the flat discs is exactly one room. -/
theorem existsUnique_room (hx : IsDiscNumbers x) {t : τ} {B : Set (stdSimplex ℝ (Fin 4))}
    (hB : IsProductBlock (flatBand x t {0}) B) :
    ∃! r : Room x, r.tet = t ∧ B = parallelSet 0 (number r) := by
  obtain ⟨q, hq, hq'⟩ :=
    ProductBlock.existsUnique_parallelCell hx.isFlatCoordinates (t := (t, false)) hB
  obtain ⟨r, hr⟩ := (number_bijective hx).2 ⟨t, q⟩
  refine ⟨r, ⟨congrArg Sigma.fst hr, hr ▸ hq⟩, ?_⟩
  rintro r' ⟨rfl, h⟩
  exact (number_bijective hx).1 ((congrArg (Sigma.mk r'.tet) (hq' (number r').2 h)).trans hr.symm)

end Published3.Links.Rooms
