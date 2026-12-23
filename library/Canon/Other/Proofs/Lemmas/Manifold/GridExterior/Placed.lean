import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Basic
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.GridFace
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Star
import Canon.Other.Proofs.Lemmas.Manifold.PlacedComplex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Kuhn complex in space

The planes of the grid increase, so the Kuhn complex of any set of cells is placed in space: its
tetrahedra are nondegenerate and meet in common faces. The tetrahedra of a cell fill its box.

## Main results

* `Canon.GridPoint.plane_strictMono`: the planes increase.
* `Canon.GridPoint.isEmbeddedAt_kuhnComplex`: the complex is placed.
* `Canon.GridPoint.iUnion_convexHull_kuhnComplex`: it covers exactly the boxes of its cells.
-/

open Finset

namespace Canon.GridPoint

variable {θ ε : ℝ}

/-- Each plane lies before the next one. -/
theorem plane_lt_succ (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) (m : ℤ) :
    plane θ ε m < plane θ ε (m + 1) := by
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h with h | h | h
  · have e1 : (m + 1) % 3 = 1 := by omega
    have e2 : (m + 1) / 3 = m / 3 := by omega
    simp [plane, h, e1, e2]; linarith
  · have e1 : (m + 1) % 3 = 2 := by omega
    have e2 : (m + 1) / 3 = m / 3 := by omega
    simp [plane, h, e1, e2]; linarith
  · have e1 : (m + 1) % 3 = 0 := by omega
    have e2 : (m + 1) / 3 = m / 3 + 1 := by omega
    simp [plane, h, e1, e2]; linarith

/-- The planes of the grid increase. -/
theorem plane_strictMono (h0 : 0 < ε) (h1 : ε < θ) (h2 : θ < 1 - ε) : StrictMono (plane θ ε) :=
  strictMono_int_of_lt_succ (plane_lt_succ h0 h1 h2)

/-- The vertices of a Kuhn tetrahedron form a grid face. -/
theorem isGridFace_kuhnTet (c : GridPoint) (σ : Equiv.Perm (Fin 3)) :
    IsGridFace coord (kuhnTet c σ) := by
  intro a ha b hb
  obtain ⟨j, rfl⟩ := mem_kuhnTet.1 ha
  obtain ⟨k, rfl⟩ := mem_kuhnTet.1 hb
  refine ⟨(le_total j k).imp (fun h => coord_corner_le c (leadingAxes_mono σ _ _ h))
    fun h => coord_corner_le c (leadingAxes_mono σ _ _ h), fun i => ?_⟩
  simp only [Pi.add_apply, Pi.one_apply, coord_corner]
  split_ifs <;> linarith

/-- The Kuhn complex of a set of cells is placed in space by increasing planes. -/
theorem isEmbeddedAt_kuhnComplex (hmono : StrictMono (plane θ ε)) (Q : Finset GridPoint) :
    (kuhnComplex Q).IsEmbeddedAt (place θ ε) := by
  intro s hs t ht w w' hw hw' he
  obtain ⟨c, -, σ, rfl⟩ := mem_kuhnComplex.1 hs
  obtain ⟨d, -, τ, rfl⟩ := mem_kuhnComplex.1 ht
  refine IsGridFace.weight_eq coord_injective (fun _ => hmono) (isGridFace_kuhnTet c σ)
    (isGridFace_kuhnTet d τ) hw hw' fun i => ?_
  simpa [place] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p i) he

/-- The box of a cell. -/
noncomputable def cellBox (θ ε : ℝ) (c : GridPoint) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i, p i ∈ Set.Icc (plane θ ε (coord c i)) (plane θ ε (coord c i + 1))}

/-- A box is convex. -/
theorem convex_cellBox (θ ε : ℝ) (c : GridPoint) : Convex ℝ (cellBox θ ε c) := by
  intro p hp q hq a b ha hb hab i
  simpa using convex_Icc _ _ (hp i) (hq i) ha hb hab

/-- Three numbers can be put in decreasing order. -/
theorem exists_antitone_perm (t : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), t (σ 1) ≤ t (σ 0) ∧ t (σ 2) ≤ t (σ 1) := by
  refine ⟨Tuple.sort fun i => -t i, ?_⟩
  have h := Tuple.monotone_sort fun i => -t i
  exact ⟨neg_le_neg_iff.1 (h (by decide : (0 : Fin 3) ≤ 1)),
    neg_le_neg_iff.1 (h (by decide : (1 : Fin 3) ≤ 2))⟩

/-- The point with given relative coordinates in a cell, as a mean of the corners along a path. -/
theorem sum_smul_place_leadingAxes (c : GridPoint) (t : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (θ ε : ℝ) :
    ∑ k : Fin 4, ![1 - t (σ 0), t (σ 0) - t (σ 1), t (σ 1) - t (σ 2), t (σ 2)] k •
        place θ ε (corner c (leadingAxes σ k)) =
      WithLp.toLp 2 fun i =>
        plane θ ε (coord c i) + t i * (plane θ ε (coord c i + 1) - plane θ ε (coord c i)) := by
  ext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  fin_cases j <;> simp [Fin.sum_univ_four, place, leadingAxes] <;> ring

/-- The tetrahedra of a cell fill its box. -/
theorem iUnion_convexHull_kuhnTet (hmono : StrictMono (plane θ ε)) (c : GridPoint) :
    ⋃ σ : Equiv.Perm (Fin 3), convexHull ℝ (place θ ε '' (kuhnTet c σ : Set GridPoint)) =
      cellBox θ ε c := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun σ => convexHull_min ?_ (convex_cellBox θ ε c))
    fun p hp => ?_
  · rintro _ ⟨a, ha, rfl⟩ i
    obtain ⟨k, rfl⟩ := mem_kuhnTet.1 (mem_coe.1 ha)
    have hle := (hmono (lt_add_one (coord c i))).le
    by_cases h : i ∈ leadingAxes σ k <;> simp [place, h, hle]
  have hw : ∀ i, 0 < plane θ ε (coord c i + 1) - plane θ ε (coord c i) := fun i =>
    sub_pos.2 (hmono (lt_add_one _))
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 → ℝ, ∀ i, t i = (p i - plane θ ε (coord c i)) /
      (plane θ ε (coord c i + 1) - plane θ ε (coord c i)) := ⟨_, fun _ => rfl⟩
  have ht0 : ∀ i, 0 ≤ t i := fun i => (ht i).symm ▸ div_nonneg (sub_nonneg.2 (hp i).1) (hw i).le
  have ht1 : ∀ i, t i ≤ 1 := fun i => by
    rw [ht, div_le_one (hw i), sub_le_sub_iff_right]
    exact (hp i).2
  obtain ⟨σ, h10, h21⟩ := exists_antitone_perm t
  have hp' : p = ∑ k : Fin 4, ![1 - t (σ 0), t (σ 0) - t (σ 1), t (σ 1) - t (σ 2), t (σ 2)] k •
      place θ ε (corner c (leadingAxes σ k)) := by
    rw [sum_smul_place_leadingAxes]
    ext i
    simp [ht, div_mul_cancel₀ _ (hw i).ne']
  refine Set.mem_iUnion.2 ⟨σ, hp' ▸ (convex_convexHull ℝ _).sum_mem (fun k _ => ?_)
    (by simp [Fin.sum_univ_four]) fun k _ => subset_convexHull ℝ _ ?_⟩
  · fin_cases k <;> simp <;> linarith [ht0 (σ 2), ht1 (σ 0)]
  · exact ⟨_, mem_coe.2 (mem_kuhnTet.2 ⟨k, rfl⟩), rfl⟩

/-- The tetrahedra of the complex cover exactly the boxes of its cells. -/
theorem iUnion_convexHull_kuhnComplex (hmono : StrictMono (plane θ ε)) (Q : Finset GridPoint) :
    ⋃ s ∈ (kuhnComplex Q).tets, convexHull ℝ (place θ ε '' (s : Set GridPoint)) =
      ⋃ c ∈ Q, cellBox θ ε c := by
  ext p
  simp only [← iUnion_convexHull_kuhnTet hmono, Set.mem_iUnion, exists_prop, mem_kuhnComplex]
  exact ⟨fun ⟨_, ⟨c, hc, σ, rfl⟩, hp⟩ => ⟨c, hc, σ, hp⟩,
    fun ⟨c, hc, σ, hp⟩ => ⟨_, ⟨c, hc, σ, rfl⟩, hp⟩⟩

end Canon.GridPoint
