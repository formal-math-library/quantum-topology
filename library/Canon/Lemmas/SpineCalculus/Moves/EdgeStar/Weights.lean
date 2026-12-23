/-
The embedded star of an edge read on vertex weights.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeChart
import Canon.Lemmas.SpineCalculus.Moves.Weights.PointWeights

/-!
# An embedded star of an edge

If at least three tetrahedra run around an edge and their vertices off the edge are pairwise
different, the weights at the vertices tell apart all points of the closed star of the edge, so
the double cone is mapped onto this star injectively, boundary included.

## Main definitions

* `SpineCalculus.EdgeStar.ringVertex`: the vertices around an edge.
* `SpineCalculus.EdgeStar.ringTets`, `SpineCalculus.EdgeStar.ringSet`: the star of an edge.

## Main results

* `SpineCalculus.EdgeStar.injOn_pointWeight_ringSet`: weights tell the points of the star apart.
* `SpineCalculus.EdgeStar.exists_chart`: the star as an embedded double cone.
-/

open TuraevViro Equiv Set Metric

noncomputable section

namespace SpineCalculus.EdgeStar

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (φ₀ : T.Tet × Perm (Fin 4))

/-- The vertices around the edge of a flag. -/
def ringVertex (i : ℕ) : M :=
  cornerPoint hT (flagAt φ₀ i).1 ((flagAt φ₀ i).2 2)

/-- The tetrahedra around the edge of a flag. -/
def ringTets : Set T.Tet :=
  range fun i => (flagAt φ₀ i).1

/-- The closed star of the edge of a flag. -/
def ringSet : Set M :=
  ⋃ t ∈ ringTets φ₀, range (tetMap hT t)

/-- The fourth vertex of a flag is the third of the next. -/
theorem cornerPoint_flagAt_three (i : ℕ) :
    cornerPoint hT (flagAt φ₀ i).1 ((flagAt φ₀ i).2 3) = ringVertex hT φ₀ (i + 1) := by
  have h := flagPoint_flagNext hT (flagAt φ₀ i)
    (x := ⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩)
    (Pi.single_eq_of_ne (M := fun _ => ℝ) (show (2 : Fin 4) ≠ 3 by decide) 1)
  rw [renamePoint_vertex, swap_apply_right, flagPoint, flagPoint, renamePoint_vertex,
    renamePoint_vertex, ← flagAt_succ] at h
  exact h.symm

/-- The vertices around the edge repeat with the period. -/
theorem ringVertex_congr {i j : ℕ} (h : i ≡ j [MOD ringLength φ₀]) :
    ringVertex hT φ₀ i = ringVertex hT φ₀ j := by
  rw [ringVertex, ringVertex, (flagAt_eq_iff φ₀).2 h]

/-- The four vertices of a flag of the ring. -/
theorem cornerPoint_flagAt_cases (i : ℕ) (k : Fin 4) :
    cornerPoint hT (flagAt φ₀ i).1 ((flagAt φ₀ i).2 k) =
      ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1), ringVertex hT φ₀ i,
        ringVertex hT φ₀ (i + 1)] k := by
  fin_cases k
  · exact cornerPoint_flagAt φ₀ hT i (by decide) (by decide)
  · exact cornerPoint_flagAt φ₀ hT i (by decide) (by decide)
  · rfl
  · exact cornerPoint_flagAt_three hT φ₀ i

/-- The four vertices of a flag of the ring are different. -/
theorem injective_vertices (i : ℕ) :
    Function.Injective ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1),
      ringVertex hT φ₀ i, ringVertex hT φ₀ (i + 1)] := fun k l h => by
  rw [← cornerPoint_flagAt_cases, ← cornerPoint_flagAt_cases] at h
  exact (flagAt φ₀ i).2.injective (cornerPoint_injective hT _ h)

/-- A vertex around the edge is no end of it. -/
theorem ringVertex_ne_end (i : ℕ) :
    ringVertex hT φ₀ i ≠ cornerPoint hT φ₀.1 (φ₀.2 0) ∧
      ringVertex hT φ₀ i ≠ cornerPoint hT φ₀.1 (φ₀.2 1) :=
  ⟨(injective_vertices hT φ₀ i).ne (show (2 : Fin 4) ≠ 0 by decide),
    (injective_vertices hT φ₀ i).ne (show (2 : Fin 4) ≠ 1 by decide)⟩

/-- The weights of a point of the ring at the vertices of its flag. -/
theorem pointWeight_flagPoint (i : ℕ) (x : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    pointWeight hT (flagPoint hT (flagAt φ₀ i) x)
        (![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1), ringVertex hT φ₀ i,
          ringVertex hT φ₀ (i + 1)] k) = x.1 k := by
  rw [← cornerPoint_flagAt_cases, flagPoint, pointWeight_tetMap_cornerPoint]
  show x.1 ((flagAt φ₀ i).2.symm ((flagAt φ₀ i).2 k)) = _
  rw [Equiv.symm_apply_apply]

/-- A point of the ring has no weight at other points. -/
theorem pointWeight_flagPoint_of_ne (i : ℕ) (x : stdSimplex ℝ (Fin 4)) {c : M}
    (h : ∀ k, ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1), ringVertex hT φ₀ i,
      ringVertex hT φ₀ (i + 1)] k ≠ c) :
    pointWeight hT (flagPoint hT (flagAt φ₀ i) x) c = 0 := by
  refine pointWeight_tetMap_of_ne hT (fun a ha => ?_) _
  obtain ⟨k, rfl⟩ := (flagAt φ₀ i).2.surjective a
  exact h k ((cornerPoint_flagAt_cases hT φ₀ i k).symm.trans ha)

/-- The tetrahedron of a flag is in the ring. -/
theorem mem_ringTets (i : ℕ) : (flagAt φ₀ i).1 ∈ ringTets φ₀ :=
  ⟨i, rfl⟩

/-- A point of a flag of the ring is in the star. -/
theorem flagPoint_mem_ringSet (i : ℕ) (x : stdSimplex ℝ (Fin 4)) :
    flagPoint hT (flagAt φ₀ i) x ∈ ringSet hT φ₀ :=
  mem_biUnion (mem_ringTets φ₀ i) ⟨_, rfl⟩

/-- Every point of the star is a point of a flag of the ring. -/
theorem exists_flagPoint_eq {q : M} (hq : q ∈ ringSet hT φ₀) :
    ∃ i x, flagPoint hT (flagAt φ₀ i) x = q := by
  obtain ⟨_, ⟨i, rfl⟩, x, rfl⟩ := mem_iUnion₂.1 hq
  refine ⟨i, renamePoint (flagAt φ₀ i).2⁻¹ x, ?_⟩
  rw [flagPoint, renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]

/-- The tetrahedra of the ring are those inside the star. -/
theorem cellsIn_ringSet : cellsIn hT (ringSet hT φ₀) = ringTets φ₀ :=
  cellsIn_biUnion_range hT _

/-- The star is a region. -/
theorem isRegion_ringSet : IsRegion hT (ringSet hT φ₀) :=
  isRegion_biUnion_range hT _

/-- A tetrahedron with a point of the star that has weight at both ends is in the ring. -/
theorem mem_ringTets_of_tetMap_eq {i : ℕ} {x : stdSimplex ℝ (Fin 4)} (h0 : 0 < x.1 0)
    (h1 : 0 < x.1 1) {t : T.Tet} {z : stdSimplex ℝ (Fin 4)}
    (h : tetMap hT t z = flagPoint hT (flagAt φ₀ i) x) : t ∈ ringTets φ₀ :=
  let ⟨j, _, hj, _⟩ := inStarAt_of_flagPoint_eq hT φ₀ h0 h1 h.symm
  ⟨j, hj⟩

variable {φ₀} (hn : 3 ≤ ringLength φ₀)
  (hinj : InjOn (ringVertex hT φ₀) (Iio (ringLength φ₀)))

include hinj in
/-- Two vertices around the edge are equal exactly at equal numbers modulo the period. -/
theorem ringVertex_eq_iff {i j : ℕ} :
    ringVertex hT φ₀ i = ringVertex hT φ₀ j ↔ i ≡ j [MOD ringLength φ₀] := by
  refine ⟨fun h => ?_, ringVertex_congr hT φ₀⟩
  rw [ringVertex_congr hT φ₀ (Nat.mod_modEq i _).symm,
    ringVertex_congr hT φ₀ (Nat.mod_modEq j _).symm] at h
  exact hinj (Nat.mod_lt _ (period_pos φ₀)) (Nat.mod_lt _ (period_pos φ₀)) h

include hinj in
/-- A vertex around the edge outside a flag is none of its vertices. -/
theorem vertices_ne_ringVertex {i j : ℕ} (h : ¬ j ≡ i [MOD ringLength φ₀])
    (h' : ¬ j ≡ i + 1 [MOD ringLength φ₀]) (k : Fin 4) :
    ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1), ringVertex hT φ₀ i,
      ringVertex hT φ₀ (i + 1)] k ≠ ringVertex hT φ₀ j := by
  fin_cases k
  · exact (ringVertex_ne_end hT φ₀ j).1.symm
  · exact (ringVertex_ne_end hT φ₀ j).2.symm
  · exact fun e => h ((ringVertex_eq_iff hT hinj).1 e).symm
  · exact fun e => h' ((ringVertex_eq_iff hT hinj).1 e).symm

include hn in
/-- A number and the two after it differ modulo the period. -/
theorem not_modEq_add {d : ℕ} (hd : 0 < d) (hd' : d ≤ 2) (i : ℕ) :
    ¬ i ≡ i + d [MOD ringLength φ₀] := fun h => by
  have := (Nat.modEq_iff_dvd' (Nat.le_add_right i d)).1 h
  rw [Nat.add_sub_cancel_left] at this
  have := Nat.le_of_dvd hd this
  omega

include hn hinj in
/-- Points of neighbouring flags with the same weights have the same place in the double cone. -/
theorem ringCoord_eq_of_pointWeight_eq_succ {i : ℕ} {x y : stdSimplex ℝ (Fin 4)}
    (h : pointWeight hT (flagPoint hT (flagAt φ₀ i) x) =
      pointWeight hT (flagPoint hT (flagAt φ₀ (i + 1)) y)) :
    ringCoord (ringLength φ₀) (i + 1) y = ringCoord (ringLength φ₀) i x := by
  have ne1 := not_modEq_add hn one_pos one_le_two
  have ne2 := not_modEq_add hn two_pos le_rfl
  have hx : ∀ k : Fin 4, x.1 k = _ := fun k =>
    (pointWeight_flagPoint hT φ₀ i x k).symm.trans (congrFun h _)
  have e0 : x.1 0 = y.1 0 := (hx 0).trans (pointWeight_flagPoint hT φ₀ (i + 1) y 0)
  have e1 : x.1 1 = y.1 1 := (hx 1).trans (pointWeight_flagPoint hT φ₀ (i + 1) y 1)
  have e2 : x.1 2 = 0 := (hx 2).trans (pointWeight_flagPoint_of_ne hT φ₀ _ y
    (vertices_ne_ringVertex hT hinj (ne1 i) (ne2 i)))
  have e3 : x.1 3 = y.1 2 := (hx 3).trans (pointWeight_flagPoint hT φ₀ (i + 1) y 2)
  have e4 : y.1 3 = 0 := (pointWeight_flagPoint hT φ₀ (i + 1) y 3).symm.trans
    ((congrFun h _).symm.trans (pointWeight_flagPoint_of_ne hT φ₀ _ x
      (vertices_ne_ringVertex hT hinj (fun e => ne2 i e.symm) fun e => ne1 (i + 1) e.symm)))
  have hy : y = renamePoint (swap 2 3) x := Subtype.ext (funext fun k => by
    show y.1 k = x.1 ((swap 2 3).symm k)
    fin_cases k <;> simp [swap_apply_of_ne_of_ne, e0, e1, e2, e3, e4])
  rw [hy, ringCoord_succ _ _ e2]

include hn hinj in
/-- Points of the ring with the same weights have the same place in the double cone. -/
theorem ringCoord_eq_of_pointWeight_eq {i j : ℕ} {x y : stdSimplex ℝ (Fin 4)}
    (h : pointWeight hT (flagPoint hT (flagAt φ₀ i) x) =
      pointWeight hT (flagPoint hT (flagAt φ₀ j) y)) :
    ringCoord (ringLength φ₀) i x = ringCoord (ringLength φ₀) j y := by
  have hpos := period_pos φ₀
  by_cases hij : i ≡ j [MOD ringLength φ₀]
  · rw [← (flagAt_eq_iff φ₀).2 hij] at h
    have he : x = y := Subtype.ext (funext fun k => (pointWeight_flagPoint hT φ₀ i x k).symm.trans
      ((congrFun h _).trans (pointWeight_flagPoint hT φ₀ i y k)))
    rw [he, ringCoord_congr hpos hij]
  by_cases hij' : j ≡ i + 1 [MOD ringLength φ₀]
  · rw [(flagAt_eq_iff φ₀).2 hij'] at h
    rw [ringCoord_congr hpos hij', ringCoord_eq_of_pointWeight_eq_succ hT hn hinj h]
  by_cases hji : i ≡ j + 1 [MOD ringLength φ₀]
  · rw [(flagAt_eq_iff φ₀).2 hji] at h
    rw [ringCoord_congr hpos hji, ringCoord_eq_of_pointWeight_eq_succ hT hn hinj h.symm]
  -- the two flags have only the edge in common
  have hx : ∀ k : Fin 4, x.1 k = _ := fun k =>
    (pointWeight_flagPoint hT φ₀ i x k).symm.trans (congrFun h _)
  have e0 : x.1 0 = y.1 0 := (hx 0).trans (pointWeight_flagPoint hT φ₀ j y 0)
  have e1 : x.1 1 = y.1 1 := (hx 1).trans (pointWeight_flagPoint hT φ₀ j y 1)
  have e2 : x.1 2 = 0 := (hx 2).trans (pointWeight_flagPoint_of_ne hT φ₀ _ y
    (vertices_ne_ringVertex hT hinj hij hji))
  have e3 : x.1 3 = 0 := (hx 3).trans (pointWeight_flagPoint_of_ne hT φ₀ _ y
    (vertices_ne_ringVertex hT hinj (fun e => hij' e.symm)
      fun e => hij (Nat.ModEq.add_right_cancel' 1 e)))
  have hsx := sum_four x
  have hsy := sum_four y
  have e4 : y.1 2 + y.1 3 = 0 := by linarith
  unfold ringCoord
  rw [e0, e1, e4, show x.1 2 + x.1 3 = 0 by rw [e2, e3, add_zero], zero_smul, zero_smul]

include hn hinj in
/-- The weights tell the points of the star apart. -/
theorem injOn_pointWeight_ringSet : InjOn (pointWeight hT) (ringSet hT φ₀) := by
  intro q hq q' hq' h
  obtain ⟨i, x, rfl⟩ := exists_flagPoint_eq hT φ₀ hq
  obtain ⟨j, y, rfl⟩ := exists_flagPoint_eq hT φ₀ hq'
  exact flagPoint_eq_of_ringCoord_eq hT φ₀ (ringCoord_eq_of_pointWeight_eq hT hn hinj h)

include hn hinj in
/-- An embedded star of an edge is an embedded double cone. -/
theorem exists_chart [T2Space M] :
    ∃ φ : closedBall (0 : AxisSpace) 1 → M, Topology.IsEmbedding φ ∧
      range φ = ringSet hT φ₀ ∧ ∀ i x (u : closedBall (0 : AxisSpace) 1),
        ringCoord (ringLength φ₀) i x = u → φ u = flagPoint hT (flagAt φ₀ i) x := by
  classical
  set n := ringLength φ₀
  let S := Σ _ : Fin n, stdSimplex ℝ (Fin 4)
  let G : S → closedBall (0 : AxisSpace) 1 := fun q =>
    ⟨ringCoord n q.1 q.2, mem_closedBall_zero_iff.2 (norm_ringCoord_le n _ _)⟩
  have hG : Continuous G :=
    Continuous.subtype_mk (f := fun q : S => ringCoord n q.1 q.2)
      (continuous_sigma fun i => continuous_ringCoord n (i : ℕ)) _
  have hGs : Function.Surjective G := fun ⟨y, hy⟩ =>
    let ⟨i, hi, x, hx⟩ := exists_ringCoord_eq φ₀ (mem_closedBall_zero_iff.1 hy)
    ⟨⟨⟨i, hi⟩, x⟩, Subtype.ext hx⟩
  let φ : closedBall (0 : AxisSpace) 1 → M := fun u =>
    flagPoint hT (flagAt φ₀ (hGs u).choose.1) (hGs u).choose.2
  have hφ : ∀ i x (u : closedBall (0 : AxisSpace) 1), ringCoord n i x = u →
      φ u = flagPoint hT (flagAt φ₀ i) x := fun i x u h =>
    flagPoint_eq_of_ringCoord_eq hT φ₀
      ((congrArg Subtype.val (hGs u).choose_spec).trans h.symm)
  have : CompactSpace (closedBall (0 : AxisSpace) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hφc : Continuous φ := (hG.isClosedMap.isQuotientMap hG hGs).continuous_iff.2
    (Continuous.congr (f := fun q : S => flagPoint hT (flagAt φ₀ q.1) q.2)
      (continuous_sigma fun i => continuous_flagPoint hT (flagAt φ₀ (i : ℕ)))
      fun q => (hφ _ _ (G q) rfl).symm)
  have hφi : Function.Injective φ := fun u v h => Subtype.ext (by
    obtain ⟨⟨i, x⟩, rfl⟩ := hGs u
    obtain ⟨⟨j, y⟩, rfl⟩ := hGs v
    rw [hφ i x (G ⟨i, x⟩) rfl, hφ j y (G ⟨j, y⟩) rfl] at h
    exact ringCoord_eq_of_pointWeight_eq hT hn hinj (congrArg (pointWeight hT) h))
  refine ⟨φ, (hφc.isClosedEmbedding hφi).isEmbedding, ?_, hφ⟩
  refine Subset.antisymm (range_subset_iff.2 fun u => flagPoint_mem_ringSet hT φ₀ _ _) ?_
  intro q hq
  obtain ⟨i, x, rfl⟩ := exists_flagPoint_eq hT φ₀ hq
  exact ⟨⟨ringCoord n i x, mem_closedBall_zero_iff.2 (norm_ringCoord_le n i x)⟩, hφ i x _ rfl⟩

end SpineCalculus.EdgeStar

end
