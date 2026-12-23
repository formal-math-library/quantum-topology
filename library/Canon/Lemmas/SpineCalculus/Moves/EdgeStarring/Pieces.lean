/-
The cones from a new vertex become the starred star of an edge.
-/
import Canon.Lemmas.SpineCalculus.Moves.BipyramidChart
import Canon.Lemmas.SpineCalculus.Moves.DerivedStages
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring.Names
import Canon.Lemmas.SpineCalculus.Moves.Image

/-!
# From cones at a new vertex to a starring of an edge

Let a linked triangulation agree with another off the embedded star of an edge and have there, by
the names of the vertices, the cones from a new vertex. Reading the weight at the new vertex as
shared out over the ends of the edge carries these cones to the pieces of the star cut at a point
of the edge, and moves no point of the boundary of the star. In the chart of the star this is the
end of an isotopy, which fixes everything outside.

## Main definitions

* `SpineCalculus.EdgeStarring.coneVertices`: the vertices of a cone from the new vertex.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_starring_of_cones`: the starred triangulation.
-/

open TuraevViro Equiv Set Metric SpineCalculus.EdgeStar
open scoped unitInterval

noncomputable section

namespace SpineCalculus

namespace EdgeStarring

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (φ₀ : T.Tet × Perm (Fin 4)) (m : M)

/-- The vertices of the `i`-th tetrahedron around the edge with the end `k` replaced by the new
vertex. -/
def coneVertices (i : ℕ) (k : Fin 4) : Fin 4 → M :=
  Function.update ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1),
    ringVertex hT φ₀ i, ringVertex hT φ₀ (i + 1)] k m

/-- The numbers of the vertices of a cone. -/
theorem range_coneVertices {i : ℕ} {k : Fin 4} {x z w : ℕ} (hk : k = 0 ∧ x = 1 ∨ k = 1 ∧ x = 0)
    (hzw : ({numberedVertex hT φ₀ m z, numberedVertex hT φ₀ m w} : Set M) =
      {ringVertex hT φ₀ i, ringVertex hT φ₀ (i + 1)}) :
    range (coneVertices hT φ₀ m i k) =
      numberedVertex hT φ₀ m '' ↑({x, 2, z, w} : Finset ℕ) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton]
  rw [hzw]
  ext q
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [coneVertices, numberedVertex, Fin.exists_fin_succ, eq_comm, or_left_comm]

/-- Each cone from the new vertex is a tetrahedron around the edge with one end replaced. -/
theorem exists_coneVertices_eq {c : Finset (Fin (ringLength φ₀ + 3))}
    (hc : c ∈ coneCells (ringLength φ₀)) : ∃ i k, (k = 0 ∨ k = 1) ∧
      range (coneVertices hT φ₀ m i k) = ringName hT φ₀ m '' ↑c := by
  obtain ⟨x, y, z, w, ⟨hx, rfl, hzw⟩, hu⟩ := mem_quadCells.1 hc
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, k = 0 ∧ x = 1 ∨ k = 1 ∧ x = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    exacts [⟨1, .inr ⟨rfl, rfl⟩⟩, ⟨0, .inl ⟨rfl, rfl⟩⟩]
  have hpos := period_pos φ₀
  rw [image_ringName, hu]
  rcases hzw with ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩
  · refine ⟨ringLength φ₀ - 1, k, hk.imp And.left And.left, range_coneVertices hT φ₀ m hk ?_⟩
    rw [show ringLength φ₀ - 1 + 1 = ringLength φ₀ by omega,
      show numberedVertex hT φ₀ m (ringLength φ₀ + 2) = ringVertex hT φ₀ (ringLength φ₀ - 1) by
        rw [show ringLength φ₀ + 2 = ringLength φ₀ - 1 + 3 by omega]; rfl,
      ringVertex_congr hT φ₀ (i := ringLength φ₀) (j := 0) (by simp [Nat.ModEq]), pair_comm]
    rfl
  · refine ⟨z - 3, k, hk.imp And.left And.left, range_coneVertices hT φ₀ m hk ?_⟩
    rw [show numberedVertex hT φ₀ m z = ringVertex hT φ₀ (z - 3) by
        conv_lhs => rw [show z = z - 3 + 3 by omega]
        rfl,
      show numberedVertex hT φ₀ m (z + 1) = ringVertex hT φ₀ (z - 3 + 1) by
        conv_lhs => rw [show z + 1 = z - 3 + 1 + 3 by omega]
        rfl]

/-- Each tetrahedron around the edge with one end replaced is a cone from the new vertex. -/
theorem exists_mem_coneCells (hn : 2 ≤ ringLength φ₀) (i : ℕ) {k : Fin 4} (hk : k = 0 ∨ k = 1) :
    ∃ c ∈ coneCells (ringLength φ₀),
      range (coneVertices hT φ₀ m i k) = ringName hT φ₀ m '' ↑c := by
  set n := ringLength φ₀
  have hi : i % n < n := Nat.mod_lt _ (by omega)
  have hcongr : coneVertices hT φ₀ m i k = coneVertices hT φ₀ m (i % n) k := by
    simp only [coneVertices, ringVertex_congr hT φ₀ (Nat.mod_modEq i n).symm,
      ringVertex_congr hT φ₀ ((Nat.mod_modEq i n).symm.add_right 1)]
  obtain ⟨x, hx, hkx⟩ : ∃ x ≤ 1, k = 0 ∧ x = 1 ∨ k = 1 ∧ x = 0 := by
    rcases hk with rfl | rfl
    exacts [⟨1, le_rfl, .inl ⟨rfl, rfl⟩⟩, ⟨0, zero_le_one, .inr ⟨rfl, rfl⟩⟩]
  obtain ⟨z, w, hzw, hset⟩ : ∃ z w, (z = 3 ∧ w = n + 2 ∨ 3 ≤ z ∧ z ≤ n + 1 ∧ w = z + 1) ∧
      ({numberedVertex hT φ₀ m z, numberedVertex hT φ₀ m w} : Set M) =
        {ringVertex hT φ₀ (i % n), ringVertex hT φ₀ (i % n + 1)} := by
    by_cases h : i % n + 1 < n
    · exact ⟨i % n + 3, i % n + 4, .inr ⟨by omega, by omega, rfl⟩, rfl⟩
    · refine ⟨3, n + 2, .inl ⟨rfl, rfl⟩, ?_⟩
      rw [show n + 2 = i % n + 3 by omega, pair_comm,
        show i % n + 1 = n by omega,
        ringVertex_congr hT φ₀ (i := n) (j := 0) (by simp [Nat.ModEq, n])]
      rfl
  have hb : x ≤ n + 2 ∧ z ≤ n + 2 ∧ w ≤ n + 2 := by omega
  refine ⟨{vert n x, vert n 2, vert n z, vert n w}, ?_, ?_⟩
  · refine mem_quadCells.2 ⟨x, 2, z, w, ⟨hx, rfl, hzw⟩, ?_⟩
    simp [toNat, val_vert hb.1, val_vert hb.2.1, val_vert hb.2.2,
      val_vert (n := n) (i := 2) (by omega)]
  · rw [hcongr, image_ringName, range_coneVertices hT φ₀ m hkx hset]
    simp [toNat, val_vert hb.1, val_vert hb.2.1, val_vert hb.2.2,
      val_vert (n := n) (i := 2) (by omega)]

variable {hT φ₀ m}

/-- The weights of a point of a cone, shared out over the ends, are those of the point of the star
with the point on the edge in the place of the new vertex. -/
theorem pointWeight_centreSubst {T' : GluedTetrahedra M} (hT' : T'.IsQuasiRegular)
    {y : stdSimplex ℝ (Fin 4)} (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0)
    (hm : ∀ t a, cornerPoint hT t a ≠ m) {i : ℕ} {k : Fin 4} (hk : k = 0 ∨ k = 1) {z : T'.Tet}
    {ρ : Perm (Fin 4)} (hz : ∀ a, cornerPoint hT' z a = coneVertices hT φ₀ m i k (ρ a))
    (w : stdSimplex ℝ (Fin 4)) :
    pointWeight hT (flagPoint hT (flagAt φ₀ i) (centreSubst k y (renamePoint ρ w))) =
      starWeight hT φ₀ m y (pointWeight hT' (tetMap hT' z w)) := by
  classical
  set u := renamePoint ρ w with hu
  set U := pointWeight hT' (tetMap hT' z w)
  set P := ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1), ringVertex hT φ₀ i,
    ringVertex hT φ₀ (i + 1)] with hP
  have hPm : ∀ j, P j ≠ m := fun j => by
    rw [hP, ← cornerPoint_flagAt_cases]
    exact hm _ _
  have hPi : Function.Injective P := injective_vertices hT φ₀ i
  have hV : ∀ j, U (coneVertices hT φ₀ m i k j) = u.1 j := fun j => by
    obtain ⟨a, rfl⟩ := ρ.surjective j
    rw [← hz]
    refine (pointWeight_tetMap_cornerPoint hT' z w a).trans ?_
    show w.1 a = w.1 (ρ.symm (ρ a))
    rw [Equiv.symm_apply_apply]
  have hV0 : ∀ c, (∀ j, coneVertices hT φ₀ m i k j ≠ c) → U c = 0 := fun c h =>
    pointWeight_tetMap_of_ne hT' (fun a => by rw [hz]; exact h _) w
  have hVk : coneVertices hT φ₀ m i k k = m := Function.update_self _ _ _
  have hVne : ∀ j, j ≠ k → coneVertices hT φ₀ m i k j = P j := fun j h =>
    Function.update_of_ne h _ _
  have hUm : U m = u.1 k := by
    have := hV k
    rwa [hVk] at this
  funext c
  by_cases hc : ∃ j, P j = c
  · obtain ⟨j, rfl⟩ := hc
    rw [pointWeight_flagPoint, starWeight, if_neg (hPm j), hUm]
    show (if j = k then 0 else u.1 j) + u.1 k * y.1 j = _
    congr 1
    · split_ifs with hjk
      · subst hjk
        refine (hV0 _ fun l => ?_).symm
        rcases eq_or_ne l j with rfl | hl
        · rw [hVk]; exact (hPm _).symm
        · rw [hVne l hl]; exact hPi.ne hl
      · rw [← hVne j hjk, hV]
    · have h0 : (P j = cornerPoint hT φ₀.1 (φ₀.2 0)) ↔ j = 0 :=
        ⟨fun h => hPi (h.trans (by simp [hP])), fun h => by simp [h, hP]⟩
      have h1 : (P j = cornerPoint hT φ₀.1 (φ₀.2 1)) ↔ j = 1 :=
        ⟨fun h => hPi (h.trans (by simp [hP])), fun h => by simp [h, hP]⟩
      simp only [h0, h1]
      fin_cases j <;> simp [hy2, hy3]
  · push Not at hc
    rw [pointWeight_flagPoint_of_ne hT φ₀ i _ hc, starWeight]
    have ha : c ≠ cornerPoint hT φ₀.1 (φ₀.2 0) := fun h => hc 0 (by simp [hP, h])
    have hb : c ≠ cornerPoint hT φ₀.1 (φ₀.2 1) := fun h => hc 1 (by simp [hP, h])
    rw [if_neg ha, if_neg hb, add_zero, mul_zero, add_zero]
    split_ifs with hcm
    · rfl
    · refine (hV0 _ fun l => ?_).symm
      rcases eq_or_ne l k with rfl | hl
      · rw [hVk]; exact Ne.symm hcm
      · rw [hVne l hl]; exact hc l

/-- In a cone one of the ends has no weight. -/
theorem eq_zero_or_eq_zero_of_coneVertices {T' : GluedTetrahedra M} (hT' : T'.IsQuasiRegular)
    (hm : ∀ t a, cornerPoint hT t a ≠ m) {i : ℕ} {k : Fin 4} (hk : k = 0 ∨ k = 1) {z : T'.Tet}
    {ρ : Perm (Fin 4)} (hz : ∀ a, cornerPoint hT' z a = coneVertices hT φ₀ m i k (ρ a))
    (w : stdSimplex ℝ (Fin 4)) :
    pointWeight hT' (tetMap hT' z w) (cornerPoint hT φ₀.1 (φ₀.2 0)) = 0 ∨
      pointWeight hT' (tetMap hT' z w) (cornerPoint hT φ₀.1 (φ₀.2 1)) = 0 := by
  set P := ![cornerPoint hT φ₀.1 (φ₀.2 0), cornerPoint hT φ₀.1 (φ₀.2 1), ringVertex hT φ₀ i,
    ringVertex hT φ₀ (i + 1)] with hP
  have key : pointWeight hT' (tetMap hT' z w) (P k) = 0 := by
    refine pointWeight_tetMap_of_ne hT' (fun a => ?_) w
    rw [hz]
    rcases eq_or_ne (ρ a) k with h | h
    · rw [h, coneVertices, Function.update_self]
      rw [hP, ← cornerPoint_flagAt_cases]
      exact (hm _ _).symm
    · rw [coneVertices, Function.update_of_ne h]
      exact (injective_vertices hT φ₀ i).ne h
  rcases hk with rfl | rfl
  exacts [.inl key, .inr key]

/-- Every point of a tetrahedron with an inner point of an edge is in one of the two cones from
that point over the sides off the edge. -/
theorem exists_centreSubst_eq {y : stdSimplex ℝ (Fin 4)} (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0)
    (hy0 : 0 < y.1 0) (hy1 : 0 < y.1 1) (v : stdSimplex ℝ (Fin 4)) :
    ∃ (k : Fin 4) (u : stdSimplex ℝ (Fin 4)), (k = 0 ∨ k = 1) ∧ centreSubst k y u = v := by
  have hv := sum_four v
  have hy := sum_four y
  rcases le_total (v.1 1 * y.1 0) (v.1 0 * y.1 1) with hle | hle
  · have hs : v.1 1 / y.1 1 * y.1 0 ≤ v.1 0 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hy1]; exact hle
    have hs0 : 0 ≤ v.1 1 / y.1 1 := div_nonneg (v.2.1 1) hy1.le
    have hs1 : v.1 1 / y.1 1 * y.1 1 = v.1 1 := div_mul_cancel₀ _ hy1.ne'
    refine ⟨1, ⟨![v.1 0 - v.1 1 / y.1 1 * y.1 0, v.1 1 / y.1 1, v.1 2, v.1 3], fun a => ?_, ?_⟩,
      .inr rfl, Subtype.ext (funext fun a => ?_)⟩
    · fin_cases a <;> simp <;> linarith [v.2.1 2, v.2.1 3]
    · rw [hy2, hy3] at hy
      simp [Fin.sum_univ_four]
      nlinarith
    · show (if a = 1 then 0 else
          ![v.1 0 - v.1 1 / y.1 1 * y.1 0, v.1 1 / y.1 1, v.1 2, v.1 3] a) +
          v.1 1 / y.1 1 * y.1 a = v.1 a
      fin_cases a <;> simp [hy2, hy3, hs1]
  · have hs : v.1 0 / y.1 0 * y.1 1 ≤ v.1 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hy0]; exact hle
    have hs0 : 0 ≤ v.1 0 / y.1 0 := div_nonneg (v.2.1 0) hy0.le
    have hs1 : v.1 0 / y.1 0 * y.1 0 = v.1 0 := div_mul_cancel₀ _ hy0.ne'
    refine ⟨0, ⟨![v.1 0 / y.1 0, v.1 1 - v.1 0 / y.1 0 * y.1 1, v.1 2, v.1 3], fun a => ?_, ?_⟩,
      .inl rfl, Subtype.ext (funext fun a => ?_)⟩
    · fin_cases a <;> simp <;> linarith [v.2.1 2, v.2.1 3]
    · rw [hy2, hy3] at hy
      simp [Fin.sum_univ_four]
      nlinarith
    · show (if a = 0 then 0 else
          ![v.1 0 / y.1 0, v.1 1 - v.1 0 / y.1 0 * y.1 1, v.1 2, v.1 3] a) +
          v.1 0 / y.1 0 * y.1 a = v.1 a
      fin_cases a <;> simp [hy2, hy3, hs1]

/-- The inside of the embedded double cone is the open star of the edge. -/
theorem norm_lt_one_iff {φ : closedBall (0 : AxisSpace) 1 → M} (hφi : Function.Injective φ)
    (hφ : ∀ i x (u : closedBall (0 : AxisSpace) 1),
      ringCoord (ringLength φ₀) i x = u → φ u = flagPoint hT (flagAt φ₀ i) x)
    {q : M} (hq : q ∈ ringSet hT φ₀) {u : closedBall (0 : AxisSpace) 1} (hu : φ u = q) :
    ‖(u : AxisSpace)‖ < 1 ↔
      0 < pointWeight hT q (cornerPoint hT φ₀.1 (φ₀.2 0)) ∧
        0 < pointWeight hT q (cornerPoint hT φ₀.1 (φ₀.2 1)) := by
  obtain ⟨i, x, rfl⟩ := exists_flagPoint_eq hT φ₀ hq
  obtain rfl : u = ⟨ringCoord (ringLength φ₀) i x,
      mem_closedBall_zero_iff.2 (norm_ringCoord_le _ i x)⟩ :=
    hφi (hu.trans (hφ i x _ rfl).symm)
  rw [norm_ringCoord_lt_iff, ← pointWeight_flagPoint hT φ₀ i x 0,
    ← pointWeight_flagPoint hT φ₀ i x 1]
  rfl

/-- A tetrahedron with a point of the open star is around the edge. -/
theorem mem_ringTets_of_pointWeight_pos {q : M} (hq : q ∈ ringSet hT φ₀)
    (h0 : 0 < pointWeight hT q (cornerPoint hT φ₀.1 (φ₀.2 0)))
    (h1 : 0 < pointWeight hT q (cornerPoint hT φ₀.1 (φ₀.2 1))) {t : T.Tet}
    {x : stdSimplex ℝ (Fin 4)} (hx : tetMap hT t x = q) : t ∈ ringTets φ₀ := by
  obtain ⟨i, v, rfl⟩ := exists_flagPoint_eq hT φ₀ hq
  refine mem_ringTets_of_tetMap_eq hT φ₀ (i := i) (x := v) ?_ ?_ hx
  · exact (pointWeight_flagPoint hT φ₀ i v 0) ▸ h0
  · exact (pointWeight_flagPoint hT φ₀ i v 1) ▸ h1

/-- The open star of an embedded edge is open. -/
theorem isOpen_image_openStar [T2Space M] {φ : closedBall (0 : AxisSpace) 1 → M}
    (hφi : Function.Injective φ) (hrange : range φ = ringSet hT φ₀)
    (hφ : ∀ i x (u : closedBall (0 : AxisSpace) 1),
      ringCoord (ringLength φ₀) i x = u → φ u = flagPoint hT (flagAt φ₀ i) x) :
    IsOpen (φ '' {u | ‖(u : AxisSpace)‖ < 1}) := by
  have himg : φ '' {u | ‖(u : AxisSpace)‖ < 1} =
      ((⋃ t ∈ (ringTets φ₀)ᶜ, range (tetMap hT t)) ∪
        {q | pointWeight hT q (cornerPoint hT φ₀.1 (φ₀.2 0)) = 0} ∪
        {q | pointWeight hT q (cornerPoint hT φ₀.1 (φ₀.2 1)) = 0})ᶜ := by
    ext q
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hq := hrange.subset (mem_range_self u)
      obtain ⟨h0, h1⟩ := (norm_lt_one_iff hφi hφ hq rfl).1 hu
      refine ⟨⟨fun h => ?_, h0.ne'⟩, h1.ne'⟩
      obtain ⟨t, ht, x, hx⟩ := mem_iUnion₂.1 h
      exact ht (mem_ringTets_of_pointWeight_pos hq h0 h1 hx)
    · rintro ⟨⟨h, h0⟩, h1⟩
      obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
      have hq : tetMap hT t x ∈ ringSet hT φ₀ :=
        mem_biUnion (by_contra fun ht => h (mem_biUnion (x := t) ht ⟨x, rfl⟩)) ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := hrange.symm.subset hq
      exact ⟨u, (norm_lt_one_iff hφi hφ hq hu).2
        ⟨(pointWeight_mem_Icc _ _ _).1.lt_of_ne (Ne.symm h0),
        (pointWeight_mem_Icc _ _ _).1.lt_of_ne (Ne.symm h1)⟩, hu⟩
  rw [himg, isOpen_compl_iff]
  refine ((Set.Finite.isClosed_biUnion (Set.toFinite _) fun t _ =>
    (isCompact_range (continuous_tetMap _ t)).isClosed).union ?_).union ?_
  all_goals exact isClosed_eq (continuous_pointWeight _ _) continuous_const

/-- Vertices with the same range are the same up to an order. -/
theorem exists_perm_of_range_eq {T' : GluedTetrahedra M} (hT' : T'.IsQuasiRegular) {z : T'.Tet}
    {V : Fin 4 → M} (he : range V = range (cornerPoint hT' z)) :
    ∃ ρ : Perm (Fin 4), ∀ a, cornerPoint hT' z a = V (ρ a) := by
  choose ρ hρ using fun a => he.symm.subset (mem_range_self a)
  have hi : Function.Injective ρ := fun a b h =>
    cornerPoint_injective hT' z ((hρ a).symm.trans (h ▸ hρ b))
  exact ⟨Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hi), fun a => (hρ a).symm⟩

end EdgeStarring

namespace LinkedTriangulation

open EdgeStarring

variable {M : Type*} [TopologicalSpace M]

/-- In the chart of the star the cones from the new vertex go to the starred star, by an
isotopy fixed off the open star. -/
theorem exists_isotopy_of_cones [T2Space M] {X Z : LinkedTriangulation M}
    {φ₀ : X.tri.Tet × Perm (Fin 4)} (hn : 3 ≤ ringLength φ₀)
    (hinj : Set.InjOn (ringVertex X.quasiRegular φ₀) (Set.Iio (ringLength φ₀)))
    {y : stdSimplex ℝ (Fin 4)} (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0) (hy0 : 0 < y.1 0)
    (hy1 : 0 < y.1 1) {m : M} (hm : ∀ t a, cornerPoint X.quasiRegular t a ≠ m)
    (hR : IsRegion Z.quasiRegular (ringSet X.quasiRegular φ₀))
    (hZ : Set.InjOn (pointWeight Z.quasiRegular) (ringSet X.quasiRegular φ₀))
    (hcell : ∀ z ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀),
      ∃ c ∈ coneCells (ringLength φ₀),
      Set.range (cornerPoint Z.quasiRegular z) = ringName X.quasiRegular φ₀ m '' ↑c)
    (htet : ∀ c ∈ coneCells (ringLength φ₀),
      ∃ z ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀),
      Set.range (cornerPoint Z.quasiRegular z) = ringName X.quasiRegular φ₀ m '' ↑c)
    (hbd : ∀ q ∈ ringSet X.quasiRegular φ₀,
      (pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0)) = 0 ∨
        pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)) = 0) →
          pointWeight Z.quasiRegular q = pointWeight X.quasiRegular q)
    :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ z ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀), ∀ w,
        ∀ x ∈ ringSet X.quasiRegular φ₀, pointWeight X.quasiRegular x =
          starWeight X.quasiRegular φ₀ m y
            (pointWeight Z.quasiRegular (tetMap Z.quasiRegular z w)) →
              H 1 (tetMap Z.quasiRegular z w) = x) ∧
      ∀ q, (q ∈ ringSet X.quasiRegular φ₀ →
        ¬(0 < pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0)) ∧
          0 < pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)))) →
        H 1 q = q := by
  classical
  set hT := X.quasiRegular with hhT
  set R := ringSet hT φ₀ with hRdef
  set n := ringLength φ₀ with hndef
  have hW : InjOn (pointWeight hT) R := injOn_pointWeight_ringSet hT hn hinj
  have hcone : ∀ z : cellsIn Z.quasiRegular R, ∃ (i : ℕ) (k : Fin 4) (ρ : Perm (Fin 4)),
      (k = 0 ∨ k = 1) ∧
        ∀ a, cornerPoint Z.quasiRegular z.1 a = coneVertices hT φ₀ m i k (ρ a) := fun z => by
    obtain ⟨c, hc, hzc⟩ := hcell z.1 z.2
    obtain ⟨i, k, hk, hV⟩ := exists_coneVertices_eq hT φ₀ m hc
    obtain ⟨ρ, hρ⟩ := exists_perm_of_range_eq Z.quasiRegular (hV.trans hzc.symm)
    exact ⟨i, k, ρ, hk, hρ⟩
  choose J K ρ hK hρ using hcone
  let D := Σ _ : cellsIn Z.quasiRegular R, stdSimplex ℝ (Fin 4)
  let src : D → M := fun d => tetMap Z.quasiRegular d.1.1 d.2
  let coord : D → stdSimplex ℝ (Fin 4) := fun d => centreSubst (K d.1) y (renamePoint (ρ d.1) d.2)
  let tgt : D → M := fun d => flagPoint hT (flagAt φ₀ (J d.1)) (coord d)
  have hWtgt : ∀ d : D, pointWeight hT (tgt d) =
      starWeight hT φ₀ m y (pointWeight Z.quasiRegular (src d)) := fun d =>
    pointWeight_centreSubst Z.quasiRegular hy2 hy3 hm (hK d.1) (hρ d.1) d.2
  have hsrcR : ∀ d : D, src d ∈ R := fun d => hR.tetMap_mem d.1.2 d.2
  have htgtR : ∀ d : D, tgt d ∈ R := fun d => flagPoint_mem_ringSet hT φ₀ _ _
  have hiff : ∀ d e : D, src d = src e ↔ tgt d = tgt e := fun d e =>
    ⟨fun h => hW (htgtR d) (htgtR e) (by rw [hWtgt, hWtgt, h]), fun h =>
      hZ (hsrcR d) (hsrcR e) (eq_of_starWeight_eq hy0 hy1 hm
        (fun c => (pointWeight_mem_Icc _ _ c).1) (fun c => (pointWeight_mem_Icc _ _ c).1)
        (eq_zero_or_eq_zero_of_coneVertices Z.quasiRegular hm (hK d.1) (hρ d.1) d.2)
        (eq_zero_or_eq_zero_of_coneVertices Z.quasiRegular hm (hK e.1) (hρ e.1) e.2)
        (by rw [← hWtgt, ← hWtgt, h]))⟩
  -- every point of the star is the image of a point of a cone
  have hsurj : ∀ x ∈ R, ∃ d : D, tgt d = x := by
    intro x hx
    obtain ⟨i, v, rfl⟩ := exists_flagPoint_eq hT φ₀ hx
    obtain ⟨k, u, hk, hku⟩ := exists_centreSubst_eq hy2 hy3 hy0 hy1 v
    obtain ⟨c, hc, hVc⟩ := exists_mem_coneCells hT φ₀ m (by omega) i hk
    obtain ⟨z, hz, hzc⟩ := htet c hc
    obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq Z.quasiRegular (hVc.trans hzc.symm)
    refine ⟨⟨⟨z, hz⟩, renamePoint τ⁻¹ u⟩,
      hW (htgtR _) (flagPoint_mem_ringSet hT φ₀ _ _) ((hWtgt _).trans ?_)⟩
    rw [← hku]
    refine ((congrArg (fun q => pointWeight hT (flagPoint hT (flagAt φ₀ i) (centreSubst k y q)))
      ?_).trans (pointWeight_centreSubst Z.quasiRegular hy2 hy3 hm hk hτ _)).symm
    rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
  -- the chart
  obtain ⟨φ, hemb, hrange, hφ⟩ := exists_chart hT hn hinj
  let g : D → closedBall (0 : AxisSpace) 1 := fun d =>
    (hrange.symm.subset (hsrcR d)).choose
  have hg : ∀ d, φ (g d) = src d := fun d => (hrange.symm.subset (hsrcR d)).choose_spec
  let g' : D → closedBall (0 : AxisSpace) 1 := fun d =>
    ⟨ringCoord n (J d.1) (coord d), mem_closedBall_zero_iff.2 (norm_ringCoord_le n _ _)⟩
  have hg' : ∀ d, φ (g' d) = tgt d := fun d => hφ _ _ _ rfl
  have hcoord : Continuous coord := continuous_sigma fun z => by
    refine (continuous_pi fun c => ?_).subtype_mk _
    have hc : ∀ a, Continuous fun w => (renamePoint (ρ z) w : stdSimplex ℝ (Fin 4)).1 a := fun a =>
      (continuous_apply a).comp (continuous_subtype_val.comp (continuous_renamePoint _))
    show Continuous fun w => (if c = K z then 0 else (renamePoint (ρ z) w).1 c) +
      (renamePoint (ρ z) w).1 (K z) * y.1 c
    refine Continuous.add ?_ ((hc _).mul continuous_const)
    split_ifs
    exacts [continuous_const, hc c]
  have hsrc : Continuous src := continuous_sigma fun z => continuous_tetMap Z.quasiRegular z.1
  have hgc : Continuous g := hemb.continuous_iff.2 (hsrc.congr fun d => (hg d).symm)
  have hgc' : Continuous g' := hemb.continuous_iff.2 (by
    refine Continuous.congr ?_ fun d => (hg' d).symm
    exact continuous_sigma fun z => (continuous_flagPoint hT (flagAt φ₀ (J z))).comp
      (hcoord.comp continuous_sigmaMk))
  have hgs : Function.Surjective g := fun u => by
    obtain ⟨z, hz, w, hw⟩ := hR.exists_tetMap_eq (hrange.subset (mem_range_self u) : φ u ∈ R)
    exact ⟨⟨⟨z, hz⟩, w⟩, hemb.injective ((hg _).trans hw)⟩
  have hgs' : Function.Surjective g' := fun u => by
    obtain ⟨d, hd⟩ := hsurj (φ u) (hrange.subset (mem_range_self u))
    exact ⟨d, hemb.injective ((hg' d).trans hd)⟩
  have hφR : ∀ u, φ u ∈ R := fun u => hrange.subset (mem_range_self u)
  have hopen := isOpen_image_openStar hemb.injective hrange hφ
  have hfix : ∀ d, ‖(g d : AxisSpace)‖ = 1 → g' d = g d := by
    intro d hd
    refine hemb.injective ((hg' d).trans ((hW (htgtR d) (hsrcR d) ?_).trans (hg d).symm))
    have hd' := mt (norm_lt_one_iff hemb.injective hφ (hsrcR d) (hg d)).2
      (by rw [hd]; exact lt_irrefl 1)
    have he := hbd (src d) (hsrcR d) <| (not_and_or.1 hd').imp
      (fun h => le_antisymm (not_lt.1 h) (pointWeight_mem_Icc _ _ _).1)
      fun h => le_antisymm (not_lt.1 h) (pointWeight_mem_Icc _ _ _).1
    have hm0 : pointWeight hT (src d) m = 0 := by
      obtain ⟨t, x, hx⟩ := exists_tetMap_eq hT (src d)
      rw [← hx]
      exact pointWeight_tetMap_of_ne hT (hm t) x
    rw [hWtgt, he]
    funext c
    rw [starWeight, hm0, zero_mul, add_zero]
    split_ifs with hc
    exacts [hc ▸ hm0.symm, rfl]
  have : CompactSpace (closedBall (0 : AxisSpace) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_subdivisions
    (Homeomorph.refl (closedBall (0 : AxisSpace) 1)) hemb.continuous
    (fun _ _ _ h => hemb.injective h) hopen hgc hgc' hgs hgs'
    (fun d e => ⟨fun h => hemb.injective (by
        rw [hg', hg']; exact (hiff d e).1 (by rw [← hg, ← hg, h])),
      fun h => hemb.injective (by
        rw [hg, hg]; exact (hiff d e).2 (by rw [← hg', ← hg', h]))⟩)
    hfix
  refine ⟨H, hH, hH0, fun z hz w x hx he => ?_, fun q hq => ?_⟩
  · set d : D := ⟨⟨z, hz⟩, w⟩
    refine (congrArg (H 1) (hg d)).symm.trans ((hH1 d).trans ((hg' d).trans ?_))
    exact hW (htgtR d) hx ((hWtgt d).trans he.symm)
  · exact hHfix 1 q fun ⟨u, hu, hq'⟩ =>
      hq (hq' ▸ hφR u) ((norm_lt_one_iff hemb.injective hφ (hq' ▸ hφR u) hq').1 hu)

/-- **Cones from a new vertex become a starring.** If a linked triangulation agrees with `X` off
the embedded star of an edge and consists there of the cones from a new vertex, an isotopy carries
it to `X` starred at the point of the edge. -/
theorem exists_starring_of_cones [T2Space M] {X Z : LinkedTriangulation M}
    {φ₀ : X.tri.Tet × Perm (Fin 4)} (hn : 3 ≤ ringLength φ₀)
    (hinj : Set.InjOn (ringVertex X.quasiRegular φ₀) (Set.Iio (ringLength φ₀)))
    {y : stdSimplex ℝ (Fin 4)} (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0) (hy0 : 0 < y.1 0)
    (hy1 : 0 < y.1 1) {m : M} (hm : ∀ t a, cornerPoint X.quasiRegular t a ≠ m)
    (hR : IsRegion Z.quasiRegular (ringSet X.quasiRegular φ₀))
    (hZ : Set.InjOn (pointWeight Z.quasiRegular) (ringSet X.quasiRegular φ₀))
    (hcell : ∀ z ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀),
      ∃ c ∈ coneCells (ringLength φ₀),
      Set.range (cornerPoint Z.quasiRegular z) = ringName X.quasiRegular φ₀ m '' ↑c)
    (htet : ∀ c ∈ coneCells (ringLength φ₀),
      ∃ z ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀),
      Set.range (cornerPoint Z.quasiRegular z) = ringName X.quasiRegular φ₀ m '' ↑c)
    (hoff : AgreesOff X Z (ringSet X.quasiRegular φ₀))
    (hbd : ∀ q ∈ ringSet X.quasiRegular φ₀,
      (pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0)) = 0 ∨
        pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)) = 0) →
          pointWeight Z.quasiRegular q = pointWeight X.quasiRegular q)
    (hcarOut : ∀ q ∉ ringSet X.quasiRegular φ₀, q ∈ Z.carrier ↔ q ∈ X.carrier)
    (hcarIn : ∀ q ∈ ringSet X.quasiRegular φ₀, ∀ x ∈ ringSet X.quasiRegular φ₀,
      pointWeight X.quasiRegular x =
        starWeight X.quasiRegular φ₀ m y (pointWeight Z.quasiRegular q) →
          (q ∈ Z.carrier ↔ x ∈ X.carrier)) :
    ∃ Y, Z.IsIsotopicTo Y ∧ X.IsStarring (flagPoint X.quasiRegular φ₀ y) Y := by
  classical
  set hT := X.quasiRegular with hhT
  obtain ⟨H, hH, hH0, hin, hout⟩ := exists_isotopy_of_cones hn hinj hy2 hy3 hy0 hy1 hm hR hZ hcell
    htet hbd
  -- where a point of a cone goes
  have hmove : ∀ z ∈ cellsIn Z.quasiRegular (ringSet hT φ₀), ∃ (i : ℕ) (k : Fin 4)
      (ρ : Perm (Fin 4)), (k = 0 ∨ k = 1) ∧ ∀ w, pointWeight hT
          (flagPoint hT (flagAt φ₀ i) (centreSubst k y (renamePoint ρ w))) =
          starWeight hT φ₀ m y (pointWeight Z.quasiRegular (tetMap Z.quasiRegular z w)) ∧
        H 1 (tetMap Z.quasiRegular z w) =
          flagPoint hT (flagAt φ₀ i) (centreSubst k y (renamePoint ρ w)) := fun z hz => by
    obtain ⟨c, hc, hzc⟩ := hcell z hz
    obtain ⟨i, k, hk, hV⟩ := exists_coneVertices_eq hT φ₀ m hc
    obtain ⟨ρ, hρ⟩ := exists_perm_of_range_eq Z.quasiRegular (hV.trans hzc.symm)
    refine ⟨i, k, ρ, hk, fun w => ?_⟩
    have he := pointWeight_centreSubst Z.quasiRegular hy2 hy3 hm hk hρ w
    exact ⟨he, hin z hz w _ (flagPoint_mem_ringSet hT φ₀ i _) he⟩
  have hcar : ∀ q, H 1 q ∈ X.carrier ↔ q ∈ Z.carrier := by
    intro q
    by_cases hq : q ∈ ringSet hT φ₀
    · obtain ⟨z, hz, w, rfl⟩ := hR.exists_tetMap_eq hq
      obtain ⟨i, k, ρ, -, h⟩ := hmove z hz
      rw [(h w).2]
      exact (hcarIn _ hq _ (flagPoint_mem_ringSet hT φ₀ i _) (h w).1).symm
    · rw [hout q fun h => absurd h hq]
      exact (hcarOut q hq).symm
  refine ⟨Z.image (H 1), Z.isIsotopicTo_image hH hH0, ?_, fun z => ?_⟩
  · rw [carrier_image]
    ext q
    obtain ⟨q, rfl⟩ := (H 1).surjective q
    rw [(H 1).injective.mem_set_image, hcar]
  by_cases hz : z ∈ cellsIn Z.quasiRegular (ringSet hT φ₀)
  · obtain ⟨i, k, ρ, hk, h⟩ := hmove z hz
    refine ⟨_, ⟨(flagAt φ₀ i).1, .inr ⟨renamePoint (flagAt φ₀ i).2 y, (flagAt φ₀ i).2 k,
      flagPoint_flagAt_of_axis hT φ₀ hy2 hy3 _, ?_, rfl⟩⟩, (flagAt φ₀ i).2 * ρ, fun w => ?_⟩
    · show y.1 ((flagAt φ₀ i).2.symm ((flagAt φ₀ i).2 k)) ≠ 0
      rw [Equiv.symm_apply_apply]
      rcases hk with rfl | rfl
      exacts [hy0.ne', hy1.ne']
    · refine (Z.tetMap_image (H 1) z w).trans ?_
      rw [(h w).2, flagPoint, renamePoint_centreSubst, renamePoint_renamePoint]
      rfl
  · obtain ⟨t, τ, hτ⟩ := hoff.symm (isRegion_ringSet hT φ₀) z hz
    have ht : t ∉ cellsIn hT (ringSet hT φ₀) := notMem_cellsIn_of_tetMap_eq hz hτ
    rw [cellsIn_ringSet] at ht
    refine ⟨_, ⟨t, .inl ⟨rfl, fun v hv => ht ?_⟩⟩, τ, fun w => ?_⟩
    · exact mem_ringTets_of_tetMap_eq hT φ₀ (i := 0) hy0 hy1 (hv.trans rfl)
    · refine (Z.tetMap_image (H 1) z w).trans ?_
      rw [hτ]
      exact hout _ fun hq h => ht (mem_ringTets_of_pointWeight_pos hq h.1 h.2 rfl)

end LinkedTriangulation

end SpineCalculus

end
