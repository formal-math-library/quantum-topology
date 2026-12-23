import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermCells
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceCover
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceEdges
import Canon.Other.Proofs.Lemmas.Knot.Polygon.NodeArcs
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Motion

/-!
# Cells of a germ from two layouts

A germ carries the routes of one layout onto those of another, nodes to nodes, and has its strips
in the carried surfaces. The meshes hold all vertices of both routes. So the cells of the two
layouts, the carried ones mirrored, refine to cells of the germ, whose edges of the link end at
even nodes, and between nodes the arcs of the carried routes are those of the fixed ones.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_isGermCells_layoutCells`
* `Canon.LinkDiagram.PathDrawing.image_curve_Icc`
-/

noncomputable section

open Set Function

namespace Canon.Flyping.FrameCells.IsImage

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {G : E → E} {S S' : FrameCells F E}

/-- The over end of an edge is carried to the over end. -/
theorem link_zero_eq (h : IsImage G S S') (k : C × Bool) : S'.link k 0 = G (S.link k 0) := by
  rw [S'.link_zero, S.link_zero, h.axis_zero]

/-- The under end of an edge is carried to the under end. -/
theorem link_last_eq (h : IsImage G S S') (k : C × Bool) :
    S'.link k (S'.linkLength k) = G (S.link k (S.linkLength k)) := by
  rw [S'.link_last, S.link_last, h.axis_last]

end Canon.Flyping.FrameCells.IsImage

namespace Canon.LinkDiagram.PathDrawing

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- The curves of the polygons are injective up to their period and disjoint. -/
theorem curve_inj {i j : Fin P.numPolygons} {s t : ℝ}
    (h : Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0) s =
      Polygon.curve (P.size j) (P.polygon j) (Polygon.uniformTime (P.size j)) (max · 0) t) :
    i = j ∧ ∃ m : ℤ, t = s + m := by
  have hτ := fun i => Polygon.isTimed_uniformTime (P.size_pos i) (P.polygon_size i)
  obtain rfl : i = j := by
    by_contra hij
    have hmem : ∀ k u, Polygon.curve (P.size k) (P.polygon k) (Polygon.uniformTime (P.size k))
        (max · 0) u ∈ Polygon.pointSet (P.size k) (P.polygon k) := fun k u =>
      (Polygon.range_curve_max_uniformTime (hτ k)).subset (mem_range_self u)
    exact (P.disjoint_pointSet hij).ne_of_mem (hmem i s) (hmem j t) h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq.1 ((P.isEmbedded_polygon i).coe_eq_of_curve_max_eq (hτ i) h))
  exact ⟨rfl, n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩

/-- A vertex is passed at the fraction of its number in the size. -/
theorem curve_div (i : Fin P.numPolygons) (k : ℕ) :
    Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0)
      ((k : ℝ) / P.size i) = P.polygon i k := by
  have h := Polygon.curve_max_uniformTime
    (Polygon.isTimed_uniformTime (P.size_pos i) (P.polygon_size i)) (k : ℤ)
    (left_mem_Icc.2 (zero_le_one (α := ℝ)))
  simp only [Int.cast_natCast, add_zero, sub_zero, one_smul, zero_smul] at h
  rw [h, ← Int.natCast_mod, Int.toNat_natCast]
  exact congrArg P.point (P.place_mod i k)

variable {D' : LinkDiagram} (P' : D'.PathDrawing) (σ : Fin P'.numPolygons ≃ Fin P.numPolygons)
  (a' a : Fin P'.numPolygons → ℕ) {χ : Fin P'.numPolygons → ℝ → ℝ}
  (hχc : ∀ i, Continuous (χ i)) (hχm : ∀ i, StrictMono (χ i))
  (hχp : ∀ i t, χ i (t + 1) = χ i t + 1) {N : ℕ}

include hχc hχm hχp

/-- **The segments between nodes cover the polygons** when all vertices are nodes. -/
theorem mem_iUnion_pointSet_iff (hN : N ≠ 0)
    (hcorner : ∀ i, ∀ j : ℤ, ∃ k : ℤ, χ i (k / N) + (a i : ℝ) / P.size (σ i) = j / P.size (σ i))
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ ⋃ i, Polygon.pointSet (P.size i) (P.polygon i) ↔ ∃ i, ∃ k : ℤ, y ∈ segment ℝ
      (Polygon.curve (P.size (σ i)) (P.polygon (σ i)) (Polygon.uniformTime (P.size (σ i)))
        (max · 0) (χ i (k / N) + (a i : ℝ) / P.size (σ i)))
      (Polygon.curve (P.size (σ i)) (P.polygon (σ i)) (Polygon.uniformTime (P.size (σ i)))
        (max · 0) (χ i ((k + 1) / N) + (a i : ℝ) / P.size (σ i))) := by
  rw [← σ.surjective.iUnion_comp, mem_iUnion]
  refine exists_congr fun i => ?_
  have hm : StrictMono fun t => χ i t + (a i : ℝ) / P.size (σ i) := (hχm i).add_const _
  rw [← Polygon.range_chordPolygon_comp
    (Polygon.isTimed_uniformTime (P.size_pos _) (P.polygon_size _))
    (χ := fun t => χ i t + (a i : ℝ) / P.size (σ i)) ((hχc i).add continuous_const) hm
    (fun t => by simp only [hχp]; ring) hN (hcorner i)]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⌊(N : ℝ) * s⌋, ?_⟩
    rw [segment_eq_image]
    exact ⟨Int.fract ((N : ℝ) * s), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  · rintro ⟨k, hk⟩
    rw [segment_eq_image] at hk
    obtain ⟨b, hb, rfl⟩ := hk
    exact ⟨((k : ℝ) + b) / N, chordPolygon_eq hN _ k hb⟩

/-- **The arcs between nodes**: carried polygons run along the fixed ones. -/
theorem image_curve_Icc (G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hN : 2 < N)
    (himage : G '' (⋃ i, Polygon.pointSet (P'.size i) (P'.polygon i)) =
      ⋃ i, Polygon.pointSet (P.size i) (P.polygon i))
    (hnode : ∀ i, ∀ k : ℤ,
      G (Polygon.curve (P'.size i) (P'.polygon i) (Polygon.uniformTime (P'.size i)) (max · 0)
        ((k : ℝ) / N + (a' i : ℝ) / P'.size i)) =
      Polygon.curve (P.size (σ i)) (P.polygon (σ i)) (Polygon.uniformTime (P.size (σ i)))
        (max · 0) (χ i (k / N) + (a i : ℝ) / P.size (σ i)))
    (i : Fin P'.numPolygons) {k l : ℤ} (hkl : k ≤ l) :
    G '' (Polygon.curve (P'.size i) (P'.polygon i) (Polygon.uniformTime (P'.size i)) (max · 0) ''
      Icc ((k : ℝ) / N + (a' i : ℝ) / P'.size i) ((l : ℝ) / N + (a' i : ℝ) / P'.size i)) =
    Polygon.curve (P.size (σ i)) (P.polygon (σ i)) (Polygon.uniformTime (P.size (σ i)))
        (max · 0) ''
      Icc (χ i (k / N) + (a i : ℝ) / P.size (σ i))
        (χ i (l / N) + (a i : ℝ) / P.size (σ i)) := by
  have hτ := fun i => Polygon.isTimed_uniformTime (P.size_pos i) (P.polygon_size i)
  have hτ' := fun i => Polygon.isTimed_uniformTime (P'.size_pos i) (P'.polygon_size i)
  let c : Fin P'.numPolygons → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    G (Polygon.curve (P'.size i) (P'.polygon i) (Polygon.uniformTime (P'.size i)) (max · 0)
      (t + (a' i : ℝ) / P'.size i))
  let d : Fin P'.numPolygons → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    Polygon.curve (P.size (σ i)) (P.polygon (σ i)) (Polygon.uniformTime (P.size (σ i)))
      (max · 0) (χ i t + (a i : ℝ) / P.size (σ i))
  have hc : ∀ i, range (c i) = G '' Polygon.pointSet (P'.size i) (P'.polygon i) := fun i => by
    rw [← Polygon.range_curve_max_uniformTime (hτ' i), ← range_comp]
    exact (Equiv.addRight ((a' i : ℝ) / P'.size i)).surjective.range_comp (G ∘ _)
  have hd : ∀ i, range (d i) = Polygon.pointSet (P.size (σ i)) (P.polygon (σ i)) := fun i => by
    rw [← Polygon.range_curve_max_uniformTime (hτ (σ i))]
    refine subset_antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
    rintro _ ⟨t, rfl⟩
    have hint : ∀ (x : ℝ) (j : ℤ), χ i (x + j) = χ i x + j := fun x j => by
      have := (show Periodic (fun x => χ i x - x) 1 from fun x => by simp only [hχp]; ring).int_mul
        j x
      simp only [mul_one] at this
      linarith
    set y := t - (a i : ℝ) / P.size (σ i) with hy
    obtain ⟨u, hu⟩ : y ∈ range (χ i) := intermediate_value_univ _ _ (hχc i)
      (show y ∈ Icc (χ i (⌊y - χ i 0⌋ : ℝ)) (χ i ((⌊y - χ i 0⌋ + 1 : ℤ) : ℝ)) by
        constructor
        · rw [← zero_add (⌊y - χ i 0⌋ : ℝ), hint]
          linarith [Int.floor_le (y - χ i 0)]
        · rw [← zero_add (((⌊y - χ i 0⌋ + 1 : ℤ)) : ℝ), hint]
          push_cast
          linarith [Int.lt_floor_add_one (y - χ i 0)])
    exact ⟨u, by simp only [d, hu, hy, sub_add_cancel]⟩
  have key := image_Icc_eq_of_nodes (c := c) (d := d)
    (fun i => G.continuous.comp ((hτ' i).continuous_curve.comp (by fun_prop)))
    (fun i => (hτ (σ i)).continuous_curve.comp (g := Polygon.curve _ _ _ (max · 0))
      (f := fun t => χ i t + (a i : ℝ) / P.size (σ i)) ((hχc i).add continuous_const))
    (fun i t => by
      show G (Polygon.curve _ _ _ _ _) = G (Polygon.curve _ _ _ _ _)
      rw [add_right_comm t 1, Polygon.curve_periodic])
    (fun i t => by
      show Polygon.curve _ _ _ _ _ = Polygon.curve _ _ _ _ _
      rw [hχp, add_right_comm _ (1 : ℝ), Polygon.curve_periodic])
    (fun i j s t hst => by
      obtain ⟨rfl, m, hm⟩ := P'.curve_inj (G.injective hst)
      exact ⟨rfl, m, by linarith⟩)
    (fun i j s t hst => by
      obtain ⟨hij, m, hm⟩ := P.curve_inj hst
      obtain rfl := σ.injective hij
      refine ⟨rfl, m, (hχm i).injective ?_⟩
      have := (show Periodic (fun x => χ i x - x) 1 from fun x => by simp only [hχp]; ring).int_mul
        m s
      simp only [mul_one] at this
      linarith)
    (by
      rw [iUnion_congr hc, iUnion_congr hd, ← image_iUnion, himage]
      exact (σ.surjective.iUnion_comp _).symm)
    hN hnode i hkl
  have hm : Monotone fun t => χ i t + (a i : ℝ) / P.size (σ i) := (hχm i).monotone.add_const _
  have h2 := ContinuousOn.image_Icc_of_monotoneOn
    (f := fun t => χ i t + (a i : ℝ) / P.size (σ i)) (a := (k : ℝ) / N) (b := (l : ℝ) / N)
    (by gcongr) ((hχc i).add continuous_const).continuousOn (hm.monotoneOn _)
  rw [← h2, ← image_add_const_Icc, image_image, image_image, image_image]
  exact key

end Canon.LinkDiagram.PathDrawing

namespace Canon.UnorientedDiagram.Layout.IsValid

open Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A time moved by a start and counted in whole steps is a node if all vertices are. -/
private theorem exists_node {n a N : ℕ} {χ : ℝ → ℝ} (hn : 0 < n)
    (hχ : ∀ j : ℤ, ∃ k : ℤ, χ (2 * k / N) = j / n) (j : ℤ) :
    ∃ k : ℤ, χ ((2 * k : ℤ) / N) + (a : ℝ) / n = j / n := by
  obtain ⟨k, hk⟩ := hχ (j - a)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  exact ⟨k, by push_cast; rw [hk]; push_cast; field_simp; ring⟩

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid) {E : LinkDiagram}
  (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))
  (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
  (hred : (Frame.ofDiagram h).IsReduced)

include hP hsph hred

/-- The white cells of a layout are the surfaces over its white regions. -/
theorem iUnion_white_layoutCells :
    ⋃ k, ⋃ t ∈ (hP.layoutCells h hsph hred).white k, convexHull ℝ (t : Set Space) =
      ⋃ q, P.regionSpace (P.whiteSquare q) := by
  simp [layoutCells, whiteFace, regionSpace]

/-- The black cells of a layout are the surfaces over its black regions. -/
theorem iUnion_black_layoutCells :
    ⋃ k, ⋃ t ∈ (hP.layoutCells h hsph hred).black k, convexHull ℝ (t : Set Space) =
      ⋃ q, P.regionSpace (P.blackSquare q) := by
  simp [layoutCells, blackFace, regionSpace]

/-- The link of the cells of a layout is the union of the polygons of its routes. -/
theorem linkSet_layoutCells_eq_pointSet :
    (hP.layoutCells h hsph hred).linkSet = ⋃ i, Polygon.pointSet
      ((hP.routeDrawing e r hedge).size i) ((hP.routeDrawing e r hedge).polygon i) :=
  (hP.linkSet_layoutCells h hsph hred).trans (hP.iUnion_pointSet_routeDrawing e r hedge).symm

/-- **The link steps at even nodes**: when all vertices of the components are at even nodes, so
are the points of the edges of the link. -/
theorem exists_even_node {ι : Type*} (σ : ι ≃ Fin (hP.routeDrawing e r hedge).numPolygons)
    (a : ι → ℕ) {χ : ι → ℝ → ℝ} {N : ℕ}
    (hχ : ∀ i, ∀ j : ℤ, ∃ k : ℤ, χ i (2 * k / N) = j / (hP.routeDrawing e r hedge).size (σ i))
    {k : Fin D.numCrossings × Bool} {j : ℕ}
    (hj : j ≤ (hP.layoutCells h hsph hred).linkLength k) :
    ∃ i, ∃ m : ℤ, (hP.layoutCells h hsph hred).link k j =
      Polygon.curve ((hP.routeDrawing e r hedge).size (σ i))
        ((hP.routeDrawing e r hedge).polygon (σ i))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (σ i))) (max · 0)
        (χ i ((2 * m : ℤ) / N) + (a i : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) := by
  obtain ⟨w, rfl⟩ := (linkEdge_bijective e r hedge h).surjective k
  obtain ⟨i₀, m, -, hm⟩ := (hP.routeDrawing e r hedge).exists_place
    ((hP.routeDrawing e r hedge).atVisit w)
  obtain ⟨i, rfl⟩ := σ.surjective i₀
  have hex : ∃ n, (hP.layoutCells h hsph hred).link (linkEdge e r w) j =
      (hP.routeDrawing e r hedge).polygon (σ i) n := by
    rcases Bool.eq_false_or_eq_true (startsOver e r w) with hs | hs
    · exact ⟨m + j, by rw [hP.polygon_eq_link e r hedge h hsph hred hm hj, if_pos hs]⟩
    · exact ⟨m + ((hP.layoutCells h hsph hred).linkLength (linkEdge e r w) - j), by
        rw [hP.polygon_eq_link e r hedge h hsph hred hm (Nat.sub_le _ _),
          if_neg (by simp [hs]), Nat.sub_sub_self hj]⟩
  obtain ⟨n, hn⟩ := hex
  obtain ⟨k, hk⟩ := exists_node (a := a i) ((hP.routeDrawing e r hedge).size_pos _) (hχ i) n
  exact ⟨i, k, by rw [hn, hk, Int.cast_natCast, (hP.routeDrawing e r hedge).curve_div]⟩

variable {D' : UnorientedDiagram} {P' : D'.Layout} (hP' : P'.IsValid) {E' : LinkDiagram}
  (e' : Fin E'.numCrossings ≃ Fin D'.numCrossings) (r' : Fin E'.numCrossings → Bool)
  (hedge' : ∀ x, slotEquiv e' r' (E'.edge x) =
    D'.edge (slotEquiv (D := E'.toUnorientedDiagram) e' r' x))
  (h' : D'.IsAlternating) (hsph' : (Frame.ofDiagram h').IsSpherical)
  (hred' : (Frame.ofDiagram h').IsReduced)
  (σ : Fin (hP'.routeDrawing e' r' hedge').numPolygons ≃
    Fin (hP.routeDrawing e r hedge).numPolygons)
  (a' a : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℕ)
  {χ : Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℝ → ℝ}
  (hχc : ∀ i, Continuous (χ i)) (hχm : ∀ i, StrictMono (χ i))
  (hχp : ∀ i t, χ i (t + 1) = χ i t + 1) {N : ℕ} [NeZero N] (hN2 : 2 < N)
  (htarget : ∀ i, ∀ j : ℤ, ∃ k : ℤ,
    χ i (2 * k / N) = j / (hP.routeDrawing e r hedge).size (σ i))
  (G : Space ≃ₜ Space)
  (himage : G '' (⋃ i, Polygon.pointSet ((hP'.routeDrawing e' r' hedge').size i)
      ((hP'.routeDrawing e' r' hedge').polygon i)) =
    ⋃ i, Polygon.pointSet ((hP.routeDrawing e r hedge).size i)
      ((hP.routeDrawing e r hedge).polygon i))
  (hnode : ∀ i, ∀ k : ℤ,
    G (Polygon.curve ((hP'.routeDrawing e' r' hedge').size i)
      ((hP'.routeDrawing e' r' hedge').polygon i)
      (Polygon.uniformTime ((hP'.routeDrawing e' r' hedge').size i)) (max · 0)
      ((k : ℝ) / N + (a' i : ℝ) / (hP'.routeDrawing e' r' hedge').size i)) =
    Polygon.curve ((hP.routeDrawing e r hedge).size (σ i))
      ((hP.routeDrawing e r hedge).polygon (σ i))
      (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (σ i))) (max · 0)
      (χ i (k / N) + (a i : ℝ) / (hP.routeDrawing e r hedge).size (σ i)))

variable {Z : Finset (Fin (hP'.routeDrawing e' r' hedge').numPolygons × Fin N)}
  {S : Bool → Fin (hP'.routeDrawing e' r' hedge').numPolygons → ℤ → Space}

include hred' hχc hχm hχp hN2 htarget himage hnode in
/-- **Cells of a germ from layouts.** The cells of the layouts refine to cells of the germ, and
the ends of their edges of the link are at even nodes. -/
theorem exists_isGermCells_layoutCells (hN : Even N)
    (hsource : ∀ i, ∀ j : ℤ, ∃ k : ℤ,
      ((2 * k : ℝ) / N) = j / (hP'.routeDrawing e' r' hedge').size i)
    (hS : ∀ c i, Periodic (S c i) (N : ℤ)) (p : Fin (hP'.routeDrawing e' r' hedge').numPolygons →
      ℤ → Space)
    (hp : ∀ i, ∀ k : ℤ, p i k = Polygon.curve ((hP.routeDrawing e r hedge).size (σ i))
      ((hP.routeDrawing e r hedge).polygon (σ i))
      (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (σ i))) (max · 0)
      (χ i (k / N) + (a i : ℝ) / (hP.routeDrawing e r hedge).size (σ i)))
    (hΓ : IsStraightComplex (stripTriangles Z) (stripVertices Z p S))
    (hG : IsPiecewiseAffineOn G univ)
    (hstrip : ∀ (c t : Bool) x,
      convexHull ℝ (stripVertices Z p S '' (stripTriangle Z c t x : Set (StripVertex Z))) ⊆
        G '' ⋃ q, P'.regionSpace (bif c then P'.blackSquare q else P'.whiteSquare q)) :
    ∃ (A : FrameCells (Frame.ofDiagram h) Space) (B : FrameCells (Frame.ofDiagram h').mirror Space),
      (hP.layoutCells h hsph hred).IsImage id A ∧
      (hP'.layoutCells h' hsph' hred').mirror.IsImage G B ∧ IsGermCells Z p S A B ∧
      (∀ k, (∃ i m, Even m ∧ A.link k 0 = p i m) ∧
        ∃ i m, Even m ∧ A.link k (A.linkLength k) = p i m) ∧
      ∀ k, (∃ i m, Even m ∧ B.link k 0 = p i m) ∧
        ∃ i m, Even m ∧ B.link k (B.linkLength k) = p i m := by
  let Q := hP.routeDrawing e r hedge
  let A₀ := hP.layoutCells h hsph hred
  let B₀ := hP'.layoutCells h' hsph' hred'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hτ := fun i => Polygon.isTimed_uniformTime (Q.size_pos i) (Q.polygon_size i)
  have hpper : ∀ i, Periodic (p i) (N : ℤ) := fun i k => by
    rw [hp, hp, Int.cast_add, Int.cast_natCast, add_div, div_self hN0, hχp,
      add_right_comm _ (1 : ℝ), Polygon.curve_periodic]
  have hcorner : ∀ i, ∀ j : ℤ, ∃ k : ℤ,
      χ i (k / N) + (a i : ℝ) / Q.size (σ i) = j / Q.size (σ i) := fun i j =>
    let ⟨k, hk⟩ := exists_node (a := a i) (Q.size_pos _) (htarget i) j
    ⟨2 * k, hk⟩
  have hrev : B₀.mirror.linkSet = B₀.linkSet := B₀.linkSet_mirror
  have hlink : G '' B₀.mirror.linkSet = A₀.linkSet := by
    rw [hrev, hP'.linkSet_layoutCells_eq_pointSet e' r' hedge' h' hsph' hred', himage,
      ← hP.linkSet_layoutCells_eq_pointSet e r hedge h hsph hred]
  have hcore : ∀ y, y ∈ A₀.linkSet ↔ ∃ i, ∃ k : ℤ, y ∈ segment ℝ (p i k) (p i (k + 1)) := by
    intro y
    rw [hP.linkSet_layoutCells_eq_pointSet e r hedge h hsph hred]
    refine (Q.mem_iUnion_pointSet_iff (hP'.routeDrawing e' r' hedge') σ a hχc hχm hχp
      (NeZero.ne N) hcorner y).trans ?_
    simp only [hp, Int.cast_add, Int.cast_one]
    rfl
  have hsub : ∀ c, stripSpace Z p S c ⊆
      G '' ⋃ q, P'.regionSpace (bif c then P'.blackSquare q else P'.whiteSquare q) := fun c =>
    iUnion_subset fun z => hstrip c z.1 z.2
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_isGermCells (p := p) (S := S) hN hΓ hN2
    (fun i => ⟨hpper i, fun c => hS c i⟩) A₀ B₀.mirror
    hred'.mirror G (hG.mono (subset_univ _)) hlink hcore
    ((hsub true).trans_eq (congrArg _ (hP'.iUnion_black_layoutCells h' hsph' hred').symm))
    ((hsub false).trans_eq (congrArg _ (Eq.trans (hP'.iUnion_white_layoutCells h' hsph' hred').symm
      (Frame.flip.surjective.iUnion_comp
        fun k => ⋃ t ∈ B₀.white k, convexHull ℝ (t : Set Space)).symm)))
  refine ⟨A, B, hA, hB, hAB, fun k => ?_, fun k => ?_⟩
  · have key : ∀ j ≤ A₀.linkLength k, ∃ i m, Even m ∧ A₀.link k j = p i m := fun j hj => by
      obtain ⟨i, m, hm⟩ := hP.exists_even_node e r hedge h hsph hred σ a htarget hj
      exact ⟨i, 2 * m, even_two_mul m, by rw [hp]; exact hm⟩
    rw [hA.link_zero_eq, hA.link_last_eq]
    exact ⟨key _ (Nat.zero_le _), key _ le_rfl⟩
  · have key : ∀ j ≤ B₀.mirror.linkLength k, ∃ i m, Even m ∧ G (B₀.mirror.link k j) = p i m :=
      fun j _ => by
      obtain ⟨i, m, hm⟩ := hP'.exists_even_node e' r' hedge' h' hsph' hred' (Equiv.refl _) a'
        (χ := fun _ t => t) hsource
        (k := (Frame.ofDiagram h').mirror.under k)
        (Nat.sub_le (B₀.linkLength ((Frame.ofDiagram h').mirror.under k)) j)
      refine ⟨i, 2 * m, even_two_mul m, ?_⟩
      rw [hp, ← hnode]
      exact congrArg G hm
    rw [hB.link_zero_eq, hB.link_last_eq]
    exact ⟨key _ (Nat.zero_le _), key _ le_rfl⟩

end Canon.UnorientedDiagram.Layout.IsValid
