/-
A polygon of a refined pair as a polygon of the pair that it refines.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel
import Canon.Lemmas.Sutured.Decomposition.Refinement

/-!
# Polygons of a refinement

A function constant on the regions of a pair does not jump along the curves added by a
refinement.  So where it is the indicator of a polygon of the refined pair it is that of the same
polygon of the pair: the closures of the regions of value one agree, the points off the refined
pair being dense, and every corner is a crossing of two old curves.

## Main results

* `FloerAnalysis.Cells.CurvePair.Refinement.isPolygonDisc`: the polygon of the coarse pair.
* `FloerAnalysis.Cells.CurvePair.Refinement.ncard_corners`: it has as many corners.
-/

noncomputable section

open Set Filter Topology HeegaardFloer

namespace FloerAnalysis.Cells.CurvePair.Refinement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {P₀ : CurvePair S d} {P : CurvePair S n} {W : Set S} (R : Refinement P₀ P W) {g : S → ℤ}
  (hg : P₀.IsRegionConstant g)
include R hg

/-- The closures of the regions of value one agree. -/
theorem polygonSet_eq : P₀.polygonSet g = P.polygonSet g := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono fun q hq => ⟨R.off_subset hq.1, hq.2⟩)
  rintro q ⟨hq, h1⟩
  exact mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 (P.dense_off q)).and_eventually
    (P₀.eventually_eq_of_mem_off hg hq)).mono fun r hr => ⟨hr.1, hr.2.2.trans h1⟩)

/-- A function constant on the old regions has no corner off the old crossings, and there the
corners of the two pairs agree. -/
theorem isCorner_iff {p : P.Crossing} :
    P.IsCorner g p ↔ ∃ h : (p : S) ∈ P₀.crossings, P₀.IsCorner g ⟨p, h⟩ := by
  by_cases hp : (p : S) ∈ P₀.crossings
  · have heq : ∀ j, P.dartValue g (p, j) = P₀.dartValue g (⟨p, hp⟩, j) := fun j =>
      R.dartValue_eq hg ⟨p, hp⟩ j
    simp only [IsCorner, heq, exists_prop_of_true hp]
  refine iff_of_false ?_ fun h => hp h.1
  rintro ⟨j, hj, hother⟩
  obtain ⟨i, -, he, he'⟩ := R.exists_isExtra hp
  have h1 := R.dartValue_sub_one hg he
  have h2 := R.dartValue_sub_one hg he'
  have key : ∀ a b : ZMod 4, a = b ∨ a = b - 1 ∨ a = b + 2 ∨ a = b + 2 - 1 := by decide
  have hne : ∀ k : ZMod 4, k - 1 ≠ k := by decide
  rcases key j i with rfl | rfl | rfl | rfl
  · exact hother _ (hne _) (h1.trans hj)
  · exact hother _ (hne _).symm (h1.symm.trans hj)
  · exact hother _ (hne _) (h2.trans hj)
  · exact hother _ (hne _).symm (h2.symm.trans hj)

/-- **The polygon of the coarse pair.** -/
theorem isPolygonDisc {e : ℂ → S} (h : P.IsPolygonDisc g e) : P₀.IsPolygonDisc g e where
  const := hg
  zero_or_one q hq := by
    obtain ⟨r, hr, hr'⟩ := ((mem_closure_iff_frequently.1 (P.dense_off q)).and_eventually
      (P₀.eventually_eq_of_mem_off hg hq)).exists
    rw [← hr'.2]
    exact h.zero_or_one r hr
  no_three p := by
    rintro ⟨j, hj, hother⟩
    refine h.no_three ⟨p, R.crossings_subset p.2⟩ ⟨j, ?_, fun k hk => ?_⟩
    · rwa [R.dartValue_eq hg p]
    · rw [R.dartValue_eq hg p, hother k hk]
  continuousOn := h.continuousOn
  injOn := h.injOn
  image_closedBall := by rw [R.polygonSet_eq hg, h.image_closedBall]
  image_sphere := by rw [R.polygonSet_eq hg, h.image_sphere]

/-- **As many corners.** -/
theorem ncard_corners :
    {p : P₀.Crossing | P₀.IsCorner g p}.ncard = {p : P.Crossing | P.IsCorner g p}.ncard := by
  refine ncard_congr (fun p _ => ⟨p, R.crossings_subset p.2⟩)
    (fun p hp => (R.isCorner_iff hg).2 ⟨p.2, hp⟩)
    (fun p q _ _ h => Subtype.ext (congrArg (fun r : P.Crossing => (r : S)) h)) fun p hp => ?_
  obtain ⟨hp₀, hc⟩ := (R.isCorner_iff hg).1 hp
  exact ⟨⟨p, hp₀⟩, hc, Subtype.ext rfl⟩

/-- A tuple without a point inside the refined polygon has none inside the coarse one. -/
theorem notMem_interior_polygonSet {x : SymmetricProductSpace S d}
    {x' : SymmetricProductSpace S n}
    (hx' : SymmetricProductSpace.points x' = SymmetricProductSpace.points x + R.pad)
    (h : ∀ q ∈ SymmetricProductSpace.points x', q ∉ interior (P.polygonSet g)) {q : S}
    (hq : q ∈ SymmetricProductSpace.points x) : q ∉ interior (P₀.polygonSet g) := by
  rw [R.polygonSet_eq hg]
  exact h q (by rw [hx', Multiset.mem_add]; exact Or.inl hq)

end FloerAnalysis.Cells.CurvePair.Refinement
