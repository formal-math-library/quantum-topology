/-
Refining two crossing curve families by further curves of either family.
-/
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Refinements of a curve pair

A surface diagram adds lines to the two families of circles of a diagram, and its regions are
bigons and squares only after that.  A function that is constant on the regions of the circles is
constant on those of the refined pair and does not jump along the added curves.  The index of a
class is a quarter of the signed zeros of a section weighted by its domain plus two point
measures, for every section that fits the circles; a section for the refined pair fits them too,
so the index can be read on the refined pair without comparing the Euler measures of the two.

## Main definitions and results

* `FloerAnalysis.Cells.CurvePair.Refinement`: the added curves, and the fixed points on them.
* `FloerAnalysis.Cells.CurvePair.Refinement.dartValue_flip`: no jump along an added curve.
* `FloerAnalysis.Cells.CurvePair.Refinement.isNiceDomain`: the domain of a class as a nice domain
  of the refined pair.
* `FloerAnalysis.Cells.CurvePair.Refinement.indexSum_eq`: its index sum is four times the index.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}

/-- The pair `P` has the curves of `P₀` in the same families and further curves, on which fixed
points, at crossings with marked corners only, complete every tuple on the tori of `P₀` to one on
the tori of `P`. -/
structure Refinement (P₀ : CurvePair S d) (P : CurvePair S n) (W : Set S) where
  /-- The numbers of the old curves among the new. -/
  index : Bool → Fin d ↪ Fin n
  /-- The old curves are among the new. -/
  curve_eq : ∀ c i, P.curve c (index c i) = P₀.curve c i
  /-- The fixed points. -/
  pad : Multiset S
  /-- The tuples with the fixed points adjoined. -/
  exists_extension : ∀ x ∈ torus (P₀.circles false) ∩ torus (P₀.circles true),
    ∃ z ∈ torus (P.circles false) ∩ torus (P.circles true),
      SymmetricProductSpace.points z = SymmetricProductSpace.points x + pad
  /-- The fixed points have marked corners only. -/
  marked_pad : ∀ e : P.Dart, (e.1 : S) ∈ pad → P.IsMarked W e

namespace Refinement

variable {P₀ : CurvePair S d} {P : CurvePair S n} {W : Set S} (R : Refinement P₀ P W)

/-- A dart along an added curve. -/
def IsExtra (e : P.Dart) : Prop := P.curveIndex e ∉ range (R.index (P.family e))

include R

/-- The old curves lie on the new ones of their family. -/
theorem union_subset (c : Bool) : P₀.union c ⊆ P.union c := by
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  exact mem_iUnion.2 ⟨R.index c i, by rwa [R.curve_eq]⟩

/-- A point off the new curves is off the old. -/
theorem off_subset : P.off ⊆ P₀.off := fun _ hq =>
  P₀.mem_off_iff.2 fun c h => P.mem_off_iff.1 hq c (R.union_subset c h)

/-- An old crossing is a new one. -/
theorem crossings_subset : P₀.crossings ⊆ P.crossings := fun _ hq =>
  ⟨R.union_subset _ hq.1, R.union_subset _ hq.2⟩

/-- A function constant on the old regions is constant on the new. -/
theorem isRegionConstant {f : S → ℤ} (hf : P₀.IsRegionConstant f) : P.IsRegionConstant f :=
  fun q hq r hr => hf q (R.off_subset hq) r (connectedComponentIn_mono q R.off_subset hr)

/-- A point of an added curve is on no old curve of its family. -/
theorem notMem_union_of_notMem_range {c : Bool} {k : Fin n} (hk : k ∉ range (R.index c)) (θ : ℝ) :
    P.path c k θ ∉ P₀.union c := fun h => by
  obtain ⟨i, φ, hφ⟩ := mem_iUnion.1 h |>.imp fun i hi => hi
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective φ
  have h' : P.path c (R.index c i) ψ = P.path c k θ := by
    rw [← hφ, path, R.curve_eq]
  exact hk ⟨i, (P.eq_of_path_eq h').1⟩

/-- An inner point of an added edge is off the old curves. -/
theorem edge_mem_off {e : P.Dart} (he : R.IsExtra e) {u : ℝ} (hu : u ∈ Ioo 0 (P.len e)) :
    P.path (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * u) ∈ P₀.off := by
  rw [P₀.mem_off_iff]
  intro c
  by_cases hc : c = P.family e
  · subst hc
    exact R.notMem_union_of_notMem_range he _
  · intro h
    refine (P.len_spec e).2.2 u hu (P.path_mem_crossings_iff.2 ?_)
    exact Bool.eq_not.2 hc ▸ R.union_subset c h

/-- **No jump along an added curve.**  A function constant on the old regions has the same value
at the two ends of an edge of an added curve. -/
theorem dartValue_flip {f : S → ℤ} (hf : P₀.IsRegionConstant f) {e : P.Dart} (he : R.IsExtra e) :
    P.dartValue f (P.dartMap.flip e) = P.dartValue f e := by
  have hrc := R.isRegionConstant hf
  have hl := (P.len_spec e).1
  set m := P.path (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * (P.len e / 2))
  have hm : m ∈ P₀.off := R.edge_mem_off he ⟨half_pos hl, half_lt_self hl⟩
  have key : ∀ v, P.dartValue f (if v = P.forward e then e else (e.1, e.2 - 1)) = f m := by
    intro v
    have hs := P.side_edge e (u := P.len e / 2) ⟨half_pos hl, half_lt_self hl⟩ v
    set k := if v = P.forward e then e else (e.1, e.2 - 1)
    have hk : P.cornerPoint k ∈ P.cornerRegion k := mem_connectedComponentIn (P.cornerPoint_mem_off k)
    rw [← hs] at hk
    have hnear := P.tendsto_sidePoint (P.family e) (P.curveIndex e)
      (P.angleOf e + sgn (P.forward e) * (P.len e / 2)) v
    obtain ⟨ε, h1, h2⟩ := (hk.2.and
      (hnear.eventually ((P₀.isOpen_regionOf m).mem_nhds (mem_connectedComponentIn hm)))).exists
    rw [dartValue, ← hrc _ hk.1 _ h1, hf m hm _ h2]
  have h1 := key (P.forward e)
  have h2 := key (!P.forward e)
  rw [if_pos rfl] at h1
  rw [if_neg (by simp)] at h2
  rw [h1, ← h2, ← hrc.isFaceConstant (P.dartMap.flip e), P.dartMap_next]
  simp [P.flipDart_flipDart]

/-- The two corners beside an added edge have one value. -/
theorem dartValue_sub_one {f : S → ℤ} (hf : P₀.IsRegionConstant f) {e : P.Dart}
    (he : R.IsExtra e) : P.dartValue f (e.1, e.2 - 1) = P.dartValue f e := by
  rw [← R.dartValue_flip hf he, ← (R.isRegionConstant hf).isFaceConstant (P.dartMap.flip e),
    P.dartMap_next]
  simp [P.flipDart_flipDart]

/-- A crossing of two old curves has the same values at its four corners in both pairs. -/
theorem dartValue_eq {f : S → ℤ} (hf : P₀.IsRegionConstant f) (p : P₀.Crossing) (j : ZMod 4) :
    P.dartValue f (⟨p, R.crossings_subset p.2⟩, j) = P₀.dartValue f (p, j) := by
  have hrc := R.isRegionConstant hf
  set q : P.Crossing := ⟨p, R.crossings_subset p.2⟩
  have key : ∀ i : ZMod 4, endFamily i = false → ∀ v,
      P.dartValue f (if v = P.forward (q, i) then (q, i) else (q, i - 1)) =
        P₀.dartValue f (if v = P₀.forward (p, i) then (p, i) else (p, i - 1)) := by
    intro i hi v
    have hv : P.forward (q, i) = P₀.forward (p, i) := by
      rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
        first | rfl | simp [endFamily] at hi
    have hfam : P.family (q, i) = false ∧ P₀.family (p, i) = false := ⟨hi, hi⟩
    have hP := P.path_angleOf (q, i)
    have hP₀ := P₀.path_angleOf (p, i)
    rw [hfam.1] at hP
    rw [hfam.2] at hP₀
    have heq : P.path false (P.curveIndex (q, i)) (P.angleOf (q, i)) =
        P.path false (R.index false (P₀.curveIndex (p, i))) (P₀.angleOf (p, i)) := by
      rw [hP, path, R.curve_eq]
      exact hP₀.symm
    obtain ⟨hidx, hexp⟩ := P.eq_of_path_eq heq
    obtain ⟨u, h1, h2⟩ :=
      ((hrc.eventually_sidePoint (q, i) v).and (hf.eventually_sidePoint (p, i) v)).exists
    obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
    rw [hfam.1, hidx, hv, R.curve_eq] at h3
    rw [hfam.2] at h4
    rw [hv, ← h3, ← h4]
    simp only [sidePoint, Circle.exp_add, hexp]
  have h0 := key 0 rfl
  have h2 := key 2 rfl
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
  · simpa [forward, endForward] using h0 true
  · simpa [forward, endForward, show (2 : ZMod 4) - 1 = 1 from rfl,
      show (2 : ZMod 4) ≠ 0 by decide] using h2 true
  · simpa [forward, endForward, show (2 : ZMod 4) ≠ 0 by decide] using h2 false
  · simpa [forward, endForward, show (0 : ZMod 4) - 1 = 3 from rfl] using h0 false

/-- At a crossing that is none of the old curves one of the two curves is added. -/
theorem exists_isExtra {p : P.Crossing} (hp : (p : S) ∉ P₀.crossings) :
    ∃ j : ZMod 4, (j = 0 ∨ j = 1) ∧ R.IsExtra (p, j) ∧ R.IsExtra (p, j + 2) := by
  have hsame : ∀ j : ZMod 4,
      P.family (p, j + 2) = P.family (p, j) ∧ P.curveIndex (p, j + 2) = P.curveIndex (p, j) := by
    intro j
    have : endFamily (j + 2) = endFamily j := by revert j; decide
    exact ⟨this, by simp only [curveIndex, family, this]⟩
  by_contra hno
  push Not at hno
  have hold : ∀ j : ZMod 4, (j = 0 ∨ j = 1) → (p : S) ∈ P₀.union (P.family (p, j)) := by
    intro j hj
    have hmem : P.curveIndex (p, j) ∈ range (R.index (P.family (p, j))) := by
      by_contra hx
      refine hno j hj hx ?_
      unfold IsExtra
      rwa [(hsame j).1, (hsame j).2]
    obtain ⟨i, hi⟩ := hmem
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [← R.curve_eq, hi]
    exact ⟨_, P.path_angleOf (p, j)⟩
  exact hp ⟨hold 0 (Or.inl rfl), hold 1 (Or.inr rfl)⟩

open Classical in
/-- A completed tuple has the multiplicities of the tuple plus those of the fixed points. -/
theorem count_extension {x : SymmetricProductSpace S d} {z : SymmetricProductSpace S n}
    (hz : SymmetricProductSpace.points z = SymmetricProductSpace.points x + R.pad) (p : S) :
    (SymmetricProductSpace.points z).count p =
      (SymmetricProductSpace.points x).count p + R.pad.count p := by
  rw [hz, Multiset.count_add]

open Classical in
/-- **The corners in the refined pair.**  A function constant on the old regions with the corners
of two tuples at the old crossings has the corners of the completed tuples at all crossings. -/
theorem defect_eq {f : S → ℤ} (hf : P₀.IsRegionConstant f)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (P₀.circles false) ∩ torus (P₀.circles true))
    (hy : y ∈ torus (P₀.circles false) ∩ torus (P₀.circles true))
    (hdef : ∀ p, P₀.dartValue f (p, 1) + P₀.dartValue f (p, 3) - P₀.dartValue f (p, 0) -
      P₀.dartValue f (p, 2) = ((SymmetricProductSpace.points y).count (p : S) : ℤ) -
        (SymmetricProductSpace.points x).count (p : S))
    {x' y' : SymmetricProductSpace S n}
    (hx' : SymmetricProductSpace.points x' = SymmetricProductSpace.points x + R.pad)
    (hy' : SymmetricProductSpace.points y' = SymmetricProductSpace.points y + R.pad)
    (p : P.Crossing) :
    P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
      ((SymmetricProductSpace.points y').count (p : S) : ℤ) -
        (SymmetricProductSpace.points x').count (p : S) := by
  rw [R.count_extension hx', R.count_extension hy', Nat.cast_add, Nat.cast_add,
    add_sub_add_right_eq_sub]
  by_cases hp : (p : S) ∈ P₀.crossings
  · rw [← hdef ⟨p, hp⟩, ← R.dartValue_eq hf, ← R.dartValue_eq hf, ← R.dartValue_eq hf,
      ← R.dartValue_eq hf]
  · have h0 : ∀ z, z ∈ torus (P₀.circles false) ∩ torus (P₀.circles true) →
        (SymmetricProductSpace.points z).count (p : S) = 0 := fun z hz =>
      Multiset.count_eq_zero_of_notMem fun h => hp (mem_crossings_of_mem_points hz h)
    obtain ⟨j, hj, he, he'⟩ := R.exists_isExtra hp
    have a := R.dartValue_sub_one hf he
    have b := R.dartValue_sub_one hf he'
    rw [h0 x hx, h0 y hy]
    rcases hj with rfl | rfl
    · simp only [show (0 : ZMod 4) - 1 = 3 from rfl, show (0 : ZMod 4) + 2 = 2 from rfl,
        show (2 : ZMod 4) - 1 = 1 from rfl] at a b
      rw [a, b]
      simp
    · simp only [show (1 : ZMod 4) - 1 = 0 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
        show (3 : ZMod 4) - 1 = 2 from rfl] at a b
      rw [a, b]
      simp

/-- The value at a marked corner of a function that vanishes at the marked points. -/
theorem dartValue_eq_zero {f : S → ℤ} (hf : P₀.IsRegionConstant f) (hfW : ∀ q ∈ W, f q = 0)
    {e : P.Dart} (he : P.IsMarked W e) : P.dartValue f e = 0 := by
  obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 he
  rw [dartValue, ← R.isRegionConstant hf _ (P.cornerPoint_mem_off e) q hq, hfW q hqW]

/-- The point measure of a completed tuple is that of the tuple. -/
theorem pointMeasure_eq {f : S → ℤ} (hf : P₀.IsRegionConstant f) (hfW : ∀ q ∈ W, f q = 0)
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (P₀.circles false) ∩ torus (P₀.circles true))
    {x' : SymmetricProductSpace S n}
    (hx'm : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hx' : SymmetricProductSpace.points x' = SymmetricProductSpace.points x + R.pad) :
    pointMeasure (P.circles false) (P.circles true) f x' =
      pointMeasure (P₀.circles false) (P₀.circles true) f x := by
  have hrc := R.isRegionConstant hf
  have hpad : (R.pad.map (pointMeasureAt (P.circles false) (P.circles true) f)).sum = 0 := by
    refine Multiset.sum_eq_zero fun r hr => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    have hc : p ∈ P.crossings :=
      mem_crossings_of_mem_points hx'm (by rw [hx', Multiset.mem_add]; exact Or.inr hp)
    rw [show p = ((⟨p, hc⟩ : P.Crossing) : S) from rfl, pointMeasureAt_eq hrc,
      Finset.sum_eq_zero fun j _ => R.dartValue_eq_zero hf hfW (R.marked_pad (⟨p, hc⟩, j) hp)]
    simp
  rw [pointMeasure, hx', Multiset.map_add, Multiset.sum_add, hpad, add_zero, pointMeasure]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  have hp₀ := mem_crossings_of_mem_points hx hp
  rw [show p = ((⟨p, hp₀⟩ : P₀.Crossing) : S) from rfl, pointMeasureAt_eq hf,
    show ((⟨p, hp₀⟩ : P₀.Crossing) : S) =
      ((⟨p, R.crossings_subset hp₀⟩ : P.Crossing) : S) from rfl, pointMeasureAt_eq hrc]
  simp only [R.dartValue_eq hf ⟨p, hp₀⟩]

variable [CompactSpace S] (hn : P.IsNice W)
  {x y : SymmetricProductSpace S d}
  (hx : x ∈ torus (P₀.circles false) ∩ torus (P₀.circles true))
  (hy : y ∈ torus (P₀.circles false) ∩ torus (P₀.circles true))
  {x' y' : SymmetricProductSpace S n}
  (hx'm : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
  (hy'm : y' ∈ torus (P.circles false) ∩ torus (P.circles true))
  (hx' : SymmetricProductSpace.points x' = SymmetricProductSpace.points x + R.pad)
  (hy' : SymmetricProductSpace.points y' = SymmetricProductSpace.points y + R.pad)
  {f : S → ℤ} (hfW : ∀ q ∈ W, f q = 0)

include hn hx hy hx'm hy'm hx' hy' hfW

open Classical in
/-- **The domain on the refined darts.**  A non-negative function constant on the old regions,
zero at the marked points, with the corners of two tuples, is a nice domain of the refined pair
for the completed tuples. -/
theorem isNiceDomain (hW : W ⊆ P.off)
    (hcomp : ∀ c, ∀ q ∉ P.union c, ∃ w ∈ W, w ∈ connectedComponentIn (P.union c)ᶜ q)
    (hf : P₀.IsRegionConstant f)
    (hdef : ∀ p, P₀.dartValue f (p, 1) + P₀.dartValue f (p, 3) - P₀.dartValue f (p, 0) -
      P₀.dartValue f (p, 2) = ((SymmetricProductSpace.points y).count (p : S) : ℤ) -
        (SymmetricProductSpace.points x).count (p : S))
    (hpos : ∀ q ∈ P₀.off, 0 ≤ f q) :
    P.dartMap.IsNiceDomain (P.IsMarked W) (P.vertexSet x') (P.vertexSet y') (P.dartValue f) :=
  P.isNiceDomain_of_defect hn hW hcomp hx'm hy'm (R.isRegionConstant hf)
    (R.defect_eq hf hx hy hdef hx' hy') (fun q hq => hpos q (R.off_subset hq)) hfW

open Classical in
/-- **The index on the refined darts.**  For the domain of a class of the old pair that vanishes
at the marked points the index sum on the refined darts is four times the Maslov index. -/
theorem indexSum_eq [Nonempty S] [Fintype P.Dart]
    (hsm : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => P.curve c i (Circle.exp θ))
    {φ : WhitneyClass (torus (P₀.circles false)) (torus (P₀.circles true)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (P₀.circles false) (P₀.circles true) φ μ)
    (hφ : IsDomain (P₀.circles false) (P₀.circles true) φ f) :
    DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue f) = 4 * μ := by
  have hf : P₀.IsRegionConstant f := isRegionConstant_of_isDomain hφ
  have hrc := R.isRegionConstant hf
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection (P.isCurveFamily false) (P.isCurveFamily true) P.crosses
      (hsm false) (hsm true)
  have h := IND.index_eq_sum_of_section (P₀.isCurveFamily false) (P₀.isCurveFamily true)
    P₀.crosses hσ hzero hsgn (fun i t => by simpa only [R.curve_eq] using hσa (R.index false i) t)
    (fun i => hψ.comp ((P₀.isCurveFamily true).continuous i))
    (fun i t => by simpa only [R.curve_eq] using hσb (R.index true i) t)
    (fun i j s t h => by
      simpa only [R.curve_eq] using
        hψX (R.index false i) (R.index true j) s t (by simpa only [R.curve_eq] using h))
    hx hy hμ hφ
  have hZ : ↑Z ⊆ P.off := IND.zeros_subset_offCurves (P.isCurveFamily false) (P.isCurveFamily true)
    hzero hσa hσb
  have hreg : ∀ Q ∈ regions (P.circles false) (P.circles true), ∀ s ∈ Q,
      f s = regionValue f Q := by
    rintro _ ⟨q, hq, rfl⟩ s hs
    rw [regionValue, dif_pos ⟨s, hs⟩]
    exact (hrc q hq s hs).trans (hrc q hq _ (Exists.choose_spec (⟨s, hs⟩ : Set.Nonempty _))).symm
  rw [IND.sum_mul_eq_four_mul_eulerMeasure hreg hZ hsum, ← R.pointMeasure_eq hf hfW hx hx'm hx',
    ← R.pointMeasure_eq hf hfW hy hy'm hy'] at h
  have key : ((DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue f) : ℤ) :
      ℚ) = ((4 * μ : ℤ) : ℚ) := by
    rw [Int.cast_mul, h, DartMap.indexSum, Int.cast_add, Int.cast_add, Int.cast_ofNat,
      mul_div_cancel_left₀ _ (four_ne_zero : (4 : ℚ) ≠ 0), mul_add, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · convert (P.eulerMeasure_eq hn hrc hfW).symm; rfl
    · convert sum_vertexSet_eq hrc hx'm
    · convert sum_vertexSet_eq hrc hy'm
  exact_mod_cast key

end Refinement

end FloerAnalysis.Cells.CurvePair
