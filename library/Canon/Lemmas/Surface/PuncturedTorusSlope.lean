/-
A closed curve of slope `(1, 2)` on the once-punctured torus and its geometric intersection
numbers with the arcs of the meridian, the longitude and the diagonal.
-/
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.IntersectionTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A curve of slope `(1, 2)` on the once-punctured torus

The graph of `z ↦ -z ^ 2` is a closed curve of the torus `Circle × Circle` which misses the point
`(1, 1)`; it is a translate of the curve of slope `(1, 2)`.  In the once-punctured torus it is a
simple diagram, and its geometric intersection numbers with the arcs of the meridian
`Circle × {1}`, of the longitude `{1} × Circle` and of the diagonal are `2`, `1` and `1`: it
meets the arcs in so many points, and an isotopy of the punctured torus with compact support is
an isotopy of the torus, where the curves of slopes `(1, 2)` and `(r, s)` cannot be made to meet
in fewer than `|s - 2 r|` points.

## Main results

* `Surface.isMulticurve_puncturedTorus_negSq`: the graph of `z ↦ -z ^ 2` is a simple diagram of
  the punctured torus.
* `Surface.geometricIntersection_puncturedTorus_negSq_meridian_arc`, `…_longitude_arc`,
  `…_diagonal_arc`: its geometric intersection numbers with the three ideal arcs are `2`, `1`
  and `1`.
* `Surface.encard_puncturedTorus_negSq_inter_meridian_arc_le`, `…_longitude_arc_le`,
  `…_diagonal_arc_le`: it has at most `2`, `1` and `1` points on the three arcs.
-/

open Set Topology

noncomputable section

namespace Surface

/-- On the torus the graph of `z ↦ -z ^ 2` is a translate of the curve of slope `(1, 2)`, and so
is carried onto it by an isotopy of the torus. -/
theorem isotopicWithCompactSupport_torus_negSq :
    IsotopicWithCompactSupport {p : Circle × Circle | p.2 = -p.1 ^ 2}
      (range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ))) := by
  have hpi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have h := IsotopicWithCompactSupport.of_ambientIsotopic
    (ambientIsotopic_torus_rotate (range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ))) Real.pi)
  have e : (fun p : Circle × Circle => (p.1, p.2 * Circle.exp Real.pi)) ''
      (range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ))) =
        {p : Circle × Circle | p.2 = -p.1 ^ 2} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, h⟩
      have hz : u ^ (1 : ℤ) = z := congrArg Prod.fst h
      have hw : u ^ (2 : ℤ) * Circle.exp Real.pi = w := congrArg Prod.snd h
      show w = -z ^ 2
      rw [← hw, ← hz, hpi, zpow_one, zpow_ofNat, mul_neg, mul_one]
    · intro hp
      have hw : w = -z ^ 2 := hp
      refine ⟨(z ^ (1 : ℤ), z ^ (2 : ℤ)), ⟨z, rfl⟩, ?_⟩
      show (z ^ (1 : ℤ), z ^ (2 : ℤ) * Circle.exp Real.pi) = (z, w)
      rw [hpi, hw, zpow_one, zpow_ofNat, mul_neg, mul_one]
  rw [e] at h
  exact h.symm

/-- On the torus the graph of `z ↦ -z ^ 2` and the curve of coprime slope `(r, s)` have
geometric intersection number `|s - 2 r|`. -/
theorem geometricIntersection_torus_negSq_slope {r s : ℤ} (hrs : IsCoprime r s) :
    geometricIntersection {p : Circle × Circle | p.2 = -p.1 ^ 2}
      (range fun z : Circle => (z ^ r, z ^ s)) = ((1 * s - 2 * r).natAbs : ℕ∞) := by
  rw [geometricIntersection_congr_left isotopicWithCompactSupport_torus_negSq,
    geometricIntersection_torus_slope isCoprime_one_left hrs]

/-- The points `(z, -z ^ 2)` of the torus are not the point `(1, 1)`. -/
theorem negSq_mem_puncturedTorus (z : Circle) :
    ((z, -z ^ 2) : Circle × Circle) ∈ puncturedTorus := by
  intro h
  have h1 : z = 1 := congrArg Prod.fst h
  have h2 : -z ^ 2 = 1 := congrArg Prod.snd h
  rw [h1, one_pow] at h2
  exact Circle.neg_ne_self 1 h2

/-- The graph of `z ↦ -z ^ 2` in the punctured torus is the graph of `z ↦ -z ^ 2` in the
torus. -/
theorem image_puncturedTorus_negSq :
    ((↑) : puncturedTorus → Circle × Circle) ''
        {x | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} =
      {p : Circle × Circle | p.2 = -p.1 ^ 2} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hp
    have hp' : p.2 = -p.1 ^ 2 := hp
    have hmem : p ∈ puncturedTorus := by
      have h := negSq_mem_puncturedTorus p.1
      rwa [← hp'] at h
    exact ⟨⟨p, hmem⟩, hp, rfl⟩

/-- The graph of `z ↦ -z ^ 2` is a simple diagram of the punctured torus: a simple closed curve
which is not contractible, the first coordinate mapping it identically onto the circle. -/
theorem isMulticurve_puncturedTorus_negSq :
    IsMulticurve {x : puncturedTorus |
      (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} := by
  let γ : C(Circle, puncturedTorus) :=
    ⟨fun z => ⟨(z, -z ^ 2), negSq_mem_puncturedTorus z⟩,
      Continuous.subtype_mk (by fun_prop) negSq_mem_puncturedTorus⟩
  have hγ : IsEmbedding γ := by
    refine IsEmbedding.of_comp γ.continuous continuous_subtype_val ?_
    exact isEmbedding_graph (f := fun z : Circle => -z ^ 2) (by fun_prop)
  have hr : range γ = {x : puncturedTorus |
      (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x : Circle × Circle).1, Subtype.ext (Prod.ext rfl (Eq.symm hx))⟩
  rw [← hr]
  refine IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve ⟨γ, hγ, rfl⟩ ?_
  exact not_isContractibleCurve_of_retraction γ hγ
    ⟨fun x => (x : Circle × Circle).1, continuous_fst.comp continuous_subtype_val⟩ fun _ => rfl

/-- The point `i` of the circle. -/
def circleI : Circle :=
  Circle.exp (Real.pi / 2)

/-- The point `i` of the circle is the complex number `i`. -/
theorem coe_circleI : (circleI : ℂ) = Complex.I := by
  unfold circleI
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The points of the circle with square `-1` are `i` and `-i`. -/
theorem eq_circleI_or_of_sq_eq_neg_one {z : Circle} (h : z ^ 2 = -1) :
    z = circleI ∨ z = -circleI := by
  have h2 : (z : ℂ) ^ 2 = Complex.I ^ 2 := by
    rw [Complex.I_sq, ← Circle.coe_pow, h]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact Or.inl (Circle.ext (h3.trans coe_circleI.symm))
  · refine Or.inr (Circle.ext ?_)
    rw [Circle.coe_neg, coe_circleI]
    exact h3

/-- The graph of `z ↦ -z ^ 2` in the punctured torus has at most two points on the arc of the
meridian: the points `(±i, 1)`. -/
theorem encard_puncturedTorus_negSq_inter_meridian_arc_le :
    ({x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
      {x : puncturedTorus | (x : Circle × Circle).2 = 1}).encard ≤ 2 := by
  have hinj : InjOn (fun x : puncturedTorus => (x : Circle × Circle).1)
      ({x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
        {x : puncturedTorus | (x : Circle × Circle).2 = 1}) := by
    intro x hx y hy hxy
    have hx2 : (x : Circle × Circle).2 = 1 := hx.2
    have hy2 : (y : Circle × Circle).2 = 1 := hy.2
    exact Subtype.ext (Prod.ext hxy (hx2.trans hy2.symm))
  have himg : (fun x : puncturedTorus => (x : Circle × Circle).1) ''
      ({x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
        {x : puncturedTorus | (x : Circle × Circle).2 = 1}) ⊆ {circleI, -circleI} := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    have h1' : (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2 := h1
    have h2' : (x : Circle × Circle).2 = 1 := h2
    rw [h2'] at h1'
    exact eq_circleI_or_of_sq_eq_neg_one (neg_eq_iff_eq_neg.1 h1'.symm)
  rw [← hinj.encard_image]
  refine (encard_le_encard himg).trans ((encard_insert_le _ _).trans ?_)
  rw [encard_singleton]
  exact one_add_one_eq_two.le

/-- The graph of `z ↦ -z ^ 2` in the punctured torus and the arc of the meridian have geometric
intersection number `2`: they meet in the two points `(±i, 1)`, and on the torus the curve of
slope `(1, 2)` and the meridian cannot be made to meet in fewer than two points. -/
theorem geometricIntersection_puncturedTorus_negSq_meridian_arc :
    geometricIntersection
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
      {x : puncturedTorus | (x : Circle × Circle).2 = 1} = 2 := by
  apply le_antisymm
  · exact (geometricIntersection_le_encard_inter_self _ _).trans
      encard_puncturedTorus_negSq_inter_meridian_arc_le
  · have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
      {x : puncturedTorus | (x : Circle × Circle).2 = 1} (P := ∅) (Q := {1})
      (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus (Set.empty_disjoint _)
    have hslope := geometricIntersection_torus_negSq_slope (r := 1) (s := 0) isCoprime_one_left
    rw [Torus.range_slopeMap_one_zero] at hslope
    rw [union_empty, image_puncturedTorus_negSq, image_puncturedTorus_meridian_arc, hslope] at h
    simpa using h

/-- The graph of `z ↦ -z ^ 2` in the punctured torus has at most one point on the arc of the
longitude: the point `(1, -1)`. -/
theorem encard_puncturedTorus_negSq_inter_longitude_arc_le :
    ({x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
      {x : puncturedTorus | (x : Circle × Circle).1 = 1}).encard ≤ 1 := by
  have hsub : {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
      {x : puncturedTorus | (x : Circle × Circle).1 = 1} ⊆
        {⟨(1, -1), fun h => Circle.neg_ne_self 1 (congrArg Prod.snd h)⟩} := by
    rintro x ⟨h2, h1⟩
    have h1' : (x : Circle × Circle).1 = 1 := h1
    have h2' : (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2 := h2
    rw [h1', one_pow] at h2'
    exact Subtype.ext (Prod.ext h1' h2')
  exact (encard_le_encard hsub).trans (encard_singleton _).le

/-- The graph of `z ↦ -z ^ 2` in the punctured torus and the arc of the longitude have geometric
intersection number `1`: they meet in the point `(1, -1)`, and on the torus the curve of slope
`(1, 2)` and the longitude cannot be pulled apart. -/
theorem geometricIntersection_puncturedTorus_negSq_longitude_arc :
    geometricIntersection
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
      {x : puncturedTorus | (x : Circle × Circle).1 = 1} = 1 := by
  apply le_antisymm
  · exact (geometricIntersection_le_encard_inter_self _ _).trans
      encard_puncturedTorus_negSq_inter_longitude_arc_le
  · have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
      {x : puncturedTorus | (x : Circle × Circle).1 = 1} (P := ∅) (Q := {1})
      (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus (Set.empty_disjoint _)
    have hslope := geometricIntersection_torus_negSq_slope (r := 0) (s := 1) isCoprime_one_right
    rw [Torus.range_slopeMap_zero_one] at hslope
    rw [union_empty, image_puncturedTorus_negSq, image_puncturedTorus_longitude_arc, hslope] at h
    simpa using h

/-- The graph of `z ↦ -z ^ 2` in the punctured torus has at most one point on the arc of the
diagonal: the point `(-1, -1)`. -/
theorem encard_puncturedTorus_negSq_inter_diagonal_arc_le :
    ({x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2}).encard ≤ 1 := by
  have hsub : {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} ∩
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} ⊆
        {⟨(-1, -1), fun h => Circle.neg_ne_self 1 (congrArg Prod.snd h)⟩} := by
    rintro x ⟨h2, h1⟩
    have h1' : (x : Circle × Circle).1 = (x : Circle × Circle).2 := h1
    have h2' : (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2 := h2
    have hz : (x : Circle × Circle).1 = -1 := by
      have h3 : (x : Circle × Circle).1 * 1 =
          (x : Circle × Circle).1 * -(x : Circle × Circle).1 := by
        rw [mul_one, mul_neg, ← sq, ← h2', h1']
      exact (neg_eq_iff_eq_neg.2 (mul_left_cancel h3)).symm ▸ rfl
    exact Subtype.ext (Prod.ext hz (h1'.symm.trans hz))
  exact (encard_le_encard hsub).trans (encard_singleton _).le

/-- The graph of `z ↦ -z ^ 2` in the punctured torus and the arc of the diagonal have geometric
intersection number `1`: they meet in the point `(-1, -1)`, and on the torus the curves of
slopes `(1, 2)` and `(1, 1)` cannot be pulled apart. -/
theorem geometricIntersection_puncturedTorus_negSq_diagonal_arc :
    geometricIntersection
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} = 1 := by
  apply le_antisymm
  · exact (geometricIntersection_le_encard_inter_self _ _).trans
      encard_puncturedTorus_negSq_inter_diagonal_arc_le
  · have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      {x : puncturedTorus | (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2}
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} (P := ∅)
      (Q := {1}) (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus
      (Set.empty_disjoint _)
    have hslope := geometricIntersection_torus_negSq_slope (r := 1) (s := 1) isCoprime_one_left
    rw [range_slopeMap_one_one] at hslope
    rw [union_empty, image_puncturedTorus_negSq, image_puncturedTorus_diagonal_arc, hslope] at h
    simpa using h

end Surface

end
