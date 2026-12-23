/-
Ideal arcs of the once-punctured torus and their intersection numbers with a closed curve.
-/
import Canon.Surface.PuncturedTorus
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.IntersectionOpens
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionMeridians

/-!
# Three ideal arcs of the once-punctured torus

The meridian `Circle × {1}`, the longitude `{1} × Circle` and the diagonal of the torus
`Circle × Circle` pass through the point `(1, 1)`.  In the once-punctured torus, where this point
is removed, what is left of each of them is an ideal arc: an open arc whose two ends run into the
puncture.  The three arcs are disjoint and cut the punctured torus into two ideal triangles.
The closed curve `Circle × {-1}` misses the first arc and meets each of the other two in one
point, and these numbers cannot be lowered by isotopies of the punctured torus with compact
support: such an isotopy extends to the torus, where the numbers are known.  The file contains
lemmas only.

## Main results

* `Surface.isMulticurve_puncturedTorus_neg_meridian`: the curve `Circle × {-1}` is a simple
  diagram of the punctured torus.
* `Surface.geometricIntersection_puncturedTorus_neg_meridian_meridian_arc`,
  `…_longitude_arc`, `…_diagonal_arc`: its geometric intersection numbers with the three ideal
  arcs are `0`, `1` and `1`.
-/

open Set Topology

namespace Surface

/-- The puncture `(1, 1)` is not a point of the punctured torus. -/
theorem disjoint_singleton_one_puncturedTorus :
    Disjoint ({1} : Set (Circle × Circle)) (puncturedTorus : Set (Circle × Circle)) := by
  rw [Set.disjoint_left]
  rintro _ rfl h
  exact h rfl

/-- The arc of the meridian in the punctured torus, together with the puncture, is the meridian
of the torus. -/
theorem image_puncturedTorus_meridian_arc :
    ((↑) : puncturedTorus → Circle × Circle) '' {x | (x : Circle × Circle).2 = 1} ∪ {1} =
      {p : Circle × Circle | p.2 = 1} := by
  ext p
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact hx
    · rfl
  · intro hp
    by_cases h1 : p = 1
    · exact Or.inr h1
    · exact Or.inl ⟨⟨p, h1⟩, hp, rfl⟩

/-- The arc of the longitude in the punctured torus, together with the puncture, is the
longitude of the torus. -/
theorem image_puncturedTorus_longitude_arc :
    ((↑) : puncturedTorus → Circle × Circle) '' {x | (x : Circle × Circle).1 = 1} ∪ {1} =
      {p : Circle × Circle | p.1 = 1} := by
  ext p
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact hx
    · rfl
  · intro hp
    by_cases h1 : p = 1
    · exact Or.inr h1
    · exact Or.inl ⟨⟨p, h1⟩, hp, rfl⟩

/-- The arc of the diagonal in the punctured torus, together with the puncture, is the diagonal
of the torus. -/
theorem image_puncturedTorus_diagonal_arc :
    ((↑) : puncturedTorus → Circle × Circle) ''
        {x | (x : Circle × Circle).1 = (x : Circle × Circle).2} ∪ {1} =
      {p : Circle × Circle | p.1 = p.2} := by
  ext p
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact hx
    · rfl
  · intro hp
    by_cases h1 : p = 1
    · exact Or.inr h1
    · exact Or.inl ⟨⟨p, h1⟩, hp, rfl⟩

/-- The curve `Circle × {-1}` of the punctured torus is the curve `Circle × {-1}` of the
torus. -/
theorem image_puncturedTorus_neg_meridian :
    ((↑) : puncturedTorus → Circle × Circle) '' {x | (x : Circle × Circle).2 = -1} =
      {p : Circle × Circle | p.2 = -1} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hp
    refine ⟨⟨p, fun h1 => ?_⟩, hp, rfl⟩
    have hp' : p.2 = -1 := hp
    rw [h1] at hp'
    exact Circle.neg_ne_self 1 hp'.symm

/-- The diagonal of the torus is the curve of slope `(1, 1)`. -/
theorem range_slopeMap_one_one :
    range (fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))) = {p : Circle × Circle | p.1 = p.2} := by
  ext ⟨a, b⟩
  simp only [zpow_one, mem_range, Prod.mk.injEq, mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨a, rfl, h⟩

/-- The curve `Circle × {-1}` is a simple diagram of the punctured torus: a simple closed curve
which is not contractible, the first coordinate mapping it identically onto the circle. -/
theorem isMulticurve_puncturedTorus_neg_meridian :
    IsMulticurve {x : puncturedTorus | (x : Circle × Circle).2 = -1} := by
  have hmem : ∀ z : Circle, ((z, -1) : Circle × Circle) ∈ puncturedTorus := fun z h =>
    Circle.neg_ne_self 1 (congrArg Prod.snd h)
  let γ : C(Circle, puncturedTorus) :=
    ⟨fun z => ⟨(z, -1), hmem z⟩, Continuous.subtype_mk (by fun_prop) hmem⟩
  have hγ : IsEmbedding γ := by
    refine IsEmbedding.of_comp γ.continuous continuous_subtype_val ?_
    exact isEmbedding_prodMkLeft (-1 : Circle)
  have hr : range γ = {x : puncturedTorus | (x : Circle × Circle).2 = -1} := by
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

/-- The curve `Circle × {-1}` of the punctured torus does not meet the arc of the meridian:
their geometric intersection number is `0`. -/
theorem geometricIntersection_puncturedTorus_neg_meridian_meridian_arc :
    geometricIntersection {x : puncturedTorus | (x : Circle × Circle).2 = -1}
      {x : puncturedTorus | (x : Circle × Circle).2 = 1} = 0 := by
  refine geometricIntersection_eq_zero_of_disjoint_self ?_
  rw [Set.disjoint_left]
  intro x h1 h2
  have h1' : (x : Circle × Circle).2 = -1 := h1
  have h2' : (x : Circle × Circle).2 = 1 := h2
  rw [h2'] at h1'
  exact Circle.neg_ne_self 1 h1'.symm

/-- The curve `Circle × {-1}` of the punctured torus and the arc of the longitude have geometric
intersection number `1`: they meet in the point `(1, -1)`, and an isotopy of the punctured torus
with compact support is an isotopy of the torus, where the two curves cannot be pulled apart. -/
theorem geometricIntersection_puncturedTorus_neg_meridian_longitude_arc :
    geometricIntersection {x : puncturedTorus | (x : Circle × Circle).2 = -1}
      {x : puncturedTorus | (x : Circle × Circle).1 = 1} = 1 := by
  apply le_antisymm
  · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    have hsub : {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∩
        {x : puncturedTorus | (x : Circle × Circle).1 = 1} ⊆
          {⟨(1, -1), fun h => Circle.neg_ne_self 1 (congrArg Prod.snd h)⟩} := by
      rintro x ⟨h2, h1⟩
      exact Subtype.ext (Prod.ext h1 h2)
    exact (encard_le_encard hsub).trans (encard_singleton _).le
  · have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      {x : puncturedTorus | (x : Circle × Circle).2 = -1}
      {x : puncturedTorus | (x : Circle × Circle).1 = 1} (P := ∅) (Q := {1})
      (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus (Set.empty_disjoint _)
    rw [union_empty, image_puncturedTorus_neg_meridian, image_puncturedTorus_longitude_arc,
      geometricIntersection_comm, geometricIntersection_torus_meridian_neg,
      geometricIntersection_torus_longitude_meridian] at h
    exact h

/-- The curve `Circle × {-1}` of the punctured torus and the arc of the diagonal have geometric
intersection number `1`: they meet in the point `(-1, -1)`, and on the torus the meridian and
the diagonal cannot be pulled apart. -/
theorem geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc :
    geometricIntersection {x : puncturedTorus | (x : Circle × Circle).2 = -1}
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} = 1 := by
  apply le_antisymm
  · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    have hsub : {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∩
        {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} ⊆
          {⟨(-1, -1), fun h => Circle.neg_ne_self 1 (congrArg Prod.snd h)⟩} := by
      rintro x ⟨h2, h1⟩
      have h2' : (x : Circle × Circle).2 = -1 := h2
      have h1' : (x : Circle × Circle).1 = (x : Circle × Circle).2 := h1
      exact Subtype.ext (Prod.ext (h1'.trans h2') h2')
    exact (encard_le_encard hsub).trans (encard_singleton _).le
  · have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      {x : puncturedTorus | (x : Circle × Circle).2 = -1}
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} (P := ∅)
      (Q := {1}) (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus
      (Set.empty_disjoint _)
    have hslope := geometricIntersection_torus_slope (p := 1) (q := 1) (r := 1) (s := 0)
      isCoprime_one_left isCoprime_one_left
    rw [range_slopeMap_one_one, Torus.range_slopeMap_one_zero] at hslope
    rw [union_empty, image_puncturedTorus_neg_meridian, image_puncturedTorus_diagonal_arc,
      geometricIntersection_comm, geometricIntersection_torus_meridian_neg, hslope] at h
    simpa using h

end Surface
