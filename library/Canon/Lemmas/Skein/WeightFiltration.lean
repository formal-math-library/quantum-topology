/-
Lemmas on the weight filtration of a skein algebra.
-/
import Canon.Skein.WeightFiltration
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.PuncturedTorusWeight
import Canon.Lemmas.Surface.IdealTriangulationEdges
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Mathlib.Data.ENat.BigOperators

/-!
# The weight filtration of a skein algebra

The term `𝓕_i` of the weight filtration of the skein algebra of a surface, for a finite set `𝒞`
of subsets of the surface, is spanned by the classes of the simple diagrams of weight at most
`i`.  The file contains lemmas only: the first properties of the terms, the index of the first
term which contains a given skein, and, on the once-punctured torus with its ideal triangulation
by the arcs of the meridian, of the longitude and of the diagonal, the class of the curve
`Circle × {-1}`, which lies in `𝓕_2` and not in `𝓕_1`; on the torus with its meridian alone,
the class of the longitude, which lies in `𝓕_1` and not in `𝓕_0`.

## Main results

* `Skein.weightFiltration_mono`, `Skein.weightFiltration_of_neg`: the terms grow with the index,
  and the terms of negative index are zero.
* `Skein.sInf_setOf_mem_weightFiltration`: if a skein lies in `𝓕_i` and not in `𝓕_{i-1}`, then
  `i` is the least index of a term which contains it.
* `Skein.curveClass_neg_meridian_mem_weightFiltration_two`,
  `Skein.curveClass_neg_meridian_notMem_weightFiltration_one`: the class of the curve
  `Circle × {-1}` of the once-punctured torus has weight `2`.
* `Skein.curveClass_torus_longitude_mem_weightFiltration_one`,
  `Skein.curveClass_torus_longitude_notMem_weightFiltration_zero`: for the meridian of the torus
  alone, the class of the longitude has weight `1`.
-/

open scoped Manifold ContDiff

open Set Surface

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a simple diagram of weight `w` lies in the term `𝓕_i` of the weight filtration
for `w ≤ i`. -/
theorem curveClass_mem_weightFiltration [T2Space F] {𝒞 : Finset (Set F)} {S : Set F}
    (hS : IsMulticurve S)
    {w : ℕ} (hw : diagramWeight 𝒞 S = w) {i : ℤ} (hi : (w : ℤ) ≤ i) :
    curveClass o R A S ∈ weightFiltration o R A 𝒞 i :=
  Submodule.subset_span ⟨S, ⟨hS, w, hw, hi⟩, rfl⟩

/-- The terms of the weight filtration grow with the index. -/
theorem weightFiltration_mono [T2Space F] (𝒞 : Finset (Set F)) {i j : ℤ} (h : i ≤ j) :
    weightFiltration o R A 𝒞 i ≤ weightFiltration o R A 𝒞 j :=
  Submodule.span_mono (image_mono fun _ hS =>
    ⟨hS.1, hS.2.imp fun _ hw => ⟨hw.1, hw.2.trans h⟩⟩)

/-- The terms of negative index of the weight filtration are zero. -/
theorem weightFiltration_of_neg [T2Space F] (𝒞 : Finset (Set F)) {i : ℤ} (hi : i < 0) :
    weightFiltration o R A 𝒞 i = ⊥ := by
  have : {S : Set F | IsMulticurve S ∧ ∃ w : ℕ, diagramWeight 𝒞 S = w ∧ (w : ℤ) ≤ i} = ∅ :=
    eq_empty_of_forall_notMem fun S ⟨_, w, _, hw⟩ => by omega
  unfold weightFiltration
  rw [this, image_empty, Submodule.span_empty]

/-- The unit of the skein algebra, the class of the empty diagram, lies in the terms of index
at least `0` of the weight filtration. -/
theorem one_mem_weightFiltration [T2Space F] (𝒞 : Finset (Set F)) {i : ℤ} (hi : 0 ≤ i) :
    (1 : SkeinAlgebra o R A) ∈ weightFiltration o R A 𝒞 i := by
  have hw : diagramWeight 𝒞 (∅ : Set F) = ((0 : ℕ) : ℕ∞) := by
    rw [Nat.cast_zero]
    exact Finset.sum_eq_zero fun c _ => geometricIntersection_empty_left c
  have h := curveClass_mem_weightFiltration o R A (𝒞 := 𝒞) (isMulticurve_empty (X := F)) hw
    (i := i) (by simpa using hi)
  rwa [curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    empty_prod, FramedLink.ofSet_empty] at h

/-- **The least index.**  If a skein lies in the term `𝓕_i` of the weight filtration and not in
`𝓕_{i-1}`, then `i` is the least index of a term which contains the skein. -/
theorem sInf_setOf_mem_weightFiltration [T2Space F] (𝒞 : Finset (Set F)) {β : SkeinAlgebra o R A}
    {i : ℤ}
    (hi : β ∈ weightFiltration o R A 𝒞 i) (hn : β ∉ weightFiltration o R A 𝒞 (i - 1)) :
    sInf {j : ℤ | β ∈ weightFiltration o R A 𝒞 j} = i := by
  have hlb : ∀ j ∈ {j : ℤ | β ∈ weightFiltration o R A 𝒞 j}, i ≤ j := by
    intro j hj
    by_contra hlt
    exact hn (weightFiltration_mono o R A 𝒞 (by omega) hj)
  exact le_antisymm (csInf_le ⟨i, hlb⟩ hi) (le_csInf ⟨i, hi⟩ hlb)

/-- When `A + A⁻¹ = 1` over a ring which is not zero, the unit of the skein algebra of a
Hausdorff surface lies in no term of negative index of a weight filtration. -/
theorem one_notMem_weightFiltration_of_neg [T2Space F] [Nontrivial R]
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (𝒞 : Finset (Set F)) {i : ℤ} (hi : i < 0) :
    (1 : SkeinAlgebra o R A) ∉ weightFiltration o R A 𝒞 i := by
  rw [weightFiltration_of_neg o R A 𝒞 hi, Submodule.mem_bot]
  intro h
  have h1 := map_one (SkeinAlgebra.sqrtSignChar o R A (fun _ : F => (1 : ℂ)) continuous_const
    (fun _ => one_ne_zero) hA)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end General

/-! ### The once-punctured torus with its ideal triangulation -/

section PuncturedTorus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- With respect to the three edges of the ideal triangulation of the once-punctured torus, the
weight of a subset is the sum of its geometric intersection numbers with the arcs of the
meridian, of the longitude and of the diagonal. -/
theorem diagramWeight_puncturedTorus_edges (S : Set puncturedTorus) :
    diagramWeight (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) S =
      geometricIntersection S {x : puncturedTorus | (x : Circle × Circle).2 = 1} +
        geometricIntersection S {x : puncturedTorus | (x : Circle × Circle).1 = 1} +
        geometricIntersection S
          {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} := by
  unfold diagramWeight
  rw [IdealTriangulation.sum_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two]

open Classical in
/-- The class of the curve `Circle × {-1}` of the once-punctured torus lies in the term `𝓕_2`
of the weight filtration for the edges of the ideal triangulation: the curve has the
intersection numbers `0`, `1` and `1` with the three edges. -/
theorem curveClass_neg_meridian_mem_weightFiltration_two :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
      weightFiltration o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 := by
  refine curveClass_mem_weightFiltration o R A isMulticurve_puncturedTorus_neg_meridian (w := 2)
    ?_ le_rfl
  rw [diagramWeight_puncturedTorus_edges,
    geometricIntersection_puncturedTorus_neg_meridian_meridian_arc,
    geometricIntersection_puncturedTorus_neg_meridian_longitude_arc,
    geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc]
  rfl

open Classical in
/-- **A skein of weight two.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the
class of the curve `Circle × {-1}` of the once-punctured torus does not lie in the term `𝓕_1` of
the weight filtration for the edges of the ideal triangulation. -/
theorem curveClass_neg_meridian_notMem_weightFiltration_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      weightFiltration o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 := by
  intro h
  refine PuncturedTorusWeight.curveClass_neg_meridian_notMem_span_of_weight_le_one o A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro S ⟨hS, w, hw, hi⟩
  refine ⟨hS, ?_⟩
  rw [← diagramWeight_puncturedTorus_edges, hw]
  exact_mod_cast hi

end PuncturedTorus

/-! ### The torus with its meridian -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the longitude `{1} × Circle` of the torus lies in the term `𝓕_1` of the weight
filtration for the meridian `Circle × {1}` alone, which the longitude crosses once. -/
theorem curveClass_torus_longitude_mem_weightFiltration_one :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 1 := by
  refine curveClass_mem_weightFiltration _ R A isMulticurve_torus_longitude (w := 1) ?_ le_rfl
  unfold diagramWeight
  rw [Finset.sum_singleton, geometricIntersection_torus_longitude_meridian]
  rfl

/-- When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the class of the longitude of
the torus does not lie in the term `𝓕_0` of the weight filtration for the meridian alone. -/
theorem curveClass_torus_longitude_notMem_weightFiltration_zero
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      weightFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0 := by
  intro h
  refine TorusEven.curveClass_longitude_notMem_span_of_even A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro S ⟨hS, w, hw, hi⟩
  unfold diagramWeight at hw
  rw [Finset.sum_singleton] at hw
  have hw0 : w = 0 := by omega
  exact ⟨hS, 0, Even.zero, by rw [hw, hw0]⟩

end Torus

end Skein
