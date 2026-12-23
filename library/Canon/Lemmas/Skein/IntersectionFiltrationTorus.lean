/-
Lemmas on the filtration of a skein algebra by intersection numbers: the unit, and the longitude
of the torus for the meridian.
-/
import Canon.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.IntersectionFiltration
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IntersectionTorus

/-!
# The terms of an intersection filtration: the unit and the longitude of the torus

Lemmas on `Skein.intersectionFiltration`.

## Main results

* `Skein.intersectionFiltration_le_of_le`: the terms grow with the index.
* `Skein.one_mem_intersectionFiltration_zero`: the unit of the skein algebra lies in the term
  `F_0`.
* `Skein.curveClass_torus_longitude_mem_intersectionFiltration_one`,
  `Skein.curveClass_torus_longitude_notMem_intersectionFiltration_zero`: on the torus, for the
  meridian alone, the class of the longitude lies in `F_1`, and not in `F_0` when `A + A⁻¹ = 1`
  and `2 ≠ 0`.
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

/-- The terms of an intersection filtration grow with the index. -/
theorem intersectionFiltration_le_of_le [T2Space F] (𝒜 : Finset (Set F)) {n m : ℕ} (h : n ≤ m) :
    intersectionFiltration o R A 𝒜 n ≤ intersectionFiltration o R A 𝒜 m :=
  Submodule.span_mono (image_mono fun _ hα =>
    ⟨hα.1, hα.2.trans (by exact_mod_cast h)⟩)

/-- The unit of the skein algebra, the class of the empty diagram, lies in the term `F_0` of
an intersection filtration. -/
theorem one_mem_intersectionFiltration_zero [T2Space F] (𝒜 : Finset (Set F)) :
    (1 : SkeinModule (thickenedOrientation o) R A) ∈ intersectionFiltration o R A 𝒜 0 := by
  have h : curveClass o R A (∅ : Set F) ∈ intersectionFiltration o R A 𝒜 0 :=
    Submodule.subset_span ⟨∅, ⟨isMulticurve_empty (X := F), by
      rw [Finset.sum_eq_zero fun a _ => geometricIntersection_empty_left a]
      exact le_rfl⟩, rfl⟩
  rwa [curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    empty_prod, FramedLink.ofSet_empty] at h

end General

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the longitude `{1} × Circle` of the torus lies in the term `F_1` of the
intersection filtration for the meridian `Circle × {1}` alone, which the longitude crosses
once. -/
theorem curveClass_torus_longitude_mem_intersectionFiltration_one :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1 := by
  refine Submodule.subset_span ⟨_, ⟨isMulticurve_torus_longitude, ?_⟩, rfl⟩
  rw [Finset.sum_singleton, geometricIntersection_torus_longitude_meridian]
  rfl

/-- When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the class of the longitude of
the torus does not lie in the term `F_0` of the intersection filtration for the meridian
alone. -/
theorem curveClass_torus_longitude_notMem_intersectionFiltration_zero
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 := by
  intro h
  refine TorusEven.curveClass_longitude_notMem_span_of_even A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro α ⟨hα, hn⟩
  rw [Finset.sum_singleton] at hn
  exact ⟨hα, 0, Even.zero, le_antisymm hn zero_le⟩

end Torus

end Skein
