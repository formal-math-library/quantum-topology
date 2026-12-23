/-
Longitudes on the boundary of the solid torus.
-/
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Models.Published5.PatternImage
import Canon.Lemmas.Published5.TorusLongitudes
import Canon.Models.Published5.TrivialSide

/-!
# Longitudes on the boundary of the solid torus

A pattern of longitudes `{a} × S¹` on the boundary of the solid torus `D² × S¹` is useful if and
only if there are at least four of them: the meridian disc crosses every longitude once.

## Main result

* `Published5.isUseful_longitudes_iff`
-/

open Metric Set Topology MarkedSurface

namespace Published5

theorem isBoundaryPattern_longitudes (A : Finset Circle) :
    IsBoundaryPattern {p : Circle × Circle | p.1 ∈ A} :=
  ⟨(A.finite_toSet.isClosed.preimage continuous_fst).isCompact,
    fun _ hp => Or.inl (planarAt_longitudes A hp)⟩

/-- **Longitudes.**  A pattern of longitudes is useful for the solid torus if and only if there are
at least four of them. -/
theorem isUseful_longitudes_iff (A : Finset Circle) :
    IsUseful {p : TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) |
      ∃ a ∈ A, (p.1.1 : ℂ) = a} ↔ 4 ≤ A.card := by
  rw [← image_torusBoundary_longitudes, isUseful_image_iff,
    and_iff_right (isBoundaryPattern_longitudes A)]
  constructor
  · intro h
    by_contra hA
    obtain ⟨E, e, -, he, -, hC, -⟩ := h _ Manifold3.SolidTorus.isProperDisc_spanningDisc
      (transverse_longitudes A 1)
      ((encard_longitudes_inter_le A 1).trans (by exact_mod_cast (show A.card ≤ 3 by omega)))
    exact Surface.not_boundsDisk_torus_meridian ⟨e, he, hC⟩
  · rintro hA _ ⟨d, hd, rfl, hb⟩ hT hcard
    obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, ∀ p,
        (torusBoundary p : closedBall (0 : ℂ) 1 × Circle) ∈ range d → p.1 ≠ a := by
      by_contra! hall
      choose! p hp hpa using hall
      have hinj : InjOn p A := fun a ha b hb h => by rw [← hpa a ha, ← hpa b hb, h]
      have h4 : (p '' A).encard ≤ 3 := by
        refine (encard_le_encard ?_).trans hcard
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨show (p a).1 ∈ A by rwa [hpa a ha], hp a ha⟩
      rw [hinj.encard_image, encard_coe_eq_coe_finsetCard] at h4
      have : A.card ≤ 3 := by exact_mod_cast h4
      omega
    obtain ⟨f, hf, hfC⟩ := boundsDisk_of_forall_ne hd hb ha
    have hB : IsDisk (range f) _ := ⟨f, hf, rfl, hfC⟩
    refine ⟨range f, isTrivialSide_of_subsingleton_vertices (isBoundaryPattern_longitudes A) hB
      (isOpen_diff_of_isDisk (fun p => ?_) hB) hT hcard
      (fun J => not_isJordanCurve_of_subset_longitudes hB) ?_⟩
    · obtain ⟨e, he, -⟩ := exists_chart_longitudes {p.1} (Finset.mem_singleton_self _) p.2
      exact ⟨e, he⟩
    · exact fun p hp => absurd (planarAt_longitudes A hp.1.1) hp.1.2

end Published5
