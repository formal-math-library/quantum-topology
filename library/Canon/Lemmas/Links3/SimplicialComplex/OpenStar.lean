/-
The open star of a simplex in barycentric coordinates and in the standard realisation.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Published2.OpenStar
import Canon.Published3.SimplicialComplex.OpenStar

/-!
# Open stars in the standard realisation

* `Published2.OpenStar.mem_simplexInterior_image_single`: the interior of a simplex that is spanned
  by basis vectors, in coordinates.
* `Published3.mem_openStar_iff`: the open star of a simplex of a finite abstract complex, which is
  defined by barycentric coordinates, is the open star in the standard realisation.
-/

open Geometry.SimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The interior of the simplex spanned by a set of vertices consists of the points whose weights
are positive at these vertices and vanish at the others. -/
theorem Published2.OpenStar.mem_simplexInterior_image_single {s : Finset V} {w : V →₀ ℝ} :
    w ∈ simplexInterior (s.image fun v => Finsupp.single v (1 : ℝ)) ↔
      (∀ v, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∀ v, v ∈ s ↔ w v ≠ 0 := by
  have hb : w ∈ simplexInterior (s.image fun v => Finsupp.single v (1 : ℝ)) ↔
      w ∈ convexHull ℝ ((s.image fun v => Finsupp.single v (1 : ℝ) : Finset (V →₀ ℝ)) :
        Set (V →₀ ℝ)) ∧ ∀ u ⊂ s.image fun v => Finsupp.single v (1 : ℝ),
          w ∉ convexHull ℝ (u : Set (V →₀ ℝ)) := by
    simp [simplexInterior]
  rw [hb, mem_convexHull_image_single]
  constructor
  · rintro ⟨⟨h0, h1, h⟩, hu⟩
    refine ⟨h0, h1, fun v => ⟨fun hv hw => ?_, fun hw => not_not.1 fun hv => hw (h v hv)⟩⟩
    refine hu ((s.erase v).image fun v => Finsupp.single v (1 : ℝ)) ?_
      ((mem_convexHull_image_single _ _).2 ⟨h0, ?_, fun u hu => ?_⟩)
    · exact (Finset.image_ssubset_image single_one_injective).2 (Finset.erase_ssubset hv)
    · rw [← h1, ← Finset.add_sum_erase s _ hv, hw, zero_add]
    · rcases eq_or_ne u v with rfl | hne
      exacts [hw, h u fun hs => hu (Finset.mem_erase.2 ⟨hne, hs⟩)]
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨h0, h1, fun v hv => not_not.1 fun hw => hv ((h v).2 hw)⟩, fun u hu hw => ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.1 hu.1
    refine hu.2 (Finset.image_subset_image fun v hv => not_not.1 fun hvt => (h v).1 hv ?_)
    exact ((mem_convexHull_image_single _ _).1 hw).2.2 v hvt

namespace Published3

variable [Fintype V]

/-- A point of the realisation of a finite complex, given by its barycentric coordinates, lies in
the open star of a simplex exactly when it does so in the standard realisation of the complex. -/
theorem mem_openStar_iff (K : AbstractSimplicialComplex V) (s : Finset V) (x : K.stdRealization) :
    x ∈ openStar K s ↔ Finsupp.equivFunOnFinite.symm x.1 ∈ Published2.OpenStar.openStar
      (onFinsupp K.toPreAbstractSimplicialComplex) (s.image fun v => Finsupp.single v 1) := by
  obtain ⟨-, -, hx, -⟩ := Set.mem_iUnion₂.1 x.2
  constructor
  · rintro ⟨t, ht, hst, h⟩
    refine Set.mem_iUnion₂.2 ⟨_, ⟨⟨t, ht, rfl⟩, Finset.image_subset_image hst⟩,
      Published2.OpenStar.mem_simplexInterior_image_single.2 ⟨hx.1, ?_, fun v => ?_⟩⟩
    · rw [← hx.2]
      exact Finset.sum_subset (Finset.subset_univ t) fun v _ hv => (h v).2 hv
    · exact ⟨fun hv => ((h v).1 hv).ne', fun hv => not_not.1 fun hvt => hv ((h v).2 hvt)⟩
  · intro h
    obtain ⟨_, ⟨⟨t, ht, rfl⟩, hst⟩, hw⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨-, -, h⟩ := Published2.OpenStar.mem_simplexInterior_image_single.1 hw
    exact ⟨t, ht, (Finset.image_subset_image_iff single_one_injective).1 hst, fun v =>
      ⟨fun hv => (hx.1 v).lt_of_ne' ((h v).1 hv), fun hv => not_not.1 fun hne => hv ((h v).2 hne)⟩⟩

end Published3
