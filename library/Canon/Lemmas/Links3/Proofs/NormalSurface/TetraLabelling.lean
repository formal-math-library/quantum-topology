/-
Labels on the pairs of vertices of listed tetrahedra as simplicial cocycles.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.GroupPotential
import Canon.Lemmas.FurtherNotions.SimplicialCocycle

/-!
# Labels on the pairs of vertices of tetrahedra

The proofs about normal surfaces use labels in a group on the pairs of vertices of finitely many
tetrahedra that multiply inside each tetrahedron.  These are the simplicial 1-cocycles on the
complex of the tetrahedra and their faces.

## Main results

* `Published3.Links.TetraLabelling.isLabelling_iff`: labels multiply inside each tetrahedron if and
  only if they are there the values of a cocycle.
* `Published3.Links.TetraLabelling.existsUnique_cocycle_iff`: labels that give exactly one cocycle.
-/

open Canon Published2

namespace Published3.Links.TetraLabelling

variable {V G : Type*} [Group G]

/-- The simplicial complex of the faces of the tetrahedra, and of all single vertices. -/
def faceComplex (K : TetraComplex V) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ((∃ v, s = {v}) ∨ ∃ t ∈ K.tets, s ⊆ t)}
  isRelLowerSet_faces := by
    rintro s ⟨h, h'⟩
    refine ⟨h, fun r hr hr' => ⟨hr', h'.imp ?_ fun ⟨t, ht, hst⟩ => ⟨t, ht, hr.trans hst⟩⟩⟩
    rintro ⟨v, rfl⟩
    exact ⟨v, (Finset.subset_singleton_iff.1 hr).resolve_left hr'.ne_empty⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, .inl ⟨v, rfl⟩⟩

/-- **Labels that multiply inside each tetrahedron are the simplicial 1-cocycles** on the complex of
the tetrahedra, up to the labels of a vertex with itself where no tetrahedron contains it. -/
theorem existsUnique_cocycle_iff [LinearOrder V] (K : TetraComplex V) (a : V → V → G) :
    (∃! c : SimplicialCocycle (faceComplex K) G, ∀ u v, {u, v} ∈ faceComplex K → c u v = a u v) ↔
      NormalSurfaces.Haken.IsLabelling K a ∧ ∀ v, (∀ t ∈ K.tets, v ∉ t) → a v v = 1 := by
  rw [SimplicialCocycle.existsUnique_iff]
  refine ⟨fun h => ⟨fun s hs u hu v hv w hw => ?_, fun v _ => ?_⟩,
    fun ⟨h, h'⟩ s hs u hu v hv w hw => ?_⟩
  · exact h s ⟨⟨u, hu⟩, .inr ⟨s, hs, subset_rfl⟩⟩ u hu v hv w hw
  · have hv := Finset.mem_singleton_self v
    exact mul_eq_left.1 (h {v} ((faceComplex K).singleton_mem v) v hv v hv v hv)
  · obtain ⟨-, ⟨x, rfl⟩ | ⟨t, ht, hst⟩⟩ := hs
    · rw [Finset.mem_singleton] at hu hv hw
      subst hu hv hw
      by_cases hx : ∃ t ∈ K.tets, w ∈ t
      · obtain ⟨t, ht, hwt⟩ := hx
        exact h t ht w hwt w hwt w hwt
      · push Not at hx
        rw [h' w hx, mul_one]
    · exact h t ht u (hst hu) v (hst hv) w (hst hw)

/-- **Labels multiply inside each tetrahedron** if and only if they have on the tetrahedra the
values of a simplicial 1-cocycle. -/
theorem isLabelling_iff [LinearOrder V] (K : TetraComplex V) (a : V → V → G) :
    NormalSurfaces.Haken.IsLabelling K a ↔
      ∃ c : SimplicialCocycle (faceComplex K) G, ∀ t ∈ K.tets, ∀ u ∈ t, ∀ v ∈ t, c u v = a u v := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ t ht u hu v hv w hw => ?_⟩
  · let b (u v : V) : G := if ∃ t ∈ K.tets, u ∈ t ∧ v ∈ t then a u v else 1
    have hb {t} (ht : t ∈ K.tets) {u} (hu : u ∈ t) {v} (hv : v ∈ t) : b u v = a u v :=
      if_pos ⟨t, ht, hu, hv⟩
    obtain ⟨c, hc, -⟩ := (existsUnique_cocycle_iff K b).2
      ⟨fun t ht u hu v hv w hw => by
        rw [hb ht hu hv, hb ht hv hw, hb ht hu hw, h t ht u hu v hv w hw], fun v hv => if_neg fun ⟨t, ht, h, _⟩ => hv t ht h⟩
    exact ⟨c, fun t ht u hu v hv => (hc u v ⟨⟨u, by simp⟩, .inr ⟨t, ht, by
      simp [Finset.insert_subset_iff, hu, hv]⟩⟩).trans (hb ht hu hv)⟩
  · rw [← hc t ht u hu v hv, ← hc t ht v hv w hw, ← hc t ht u hu w hw]
    exact c.mul_apply (s := t) ⟨⟨u, hu⟩, .inr ⟨t, ht, subset_rfl⟩⟩ hu hv hw

end Published3.Links.TetraLabelling
