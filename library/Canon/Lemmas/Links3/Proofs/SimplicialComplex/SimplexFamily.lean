import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.LabelList
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Stellar
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Tetrahedra
import Canon.SimplicialComplex.Stellar
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Families of simplices and simplicial complexes

A complex may be given by a family of simplices that contain all others.  The starring of such a
family, its realisation and its alternating count are those of the complex that it generates.

## Main results

* `Published3.Links.SimplexFamily.mem_stellarSubdivisionB_iff`: the starred simplices generate the
  stellar subdivision.
* `Published3.Links.SimplexFamily.tetrahedraSpace_eq`, `trianglesSpace_eq`: the weights on a family
  are the realisation of a list of simplices.
* `Published3.Links.SimplexFamily.eulerChar_eq`: the alternating count of a finite complex is minus
  its Euler characteristic.
-/

open LowDimensionalTopology.Tower.Bundle Manifold3

namespace Published3.Links.SimplexFamily

/-- **Starring a family of simplices is stellar subdivision**: if the simplices in `K` generate the
complex `L`, then those in `stellarFaces e F K` generate its stellar subdivision on `F` with the new
vertex `e`. -/
theorem mem_stellarSubdivisionB_iff {V : Type*} [DecidableEq V] {K : Set (Finset V)}
    {L : PreAbstractSimplicialComplex V}
    (hL : ∀ t, t ∈ L.faces ↔ t.Nonempty ∧ ∃ σ ∈ K, t ⊆ σ) (F : Finset V) (e : V) (t : Finset V) :
    t ∈ (L.stellarSubdivisionB F e).faces ↔ t.Nonempty ∧ ∃ σ ∈ stellarFaces e F K, t ⊆ σ := by
  constructor
  · rintro (⟨ht, hF⟩ | ⟨he, hF, ht⟩)
    · obtain ⟨hne, σ, hσ, hts⟩ := (hL t).1 ht
      refine ⟨hne, ?_⟩
      by_cases hFs : F ⊆ σ
      · obtain ⟨u, hu, hut⟩ := Finset.not_subset.1 hF
        exact ⟨_, .inr ⟨σ, hσ, hFs, u, hu, rfl⟩, fun v hv => Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨fun h => hut (h ▸ hv), hts hv⟩)⟩
      · exact ⟨σ, .inl ⟨hσ, hFs⟩, hts⟩
    · obtain ⟨-, σ, hσ, hts⟩ := (hL _).1 ht
      obtain ⟨u, hu, hut⟩ := Finset.not_subset.1 hF
      refine ⟨⟨e, he⟩, _, .inr ⟨σ, hσ, Finset.subset_union_right.trans hts, u, hu, rfl⟩,
        fun v hv => ?_⟩
      rcases eq_or_ne v e with rfl | hve
      · exact Finset.mem_insert_self _ _
      · have hv' := Finset.mem_erase.2 ⟨hve, hv⟩
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hut (h ▸ hv'),
          hts (Finset.mem_union_left _ hv')⟩)
  · rintro ⟨hne, τ, ⟨hτ, hF⟩ | ⟨σ, hσ, hF, u, hu, rfl⟩, ht⟩
    · exact .inl ⟨(hL t).2 ⟨hne, τ, hτ, ht⟩, fun h => hF (h.trans ht)⟩
    · have hsub : ∀ v ∈ t, v ≠ e → v ≠ u ∧ v ∈ σ := fun v hv hve =>
        Finset.mem_erase.1 (Finset.mem_of_mem_insert_of_ne (ht hv) hve)
      by_cases he : e ∈ t
      · refine .inr ⟨he, fun h => ?_, (hL _).2 ⟨⟨u, Finset.mem_union_right _ hu⟩, σ, hσ,
          Finset.union_subset (fun v hv => ?_) hF⟩⟩
        · obtain ⟨hue, hut⟩ := Finset.mem_erase.1 (h hu)
          exact (hsub u hut hue).1 rfl
        · obtain ⟨hve, hv⟩ := Finset.mem_erase.1 hv
          exact (hsub v hv hve).2
      · have hte : ∀ v ∈ t, v ≠ e := fun v hv h => he (h ▸ hv)
        exact .inl ⟨(hL t).2 ⟨hne, σ, hσ, fun v hv => (hsub v hv (hte v hv)).2⟩,
          fun h => (hsub u (h hu) (hte u (h hu))).1 rfl⟩

/-- The realisation of a list of simplices is the set of weights on the label sets of its
members. -/
theorem tetrahedraSpace_eq (c : ℕ × List (List ℕ)) :
    tetrahedraSpace c = trianglesSpace
      {s | ∃ l ∈ c.2, s = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l} := by
  ext x
  simp only [tetrahedraSpace, trianglesSpace, weightsOn_eq_closedFace, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨l, hl, hx⟩ => ⟨_, ⟨l, hl, rfl⟩, hx⟩, fun ⟨_, ⟨l, hl, e⟩, hx⟩ => ⟨l, hl, e ▸ hx⟩⟩

/-- The set of weights on the members of a finite family of sets of labels is the realisation of the
list of these sets. -/
theorem trianglesSpace_eq {n : ℕ} (K : Finset (Finset (Fin (n + 1)))) :
    trianglesSpace (K : Set (Finset (Fin (n + 1)))) =
      tetrahedraSpace (n, K.toList.map fun s => s.toList.map Fin.val) := by
  rw [tetrahedraSpace_eq]
  congr 1
  ext s
  simp [eq_comm, Fin.val_inj]

/-- **The alternating count is minus the Euler characteristic** of a finite complex. -/
theorem eulerChar_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) :
    K.eulerChar = -Port.TriangleSurface.alternatingCount hK.toFinset := by
  rw [Geometry.SimplicialComplex.eulerChar, Port.TriangleSurface.alternatingCount,
    ← Finset.sum_neg_distrib,
    finsum_set_coe_eq_finsum_mem (f := fun s : Finset E => (-1 : ℤ) ^ (s.card + 1)),
    finsum_mem_eq_finite_toFinset_sum _ hK]
  exact Finset.sum_congr rfl fun s _ => by rw [pow_succ, mul_neg_one]

end Published3.Links.SimplexFamily
