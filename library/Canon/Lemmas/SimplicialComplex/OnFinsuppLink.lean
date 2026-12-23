/-
Links and stars in standard realisations, by index sets; the abstract complex of a link.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap

/-!
# Links and stars in standard realisations

For the standard realisation `onFinsupp P` of an abstract complex `P` on an index type `ι`, whose
vertices are basis vectors of `ι →₀ ℝ`, the faces of the link and of the star of the simplex with
index set `c` are described by index sets, and in particular for the boundary of the standard
simplex. The abstract complex of the faces of a link of a geometric complex is the link of its
abstract complex.
-/

namespace Geometry.SimplicialComplex

section general

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The faces of the link of `s` in a geometric complex are those of the link of `s` in its
abstract complex. -/
theorem toPreAbstractSimplicialComplex_link_eq (K : SimplicialComplex ℝ E) (s : Finset E) :
    (K.link s).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.link s := by
  ext t
  constructor
  · rintro ⟨ht, hd, hu⟩
    exact ⟨K.nonempty_of_mem_faces ht, hd.symm, Finset.union_comm s t ▸ hu⟩
  · rintro ⟨hne, hd, hu⟩
    exact ⟨K.down_closed hu Finset.subset_union_left hne, hd.symm, Finset.union_comm t s ▸ hu⟩

end general

section realisation

variable {ι : Type*} [DecidableEq ι]

/-- In the standard realisation of `P`, a set of basis vectors is a face of the link of the
simplex with index set `c` exactly when its index set is a face of `P` that does not meet `c` and
whose union with `c` is a face of `P`. -/
theorem image_single_mem_faces_link_onFinsupp_iff (P : PreAbstractSimplicialComplex ι)
    (c u : Finset ι) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) P).link (c.image fun i => Finsupp.single i (1 : ℝ))).faces ↔
      u ∈ P.faces ∧ Disjoint c u ∧ c ∪ u ∈ P.faces := by
  show _ ∈ (onFinsupp (𝕜 := ℝ) P).faces ∧ Disjoint _ _ ∧ _ ∪ _ ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ _
  rw [← Finset.image_union, image_single_mem_faces_onFinsupp, image_single_mem_faces_onFinsupp,
    Finset.disjoint_image single_one_injective]

/-- In the standard realisation of `P`, a set of basis vectors is a face of the star of the
simplex with index set `c` exactly when its index set is a face of `P` whose union with `c` is a
face of `P`. -/
theorem image_single_mem_faces_star_onFinsupp_iff (P : PreAbstractSimplicialComplex ι)
    (c u : Finset ι) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) P).star (c.image fun i => Finsupp.single i (1 : ℝ))).faces ↔
      u ∈ P.faces ∧ c ∪ u ∈ P.faces := by
  show _ ∈ (onFinsupp (𝕜 := ℝ) P).faces ∧ _ ∪ _ ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ _
  rw [← Finset.image_union, image_single_mem_faces_onFinsupp, image_single_mem_faces_onFinsupp]

end realisation

namespace stdSimplexBoundary

/-- A set of basis vectors is a face of the boundary of the standard simplex exactly when it is
nonempty and not the set of all of them. -/
theorem image_single_mem_faces_iff (n : ℕ) (u : Finset (Fin (n + 1))) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈ (stdSimplexBoundary n).faces ↔
      u.Nonempty ∧ u ≠ Finset.univ :=
  image_single_mem_faces_onFinsupp _ u

/-- A face of the boundary of the standard `n`-simplex has at most `n` vertices. -/
theorem card_le_of_mem_faces {n : ℕ} {s : Finset (Fin (n + 1) →₀ ℝ)}
    (hs : s ∈ (stdSimplexBoundary n).faces) : s.card ≤ n := by
  obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
  rw [Finset.card_image_of_injective _ single_one_injective]
  have h := (Finset.card_lt_iff_ne_univ u).2 hu.2
  rw [Fintype.card_fin] at h
  omega

end stdSimplexBoundary

end Geometry.SimplicialComplex
