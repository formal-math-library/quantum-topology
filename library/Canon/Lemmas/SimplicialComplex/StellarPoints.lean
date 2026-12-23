/-
Stellar subdivisions of geometric simplicial complexes at finitely many points.
-/
import Canon.Lemmas.SimplicialComplex.StellarPoint

/-!
# Stellar subdivision at finitely many points

Stellar subdivisions at the points of a finite set, one after the other, make these points vertices
and add no others.  The simplices at a set of vertices stay if the new points lie outside them.

## Main results

* `Geometry.SimplicialComplex.exists_subdivision_vertices_eq`.
-/

open Finset Finsupp

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Finitely many points of a finite complex become vertices** in a subdivision without further
new vertices, which keeps the simplices at the vertices in `Z` if these meet no new point. -/
theorem exists_subdivision_vertices_eq {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {F : Set E} (hF : F.Finite) (hFK : F ⊆ K.space) {Z : Set E} (hZ : Z ⊆ K.vertices)
    (hZF : ∀ s ∈ K.faces, ∀ z ∈ Z, z ∈ s → ∀ p ∈ F, p ∈ convexHull ℝ (s : Set E) →
      p ∈ K.vertices) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧
      K'.vertices = K.vertices ∪ F ∧ ∀ s, ∀ z ∈ Z, z ∈ s → (s ∈ K'.faces ↔ s ∈ K.faces) := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨K, hK, rfl, (Set.union_empty _).symm, fun _ _ _ _ => Iff.rfl⟩
  | @insert p F _ _ ih =>
    obtain ⟨K₁, h₁, hs₁, hv₁, hf₁⟩ := ih ((Set.subset_insert p F).trans hFK)
      fun s hs z hz hzs q hq => hZF s hs z hz hzs q (Set.mem_insert_of_mem p hq)
    by_cases hp : p ∈ K₁.vertices
    · exact ⟨K₁, h₁, hs₁, by rw [Set.union_insert, ← hv₁, Set.insert_eq_of_mem hp], hf₁⟩
    obtain ⟨l, hl, rfl⟩ := mem_space_iff_exists_weights.1 (hs₁ ▸ hFK (Set.mem_insert p F))
    set p := linearCombination ℝ id l with hpl
    have hne := support_nonempty_of_weight_sum hl.2.2
    have hstar : ∀ s ∈ K₁.faces, l.support ⊆ s → ∀ z ∈ Z, z ∉ s := fun s hs hls z hz hzs =>
      hp (hv₁ ▸ Or.inl (hZF s ((hf₁ s z hz hzs).1 hs) z hz hzs p (Set.mem_insert p F)
        (mem_convexHull_iff_exists_finsupp.2 ⟨l, hls, hl.2.1, hl.2.2, rfl⟩)))
    have hsingle : ∀ q, ¬ l.support ⊆ {q} := fun q hq => by
      have h1 := hl.2.2
      rw [Finsupp.support_subset_singleton.1 hq] at h1 hpl
      simp only [linearCombination_single, smul_eq_mul, mul_one, id] at h1 hpl
      refine hp (K₁.down_closed hl.1 (singleton_subset_iff.2 ?_) (singleton_nonempty p))
      obtain ⟨v, hv⟩ := hne
      rw [hpl, h1, one_smul, ← mem_singleton.1 (hq hv)]
      exact hv
    refine ⟨K₁.starring hl, K₁.finite_faces_starring h₁ hl, (K₁.space_starring hl).trans hs₁, ?_,
      fun s z hz hzs => ⟨?_, fun hs => Or.inl ⟨(hf₁ s z hz hzs).2 hs, fun h =>
        hstar s ((hf₁ s z hz hzs).2 hs) h z hz hzs⟩⟩⟩
    · rw [Set.union_insert, ← hv₁]
      ext q
      refine ⟨?_, ?_⟩
      · rintro (⟨hq, -⟩ | ⟨u, -, hq⟩)
        · exact Or.inr hq
        · exact Or.inl (mem_singleton.1 (hq ▸ mem_insert_self p u)).symm
      · rintro (rfl | hq)
        · exact Or.inr ⟨∅, ⟨fun h => hne.ne_empty (subset_empty.1 h), by simpa using hl.1⟩, rfl⟩
        · exact Or.inl ⟨hq, hsingle q⟩
    · rintro (⟨hs, -⟩ | ⟨u, ⟨-, hu⟩, rfl⟩)
      · exact (hf₁ s z hz hzs).1 hs
      · rcases mem_insert.1 hzs with rfl | hzu
        · exact absurd (hv₁ ▸ Or.inl (hZ hz)) hp
        · exact absurd (mem_union_left _ hzu) (hstar _ hu subset_union_right z hz)

end Geometry.SimplicialComplex
