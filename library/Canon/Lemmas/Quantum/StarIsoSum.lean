import Canon.Lemmas.Quantum.HamiltonianSchema

/-!
# Isomorphisms of closed stars: inclusions and sums over the sites

An isomorphism of closed stars of simplicial complexes (`Quantum.IsStarIso`) is injective on
each simplex of the first star, so it respects the inclusions between the faces of such a
simplex, and it matches the sites of the two stars, so a sum over the sites of the first star
is the sum of the corresponding terms over the sites of the second.

A sum over all sets of vertices of a function that vanishes away from the vertices and the
triangles of a complex splits into the sum over the vertices and the sum over the triangles.

## Main results

* `Quantum.IsStarIso.image_subset_image_iff`: inclusions are respected.
* `Quantum.IsStarIso.sum_starSites`: sums over the sites of the two stars.
* `Quantum.sum_eq_sum_singleton_add_sum_sites_three`: vertices and triangles.
-/

namespace Quantum

section StarIso

variable {n m : ℕ} {c : Set ℕ} {K : AbstractSimplicialComplex (Fin n)}
  {K' : AbstractSimplicialComplex (Fin m)} {s : Finset (Fin n)} {f : Fin n → Fin m}

/-- An isomorphism of closed stars respects inclusions between sets of vertices of one simplex of
the first star. -/
theorem IsStarIso.image_subset_image_iff (hf : IsStarIso K K' s f) {t a b : Finset (Fin n)}
    (hts : t ∪ s ∈ K.faces) (ha : a ⊆ t ∪ s) (hb : b ⊆ t ∪ s) :
    a.image f ⊆ b.image f ↔ a ⊆ b := by
  have hinj : Set.InjOn f ((t ∪ s : Finset (Fin n)) : Set (Fin n)) :=
    hf.1.mono fun v hv => by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv | hv
      · exact insert_mem_faces_of_union_mem hts hv
      · exact subset_mem_faces hts (Finset.insert_subset (Finset.mem_union_right _ hv)
          Finset.subset_union_right) (Finset.insert_nonempty _ _)
  rw [← Finset.coe_subset, Finset.coe_image, Finset.coe_image,
    hinj.image_subset_image_iff (Finset.coe_subset.mpr ha) (Finset.coe_subset.mpr hb),
    Finset.coe_subset]

/-- An isomorphism of closed stars carries sums over the sites of the first star to sums over
the sites of the second: two functions that agree at corresponding sites have the same sum. -/
theorem IsStarIso.sum_starSites {M : Type*} [AddCommMonoid M] (hf : IsStarIso K K' s f)
    (g : starSites c K s → M) (g' : starSites c K' (s.image f) → M)
    (h : ∀ (t : starSites c K s) (t' : starSites c K' (s.image f)),
      ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f →
        g' t' = g t) :
    ∑ t', g' t' = ∑ t, g t := by
  classical
  choose e he using hf.exists_starSite (c := c)
  have hbij : Function.Bijective e := by
    refine ⟨fun t₁ t₂ h12 => hf.starSite_injective ?_, fun t' => ?_⟩
    · rw [← he t₁, ← he t₂, h12]
    · obtain ⟨t, ht⟩ := hf.exists_starSite_symm t'
      exact ⟨t, Subtype.ext (Subtype.ext ((he t).trans ht.symm))⟩
  exact (Fintype.sum_bijective e hbij g g' fun t => (h t (e t) (he t)).symm).symm

end StarIso

section Split

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- A sum over all sets of vertices of a complex, of a function that vanishes away from the
vertices and the triangles of the complex, is the sum over the vertices plus the sum over the
triangles. -/
theorem sum_eq_sum_singleton_add_sum_sites_three {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin n) → M)
    (hF : ∀ s, ¬(s ∈ K.faces ∧ (s.card = 1 ∨ s.card = 3)) → F s = 0) :
    ∑ s, F s = ∑ v : Fin n, F {v} + ∑ f : sites {3} K, F f := by
  classical
  have hdisj : Disjoint (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)))
      (sites {3} K) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
    have := (mem_sites.mp hs').2
    simp at this
  rw [← Finset.sum_subset (Finset.subset_univ
    ((Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) ∪ sites {3} K)),
    Finset.sum_union hdisj, Finset.sum_image fun a _ b _ hab => Finset.singleton_injective hab,
    Finset.sum_coe_sort (sites {3} K) F]
  intro s _ hs
  refine hF s fun h => hs ?_
  rcases h.2 with h1 | h3
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  · exact Finset.mem_union_right _ (mem_sites.mpr ⟨h.1, h3⟩)

end Split

end Quantum
