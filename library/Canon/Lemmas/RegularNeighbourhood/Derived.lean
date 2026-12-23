/-
Faces of derived subdivisions.
-/
import Canon.Published2.DerivedSubdivision

/-!
# Faces of derived subdivisions

A face of the derived subdivision of a simplicial complex is the set of the centres of a chain of
simplices.  The chain consists of the simplices whose centres lie in the face.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.centre_mem_convexHull_iff`: the centres in a simplex.
* `ComparisonTheorems.RegularNeighbourhood.injOn_centre`: different simplices have different centres.
* `ComparisonTheorems.RegularNeighbourhood.space_derivedSubdivision`: the subdivision covers the complex.
* `ComparisonTheorems.RegularNeighbourhood.mem_faces_derivedSubdivision_iff`: the faces.
-/

namespace ComparisonTheorems.RegularNeighbourhood

open Geometry Published2.DerivedSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {c : Finset E → E}
  {s t : Finset E}

/-- A simplex contains the centres of its faces, and no others. -/
theorem centre_mem_convexHull_iff (hc : IsCentreMap K c) (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    c s ∈ convexHull ℝ (t : Set E) ↔ s ⊆ t := by
  classical
  refine ⟨fun h => ?_, fun h => convexHull_mono (Finset.coe_subset.2 h) (hc s hs).1⟩
  by_contra hst
  refine (hc s hs).2 (Set.mem_iUnion₂.2 ⟨s ∩ t, ?_, ?_⟩)
  · exact Finset.inter_subset_left.ssubset_of_ne fun h => hst (Finset.inter_eq_left.1 h)
  · rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨(hc s hs).1, h⟩

/-- Different simplices have different centres. -/
theorem injOn_centre (hc : IsCentreMap K c) : Set.InjOn c K.faces := fun s hs t ht h =>
  ((centre_mem_convexHull_iff hc hs ht).1 (h ▸ (hc t ht).1)).antisymm
    ((centre_mem_convexHull_iff hc ht hs).1 (h ▸ (hc s hs).1))

/-- A derived subdivision covers the complex. -/
theorem space_derivedSubdivision (hc : IsCentreMap K c) :
    (derivedSubdivision K c hc).space = K.space := by
  ext p
  simp only [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨x, ⟨C, hne, hC, h, hx⟩, hp⟩
    obtain ⟨t, ht, hle⟩ := exists_top hne h
    refine ⟨t, hC ht, convexHull_min ?_ (convex_convexHull ℝ _) hp⟩
    rw [hx]
    rintro _ ⟨s, hs, rfl⟩
    exact (centre_mem_convexHull_iff hc (hC hs) (hC ht)).2 (hle s hs)
  · rintro ⟨t, ht, hp⟩
    classical
    obtain ⟨C, hne, hC, h, -, hp⟩ := exists_chain_mem_convexHull hc ht hp
    exact ⟨C.image c, ⟨C, hne, hC, h, Finset.coe_image⟩, by rwa [Finset.coe_image]⟩

/-- The derived subdivision of a finite complex is finite. -/
theorem finite_derivedSubdivision (hK : K.faces.Finite) (hc : IsCentreMap K c) :
    (derivedSubdivision K c hc).faces.Finite := by
  refine ((hK.image c).finite_subsets.preimage Finset.coe_injective.injOn).subset ?_
  rintro x ⟨C, -, hC, -, hx⟩
  exact hx.subset.trans (Set.image_mono hC)

/-- The faces of a derived subdivision are the nonempty finite sets of centres of comparable
simplices. -/
theorem mem_faces_derivedSubdivision_iff (hc : IsCentreMap K c) {x : Finset E} :
    x ∈ (derivedSubdivision K c hc).faces ↔ x.Nonempty ∧ (∀ p ∈ x, ∃ s ∈ K.faces, c s = p) ∧
      ∀ s ∈ K.faces, ∀ t ∈ K.faces, c s ∈ x → c t ∈ x → s ⊆ t ∨ t ⊆ s := by
  classical
  constructor
  · rintro ⟨C, hne, hC, h, hx⟩
    have key {s : Finset E} (hs : s ∈ K.faces) (hsx : c s ∈ x) : s ∈ C := by
      obtain ⟨r, hr, e⟩ : c s ∈ c '' C := hx ▸ hsx
      exact injOn_centre hc (hC hr) hs e ▸ hr
    refine ⟨Finset.coe_nonempty.1 (hx ▸ (Finset.coe_nonempty.2 hne).image c), fun p hp => ?_,
      fun s hs t ht hsx htx => h.total (key hs hsx) (key ht htx)⟩
    obtain ⟨s, hs, rfl⟩ : p ∈ c '' C := hx ▸ hp
    exact ⟨s, hC hs, rfl⟩
  · rintro ⟨⟨p, hp⟩, hx, h⟩
    choose! g hg hgc using hx
    have hgx {s : Finset E} (hs : s ∈ x.image g) : s ∈ K.faces ∧ c s ∈ x := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨hg q hq, (hgc q hq).symm ▸ hq⟩
    refine ⟨x.image g, ⟨g p, Finset.mem_image_of_mem g hp⟩, fun s hs => (hgx hs).1,
      fun s hs t ht _ => h s (hgx hs).1 t (hgx ht).1 (hgx hs).2 (hgx ht).2, ?_⟩
    rw [Finset.coe_image, ← Set.image_comp]
    exact ((Set.image_congr fun q hq => hgc q hq).trans (Set.image_id _)).symm

end ComparisonTheorems.RegularNeighbourhood
