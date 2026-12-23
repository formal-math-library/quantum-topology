/-
Finite simplicial complexes given by a table of facets with increasing vertices.
-/
import Canon.Triangulation.Simplex
import Mathlib.Data.Finset.Sort
import Mathlib.Order.WellFounded

/-!
# Complexes given by a table of facets

A pure simplicial complex of dimension `d` on the vertices `0, …, n - 1` can be given by the table
`V : Fin m → Fin (d + 1) → Fin n` of its facets, the row `V i` listing the vertices of the `i`-th
facet in increasing order.  This file builds the complex and the triangulation of its geometric
realisation from such a table, identifies the `d`-simplices with the rows, and reduces the
conditions on orientations to statements about the table, which are decidable.

## Main definitions and results

* `AbstractSimplicialComplex.ofFacets V hV`: the complex whose faces are the non-empty sets of
  vertices contained in a row of `V`.
* `TriangulationB.ofFacets V hV`: the triangulation of the realisation of this complex by the
  identity map.
* `TriangulationB.ofFacets.facetEquiv`: the rows of the table are the `d`-simplices, and
  `TriangulationB.ofFacets.facet_vertex`: the vertices of the `i`-th one, in order, are `V i`.
* `TriangulationB.ofFacets.exists_vertex_eq`: the vertices of every simplex are, in order, entries
  of one row.
* `TriangulationB.ofFacets.orientation`: signs on the rows orient the triangulation as soon as
  they cancel on each face of a facet.
-/

open Finset

namespace AbstractSimplicialComplex

variable {n m d : ℕ}

/-- The complex on the vertices `0, …, n - 1` spanned by the rows of the table `V`: its faces are
the non-empty sets of vertices all of whose elements are entries of one row.  Every vertex is
required to be an entry of the table. -/
def ofFacets (V : Fin m → Fin (d + 1) → Fin n) (hV : ∀ v, ∃ i j, V i j = v) :
    AbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ ∃ i, ∀ v ∈ s, ∃ j, V i j = v}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    obtain ⟨i, hi⟩ := hs.2
    exact ⟨i, fun v hv => hi v (hts hv)⟩
  singleton_mem v := by
    obtain ⟨i, j, h⟩ := hV v
    exact ⟨singleton_nonempty v, i, fun w hw => ⟨j, by rw [mem_singleton.1 hw, h]⟩⟩

end AbstractSimplicialComplex

namespace TriangulationB

variable {n m d : ℕ}

/-- The triangulation of the realisation of the complex spanned by the rows of the table `V`,
by the identity map. -/
abbrev ofFacets (V : Fin m → Fin (d + 1) → Fin n) (hV : ∀ v, ∃ i j, V i j = v) :
    TriangulationB (AbstractSimplicialComplex.ofFacets V hV).stdRealization :=
  TriangulationB.ofHomeomorph (AbstractSimplicialComplex.ofFacets V hV) (Homeomorph.refl _)

/-- The simplices of each dimension of the triangulation given by a table form a finite type. -/
noncomputable instance ofFacets.instFintypeSimplex (V : Fin m → Fin (d + 1) → Fin n)
    (hV : ∀ v, ∃ i j, V i j = v) (k : ℕ) : Fintype ((ofFacets V hV).Simplex k) :=
  Simplex.instFintype _ k

namespace ofFacets

/-- Removing the `j`-th value of an injective function on `Fin (d + 1)` from its set of values
leaves the values at the other arguments. -/
theorem image_erase {f : Fin (d + 1) → Fin n} (hf : Function.Injective f) (j : Fin (d + 1)) :
    (univ.image f).erase (f j) = univ.image (f ∘ j.succAbove) := by
  ext v
  simp only [mem_erase, mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := k) (y := j) (fun h => hne (h ▸ rfl))
    exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j l (hf h), _, rfl⟩

/-- Two increasing functions on `Fin d` with the same set of values are equal. -/
theorem image_eq_image_iff {f g : Fin d → Fin n} (hf : StrictMono f) (hg : StrictMono g) :
    univ.image f = univ.image g ↔ f = g := by
  refine ⟨fun h => (StrictMono.range_inj hf hg).1 ?_, fun h => by rw [h]⟩
  have := congrArg (fun u : Finset (Fin n) => (u : Set (Fin n))) h
  simpa only [coe_image, coe_univ, Set.image_univ] using this

variable {V : Fin m → Fin (d + 1) → Fin n} {hV : ∀ v, ∃ i j, V i j = v}

/-- The `i`-th row of a table with increasing rows, as a `d`-simplex of the triangulation. -/
def facet (hmono : ∀ i, StrictMono (V i)) (i : Fin m) : (ofFacets V hV).Simplex d :=
  ⟨(univ.image (V i) : Finset (Fin n)),
    ⟨⟨V i 0, mem_image_of_mem (V i) (mem_univ 0)⟩, i, fun _ hv =>
      (mem_image.1 hv).imp fun _ h => h.2⟩,
    (card_image_of_injective univ (hmono i).injective).trans
      (card_univ.trans (Fintype.card_fin _))⟩

variable (hmono : ∀ i, StrictMono (V i))

/-- The vertices of the `i`-th facet, in increasing order, are the entries of the `i`-th row. -/
theorem facet_vertex (i : Fin m) (j : Fin (d + 1)) :
    (facet (hV := hV) hmono i).vertex j = V i j :=
  (congrFun (orderEmbOfFin_unique (facet (hV := hV) hmono i).2.2
    (fun x => mem_image_of_mem (V i) (mem_univ x)) (hmono i)) j).symm

/-- Every `d`-simplex of the triangulation is a row of the table. -/
theorem exists_facet_eq (s : (ofFacets V hV).Simplex d) : ∃ i, facet hmono i = s := by
  obtain ⟨i, hi⟩ := s.2.1.2
  refine ⟨i, Subtype.ext (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro v hv
    obtain ⟨j, hj⟩ := hi v hv
    exact mem_image.2 ⟨j, mem_univ j, hj⟩
  · exact ((facet (hV := hV) hmono i).2.2.trans s.2.2.symm).le

/-- Distinct rows are distinct simplices. -/
theorem facet_injective (hinj : ∀ i j, (∀ k, V i k = V j k) → i = j) :
    Function.Injective (facet (hV := hV) hmono) := by
  intro i j h
  refine hinj i j fun k => ?_
  rw [← facet_vertex (hV := hV) hmono i k, ← facet_vertex (hV := hV) hmono j k, h]

/-- The rows of a table with increasing, pairwise distinct rows are the `d`-simplices of the
triangulation. -/
noncomputable def facetEquiv (hinj : ∀ i j, (∀ k, V i k = V j k) → i = j) :
    Fin m ≃ (ofFacets V hV).Simplex d :=
  Equiv.ofBijective (facet hmono) ⟨facet_injective hmono hinj, exists_facet_eq hmono⟩

/-- The simplex of the `i`-th row under the identification of the rows with the `d`-simplices. -/
theorem facetEquiv_apply (hinj : ∀ i j, (∀ k, V i k = V j k) → i = j) (i : Fin m) :
    facetEquiv (hV := hV) hmono hinj i = facet hmono i :=
  rfl

include hmono in
/-- The vertices of every simplex of the triangulation are, in increasing order, entries of one
row of the table, in increasing positions. -/
theorem exists_vertex_eq {k : ℕ} (s : (ofFacets V hV).Simplex k) :
    ∃ i, ∃ e : Fin (k + 1) → Fin (d + 1), StrictMono e ∧ ∀ a, s.vertex a = V i (e a) := by
  obtain ⟨i, hi⟩ := s.2.1.2
  choose e he using fun a : Fin (k + 1) => hi (s.vertex a) (orderEmbOfFin_mem s.1 s.2.2 a)
  refine ⟨i, e, fun a b hab => ?_, fun a => (he a).symm⟩
  have h := s.vertex.strictMono hab
  rw [← he a, ← he b] at h
  exact (hmono i).lt_iff_lt.1 h

/-- Removing the `j`-th vertex from the `i`-th facet leaves the set of the other entries of the
`i`-th row. -/
theorem facet_erase (i : Fin m) (j : Fin (d + 1)) :
    (facet (hV := hV) hmono i).1.erase ((facet (hV := hV) hmono i).vertex j) =
      (univ.image (V i ∘ j.succAbove) : Finset (Fin n)) := by
  rw [facet_vertex]
  exact image_erase (hmono i).injective j

include hmono in
/-- If the signs of the facets cancel around every face of a facet, they cancel around every set
of vertices. -/
theorem sum_boundary_eq_zero (sgn : Fin m → ℤˣ)
    (h : ∀ (i₀ : Fin m) (j₀ : Fin (d + 1)), ∑ i, ∑ j : Fin (d + 1),
      (if V i ∘ j.succAbove = V i₀ ∘ j₀.succAbove then (-1 : ℤ) ^ (j : ℕ) * (sgn i : ℤ) else 0)
        = 0) (t : Finset (Fin n)) :
    ∑ i, ∑ j : Fin (d + 1),
      (if univ.image (V i ∘ j.succAbove) = t then (-1 : ℤ) ^ (j : ℕ) * (sgn i : ℤ) else 0) = 0 := by
  by_cases hex : ∃ (i₀ : Fin m) (j₀ : Fin (d + 1)), univ.image (V i₀ ∘ j₀.succAbove) = t
  · obtain ⟨i₀, j₀, rfl⟩ := hex
    simp only [image_eq_image_iff ((hmono _).comp (Fin.strictMono_succAbove _))
      ((hmono i₀).comp (Fin.strictMono_succAbove j₀))]
    exact h i₀ j₀
  · push Not at hex
    simp [hex]

/-- Signs on the rows of a table with increasing, pairwise distinct rows orient the triangulation,
provided that on every face of a facet, obtained by leaving out one entry of a row, the signs of
the facets around it cancel: the sum of `(-1) ^ j * sgn i` over the rows `i` and positions `j`
that leave the same face is zero.  The sign of the `i`-th facet is `sgn i`
(`TriangulationB.ofFacets.orientation_sign`). -/
noncomputable def orientation (hinj : ∀ i j, (∀ k, V i k = V j k) → i = j) (sgn : Fin m → ℤˣ)
    (h : ∀ (i₀ : Fin m) (j₀ : Fin (d + 1)), ∑ i, ∑ j : Fin (d + 1),
      (if V i ∘ j.succAbove = V i₀ ∘ j₀.succAbove then (-1 : ℤ) ^ (j : ℕ) * (sgn i : ℤ) else 0)
        = 0) :
    (ofFacets V hV).Orientation d where
  sign s := sgn ((facetEquiv hmono hinj).symm s)
  boundary_eq_zero := by
    intro t _
    rw [finsum_eq_sum_of_fintype, ← (facetEquiv (hV := hV) hmono hinj).sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      (sum_boundary_eq_zero hmono sgn h t)
    rw [Equiv.symm_apply_apply]
    exact if_congr (Eq.congr_left (facet_erase hmono i j)) rfl rfl

/-- The orientation given by signs on the rows gives the `i`-th facet the sign `sgn i`. -/
theorem orientation_sign (hinj : ∀ i j, (∀ k, V i k = V j k) → i = j) (sgn : Fin m → ℤˣ)
    (h : ∀ (i₀ : Fin m) (j₀ : Fin (d + 1)), ∑ i, ∑ j : Fin (d + 1),
      (if V i ∘ j.succAbove = V i₀ ∘ j₀.succAbove then (-1 : ℤ) ^ (j : ℕ) * (sgn i : ℤ) else 0)
        = 0) (i : Fin m) :
    (orientation (hV := hV) hmono hinj sgn h).sign (facet hmono i) = sgn i :=
  congrArg sgn ((facetEquiv (hV := hV) hmono hinj).symm_apply_apply i)

end ofFacets

end TriangulationB
