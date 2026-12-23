/-
Stars of edges and changes of colourings in a set of triangles.
-/
import Canon.Lemmas.GarsideBaxter.Polyhedron.Basic
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Jump
import Canon.Published3.SimplicialComplex.ModTwoBoundary
import Canon.SimplicialComplex.StarLink

/-!
# Colourings of triangles as chains modulo 2

Triangles are given as sets of three vertices.  They generate a simplicial complex of dimension two.
The triangles at an edge are those in the star of the edge, and the change of a colouring of the
triangles across an edge is the coefficient of the edge in the boundary of the colouring, taken as a
chain modulo 2.

## Main results

* `Published3.Links.edgeStar_eq_simplexStar`
* `Published3.Links.jump_eq_modTwoBoundary`
-/

noncomputable section

open GarsideBaxter.Polyhedron LowDimensionalTopology.Polyhedron

namespace Published3.Links

variable {V : Type*} {T : Set (Finset V)}

/-- **The triangles at an edge** are the triangles in the star of the edge. -/
theorem edgeStar_eq_simplexStar (hT : ∀ t ∈ T, t.card = 3) (e : (generated T).faces)
    (he : e.1.card = 2) :
    edgeStar T e = {t | t ∈ ((generated T).simplexStar e).faces ∧ t.card = 3} := by
  ext t
  constructor
  · rintro ⟨-, ht, het⟩
    have ht0 : t.Nonempty := Finset.card_pos.1 (by rw [hT t ht]; norm_num)
    exact ⟨⟨ht0, t, mem_generated ht ht0, het, subset_rfl⟩, hT t ht⟩
  · rintro ⟨⟨-, u, ⟨-, t', ht', hu⟩, heu, htu⟩, h3⟩
    obtain rfl : t = t' :=
      Finset.eq_of_subset_of_card_le (htu.trans hu) (by rw [hT t' ht', h3])
    exact ⟨he, ht', heu.trans hu⟩

/-- **The change of a colouring across an edge** is the coefficient of the edge in the boundary
modulo 2 of the colouring. -/
theorem jump_eq_modTwoBoundary (hT : ∀ t ∈ T, t.card = 3) (F : Finset V → ZMod 2)
    (e : (generated T).faces) (he : e.1.card = 2) :
    jump T F e = modTwoBoundary (generated T) (fun t => F t) e := by
  have h : edgeStar T e =
      Subtype.val '' {t : (generated T).faces | e.1 ⊆ t.1 ∧ t.1.card = e.1.card + 1} := by
    ext t
    constructor
    · rintro ⟨-, ht, het⟩
      exact ⟨⟨t, mem_generated ht (Finset.card_pos.1 (by rw [hT t ht]; norm_num))⟩,
        ⟨het, by rw [hT t ht, he]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨-, t', ht', hut⟩ := u.2
      have := Finset.eq_of_subset_of_card_le hut (by rw [hT t' ht', hu.2, he])
      exact ⟨he, this ▸ ht', hu.1⟩
  rw [jump, h, finsum_mem_image Subtype.val_injective.injOn, modTwoBoundary]

end Published3.Links
