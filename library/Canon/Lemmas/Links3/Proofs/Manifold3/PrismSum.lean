import Canon.Manifold3.GromovNorm.Proofs.Smearing.CutVolume
import Canon.Published2.Prism.Basic

/-!
# The prism over a triangle in the proof of smearing

The proof that smeared simplices have the right volume moves the three corners of a triangle by a
map and sums a function of four points over the three tetrahedra of the prism between the two
triangles. They are the simplices of the staircase triangulation of the prism, with its signs.

## Main result

* `Published3.Links.PrismSum.prismSum_eq`: the sum over the simplices of the official triangulation.
-/

namespace Published3.Links.PrismSum

open Manifold3.GromovThurston

/-- The sum of a function of four points over the prism between three points `a` and their images
under `s` is the prism operator of the function: the alternating sum over the simplices
`[v₀, …, vᵢ, wᵢ, …, w₂]` of the staircase triangulation of the prism, with `a j` at the bottom
vertex `v_j` and `s (a j)` at the top vertex `w_j`. -/
theorem prismSum_eq {A : Type*} (F : (Fin 4 → A) → ℝ) (s : A → A) (a : Fin 3 → A) :
    prismSum F s a = Published2.Prism.operator F a (s ∘ a) := by
  have h : ∀ i : Fin 3, Published2.Prism.vertices a (s ∘ a) i = ![![a 0, s (a 0), s (a 1), s (a 2)],
        ![a 0, a 1, s (a 1), s (a 2)], ![a 0, a 1, a 2, s (a 2)]] i := fun i => by
    funext k
    fin_cases i <;> fin_cases k <;> rfl
  change _ = ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • F (Published2.Prism.vertices a (s ∘ a) i)
  simp only [h, Fin.sum_univ_three, prismSum]
  simp
  ring

end Published3.Links.PrismSum
