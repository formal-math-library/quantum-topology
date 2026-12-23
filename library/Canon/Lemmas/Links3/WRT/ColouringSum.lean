/-
The Kauffman multi-bracket of sums of colours, expanded over the colourings.
-/
import Canon.Lemmas.LinkPoly.MultiBracket
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The multi-bracket of sums of colours

A link diagram every component of which carries one linear combination of colours has as
multi-bracket the sum over all colourings of the components by the terms of the combination.
-/

open Polynomial

namespace Published3.WRT

variable {R : Type*} [CommRing R]

/-- If every component `c` of a diagram carries the colour `∑_{i ∈ s} a_i q_i`, the multi-bracket
is the sum over the colourings `i` of the components by elements of `s` of the products
`∏_c a_{i_c}` times the multi-brackets with the colours `q_{i_c}`. -/
theorem multiBracketAt_sum (A : Rˣ) (D : Diagram.PD) (s : Finset ℕ) (a : ℕ → R) (q : ℕ → R[X]) :
    LinkPoly.multiBracketAt A D (fun _ => ∑ i ∈ s, C (a i) * q i) =
      ∑ i ∈ Fintype.piFinset fun _ : D.Component => s,
        (∏ c, a (i c)) * LinkPoly.multiBracketAt A D fun c => q (i c) := by
  classical
  let M : MultilinearMap R (fun _ : D.Component => R[X]) R :=
    { toFun := LinkPoly.multiBracketAt A D
      map_update_add' := fun p j x y => by
        convert LinkPoly.multiBracketAt_update_add A D p j x y
      map_update_smul' := fun p j c x => by
        rw [smul_eq_mul]
        convert LinkPoly.multiBracketAt_update_smul A D p j c x }
  have h := M.map_sum_finset (fun _ i => a i • q i) fun _ => s
  simp only [smul_eq_C_mul] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  have h2 := M.map_smul_univ (fun c => a (i c)) fun c => q (i c)
  simp only [smul_eq_C_mul, smul_eq_mul] at h2
  exact h2

end Published3.WRT
