/-
The Kirby colour of one degree in graded vector spaces.
-/
import Canon.Lemmas.ReshetikhinTuraev.ColourSum
import Canon.ReshetikhinTuraev.Refined

/-!
# Refined sums in graded vector spaces with every component of one degree

If the degree of the line of `g` is `g` itself, the part of degree `g` of the Kirby colour is that
line, so the refined sum of a closed braid is `c g g` to the power the sum of all the entries of
its linking matrix.  The Hopf link has a non-trivial entry between its two components, the split
pair of unknots has none.

## Main results

* `ReshetikhinTuraev.gradedKirbySum_vecG_const`: this value.
* `ReshetikhinTuraev.gradedKirbySum_vecG_hopf`: on the Hopf link it is `(c g g) ^ 2`.
* `ReshetikhinTuraev.gradedKirbySum_vecG_split`: on two split unknots it is `1`.
-/

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat groupCohomology braidClosureValue

universe u v

variable {k : Type u} [Field k] {A : Type v} [CommGroup A] [Fintype A]
  (ζ : mulAbelianCocycles₃ A kˣ)
  [HasBiproduct fun g : A => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g]

/-- With every component of degree `g` the refined sum is the scalar `c g g` to the power the sum
of the entries of the linking matrix. -/
theorem gradedKirbySum_vecG_const {n : ℕ} (w : List (Fin (n - 1) × Bool)) (g : A) :
    gradedKirbySum k (VecG.twist ζ) (fun h : A => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) h)
        (fun h : A => h) w (fun _ => g) =
      ((ζ.1.2 g g ^ (∑ a, ∑ b, linkingMatrix w a b) : kˣ) : k) := by
  classical
  unfold gradedKirbySum
  rw [Finset.sum_eq_single (fun _ => g)
    (fun col _ hne => if_neg fun h => hne (funext h)) (fun h => (h (Finset.mem_univ _)).elim),
    if_pos fun _ => rfl]
  simp [VecG.ribbonScalarDim_twist_single, endScalar_colouredTrace_vecG_const ζ (fun h => h) g w]

/-- On the Hopf link both of whose components have the degree `g` the refined sum is
`(c g g) ^ 2`. -/
theorem gradedKirbySum_vecG_hopf (g : A) :
    gradedKirbySum k (VecG.twist ζ) (fun h : A => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) h)
        (fun h : A => h) [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] (fun _ => g) =
      ((ζ.1.2 g g : kˣ) : k) ^ 2 := by
  rw [gradedKirbySum_vecG_const, sum_sum_linkingMatrix]
  rfl

/-- On two split unknots, each of degree `g`, the refined sum is `1`. -/
theorem gradedKirbySum_vecG_split (g : A) :
    gradedKirbySum k (VecG.twist ζ) (fun h : A => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) h)
        (fun h : A => h) ([] : List (Fin (2 - 1) × Bool)) (fun _ => g) = 1 := by
  rw [gradedKirbySum_vecG_const, sum_sum_linkingMatrix]
  simp

end ReshetikhinTuraev
