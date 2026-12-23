/-
The class complexes of the signed discs of a path.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ClassComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps

/-!
# The complexes of signed discs

For a sign rule the rigid discs of two families of circles that avoid a point make the free abelian
group on some of their common points a class complex.  Its classes are the points that are joined by
discs.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.discComplex`: the complex of a path.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.discComplex_congr`: equal numbers of discs.
-/

open HeegaardFloer FloerAnalysis
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The entries of a linear map with a given matrix are zero where the matrix is. -/
theorem matrixMap_single_apply_of_eq_zero {R G₁ G : Type*} [CommRing R] {c : G₁ → G → R} {x : G₁}
    {v : G} (h : c x v = 0) (r : R) : matrixMap c (Finsupp.single x r) v = 0 := by
  classical
  rw [matrixMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
    finsum_induction (fun s : G →₀ R => s v = 0) rfl
      (fun s t hs ht => by rw [Finsupp.add_apply, hs, ht, add_zero]) fun w => ?_, smul_zero]
  rw [Finsupp.single_apply]
  split_ifs with hw
  exacts [hw ▸ h, rfl]

namespace SignRule

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} (σ : SignRule S d) (w : S)
  (P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) {B : Type} (p : B → Gen a b)

variable {σ w P} in
/-- Points between which discs count are joined. -/
theorem joinedPoints_of_discCount_ne_zero {x x' : Gen a b} (h : σ.discCount w P x x' ≠ 0) :
    joinedPoints a b x x' := by
  by_contra he
  have he' := not_nonempty_iff.1 he
  exact h (finsum_eq_zero_of_forall_eq_zero fun t => he'.elim t.1.1.1)

/-- The *complex of the signed discs* of the path `P` that avoid the point `w`, between the points
`p x` for `x` in `B`. -/
def discComplex : ClassComplex where
  basis := B
  classes := (joinedPoints a b).comap p
  differential := matrixMap fun x y => σ.discCount w P (p x) (p y)
  rel_of_ne h := joinedPoints_of_discCount_ne_zero fun h0 =>
    h (matrixMap_single_apply_of_eq_zero (c := fun x y => σ.discCount w P (p x) (p y)) h0 1)

variable {σ w P p} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] {d' : ℕ} {a' b' : Fin d' → Circle → S'} {σ' : SignRule S' d'} {w' : S'}
  {P' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')} {p' : B → Gen a' b'}

/-- **Equal numbers of discs** give equal complexes. -/
theorem discComplex_congr
    (h : ∀ x y, joinedPoints a b (p x) (p y) ↔ joinedPoints a' b' (p' x) (p' y))
    (h' : ∀ x y, σ.discCount w P (p x) (p y) = σ'.discCount w' P' (p' x) (p' y)) :
    σ.discComplex w P p = σ'.discComplex w' P' p' := by
  have e : (joinedPoints a b).comap p = (joinedPoints a' b').comap p' := Setoid.ext h
  have e' : (fun x y => σ.discCount w P (p x) (p y)) =
      fun x y => σ'.discCount w' P' (p' x) (p' y) := funext₂ h'
  unfold discComplex
  congr 1
  exact congrArg matrixMap e'

end SignRule

end RefinedNotions.SignedNaturality
