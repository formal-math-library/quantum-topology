import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold

/-!
# k-tuply monoidal `(∞, n)`-categories

A monoidal structure is a Segal monoid, that is a simplicial object with contractible zeroth
level whose Segal maps are equivalences, and `k` compatible ones amount to an `E_k`-monoidal
structure. So an `E_k`-monoidal `(∞, n)`-category is modelled by a `(k + n)`-uple simplicial space
whose first `k` indices are those of an iterated Segal monoid and whose last `n` indices carry
complete `n`-fold Segal spaces.
-/

open CategoryTheory Limits Simplicial Opposite

namespace Canon

variable {k n : ℕ}

namespace MultiSimplex

/-- Put fixed indices in front of a varying multi-simplex. -/
def innerIncl (m : MultiSimplex k) : MultiSimplex n ⥤ MultiSimplex (k + n) :=
  Functor.pi' fun j ↦ Fin.addCases (fun i ↦ (Functor.const (MultiSimplex n)).obj (m i))
    (fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) j

end MultiSimplex

namespace MultiSimplicialSpace

/-- The `n`-uple simplicial space obtained by fixing the first `k` indices. -/
def innerPart (X : MultiSimplicialSpace (k + n)) (m : MultiSimplex k) : MultiSimplicialSpace n :=
  (MultiSimplex.innerIncl m).op ⋙ X

/-- An `E_k`-monoidal `(∞, n)`-category, as a `k`-fold Segal monoid in complete `n`-fold Segal
spaces: in each of the first `k` directions the Segal condition holds and the levels with a
vanishing index are contractible, and fixing the first `k` indices leaves a complete `n`-fold
Segal space.


-/
structure IsKTuplyMonoidal (X : MultiSimplicialSpace (k + n)) : Prop where
  /-- The Segal condition in each of the first `k` directions. -/
  segal : ∀ (i : Fin k) (m : MultiSimplex (k + n)),
    (X.direction (Fin.castAdd n i) m).IsSegalSpace
  /-- A level with one of the first `k` indices equal to `0` is contractible. -/
  contractible : ∀ (i : Fin k) (m : MultiSimplex (k + n)), m (Fin.castAdd n i) = ⦋0⦌ →
    IsWeakEquivalence (terminal.from (X.obj (op m)))
  /-- At fixed first indices one has an `(∞, n)`-category. -/
  isComplete : ∀ m : MultiSimplex k, (X.innerPart m).IsCompleteNFoldSegalSpace

/-- A completion, in the last `n` directions, of a `(k + n)`-uple simplicial space: at each
choice of the first `k` indices the map is a completion of `n`-fold Segal spaces.



-/
structure IsInnerCompletion {X Y : MultiSimplicialSpace (k + n)} (f : X ⟶ Y) : Prop where
  /-- The map is a completion at each choice of the first `k` indices. -/
  level : ∀ m : MultiSimplex k,
    IsCompletion (Functor.whiskerLeft (MultiSimplex.innerIncl m).op f :
      X.innerPart m ⟶ Y.innerPart m)

end MultiSimplicialSpace

end Canon
