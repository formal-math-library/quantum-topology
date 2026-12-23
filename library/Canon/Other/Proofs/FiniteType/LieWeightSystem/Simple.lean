import Canon.Other.Proofs.FiniteType.LieWeightSystem.Superalgebra
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Pi

/-!
# Simple Lie superalgebras and their direct sums

Graded subspaces, ideals and simple ideals of a Lie superalgebra, the algebras which are finite
direct sums of simple ideals, and the product of a family of Lie superalgebras.

## Main definitions

* `Canon.FiniteType.LieSuperalgebra.IsSimple`: a simple Lie superalgebra.
* `Canon.FiniteType.LieSuperalgebra.IsDirectSumOfSimple`: a finite direct sum of simple ones.
* `Canon.FiniteType.LieSuperalgebra.pi`: the product of a family.
-/

namespace Canon.FiniteType

/-- A subspace is graded when it is spanned by its even and its odd elements. -/
def SuperGrading.IsGraded {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : SuperGrading K V) (I : Submodule K V) : Prop :=
  I ≤ I ⊓ G.part 0 ⊔ I ⊓ G.part 1

namespace LieSuperalgebra

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- An ideal of a Lie superalgebra: a graded subspace closed under bracketing with every element.

-/
structure IsIdeal (g : LieSuperalgebra K L) (I : Submodule K L) : Prop where
  graded : g.toSuperGrading.IsGraded I
  bracket_mem : ∀ x, ∀ y ∈ I, g.bracket x y ∈ I

/-- An ideal which, as a Lie superalgebra, is simple: its bracket is not zero, and the only graded
subspaces of it closed under bracketing with it are zero and the whole ideal.

-/
structure IsSimpleIdeal (g : LieSuperalgebra K L) (I : Submodule K L) : Prop
    extends g.IsIdeal I where
  not_abelian : ∃ x ∈ I, ∃ y ∈ I, g.bracket x y ≠ 0
  eq_bot_or_eq : ∀ J ≤ I, g.toSuperGrading.IsGraded J →
    (∀ x ∈ I, ∀ y ∈ J, g.bracket x y ∈ J) → J = ⊥ ∨ J = I

/-- A simple Lie superalgebra: its bracket is not zero and it has no graded ideals besides zero
and itself. A simple Lie algebra is the case of a zero odd part.


-/
def IsSimple (g : LieSuperalgebra K L) : Prop :=
  g.IsSimpleIdeal ⊤

/-- A Lie superalgebra that is a direct sum of finitely many simple ones: it is the direct sum of
finitely many ideals, each simple as a Lie superalgebra.


-/
def IsDirectSumOfSimple (g : LieSuperalgebra K L) : Prop :=
  ∃ (k : ℕ) (I : Fin k → Submodule K L),
    DirectSum.IsInternal I ∧ ∀ j, g.IsSimpleIdeal (I j)

/-- The product of a family of Lie superalgebras, with the parts and the bracket taken
componentwise; for a finite family it is their direct sum.

-/
def pi {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)]
    (g : ∀ i, LieSuperalgebra K (L i)) : LieSuperalgebra K (∀ i, L i) where
  part j := Submodule.pi Set.univ fun i => (g i).part j
  isCompl := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hy => funext fun i => Submodule.disjoint_def.1
      (g i).isCompl.disjoint _ (hx i trivial) (hy i trivial), codisjoint_iff.2 ?_⟩
    refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2 ?_
    choose a ha b hb hab using fun i => Submodule.mem_sup.1
      ((g i).isCompl.sup_eq_top ▸ Submodule.mem_top (x := x i))
    exact ⟨a, fun i _ => ha i, b, fun i _ => hb i, funext hab⟩
  bracket := LinearMap.mk₂ K (fun x y i => (g i).bracket (x i) (y i))
    (fun x x' y => funext fun i => by simp) (fun c x y => funext fun i => by simp)
    (fun x y y' => funext fun i => by simp) fun c x y => funext fun i => by simp
  bracket_mem _ _ x hx y hy i _ := (g i).bracket_mem _ (hx i trivial) _ (hy i trivial)
  skew _ _ x hx y hy := funext fun i => (g i).skew _ (hx i trivial) _ (hy i trivial)
  jacobi _ _ _ x hx y hy z hz :=
    funext fun i => (g i).jacobi _ (hx i trivial) _ (hy i trivial) _ (hz i trivial)

end LieSuperalgebra

end Canon.FiniteType
