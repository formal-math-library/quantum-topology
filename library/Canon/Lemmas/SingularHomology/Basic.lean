import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv

/-!
# First facts on singular homology

Lemmas on Mathlib's singular homology `AlgebraicTopology.singularHomologyFunctor`, stated for
the functor itself so that they apply to every way of writing `H_n(X; A)`.

## For an arbitrary coefficient category

* `AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic`: homotopic maps induce the
  same map.
* `AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv`, `singularHomologyIsoOfHomeomorph`:
  homotopy equivalences and homeomorphisms induce isomorphisms.
* `AlgebraicTopology.isZero_singularHomologyFunctor_of_contractibleSpace`: a contractible space
  has no homology in positive degrees.

## For coefficients in a module `A` over a ring `R`

* `AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv`, `…OfHomeomorph`,
  `…OfCoefficients`: the induced linear equivalences.
* `AlgebraicTopology.singularHomologyZeroLinearEquiv`: `H_0(X; A) ≃ₗ (π_0(X) →₀ A)`.
* `AlgebraicTopology.singularHomologyZeroLinearEquivOfPathConnected`: `H_0(X; A) ≃ₗ A` for a
  path-connected space; `…OfTotallyDisconnected`: `H_0(X; A) ≃ₗ (X →₀ A)`.
* `AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace`,
  `…_of_totallyDisconnectedSpace`: vanishing in positive degrees.
* `AlgebraicTopology.nonempty_zerothHomotopy_equiv_of_singularHomologyZero`: over a ring with
  invariant basis number, spaces with isomorphic `H_0(-; R)` have equally many path components.
-/

universe w w' v u t t'

namespace AlgebraicTopology

open CategoryTheory Limits

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]

/-- Homotopic continuous maps induce the same morphism on singular homology. -/
theorem singularHomologyFunctor_map_eq_of_homotopic (A : C) (n : ℕ) {X Y : TopCat.{w}}
    {f g : X ⟶ Y} (h : f.hom.Homotopic g.hom) :
    ((singularHomologyFunctor C n).obj A).map f = ((singularHomologyFunctor C n).obj A).map g :=
  h.elim fun H => TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H A n

/-- A homotopy equivalence induces an isomorphism on singular homology. -/
noncomputable def singularHomologyIsoOfHomotopyEquiv (A : C) (n : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    ((singularHomologyFunctor C n).obj A).obj (TopCat.of X) ≅
      ((singularHomologyFunctor C n).obj A).obj (TopCat.of Y) where
  hom := ((singularHomologyFunctor C n).obj A).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor C n).obj A).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic A n e.left_inv
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic A n e.right_inv

/-- A homeomorphism induces an isomorphism on singular homology. -/
noncomputable def singularHomologyIsoOfHomeomorph (A : C) (n : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ((singularHomologyFunctor C n).obj A).obj (TopCat.of X) ≅
      ((singularHomologyFunctor C n).obj A).obj (TopCat.of Y) :=
  singularHomologyIsoOfHomotopyEquiv A n e.toHomotopyEquiv

/-- The singular homology of a contractible space vanishes in positive degrees. -/
theorem isZero_singularHomologyFunctor_of_contractibleSpace (A : C) {n : ℕ} (hn : n ≠ 0)
    (X : Type w) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero (((singularHomologyFunctor C n).obj A).obj (TopCat.of X)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{w + 1}
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n A
    (TopCat.of PUnit.{w + 1}) hn).of_iso (singularHomologyIsoOfHomotopyEquiv A n e)

end General

section Module

variable {R : Type v} [Ring R]

/-- In a category of modules, a coproduct of copies of one module `A` indexed by a type `ι` is
the module `ι →₀ A` of finitely supported functions. -/
noncomputable def sigmaConstLinearEquivFinsupp (ι : Type w) (A : ModuleCat.{max w t} R) :
    (∐ fun _ : ι => A : ModuleCat.{max w t} R) ≃ₗ[R] (ι →₀ A) :=
  letI : DecidableEq ι := Classical.decEq ι
  (ModuleCat.coprodIsoDirectSum (fun _ : ι => A)).toLinearEquiv.trans
    (finsuppLEquivDirectSum R A ι).symm

/-- A homotopy equivalence induces a linear equivalence on singular homology with coefficients
in a module. -/
noncomputable def singularHomologyLinearEquivOfHomotopyEquiv (A : ModuleCat.{max w t} R)
    (n : ℕ) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) ≃ₗ[R]
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of Y)) :=
  (singularHomologyIsoOfHomotopyEquiv A n e).toLinearEquiv

/-- A homeomorphism induces a linear equivalence on singular homology with coefficients in a
module. -/
noncomputable def singularHomologyLinearEquivOfHomeomorph (A : ModuleCat.{max w t} R)
    (n : ℕ) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) ≃ₗ[R]
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of Y)) :=
  (singularHomologyIsoOfHomeomorph A n e).toLinearEquiv

/-- A linear equivalence of coefficient modules induces a linear equivalence on singular
homology. -/
noncomputable def singularHomologyLinearEquivOfCoefficients {A B : ModuleCat.{max w t} R}
    (e : A ≃ₗ[R] B) (n : ℕ) (X : Type w) [TopologicalSpace X] :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) ≃ₗ[R]
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj B).obj (TopCat.of X)) :=
  (((singularHomologyFunctor (ModuleCat.{max w t} R) n).mapIso e.toModuleIso).app
    (TopCat.of X)).toLinearEquiv

/-- The zeroth singular homology of `X` with coefficients in a module `A` is the module of
finitely supported `A`-valued functions on the set of path components of `X`. -/
noncomputable def singularHomologyZeroLinearEquiv (A : ModuleCat.{max w t} R) (X : Type w)
    [TopologicalSpace X] :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of X)) ≃ₗ[R]
      (ZerothHomotopy X →₀ A) :=
  ((TopCat.of X).singularHomology₀Iso A).toLinearEquiv.trans
    (sigmaConstLinearEquivFinsupp (ZerothHomotopy X) A)

/-- The zeroth singular homology of a path-connected space is the coefficient module. -/
noncomputable def singularHomologyZeroLinearEquivOfPathConnected (A : ModuleCat.{max w t} R)
    (X : Type w) [TopologicalSpace X] [PathConnectedSpace X] :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of X)) ≃ₗ[R] A :=
  (singularHomologyZeroLinearEquiv A X).trans
    (Finsupp.uniqueLinearEquiv R A (pathConnectedSpace_iff_zerothHomotopy.1 ‹_›).1.some)

/-- The zeroth singular homology of a totally disconnected space `X` is the module of finitely
supported functions on `X`. -/
noncomputable def singularHomologyZeroLinearEquivOfTotallyDisconnected
    (A : ModuleCat.{max w t} R) (X : Type w) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of X)) ≃ₗ[R]
      (X →₀ A) :=
  (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{max w t} R) A
    (TopCat.of X)).toLinearEquiv.trans (sigmaConstLinearEquivFinsupp X A)

/-- The singular homology of a totally disconnected space vanishes in positive degrees. -/
theorem subsingleton_singularHomology_of_totallyDisconnectedSpace (A : ModuleCat.{max w t} R)
    {n : ℕ} (hn : n ≠ 0) (X : Type w) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) :=
  ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n A (TopCat.of X) hn)

/-- The singular homology of a contractible space vanishes in positive degrees. -/
theorem subsingleton_singularHomology_of_contractibleSpace (A : ModuleCat.{max w t} R)
    {n : ℕ} (hn : n ≠ 0) (X : Type w) [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj A).obj (TopCat.of X)) :=
  ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomologyFunctor_of_contractibleSpace A hn X)

end Module

section Rank

variable {R : Type v} [Ring R] [InvariantBasisNumber R]

/-- Over a ring with invariant basis number, two spaces whose zeroth singular homology modules
(with coefficient modules isomorphic to `R`) are isomorphic have equally many path components.
The spaces may live in different universes. -/
theorem nonempty_zerothHomotopy_equiv_of_singularHomologyZero
    {A : ModuleCat.{max w t} R} {B : ModuleCat.{max w' t'} R} (eA : A ≃ₗ[R] R) (eB : B ≃ₗ[R] R)
    {X : Type w} [TopologicalSpace X] {Y : Type w'} [TopologicalSpace Y]
    (e : (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of X)) ≃ₗ[R]
      (((singularHomologyFunctor (ModuleCat.{max w' t'} R) 0).obj B).obj (TopCat.of Y))) :
    Nonempty (ZerothHomotopy X ≃ ZerothHomotopy Y) := by
  have f : (ZerothHomotopy X →₀ R) ≃ₗ[R] (ZerothHomotopy Y →₀ R) :=
    ((Finsupp.mapRange.linearEquiv (α := ZerothHomotopy X) eA).symm.trans
      ((singularHomologyZeroLinearEquiv A X).symm.trans
        (e.trans (singularHomologyZeroLinearEquiv B Y)))).trans
      (Finsupp.mapRange.linearEquiv (α := ZerothHomotopy Y) eB)
  exact ⟨(Finsupp.basisSingleOne (R := R) (ι := ZerothHomotopy X)).indexEquiv
    ((Finsupp.basisSingleOne (R := R) (ι := ZerothHomotopy Y)).map f.symm)⟩

end Rank

end AlgebraicTopology
