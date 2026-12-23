/-
The homology of the preimages of subsets of the base in an infinite cyclic covering.
-/
import Canon.Lemmas.Algebra.ReducedEndomorphism
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Contractible

/-!
# Homology of preimages in an infinite cyclic covering

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`.  The preimage
of a subset `U` of `Y` is invariant under the deck transformations, so the deck transformation
`y ↦ 1 +ᵥ y` acts on its singular homology.  This file fixes the vocabulary for computing the
homology of `E` from a decomposition of `Y` into open pieces by Mayer–Vietoris sequences.

## Main definitions

* `CyclicCovering.preimageHomology p U k`: the `k`-th singular homology group, with integer
  coefficients, of the preimage of `U`.
* `CyclicCovering.homologyShift hp U k`: the endomorphism of this group induced by the deck
  transformation `y ↦ 1 +ᵥ y`.
* `CyclicCovering.VanishesFrom p U m`: the homology of the preimage of `U` vanishes in the
  degrees `k ≥ m`.
* `CyclicCovering.IsReducedAt hp U k`: the deck transformation is reduced on the homology of
  the preimage of `U` in degree `k`.
* `CyclicCovering.IsThin hp U`, `CyclicCovering.IsGraphLike hp U`: the homology of the preimage
  of `U` is that of a family of contractible spaces, respectively of graphs, as far as these
  two conditions see.
* `CyclicCovering.IsSimpleOpen W`: `W` is open and contractible.
* `CyclicCovering.IsPageLike U`, `CyclicCovering.IsBookDecomposition`: the shape of the
  decompositions to which the Mayer–Vietoris argument applies.
-/

open CategoryTheory

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The singular homology with integer coefficients of the preimage of a set of the base. -/
noncomputable abbrev preimageHomology (p : E → Y) (U : Set Y) (k : ℕ) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥(p ⁻¹' U))

/-- The preimage of a set of the base is invariant under the deck transformations. -/
theorem vadd_mem_preimage (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (j : ℤ) {y : E}
    (hy : y ∈ p ⁻¹' U) : j +ᵥ y ∈ p ⁻¹' U := by
  rwa [Set.mem_preimage, hp.map_vadd]

/-- The deck transformation `y ↦ 1 +ᵥ y` on the preimage of a set of the base. -/
def preimageShift (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) :
    C(↥(p ⁻¹' U), ↥(p ⁻¹' U)) where
  toFun y := ⟨(1 : ℤ) +ᵥ (y : E), vadd_mem_preimage hp U 1 y.2⟩
  continuous_toFun := ((hp.continuous_const_vadd 1).comp continuous_subtype_val).subtype_mk _

/-- The map induced by the deck transformation `y ↦ 1 +ᵥ y` on the homology of the preimage of
a set of the base. -/
noncomputable def homologyShift (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k : ℕ) :
    preimageHomology p U k →+ preimageHomology p U k :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom (preimageShift hp U))).hom.toAddMonoidHom

/-- The homology of the preimage of `U` vanishes from the degree `m` on. -/
def VanishesFrom (p : E → Y) (U : Set Y) (m : ℕ) : Prop :=
  ∀ k, m ≤ k → Subsingleton (preimageHomology p U k)

/-- The map induced by the deck transformation on the homology of the preimage of `U` in degree
`k` is reduced. -/
def IsReducedAt (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k : ℕ) : Prop :=
  (homologyShift hp U k).IsReduced

/-- The preimage of `U` has no homology in positive degrees, and the deck transformation is
reduced on its homology in degree zero. -/
def IsThin (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) : Prop :=
  VanishesFrom p U 1 ∧ IsReducedAt hp U 0

/-- The preimage of `U` has no homology in degrees at least two, and the deck transformation is
reduced on its homology in degree one. -/
def IsGraphLike (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) : Prop :=
  VanishesFrom p U 2 ∧ IsReducedAt hp U 1

/-- An open subset that is contractible as a space. -/
def IsSimpleOpen (W : Set Y) : Prop := IsOpen W ∧ ContractibleSpace ↥W

/-- The set `U` is the union of a contractible open set `Z` and of finitely many pairwise
disjoint contractible open sets `S k`, each of which meets `Z` in two disjoint contractible open
sets `L k` and `R k`: a plane with finitely many points removed, cut along rays, times an
interval, is of this form. -/
def IsPageLike (U : Set Y) : Prop :=
  ∃ (m : ℕ) (Z : Set Y) (S L R : Fin m → Set Y), IsSimpleOpen Z ∧ (∀ k, IsSimpleOpen (S k)) ∧
    (∀ k, IsSimpleOpen (L k)) ∧ (∀ k, IsSimpleOpen (R k)) ∧
    (∀ j k, j ≠ k → Disjoint (S j) (S k)) ∧ (∀ k, Z ∩ S k = L k ∪ R k) ∧
    (∀ k, Disjoint (L k) (R k)) ∧ U = Z ∪ ⋃ k, S k

/-- A decomposition of a space in the manner of an open book with a neighbourhood of its
binding: two page-like open sets `V₁`, `V₂` (thickened pages) that meet in two disjoint page-like
sets `S`, `S'`, and a neighbourhood `N ∪ B` of the binding made of two contractible open sets
that meet in two disjoint contractible open sets `T`, `T'`, such that each of `V₁`, `V₂`, `S`,
`S'` meets each of `N`, `B`, `T`, `T'` in a contractible open set. -/
structure IsBookDecomposition (V₁ V₂ S S' N B T T' : Set Y) : Prop where
  isPageLike_left : IsPageLike V₁
  isPageLike_right : IsPageLike V₂
  isPageLike_inter : IsPageLike S
  isPageLike_inter' : IsPageLike S'
  inter_eq : V₁ ∩ V₂ = S ∪ S'
  disjoint_inter : Disjoint S S'
  isSimpleOpen_N : IsSimpleOpen N
  isSimpleOpen_B : IsSimpleOpen B
  isSimpleOpen_T : IsSimpleOpen T
  isSimpleOpen_T' : IsSimpleOpen T'
  inter_binding : N ∩ B = T ∪ T'
  disjoint_binding : Disjoint T T'
  isSimpleOpen_inter : ∀ W ∈ ({V₁, V₂, S, S'} : Set (Set Y)),
    ∀ C ∈ ({N, B, T, T'} : Set (Set Y)), IsSimpleOpen (W ∩ C)
  union_eq : V₁ ∪ V₂ ∪ (N ∪ B) = Set.univ

end CyclicCovering
