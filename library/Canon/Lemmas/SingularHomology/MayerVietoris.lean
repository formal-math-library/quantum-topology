import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Algebra.Homology.Homotopy
import Canon.Lemmas.SingularHomology.IntegralChains
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Canon.Lemmas.SingularHomology.Augmentation

section

section

/-!
# From a homotopy operator on integral chains to a homotopy equivalence

Let `A` be a subcomplex of a simplicial set `S`, and let `D` be a family of operators on the
integral chains of `S` raising the degree by one, such that

* `D` vanishes on the simplices of `A`, and
* for every simplex `x` of `S` the chain `x - ∂ D x - D ∂ x` is a combination of simplices of `A`.

Then the inclusion of `A` into `S` induces a homotopy equivalence of chain complexes with
coefficients in any object `R` of any preadditive category with coproducts
(`SingularHomology.homotopyEquivOfIntOperator`): the operator `1 - ∂ D - D ∂` corestricts to a
retraction onto the chains of `A`, and `D` is a homotopy between it and the identity.

This is the formal half of the theorem on small simplices: there `S` is the singular simplicial
set of a space, `A` consists of the simplices subordinate to a cover, and `D` is built from
iterated barycentric subdivision.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite

namespace SingularHomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

section Restriction

variable {α : Type*} (s : Set α)

/-- Restricting a chain supported in a subset to that subset and extending it again gives the
chain back. -/
theorem mapDomain_subtypeDomain_of_support (c : α →₀ ℤ) (hc : ∀ a ∈ c.support, a ∈ s) :
    Finsupp.mapDomain (Subtype.val : s → α) (Finsupp.subtypeDomain (· ∈ s) c) = c := by
  ext a
  by_cases ha : a ∈ s
  · have h := Finsupp.mapDomain_apply Subtype.val_injective
      (Finsupp.subtypeDomain (· ∈ s) c) (⟨a, ha⟩ : s)
    rw [h, Finsupp.subtypeDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using ha)]
    by_contra h
    exact ha (hc a (Finsupp.mem_support_iff.mpr (Ne.symm h)))

/-- Extending a chain on a subset to the whole type and restricting it again gives the chain
back. -/
theorem subtypeDomain_mapDomain_val (c : s →₀ ℤ) :
    Finsupp.subtypeDomain (· ∈ s) (Finsupp.mapDomain (Subtype.val : s → α) c) = c := by
  ext a
  rw [Finsupp.subtypeDomain_apply, Finsupp.mapDomain_apply Subtype.val_injective]

end Restriction

variable (S : SSet.{w}) (A : S.Subcomplex) (R : C)

/-- Restriction of integral chains of a simplicial set to a subcomplex: the simplices outside the
subcomplex are dropped. -/
noncomputable def intRestrict (n : ℕ) : (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (A.toSSet _⦋n⦌ →₀ ℤ) :=
  Finsupp.lsubtypeDomain (A.obj (op ⦋n⦌))

/-- Restriction to a subcomplex is a retraction of the inclusion of its chains. -/
theorem intRestrict_comp_lmapDomain (n : ℕ) :
    intRestrict S A n ∘ₗ Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌)) = LinearMap.id :=
  LinearMap.ext fun c => subtypeDomain_mapDomain_val (A.obj (op ⦋n⦌)) c

/-- An operator all of whose values on simplices are supported in a subcomplex is not changed by
restricting to the subcomplex and including again. -/
theorem lmapDomain_comp_intRestrict_comp {T : SSet.{w}} {m : ℕ} (n : ℕ)
    (f : (T _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n⦌ →₀ ℤ))
    (hf : ∀ x : T _⦋m⦌, ∀ y ∈ (f (Finsupp.single x 1)).support, y ∈ A.obj (op ⦋n⦌)) :
    Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌)) ∘ₗ intRestrict S A n ∘ₗ f = f := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  exact mapDomain_subtypeDomain_of_support (A.obj (op ⦋n⦌)) (f (Finsupp.single x 1)) (hf x)

/-- In each degree the chain map induced by the inclusion of a subcomplex has a retraction,
induced by restriction of integral chains. -/
@[reassoc]
theorem chainComplexMap_ι_f_comp_ofInt_intRestrict (n : ℕ) :
    (SSet.chainComplexMap A.ι R).f n ≫ ofInt R (intRestrict S A n) = 𝟙 _ := by
  rw [chainComplexMap_f_eq_ofInt, ← ofInt_comp, intRestrict_comp_lmapDomain, ofInt_id]

variable (D : ∀ n, (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n + 1⦌ →₀ ℤ))

/-- If `D` vanishes on the simplices of a subcomplex, then the defect operator `1 - ∂ D - D ∂`
fixes the chains of the subcomplex. -/
theorem intDefect_comp_lmapDomain
    (hD : ∀ (n : ℕ) (x : S _⦋n⦌), x ∈ A.obj (op ⦋n⦌) → D n (Finsupp.single x 1) = 0) (n : ℕ) :
    intDefect S D n ∘ₗ Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌))
      = Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌)) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have hx : Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌)) (Finsupp.single x 1)
      = Finsupp.single (A.ι.app (op ⦋n⦌) x) 1 := Finsupp.mapDomain_single
  have hxA : A.ι.app (op ⦋n⦌) x ∈ A.obj (op ⦋n⦌) := x.2
  show intDefect S D n (Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌)) (Finsupp.single x 1))
    = Finsupp.lmapDomain ℤ ℤ (A.ι.app (op ⦋n⦌)) (Finsupp.single x 1)
  rw [hx]
  generalize A.ι.app (op ⦋n⦌) x = y at hxA
  cases n with
  | zero =>
    rw [intDefect_zero, LinearMap.sub_apply, LinearMap.comp_apply, hD 0 y hxA, map_zero,
      LinearMap.id_apply, sub_zero]
  | succ n =>
    rw [intDefect_succ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hD (n + 1) y hxA, map_zero, LinearMap.id_apply, sub_zero,
      intBoundary_single, map_sum]
    rw [Finset.sum_eq_zero, sub_zero]
    intro i _
    have hface : S.δ i y ∈ A.obj (op ⦋n⦌) := A.map (SimplexCategory.δ i).op hxA
    rw [map_smul, hD n _ hface, smul_zero]

/-- If all values of the defect operator on simplices are supported in a subcomplex, then the
morphism it induces factors through the chains of the subcomplex. -/
@[reassoc]
theorem ofInt_intRestrict_comp_intDefect_comp_chainComplexMap
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) (n : ℕ) :
    ofInt R (intRestrict S A n ∘ₗ intDefect S D n) ≫ (SSet.chainComplexMap A.ι R).f n
      = ofInt R (intDefect S D n) := by
  rw [chainComplexMap_f_eq_ofInt, ← ofInt_comp,
    lmapDomain_comp_intRestrict_comp S A n (intDefect S D n) (hρ n)]

/-- The chain map onto the chains of a subcomplex induced by the defect operator `1 - ∂ D - D ∂`
of a family `D` of integral operators, when all its values on simplices are supported in the
subcomplex. -/
noncomputable def retractionOfIntOperator
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) :
    S.chainComplex R ⟶ A.toSSet.chainComplex R where
  f n := ofInt R (intRestrict S A n ∘ₗ intDefect S D n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    have hmono : Mono ((SSet.chainComplexMap A.ι R).f j) :=
      mono_of_mono_fac (chainComplexMap_ι_f_comp_ofInt_intRestrict S A R j)
    rw [← cancel_mono ((SSet.chainComplexMap A.ι R).f j), Category.assoc, Category.assoc,
      ofInt_intRestrict_comp_intDefect_comp_chainComplexMap S A R D hρ j,
      ← (SSet.chainComplexMap A.ι R).comm (j + 1) j,
      ofInt_intRestrict_comp_intDefect_comp_chainComplexMap_assoc S A R D hρ (j + 1),
      ofInt_intDefect_comp_d]

/-- The retraction in degree `n` is induced by the restricted defect operator. -/
theorem retractionOfIntOperator_f
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) (n : ℕ) :
    (retractionOfIntOperator S A R D hρ).f n = ofInt R (intRestrict S A n ∘ₗ intDefect S D n) :=
  rfl

/-- If moreover `D` vanishes on the simplices of the subcomplex, the chain map induced by the
defect operator is a retraction of the chain map induced by the inclusion. -/
@[reassoc]
theorem chainComplexMap_ι_comp_retractionOfIntOperator
    (hD : ∀ (n : ℕ) (x : S _⦋n⦌), x ∈ A.obj (op ⦋n⦌) → D n (Finsupp.single x 1) = 0)
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) :
    SSet.chainComplexMap A.ι R ≫ retractionOfIntOperator S A R D hρ = 𝟙 _ := by
  ext n : 1
  rw [HomologicalComplex.comp_f, retractionOfIntOperator_f, chainComplexMap_f_eq_ofInt,
    ← ofInt_comp, LinearMap.comp_assoc, intDefect_comp_lmapDomain S A D hD n,
    intRestrict_comp_lmapDomain, ofInt_id, HomologicalComplex.id_f]

/-- The family `D` induces a chain homotopy between the identity and the composite of the
retraction with the inclusion. -/
noncomputable def homotopyOfIntOperator
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) :
    Homotopy (retractionOfIntOperator S A R D hρ ≫ SSet.chainComplexMap A.ι R) (𝟙 _) where
  hom i j := if h : i + 1 = j then -(ofInt R (D i) ≫ eqToHom (by rw [h])) else 0
  zero i j hij := dif_neg hij
  comm n := by
    rw [HomologicalComplex.comp_f, retractionOfIntOperator_f,
      ofInt_intRestrict_comp_intDefect_comp_chainComplexMap S A R D hρ n,
      HomologicalComplex.id_f, Homotopy.prevD_chainComplex]
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, intDefect_zero, ofInt_sub, ofInt_comp, ofInt_id,
        ← d_eq_ofInt]
      simp only [Nat.reduceAdd, zero_add, ↓reduceDIte, eqToHom_refl, Category.comp_id,
        Preadditive.neg_comp]
      abel
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, intDefect_succ, ofInt_sub, ofInt_sub, ofInt_comp, ofInt_comp,
        ofInt_id, ← d_eq_ofInt, ← d_eq_ofInt]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, Preadditive.comp_neg,
        Preadditive.neg_comp]
      abel

/-- **From a homotopy operator on integral chains to a homotopy equivalence.**  Let `A` be a
subcomplex of a simplicial set `S` and `D` a family of operators on integral chains of `S`,
raising the degree by one, which vanishes on the simplices of `A` and such that all values of
`1 - ∂ D - D ∂` on simplices are supported in `A`.  Then the chain complexes of `A` and of `S`
with coefficients in any object `R` are homotopy equivalent. -/
noncomputable def homotopyEquivOfIntOperator
    (hD : ∀ (n : ℕ) (x : S _⦋n⦌), x ∈ A.obj (op ⦋n⦌) → D n (Finsupp.single x 1) = 0)
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) :
    HomotopyEquiv (A.toSSet.chainComplex R) (S.chainComplex R) where
  hom := SSet.chainComplexMap A.ι R
  inv := retractionOfIntOperator S A R D hρ
  homotopyHomInvId :=
    Homotopy.ofEq (chainComplexMap_ι_comp_retractionOfIntOperator S A R D hD hρ)
  homotopyInvHomId := homotopyOfIntOperator S A R D hρ

/-- The homotopy equivalence attached to a homotopy operator on integral chains is the chain map
induced by the inclusion of the subcomplex. -/
@[simp]
theorem homotopyEquivOfIntOperator_hom
    (hD : ∀ (n : ℕ) (x : S _⦋n⦌), x ∈ A.obj (op ⦋n⦌) → D n (Finsupp.single x 1) = 0)
    (hρ : ∀ (n : ℕ) (x : S _⦋n⦌), ∀ y ∈ (intDefect S D n (Finsupp.single x 1)).support,
      y ∈ A.obj (op ⦋n⦌)) :
    (homotopyEquivOfIntOperator S A R D hD hρ).hom = SSet.chainComplexMap A.ι R :=
  rfl

end SingularHomology


end

section

/-!
# The theorem on small simplices

Let `𝒰` be a family of subsets of a topological space `X` whose interiors cover `X`.  The singular
simplices of `X` whose image lies in a member of `𝒰` form a subcomplex
`SingularHomology.smallSubcomplex X 𝒰` of the singular simplicial set of `X`.  The theorem on
small simplices says that its inclusion induces a homotopy equivalence of chain complexes
(`SingularHomology.smallSimplicesHomotopyEquiv`), hence an isomorphism in homology
(`SingularHomology.isIso_homologyMap_smallSubcomplex_ι`).  This holds for the chain complexes of
Mathlib's `SSet.chainComplex`, that is with coefficients in an arbitrary object of an arbitrary
preadditive category with coproducts.

The proof combines the homotopy operator on integral singular chains constructed from iterated
barycentric subdivision (`SingularSubdivision.exists_homotopy_operator`) with the formal passage
from such an operator to a homotopy equivalence for all coefficients
(`SingularHomology.homotopyEquivOfIntOperator`).
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite

namespace SingularHomology

variable (X : TopCat.{w}) (𝒰 : Set (Set X))

/-- The subcomplex of the singular simplicial set of a space formed by the singular simplices
whose image lies in a member of a given family of subsets. -/
def smallSubcomplex : (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv X n σ) ⊆ V}
  map := by
    rintro n m f σ ⟨V, hV, hσ⟩
    refine ⟨V, hV, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hσ ⟨stdSimplex.map f.unop z, rfl⟩

/-- A singular simplex belongs to the subcomplex of small simplices exactly when its image lies
in a member of the family. -/
theorem mem_smallSubcomplex_obj (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (smallSubcomplex X 𝒰).obj n
      ↔ ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv X n σ) ⊆ V :=
  Iff.rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- **The theorem on small simplices.**  Let `𝒰` be a family of subsets of a space `X` whose
interiors cover `X`.  The inclusion of the singular simplices subordinate to `𝒰` into all singular
simplices induces a homotopy equivalence of chain complexes, with coefficients in any object of
any preadditive category with coproducts. -/
noncomputable def smallSimplicesHomotopyEquiv (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) (R : C) :
    HomotopyEquiv ((smallSubcomplex X 𝒰).toSSet.chainComplex R)
      ((TopCat.toSSet.obj X).chainComplex R) :=
  homotopyEquivOfIntOperator (TopCat.toSSet.obj X) (smallSubcomplex X 𝒰) R
    (Classical.choose (SingularSubdivision.exists_homotopy_operator 𝒰 h𝒰))
    (Classical.choose_spec (SingularSubdivision.exists_homotopy_operator 𝒰 h𝒰)).1
    (fun n => by
      cases n with
      | zero =>
        exact (Classical.choose_spec (SingularSubdivision.exists_homotopy_operator 𝒰 h𝒰)).2.1
      | succ n =>
        exact (Classical.choose_spec (SingularSubdivision.exists_homotopy_operator 𝒰 h𝒰)).2.2 n)

/-- The homotopy equivalence of the theorem on small simplices is induced by the inclusion of
the subcomplex of small simplices. -/
@[simp]
theorem smallSimplicesHomotopyEquiv_hom (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) (R : C) :
    (smallSimplicesHomotopyEquiv X 𝒰 h𝒰 R).hom = SSet.chainComplexMap (smallSubcomplex X 𝒰).ι R :=
  rfl

/-- The inclusion of the small simplices induces an isomorphism in homology. -/
theorem isIso_homologyMap_smallSubcomplex_ι [CategoryWithHomology C]
    (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) (R : C) (n : ℕ) :
    IsIso (SSet.homologyMap (smallSubcomplex X 𝒰).ι R n) :=
  ((smallSimplicesHomotopyEquiv X 𝒰 h𝒰 R).toHomologyIso n).isIso_hom

end SingularHomology


end


end

section

section

/-!
# The Mayer-Vietoris sequence of a union square of simplicial sets

A commutative square of simplicial sets

```
P ⟶ A
↓    ↓
B ⟶ T
```

is called a union square (`SingularHomology.IsUnionSquare`) when in every degree the simplices of
`T` are the union of the (injective) images of those of `A` and `B`, and `P` is the intersection.
For such a square and any coefficient object `R` of an abelian category with coproducts, the
sequence of chain complexes `0 ⟶ C(P) ⟶ C(A) ⊞ C(B) ⟶ C(T) ⟶ 0` is split exact in every degree
(`SingularHomology.IsUnionSquare.shortComplex_shortExact`).  Its long exact homology sequence is
the Mayer-Vietoris sequence: the connecting morphism is `SingularHomology.IsUnionSquare.δ` and
exactness at the three kinds of terms is `exact₁`, `exact₂` and `exact₃`.

The splitting is written down on the summands of the chain objects: a chain of `T` is split into
its part on simplices of `A` and its part on the other simplices, which belong to `B`.

The same exact sequence says that the chain complexes of a union square form a pushout square, so
that the quotient `C(A) / C(P)` maps isomorphically to the quotient `C(T) / C(B)`
(`SingularHomology.IsUnionSquare.isIso_cokernel_map`): this is excision on chains.  The file also
contains the five lemma for quotient complexes (`SingularHomology.quasiIso_cokernel_map`) and
the short exact sequence `0 ⟶ coker f ⟶ coker (f ≫ g) ⟶ coker g ⟶ 0` of a pair of composable
morphisms with `g` a monomorphism (`SingularHomology.shortExact_cokernel_map`), which gives the
long exact sequence of a triple of spaces.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite

namespace SingularHomology

section OfPartial

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {S T : SSet.{w}} {m n : ℕ}

/-- The morphism between chain objects with coefficients in `R` determined by a partial map on
simplices: the summand of a simplex is sent to the summand of its image, or to zero where the
partial map is undefined. -/
noncomputable def ofPartial (φ : S _⦋m⦌ → Option (T _⦋n⦌)) :
    (S.chainComplex R).X m ⟶ (T.chainComplex R).X n :=
  Sigma.desc fun x => (φ x).elim 0 fun y => T.ιChainComplex y

/-- The morphism of a partial map sends the summand of a simplex to the summand of its image. -/
@[reassoc]
theorem ι_ofPartial_of_eq_some {φ : S _⦋m⦌ → Option (T _⦋n⦌)} {x : S _⦋m⦌} {y : T _⦋n⦌}
    (h : φ x = some y) : S.ιChainComplex x ≫ ofPartial R φ = T.ιChainComplex y := by
  have h' := Sigma.ι_desc (fun x => (φ x).elim 0 fun y => T.ιChainComplex (R := R) y) x
  rw [h] at h'
  exact h'

/-- The morphism of a partial map vanishes on the summand of a simplex where the map is
undefined. -/
@[reassoc]
theorem ι_ofPartial_of_eq_none {φ : S _⦋m⦌ → Option (T _⦋n⦌)} {x : S _⦋m⦌}
    (h : φ x = none) : S.ιChainComplex x ≫ ofPartial R φ = 0 := by
  have h' := Sigma.ι_desc (fun x => (φ x).elim 0 fun y => T.ιChainComplex (R := R) y) x
  rw [h] at h'
  exact h'

/-- The partial inverse of an injective map is undefined outside its range. -/
theorem partialInv_eq_none {α β : Type*} {f : α → β} (hf : Function.Injective f) {b : β}
    (hb : ∀ a, f a ≠ b) : Function.partialInv f b = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro a ha
  exact hb a ((hf.isPartialInv a b).1 ha)

/-- The morphism between chain objects going backwards along a map of simplicial sets: the
summand of a simplex in the range is sent to the summand of its preimage (chosen; unique when the
map is injective), and the summands of the other simplices are sent to zero. -/
noncomputable def ofPartialInv (f : S ⟶ T) (n : ℕ) :
    (T.chainComplex R).X n ⟶ (S.chainComplex R).X n :=
  ofPartial R (Function.partialInv (f.app (op ⦋n⦌)))

/-- For a map of simplicial sets which is injective on `n`-simplices, the backwards morphism is a
retraction of the induced map on `n`-chains. -/
@[reassoc]
theorem chainComplexMap_f_comp_ofPartialInv (f : S ⟶ T) (n : ℕ)
    (hf : Function.Injective (f.app (op ⦋n⦌))) :
    (SSet.chainComplexMap f R).f n ≫ ofPartialInv R f n = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, Category.comp_id]
  exact ι_ofPartial_of_eq_some R (Function.partialInv_left hf x)

end OfPartial

/-- A commutative square of simplicial sets which in every degree exhibits `T` as the union of
the images of `A` and `B`, with `P` as their intersection. -/
structure IsUnionSquare {P A B T : SSet.{w}} (iA : P ⟶ A) (iB : P ⟶ B) (jA : A ⟶ T)
    (jB : B ⟶ T) : Prop where
  /-- The square commutes. -/
  comm : iA ≫ jA = iB ≫ jB
  /-- The map from the intersection to the second piece is injective on simplices. -/
  injective_iB (n : ℕ) : Function.Injective (iB.app (op ⦋n⦌))
  /-- The map from the first piece is injective on simplices. -/
  injective_jA (n : ℕ) : Function.Injective (jA.app (op ⦋n⦌))
  /-- The map from the second piece is injective on simplices. -/
  injective_jB (n : ℕ) : Function.Injective (jB.app (op ⦋n⦌))
  /-- A simplex lying in both pieces comes from the intersection. -/
  exists_of_eq (n : ℕ) (a : A _⦋n⦌) (b : B _⦋n⦌) :
    jA.app (op ⦋n⦌) a = jB.app (op ⦋n⦌) b →
      ∃ p : P _⦋n⦌, iA.app (op ⦋n⦌) p = a ∧ iB.app (op ⦋n⦌) p = b
  /-- Every simplex lies in one of the two pieces. -/
  exists_or (n : ℕ) (t : T _⦋n⦌) :
    (∃ a : A _⦋n⦌, jA.app (op ⦋n⦌) a = t) ∨ ∃ b : B _⦋n⦌, jB.app (op ⦋n⦌) b = t

namespace IsUnionSquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
variable {P A B T : SSet.{w}} {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}

/-- The square commutes on simplices. -/
theorem comm_apply (h : IsUnionSquare iA iB jA jB) (n : ℕ) (p : P _⦋n⦌) :
    jA.app (op ⦋n⦌) (iA.app (op ⦋n⦌) p) = jB.app (op ⦋n⦌) (iB.app (op ⦋n⦌) p) :=
  congrArg (fun f => f.app (op ⦋n⦌) p) h.comm

/-- A simplex of the second piece which does not lie in the first piece does not come from the
intersection. -/
theorem forall_iB_ne (h : IsUnionSquare iA iB jA jB) (n : ℕ) (b : B _⦋n⦌)
    (hb : ¬ ∃ a : A _⦋n⦌, jA.app (op ⦋n⦌) a = jB.app (op ⦋n⦌) b) (p : P _⦋n⦌) :
    iB.app (op ⦋n⦌) p ≠ b := by
  rintro rfl
  exact hb ⟨_, h.comm_apply n p⟩

/-- Going forwards along the second piece and backwards along the first is the same as going
backwards and forwards through the intersection. -/
theorem chainComplexMap_jB_comp_ofPartialInv_jA (h : IsUnionSquare iA iB jA jB) (n : ℕ) :
    (SSet.chainComplexMap jB R).f n ≫ ofPartialInv R jA n
      = ofPartialInv R iB n ≫ (SSet.chainComplexMap iA R).f n := by
  refine SSet.chainComplex_hom_ext fun b => ?_
  rw [SSet.ι_chainComplexMap_f_assoc]
  by_cases hb : ∃ a : A _⦋n⦌, jA.app (op ⦋n⦌) a = jB.app (op ⦋n⦌) b
  · obtain ⟨a, ha⟩ := hb
    obtain ⟨p, hpa, hpb⟩ := h.exists_of_eq n a b ha
    rw [ofPartialInv, ι_ofPartial_of_eq_some R (((h.injective_jA n).isPartialInv _ _).2 ha),
      ofPartialInv,
      ι_ofPartial_of_eq_some_assoc R (((h.injective_iB n).isPartialInv _ _).2 hpb),
      SSet.ι_chainComplexMap_f, hpa]
  · rw [ofPartialInv, ι_ofPartial_of_eq_none R
        (partialInv_eq_none (h.injective_jA n) fun a ha => hb ⟨a, ha⟩),
      ofPartialInv, ι_ofPartial_of_eq_none_assoc R
        (partialInv_eq_none (h.injective_iB n) (h.forall_iB_ne n b hb)), zero_comp]

open Classical in
/-- The morphism from the chains of `T` to the chains of the second piece `B` which sends the
summand of a simplex not in the first piece to the summand of its preimage in `B`, and the
summands of the simplices of the first piece to zero. -/
noncomputable def ofPartialInvOutside (jA : A ⟶ T) (jB : B ⟶ T) (n : ℕ) :
    (T.chainComplex R).X n ⟶ (B.chainComplex R).X n :=
  ofPartial R fun t =>
    if ∃ a : A _⦋n⦌, jA.app (op ⦋n⦌) a = t then none else Function.partialInv (jB.app (op ⦋n⦌)) t

/-- The chains of the first piece are killed by the morphism to the chains of the second piece
that only sees simplices outside the first piece. -/
theorem chainComplexMap_jA_comp_ofPartialInvOutside (n : ℕ) :
    (SSet.chainComplexMap jA R).f n ≫ ofPartialInvOutside R jA jB n = 0 := by
  refine SSet.chainComplex_hom_ext fun a => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  exact ι_ofPartial_of_eq_none R (if_pos ⟨a, rfl⟩)

/-- On the chains of the second piece, the morphism that only sees simplices outside the first
piece is the identity minus the projection to the intersection. -/
theorem chainComplexMap_jB_comp_ofPartialInvOutside (h : IsUnionSquare iA iB jA jB) (n : ℕ) :
    (SSet.chainComplexMap jB R).f n ≫ ofPartialInvOutside R jA jB n
      = 𝟙 _ - ofPartialInv R iB n ≫ (SSet.chainComplexMap iB R).f n := by
  refine SSet.chainComplex_hom_ext fun b => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, Preadditive.comp_sub, Category.comp_id]
  by_cases hb : ∃ a : A _⦋n⦌, jA.app (op ⦋n⦌) a = jB.app (op ⦋n⦌) b
  · obtain ⟨a, ha⟩ := hb
    obtain ⟨p, hpa, hpb⟩ := h.exists_of_eq n a b ha
    rw [ofPartialInvOutside, ι_ofPartial_of_eq_none R (if_pos ⟨a, ha⟩), ofPartialInv,
      ι_ofPartial_of_eq_some_assoc R (((h.injective_iB n).isPartialInv _ _).2 hpb),
      SSet.ι_chainComplexMap_f, hpb, sub_self]
  · rw [ofPartialInvOutside, ι_ofPartial_of_eq_some R
        ((if_neg hb).trans (Function.partialInv_left (h.injective_jB n) b)),
      ofPartialInv, ι_ofPartial_of_eq_none_assoc R
        (partialInv_eq_none (h.injective_iB n) (h.forall_iB_ne n b hb)), zero_comp, sub_zero]

/-- Every chain of `T` is the sum of its part in the first piece and its part outside the first
piece, which lies in the second piece. -/
theorem ofPartialInv_comp_add_ofPartialInvOutside_comp (h : IsUnionSquare iA iB jA jB) (n : ℕ) :
    ofPartialInv R jA n ≫ (SSet.chainComplexMap jA R).f n
      + ofPartialInvOutside R jA jB n ≫ (SSet.chainComplexMap jB R).f n = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext fun t => ?_
  rw [Preadditive.comp_add, Category.comp_id]
  by_cases ht : ∃ a : A _⦋n⦌, jA.app (op ⦋n⦌) a = t
  · obtain ⟨a, rfl⟩ := ht
    rw [ofPartialInv, ι_ofPartial_of_eq_some_assoc R (Function.partialInv_left (h.injective_jA n) a),
      SSet.ι_chainComplexMap_f, ofPartialInvOutside,
      ι_ofPartial_of_eq_none_assoc R (if_pos ⟨a, rfl⟩), zero_comp, add_zero]
  · obtain ⟨b, rfl⟩ := (h.exists_or n t).resolve_left ht
    rw [ofPartialInv, ι_ofPartial_of_eq_none_assoc R
        (partialInv_eq_none (h.injective_jA n) fun a ha => ht ⟨a, ha⟩),
      ofPartialInvOutside, ι_ofPartial_of_eq_some_assoc R
        ((if_neg ht).trans (Function.partialInv_left (h.injective_jB n) b)),
      SSet.ι_chainComplexMap_f, zero_comp, zero_add]

end IsUnionSquare

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Two morphisms out of a degree of a binary biproduct of chain complexes agree if they agree
on the two summands. -/
theorem biprod_X_hom_ext {K L : ChainComplex C ℕ} (n : ℕ) {Z : C} {f g : (K ⊞ L).X n ⟶ Z}
    (h₁ : (biprod.inl : K ⟶ K ⊞ L).f n ≫ f = (biprod.inl : K ⟶ K ⊞ L).f n ≫ g)
    (h₂ : (biprod.inr : L ⟶ K ⊞ L).f n ≫ f = (biprod.inr : L ⟶ K ⊞ L).f n ≫ g) : f = g := by
  have total : (biprod.fst : K ⊞ L ⟶ K).f n ≫ (biprod.inl : K ⟶ K ⊞ L).f n
      + (biprod.snd : K ⊞ L ⟶ L).f n ≫ (biprod.inr : L ⟶ K ⊞ L).f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.add_f_apply, biprod.total, HomologicalComplex.id_f]
  rw [← Category.id_comp f, ← Category.id_comp g, ← total, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₁, h₂]

open HomologicalComplex in
/-- The homology of a binary biproduct of chain complexes is the biproduct of the homologies. -/
noncomputable def homologyBiprodIso (K L : ChainComplex C ℕ) (n : ℕ) :
    (K ⊞ L).homology n ≅ K.homology n ⊞ L.homology n where
  hom := biprod.lift (homologyMap biprod.fst n) (homologyMap biprod.snd n)
  inv := biprod.desc (homologyMap biprod.inl n) (homologyMap biprod.inr n)
  hom_inv_id := by
    rw [biprod.lift_desc, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total,
      homologyMap_id]
  inv_hom_id := by
    ext
    · simp [← homologyMap_comp]
    · simp [← homologyMap_comp]
    · simp [← homologyMap_comp]
    · simp [← homologyMap_comp]

open HomologicalComplex in
/-- The homology map of a morphism into a biproduct, in terms of its components. -/
@[reassoc]
theorem homologyMap_lift_comp_homologyBiprodIso_hom {M K L : ChainComplex C ℕ} (a : M ⟶ K)
    (b : M ⟶ L) (n : ℕ) :
    homologyMap (biprod.lift a b) n ≫ (homologyBiprodIso K L n).hom
      = biprod.lift (homologyMap a n) (homologyMap b n) := by
  ext
  · simp [homologyBiprodIso, ← homologyMap_comp]
  · simp [homologyBiprodIso, ← homologyMap_comp]

open HomologicalComplex in
/-- The homology map of a morphism out of a biproduct, in terms of its components. -/
@[reassoc]
theorem homologyBiprodIso_inv_comp_homologyMap_desc {M K L : ChainComplex C ℕ} (a : K ⟶ M)
    (b : L ⟶ M) (n : ℕ) :
    (homologyBiprodIso K L n).inv ≫ homologyMap (biprod.desc a b) n
      = biprod.desc (homologyMap a n) (homologyMap b n) := by
  ext
  · simp [homologyBiprodIso, ← homologyMap_comp]
  · simp [homologyBiprodIso, ← homologyMap_comp]

namespace IsUnionSquare

variable [HasCoproducts.{w} C] (R : C)
variable {P A B T : SSet.{w}} {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}

/-- The Mayer-Vietoris short complex of chain complexes attached to a union square of simplicial
sets: the chains of the intersection map diagonally to the sum of the chains of the two pieces,
which maps to the chains of the union by the difference of the two inclusions. -/
noncomputable def shortComplex (h : IsUnionSquare iA iB jA jB) :
    ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (biprod.lift (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R))
    (biprod.desc (SSet.chainComplexMap jA R) (-SSet.chainComplexMap jB R)) (by
      rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero,
        ← Functor.map_comp, ← Functor.map_comp, h.comm])

/-- In every degree the Mayer-Vietoris short complex is split. -/
noncomputable def splitting (h : IsUnionSquare iA iB jA jB) (n : ℕ) :
    ((h.shortComplex R).map (HomologicalComplex.eval C (ComplexShape.down ℕ) n)).Splitting where
  r := (biprod.snd : A.chainComplex R ⊞ B.chainComplex R ⟶ B.chainComplex R).f n
    ≫ ofPartialInv R iB n
  s := ofPartialInv R jA n
      ≫ (biprod.inl : A.chainComplex R ⟶ A.chainComplex R ⊞ B.chainComplex R).f n
    - ofPartialInvOutside R jA jB n
      ≫ (biprod.inr : B.chainComplex R ⟶ A.chainComplex R ⊞ B.chainComplex R).f n
  f_r := by
    show (biprod.lift (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)).f n
      ≫ (biprod.snd : A.chainComplex R ⊞ B.chainComplex R ⟶ B.chainComplex R).f n
      ≫ ofPartialInv R iB n = 𝟙 _
    rw [← HomologicalComplex.comp_f_assoc, biprod.lift_snd,
      chainComplexMap_f_comp_ofPartialInv R iB n (h.injective_iB n)]
  s_g := by
    show (ofPartialInv R jA n
        ≫ (biprod.inl : A.chainComplex R ⟶ A.chainComplex R ⊞ B.chainComplex R).f n
      - ofPartialInvOutside R jA jB n
        ≫ (biprod.inr : B.chainComplex R ⟶ A.chainComplex R ⊞ B.chainComplex R).f n)
      ≫ (biprod.desc (SSet.chainComplexMap jA R) (-SSet.chainComplexMap jB R)).f n = 𝟙 _
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, biprod.inl_desc, biprod.inr_desc,
      HomologicalComplex.neg_f_apply, Preadditive.comp_neg, sub_neg_eq_add]
    exact h.ofPartialInv_comp_add_ofPartialInvOutside_comp R n
  id := by
    show ((biprod.snd : A.chainComplex R ⊞ B.chainComplex R ⟶ B.chainComplex R).f n
        ≫ ofPartialInv R iB n)
        ≫ (biprod.lift (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)).f n
      + (biprod.desc (SSet.chainComplexMap jA R) (-SSet.chainComplexMap jB R)).f n
        ≫ (ofPartialInv R jA n
          ≫ (biprod.inl : A.chainComplex R ⟶ A.chainComplex R ⊞ B.chainComplex R).f n
        - ofPartialInvOutside R jA jB n
          ≫ (biprod.inr : B.chainComplex R ⟶ A.chainComplex R ⊞ B.chainComplex R).f n) = 𝟙 _
    refine biprod_X_hom_ext n ?_ ?_
    · rw [Preadditive.comp_add, Category.assoc, ← HomologicalComplex.comp_f_assoc,
        biprod.inl_snd, HomologicalComplex.zero_f, zero_comp, zero_add,
        ← HomologicalComplex.comp_f_assoc, biprod.inl_desc, Preadditive.comp_sub,
        chainComplexMap_f_comp_ofPartialInv_assoc R jA n (h.injective_jA n),
        ← Category.assoc, chainComplexMap_jA_comp_ofPartialInvOutside, zero_comp, sub_zero,
        Category.comp_id]
    · rw [Preadditive.comp_add, Category.assoc, ← HomologicalComplex.comp_f_assoc,
        biprod.inr_snd, HomologicalComplex.id_f, Category.id_comp,
        ← HomologicalComplex.comp_f_assoc, biprod.inr_desc, HomologicalComplex.neg_f_apply,
        Preadditive.neg_comp, Preadditive.comp_sub, ← Category.assoc, ← Category.assoc,
        h.chainComplexMap_jB_comp_ofPartialInv_jA R n,
        h.chainComplexMap_jB_comp_ofPartialInvOutside R n, biprod.lift_eq,
        HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        Preadditive.comp_add, Preadditive.sub_comp, Category.id_comp, Category.comp_id,
        Category.assoc, Category.assoc]
      abel

/-- The Mayer-Vietoris short complex of chain complexes of a union square is short exact. -/
theorem shortComplex_shortExact (h : IsUnionSquare iA iB jA jB) :
    (h.shortComplex R).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => (h.splitting R n).shortExact

section Homology

open HomologicalComplex

variable (h : IsUnionSquare iA iB jA jB) (n : ℕ)

/-- The connecting morphism of the Mayer-Vietoris sequence of a union square, from the homology
of the union in degree `n + 1` to the homology of the intersection in degree `n`. -/
noncomputable def δ : T.homology R (n + 1) ⟶ P.homology R n :=
  (h.shortComplex_shortExact R).δ (n + 1) n rfl

/-- The connecting morphism followed by the maps to the homology of the two pieces is zero. -/
@[reassoc]
theorem δ_comp_lift :
    h.δ R n ≫ biprod.lift (SSet.homologyMap iA R n) (SSet.homologyMap iB R n) = 0 := by
  have h0 := (h.shortComplex_shortExact R).δ_comp (n + 1) n rfl
  rw [← homologyMap_lift_comp_homologyBiprodIso_hom]
  exact ((reassoc_of% h0) _).trans zero_comp

include h in
/-- The maps from the homology of the intersection to the homology of the union through the two
pieces agree. -/
@[reassoc]
theorem lift_comp_desc :
    biprod.lift (SSet.homologyMap iA R n) (SSet.homologyMap iB R n)
      ≫ biprod.desc (SSet.homologyMap jA R n) (-SSet.homologyMap jB R n) = 0 := by
  rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero,
    ← SSet.homologyMap_comp, ← SSet.homologyMap_comp, h.comm]

/-- The difference of the maps from the homology of the two pieces to the homology of the union,
followed by the connecting morphism, is zero. -/
@[reassoc]
theorem desc_comp_δ :
    biprod.desc (SSet.homologyMap jA R (n + 1)) (-SSet.homologyMap jB R (n + 1)) ≫ h.δ R n
      = 0 := by
  have h0 := (h.shortComplex_shortExact R).comp_δ (n + 1) n rfl
  have h1 : homologyMap (-SSet.chainComplexMap jB R) (n + 1) = -SSet.homologyMap jB R (n + 1) :=
    homologyMap_neg _ _
  rw [← h1, ← homologyBiprodIso_inv_comp_homologyMap_desc, Category.assoc]
  exact (congrArg (fun φ => (homologyBiprodIso _ _ (n + 1)).inv ≫ φ) h0).trans comp_zero

/-- The Mayer-Vietoris sequence of a union square is exact at the homology of the
intersection. -/
theorem exact₁ : (ShortComplex.mk _ _ (h.δ_comp_lift R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((h.shortComplex_shortExact R).homology_exact₁ (n + 1) n rfl)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyBiprodIso _ _ n)
    ((Category.id_comp (h.δ R n)).trans (Category.comp_id (h.δ R n)).symm)
    ((Category.id_comp _).trans (homologyMap_lift_comp_homologyBiprodIso_hom _ _ n).symm)

/-- The Mayer-Vietoris sequence of a union square is exact at the sum of the homologies of the
two pieces. -/
theorem exact₂ : (ShortComplex.mk _ _ (h.lift_comp_desc R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((h.shortComplex_shortExact R).homology_exact₂ n)
  have h1 : homologyMap (-SSet.chainComplexMap jB R) n = -SSet.homologyMap jB R n :=
    homologyMap_neg _ _
  have h2 : (homologyBiprodIso (A.chainComplex R) (B.chainComplex R) n).hom
        ≫ biprod.desc (SSet.homologyMap jA R n) (-SSet.homologyMap jB R n)
      = homologyMap (h.shortComplex R).g n := by
    rw [← h1, ← homologyBiprodIso_inv_comp_homologyMap_desc, Iso.hom_inv_id_assoc]
    rfl
  exact ShortComplex.isoMk (Iso.refl _) (homologyBiprodIso _ _ n) (Iso.refl _)
    ((Category.id_comp _).trans (homologyMap_lift_comp_homologyBiprodIso_hom _ _ n).symm)
    (h2.trans (Category.comp_id _).symm)

/-- The Mayer-Vietoris sequence of a union square is exact at the homology of the union. -/
theorem exact₃ : (ShortComplex.mk _ _ (h.desc_comp_δ R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((h.shortComplex_shortExact R).homology_exact₃ (n + 1) n rfl)
  have h1 : homologyMap (-SSet.chainComplexMap jB R) (n + 1) = -SSet.homologyMap jB R (n + 1) :=
    homologyMap_neg _ _
  have h2 : (homologyBiprodIso (A.chainComplex R) (B.chainComplex R) (n + 1)).hom
        ≫ biprod.desc (SSet.homologyMap jA R (n + 1)) (-SSet.homologyMap jB R (n + 1))
      = homologyMap (h.shortComplex R).g (n + 1) := by
    rw [← h1, ← homologyBiprodIso_inv_comp_homologyMap_desc, Iso.hom_inv_id_assoc]
    rfl
  exact ShortComplex.isoMk (homologyBiprodIso _ _ (n + 1)) (Iso.refl _) (Iso.refl _)
    (h2.trans (Category.comp_id _).symm)
    ((Category.id_comp (h.δ R n)).trans (Category.comp_id (h.δ R n)).symm)

end Homology

end IsUnionSquare

end Abelian

section Pushout

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] {X₁ X₂ X₃ X₄ : 𝒜}
  [HasBinaryBiproduct X₂ X₃]

/-- A commutative square in a preadditive category is a pushout square as soon as its corner
`X₄` is a cokernel of the morphism `X₁ ⟶ X₂ ⊞ X₃` with the two sides as components, by the
morphism `X₂ ⊞ X₃ ⟶ X₄` which is one side on the first summand and the opposite of the other
side on the second summand. -/
theorem isPushout_of_isColimit_cokernelCofork {f : X₁ ⟶ X₂} {g : X₁ ⟶ X₃} {inl : X₂ ⟶ X₄}
    {inr : X₃ ⟶ X₄} (w : biprod.lift f g ≫ biprod.desc inl (-inr) = 0)
    (hc : IsColimit (CokernelCofork.ofπ (biprod.desc inl (-inr)) w)) :
    IsPushout f g inl inr := by
  have w' : f ≫ inl = g ≫ inr := by
    rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at w
    exact w
  refine ⟨⟨w'⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => hc.desc (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
      (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
          exact s.condition))) ?_ ?_ ?_⟩⟩
  · intro s
    have h := hc.fac (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
      (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
          exact s.condition)) WalkingParallelPair.one
    have h' := congrArg (fun k => biprod.inl ≫ k) h
    simpa using h'
  · intro s
    have h := hc.fac (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
      (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
          exact s.condition)) WalkingParallelPair.one
    have h' := congrArg (fun k => biprod.inr ≫ k) h
    simpa using h'
  · intro s m h₁ h₂
    refine Cofork.IsColimit.hom_ext hc ?_
    have h := hc.fac (CokernelCofork.ofπ (biprod.desc s.inl (-s.inr))
      (by rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
          exact s.condition)) WalkingParallelPair.one
    refine Eq.trans ?_ h.symm
    ext
    · simpa using h₁
    · simpa using h₂

end Pushout

section FiveLemma

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- **Five lemma for quotient complexes.**  Given a commutative square of homological complexes
whose two horizontal maps are monomorphisms and whose two vertical maps are quasi-isomorphisms,
the induced map between the cokernels of the horizontal maps is a quasi-isomorphism. -/
theorem quasiIso_cokernel_map {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f : K₁ ⟶ K₂)
    (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂) (w : f ≫ q = p ≫ g) [Mono f] [Mono g]
    (hp : QuasiIso p) (hq : QuasiIso q) : QuasiIso (cokernel.map f g p q w) := by
  let S₁ : ShortComplex (HomologicalComplex C c) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  let S₂ : ShortComplex (HomologicalComplex C c) :=
    ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
  have hS₁ : S₁.ShortExact :=
    have : Mono S₁.f := inferInstanceAs (Mono f)
    have : Epi S₁.g := inferInstanceAs (Epi (cokernel.π f))
    ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel f)
  have hS₂ : S₂.ShortExact :=
    have : Mono S₂.f := inferInstanceAs (Mono g)
    have : Epi S₂.g := inferInstanceAs (Epi (cokernel.π g))
    ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel g)
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := p
      τ₂ := q
      τ₃ := cokernel.map f g p q w
      comm₁₂ := w.symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂ hp hq

end FiveLemma

section Chains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

/-- A map of simplicial sets which is injective on simplices induces a monomorphism of chain
complexes. -/
theorem mono_chainComplexMap {S T : SSet.{w}} (f : S ⟶ T)
    (hf : ∀ n : ℕ, Function.Injective (f.app (op ⦋n⦌))) : Mono (SSet.chainComplexMap f R) := by
  have h : ∀ n : ℕ, Mono ((SSet.chainComplexMap f R).f n) := fun n => by
    have : Mono ((SSet.chainComplexMap f R).f n ≫ ofPartialInv R f n) := by
      rw [chainComplexMap_f_comp_ofPartialInv R f n (hf n)]
      infer_instance
    exact mono_of_mono _ (ofPartialInv R f n)
  exact HomologicalComplex.mono_of_mono_f _ h

end Chains

namespace IsUnionSquare

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {P A B T : SSet.{w}} {iA : P ⟶ A} {iB : P ⟶ B} {jA : A ⟶ T} {jB : B ⟶ T}

/-- The chain complexes of a union square of simplicial sets form a pushout square. -/
theorem isPushout_chainComplexMap (h : IsUnionSquare iA iB jA jB) :
    IsPushout (SSet.chainComplexMap iA R) (SSet.chainComplexMap iB R)
      (SSet.chainComplexMap jA R) (SSet.chainComplexMap jB R) :=
  have := (h.shortComplex_shortExact R).epi_g
  isPushout_of_isColimit_cokernelCofork (h.shortComplex R).zero
    (h.shortComplex_shortExact R).exact.gIsCokernel

/-- **Excision for a union square, on chains.**  For a union square of simplicial sets, the
quotient of the chains of the first piece by the chains of the intersection maps isomorphically
to the quotient of the chains of the union by the chains of the second piece. -/
theorem isIso_cokernel_map (h : IsUnionSquare iA iB jA jB) :
    IsIso (cokernel.map (SSet.chainComplexMap iA R) (SSet.chainComplexMap jB R)
      (SSet.chainComplexMap iB R) (SSet.chainComplexMap jA R)
      (h.isPushout_chainComplexMap R).w) :=
  isIso_cokernel_map_of_isPushout (h.isPushout_chainComplexMap R)

end IsUnionSquare

section Triple

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {X Y Z : 𝒜}

/-- For composable morphisms `f` and `g`, the map from the cokernel of `f` to the cokernel of the
composite, followed by the map from the cokernel of the composite to the cokernel of `g`, is
zero.  The composite is given as a third morphism `k`, and the identity maps as morphisms `a` and
`b`, so that the statement applies to maps that are only propositionally of this form. -/
theorem cokernel_map_comp_cokernel_map_eq_zero (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (a : X ⟶ X)
    (b : Z ⟶ Z) (hb : b = 𝟙 Z) (w₁ : f ≫ g = a ≫ k) (w₂ : k ≫ b = f ≫ g) :
    cokernel.map f k a g w₁ ≫ cokernel.map k g f b w₂ = 0 := by
  subst hb
  refine coequalizer.hom_ext ?_
  rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, Category.id_comp,
    cokernel.condition, comp_zero]

/-- **The short exact sequence of a triple.**  For composable morphisms `f` and `g` of an abelian
category with `g` a monomorphism, the sequence `0 ⟶ coker f ⟶ coker (f ≫ g) ⟶ coker g ⟶ 0` is
short exact.  The composite is given as a third morphism `k`, and the identity maps as morphisms
`a` and `b`, so that the statement applies to maps that are only propositionally of this form. -/
theorem shortExact_cokernel_map (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] (k : X ⟶ Z) (hk : f ≫ g = k)
    (a : X ⟶ X) (ha : a = 𝟙 X) (b : Z ⟶ Z) (hb : b = 𝟙 Z) (w₁ : f ≫ g = a ≫ k)
    (w₂ : k ≫ b = f ≫ g) :
    (ShortComplex.mk (cokernel.map f k a g w₁) (cokernel.map k g f b w₂)
      (cokernel_map_comp_cokernel_map_eq_zero f g k a b hb w₁ w₂)).ShortExact := by
  subst hk ha hb
  have hmono : Mono (cokernel.map f (f ≫ g) (𝟙 X) g w₁) :=
    Abelian.mono_cokernel_map_of_isPullback
      (IsPullback.of_vert_isIso_mono (fst := f) (snd := 𝟙 X) (f := g) (g := f ≫ g) ⟨w₁⟩)
  have hepi : Epi (cokernel.map (f ≫ g) g f (𝟙 Z) w₂) := by
    have h : cokernel.π (f ≫ g) ≫ cokernel.map (f ≫ g) g f (𝟙 Z) w₂ = cokernel.π g := by
      rw [cokernel.π_desc, Category.id_comp]
    exact epi_of_epi_fac h
  exact ShortComplex.ShortExact.mk (kernelCokernelCompSequence.snakeInput f g).L₃_exact

end Triple

end SingularHomology


end

section

section

/-!
# The Mayer-Vietoris sequence and excision in singular homology

Let `U` and `V` be subsets of a topological space `X` whose interiors cover `X`, and let `R` be an
object of an abelian category `C` with coproducts.  Writing `H_n` for Mathlib's
`AlgebraicTopology.singularHomologyFunctor C n` evaluated at `R`, this file constructs the
connecting morphism `SingularHomology.mayerVietorisδ : H_(n+1)(X) ⟶ H_n(U ∩ V)` and proves that
the Mayer-Vietoris sequence

`⋯ ⟶ H_(n+1)(U) ⊞ H_(n+1)(V) ⟶ H_(n+1)(X) ⟶ H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V) ⟶ H_n(X) ⟶ ⋯`

is exact at all three kinds of terms (`mayerVietoris_exact₁`, `mayerVietoris_exact₂`,
`mayerVietoris_exact₃`).  In particular the connecting morphism is an isomorphism when `U` and
`V` have no homology in the two degrees involved (`isIso_mayerVietorisδ`).  The map out of `H_n(U ∩ V)` has as components the maps induced by the
inclusions into `U` and `V`, and the map into `H_n(X)` is the map induced by the inclusion of `U`
minus the map induced by the inclusion of `V`.

The proof applies the Mayer-Vietoris sequence of a union square of simplicial sets to the
singular simplicial sets of `U ∩ V`, `U`, `V` and the simplicial set of singular simplices of `X`
lying in `U` or in `V`, and then replaces the latter by all singular simplices of `X` by means of
the theorem on small simplices.

The same two ingredients give excision for singular chains
(`SingularHomology.quasiIso_cokernel_map_singularChainComplexFunctor`): for embeddings `A ⟶ Y` and
`B ⟶ Y` whose images have interiors covering `Y`, with intersection `P`, the map of quotient
complexes `S(A) / S(P) ⟶ S(Y) / S(B)` is a quasi-isomorphism.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite

namespace SingularHomology

section Simplices

variable {X Y : TopCat.{w}}

/-- Under the identification of singular simplices with continuous maps from standard simplices,
the map of singular simplicial sets induced by a continuous map is composition with it. -/
theorem toSSetObjEquiv_map_app (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) :
    TopCat.toSSetObjEquiv Y n ((TopCat.toSSet.map f).app n σ)
      = f.hom.comp (TopCat.toSSetObjEquiv X n σ) :=
  rfl

/-- An injective continuous map induces an injective map on singular simplices. -/
theorem injective_toSSet_map_app (f : X ⟶ Y) (hf : Function.Injective f.hom)
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((TopCat.toSSet.map f).app n) := by
  intro σ τ h
  apply (TopCat.toSSetObjEquiv X n).injective
  have h' := congrArg (TopCat.toSSetObjEquiv Y n) h
  rw [toSSetObjEquiv_map_app, toSSetObjEquiv_map_app] at h'
  ext z
  exact hf (DFunLike.congr_fun h' z)

end Simplices

section Subspace

variable {X : Type w} [TopologicalSpace X]

/-- The inclusion of a subspace, as a morphism of topological spaces. -/
abbrev subspaceι (U : Set X) : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a subspace into a larger subspace, as a morphism of topological spaces. -/
abbrev subspaceInclusion {U V : Set X} (h : U ⊆ V) : TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom (ContinuousMap.inclusion h)

/-- A singular simplex of a subspace, seen in the ambient space, has its image in the subspace. -/
theorem range_toSSetObjEquiv_map_subspaceι (U : Set X) (n : SimplexCategoryᵒᵖ)
    (τ : (TopCat.toSSet.obj (TopCat.of U)).obj n) :
    Set.range (TopCat.toSSetObjEquiv (TopCat.of X) n ((TopCat.toSSet.map (subspaceι U)).app n τ))
      ⊆ U := by
  rintro _ ⟨z, rfl⟩
  exact (TopCat.toSSetObjEquiv (TopCat.of U) n τ z).2

/-- A singular simplex of the ambient space whose image lies in a subspace comes from a singular
simplex of the subspace. -/
theorem exists_toSSet_map_subspaceι_app_eq (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n)
    (hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of X) n σ) ⊆ U) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of U)).obj n,
      (TopCat.toSSet.map (subspaceι U)).app n τ = σ := by
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of U) n).symm
    ⟨fun z => ⟨TopCat.toSSetObjEquiv (TopCat.of X) n σ z, hσ ⟨z, rfl⟩⟩,
      (TopCat.toSSetObjEquiv (TopCat.of X) n σ).continuous.subtype_mk _⟩, ?_⟩
  apply (TopCat.toSSetObjEquiv (TopCat.of X) n).injective
  rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
  rfl

/-- The singular simplices of a subspace which is a member of a family are small for that
family. -/
theorem range_toSSet_map_subspaceι_le {𝒰 : Set (Set X)} {U : Set X} (hU : U ∈ 𝒰) :
    SSet.Subcomplex.range (TopCat.toSSet.map (subspaceι U)) ≤ smallSubcomplex (TopCat.of X) 𝒰 := by
  rintro n _ ⟨τ, rfl⟩
  exact ⟨U, hU, range_toSSetObjEquiv_map_subspaceι U n τ⟩

variable (U V : Set X)

/-- The map from the singular simplicial set of the first of two subspaces to the simplicial set
of singular simplices lying in one of the two. -/
noncomputable def coverMapLeft :
    TopCat.toSSet.obj (TopCat.of U) ⟶ (smallSubcomplex (TopCat.of X) {U, V}).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (subspaceι U))
    (range_toSSet_map_subspaceι_le (Set.mem_insert U {V}))

/-- The map from the singular simplicial set of the second of two subspaces to the simplicial set
of singular simplices lying in one of the two. -/
noncomputable def coverMapRight :
    TopCat.toSSet.obj (TopCat.of V) ⟶ (smallSubcomplex (TopCat.of X) {U, V}).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (subspaceι V))
    (range_toSSet_map_subspaceι_le (Set.mem_insert_of_mem U rfl))

/-- The first cover map followed by the inclusion of the small simplices is induced by the
inclusion of the subspace. -/
@[reassoc (attr := simp)]
theorem coverMapLeft_ι :
    coverMapLeft U V ≫ (smallSubcomplex (TopCat.of X) {U, V}).ι
      = TopCat.toSSet.map (subspaceι U) :=
  rfl

/-- The second cover map followed by the inclusion of the small simplices is induced by the
inclusion of the subspace. -/
@[reassoc (attr := simp)]
theorem coverMapRight_ι :
    coverMapRight U V ≫ (smallSubcomplex (TopCat.of X) {U, V}).ι
      = TopCat.toSSet.map (subspaceι V) :=
  rfl

/-- For two subspaces `U` and `V` of a space, the singular simplicial sets of `U ∩ V`, `U`, `V`
and the simplicial set of singular simplices lying in `U` or in `V` form a union square. -/
theorem isUnionSquare_cover :
    IsUnionSquare
      (TopCat.toSSet.map (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
      (coverMapLeft U V) (coverMapRight U V) where
  comm := by
    rw [← cancel_mono (smallSubcomplex (TopCat.of X) {U, V}).ι, Category.assoc, Category.assoc,
      coverMapLeft_ι, coverMapRight_ι, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  injective_iB n := injective_toSSet_map_app _ (Set.inclusion_injective Set.inter_subset_right) _
  injective_jA n := fun a a' h =>
    injective_toSSet_map_app (subspaceι U) Subtype.val_injective _ (congrArg Subtype.val h)
  injective_jB n := fun b b' h =>
    injective_toSSet_map_app (subspaceι V) Subtype.val_injective _ (congrArg Subtype.val h)
  exists_of_eq n a b h := by
    have h' : (TopCat.toSSet.map (subspaceι U)).app _ a = (TopCat.toSSet.map (subspaceι V)).app _ b :=
      congrArg Subtype.val h
    have h'' := congrArg (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)) h'
    rw [toSSetObjEquiv_map_app, toSSetObjEquiv_map_app] at h''
    have hz : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋n⦌) a z : X)
        = (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋n⦌) b z : X) :=
      fun z => DFunLike.congr_fun h'' z
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of ↥(U ∩ V)) (op ⦋n⦌)).symm
      ⟨fun z => ⟨(TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋n⦌) a z : X),
        (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋n⦌) a z).2,
        (hz z) ▸ (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋n⦌) b z).2⟩,
        (continuous_subtype_val.comp
          (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋n⦌) a).continuous).subtype_mk _⟩, ?_, ?_⟩
    · apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋n⦌)).injective
      rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
      rfl
    · apply (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋n⦌)).injective
      rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
      ext z
      exact hz z
  exists_or n t := by
    obtain ⟨σ, W, hW, hσ⟩ := t
    rcases hW with rfl | hW
    · obtain ⟨τ, hτ⟩ := exists_toSSet_map_subspaceι_app_eq _ _ σ hσ
      exact Or.inl ⟨τ, Subtype.ext hτ⟩
    · obtain rfl : W = V := hW
      obtain ⟨τ, hτ⟩ := exists_toSSet_map_subspaceι_app_eq _ _ σ hσ
      exact Or.inr ⟨τ, Subtype.ext hτ⟩

end Subspace

section MayerVietoris

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {X : Type w} [TopologicalSpace X] (U V : Set X)

/-- If the interiors of two sets cover the space, then so do the interiors of the members of the
family consisting of the two sets. -/
theorem iUnion_interior_pair_eq_univ (hUV : interior U ∪ interior V = Set.univ) :
    ⋃ W ∈ ({U, V} : Set (Set X)), interior W = Set.univ := by
  rw [Set.biUnion_pair]
  exact hUV

/-- The isomorphism between the homology of the singular simplices lying in one of two sets
whose interiors cover the space and the homology of all singular simplices. -/
noncomputable def coverHomologyIso (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (smallSubcomplex (TopCat.of X) {U, V}).toSSet.homology R n
      ≅ (TopCat.toSSet.obj (TopCat.of X)).homology R n :=
  (smallSimplicesHomotopyEquiv (TopCat.of X) {U, V}
    (iUnion_interior_pair_eq_univ U V hUV) R).toHomologyIso n

/-- The isomorphism `coverHomologyIso` is induced by the inclusion of the small simplices. -/
theorem coverHomologyIso_hom (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (coverHomologyIso R U V hUV n).hom
      = SSet.homologyMap (smallSubcomplex (TopCat.of X) {U, V}).ι R n :=
  rfl

/-- The difference of the maps induced by the two cover maps, followed by the isomorphism to the
homology of the space, is the difference of the maps induced by the inclusions of the two
subspaces. -/
@[reassoc]
theorem desc_homologyMap_coverMap_comp_coverHomologyIso_hom
    (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    biprod.desc (SSet.homologyMap (coverMapLeft U V) R n)
        (-SSet.homologyMap (coverMapRight U V) R n) ≫ (coverHomologyIso R U V hUV n).hom
      = biprod.desc (SSet.homologyMap (TopCat.toSSet.map (subspaceι U)) R n)
        (-SSet.homologyMap (TopCat.toSSet.map (subspaceι V)) R n) := by
  rw [coverHomologyIso_hom, ← coverMapLeft_ι U V, ← coverMapRight_ι U V, SSet.homologyMap_comp,
    SSet.homologyMap_comp]
  ext
  · simp
  · simp

/-- The connecting morphism of the Mayer-Vietoris sequence, on the homology of singular
simplicial sets. -/
noncomputable def coverδ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)).homology R (n + 1) ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R n :=
  (coverHomologyIso R U V hUV (n + 1)).inv ≫ (isUnionSquare_cover U V).δ R n

/-- The connecting morphism followed by the maps induced by the inclusions of `U ∩ V` into `U`
and `V` is zero. -/
theorem coverδ_comp_lift (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    coverδ R U V hUV n ≫ biprod.lift
        (SSet.homologyMap (TopCat.toSSet.map
          (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U))) R n)
        (SSet.homologyMap (TopCat.toSSet.map
          (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V))) R n) = 0 := by
  rw [coverδ, Category.assoc, (isUnionSquare_cover U V).δ_comp_lift R n, comp_zero]

/-- The two maps from the homology of `U ∩ V` to the homology of the space, through `U` and
through `V`, agree. -/
theorem cover_lift_comp_desc (n : ℕ) :
    biprod.lift
        (SSet.homologyMap (TopCat.toSSet.map
          (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U))) R n)
        (SSet.homologyMap (TopCat.toSSet.map
          (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V))) R n)
      ≫ biprod.desc (SSet.homologyMap (TopCat.toSSet.map (subspaceι U)) R n)
        (-SSet.homologyMap (TopCat.toSSet.map (subspaceι V)) R n) = 0 := by
  rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero,
    ← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The difference of the maps induced by the inclusions of `U` and `V` into the space, followed
by the connecting morphism, is zero. -/
theorem cover_desc_comp_δ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    biprod.desc (SSet.homologyMap (TopCat.toSSet.map (subspaceι U)) R (n + 1))
        (-SSet.homologyMap (TopCat.toSSet.map (subspaceι V)) R (n + 1))
      ≫ coverδ R U V hUV n = 0 := by
  rw [← desc_homologyMap_coverMap_comp_coverHomologyIso_hom R U V hUV (n + 1), coverδ,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact (isUnionSquare_cover U V).desc_comp_δ R n

/-- Exactness of the Mayer-Vietoris sequence at the homology of the intersection, on the
homology of singular simplicial sets. -/
theorem cover_exact₁ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (coverδ_comp_lift R U V hUV n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((isUnionSquare_cover U V).exact₁ R n)
  exact ShortComplex.isoMk (coverHomologyIso R U V hUV (n + 1)) (Iso.refl _) (Iso.refl _)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Exactness of the Mayer-Vietoris sequence at the sum of the homologies of the two pieces, on
the homology of singular simplicial sets. -/
theorem cover_exact₂ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (cover_lift_comp_desc R U V n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((isUnionSquare_cover U V).exact₂ R n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (coverHomologyIso R U V hUV n)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans
      (desc_homologyMap_coverMap_comp_coverHomologyIso_hom R U V hUV n).symm)

/-- Exactness of the Mayer-Vietoris sequence at the homology of the space, on the homology of
singular simplicial sets. -/
theorem cover_exact₃ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (cover_desc_comp_δ R U V hUV n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((isUnionSquare_cover U V).exact₃ R n)
  exact ShortComplex.isoMk (Iso.refl _) (coverHomologyIso R U V hUV (n + 1)) (Iso.refl _)
    ((Category.id_comp _).trans
      (desc_homologyMap_coverMap_comp_coverHomologyIso_hom R U V hUV (n + 1)).symm)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)

open AlgebraicTopology

/-- The connecting morphism of the Mayer-Vietoris sequence of two subsets `U`, `V` of a space
whose interiors cover the space: from the singular homology of the space in degree `n + 1` to the
singular homology of `U ∩ V` in degree `n`. -/
noncomputable def mayerVietorisδ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    ((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of X) ⟶
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(U ∩ V)) :=
  coverδ R U V hUV n

/-- In the Mayer-Vietoris sequence, the connecting morphism followed by the maps induced by the
inclusions of `U ∩ V` into `U` and `V` is zero. -/
theorem mayerVietorisδ_comp_lift (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    mayerVietorisδ R U V hUV n ≫ biprod.lift
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V))) = 0 :=
  coverδ_comp_lift R U V hUV n

/-- In the Mayer-Vietoris sequence, the two maps from the homology of `U ∩ V` to the homology of
the space, through `U` and through `V`, agree. -/
theorem lift_comp_desc_subspaceι (n : ℕ) :
    biprod.lift
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
      ≫ biprod.desc (((singularHomologyFunctor C n).obj R).map (subspaceι U))
        (-((singularHomologyFunctor C n).obj R).map (subspaceι V)) = 0 :=
  cover_lift_comp_desc R U V n

/-- In the Mayer-Vietoris sequence, the difference of the maps induced by the inclusions of `U`
and `V` into the space, followed by the connecting morphism, is zero. -/
theorem desc_subspaceι_comp_mayerVietorisδ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    biprod.desc (((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι U))
        (-((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι V))
      ≫ mayerVietorisδ R U V hUV n = 0 :=
  cover_desc_comp_δ R U V hUV n

/-- **Mayer-Vietoris sequence**, exactness at the homology of the intersection:
`H_(n+1)(X) ⟶ H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V)` is exact when the interiors of `U` and `V`
cover `X`. -/
theorem mayerVietoris_exact₁ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (mayerVietorisδ_comp_lift R U V hUV n)).Exact :=
  cover_exact₁ R U V hUV n

/-- **Mayer-Vietoris sequence**, exactness at the sum of the homologies of the two pieces:
`H_n(U ∩ V) ⟶ H_n(U) ⊞ H_n(V) ⟶ H_n(X)` is exact when the interiors of `U` and `V` cover `X`. -/
theorem mayerVietoris_exact₂ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (lift_comp_desc_subspaceι R U V n)).Exact :=
  cover_exact₂ R U V hUV n

/-- **Mayer-Vietoris sequence**, exactness at the homology of the space:
`H_(n+1)(U) ⊞ H_(n+1)(V) ⟶ H_(n+1)(X) ⟶ H_n(U ∩ V)` is exact when the interiors of `U` and `V`
cover `X`. -/
theorem mayerVietoris_exact₃ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (desc_subspaceι_comp_mayerVietorisδ R U V hUV n)).Exact :=
  cover_exact₃ R U V hUV n

/-- In the Mayer-Vietoris sequence, the connecting morphism `H_(n+1)(X) ⟶ H_n(U ∩ V)` is a
monomorphism when `U` and `V` have no homology in degree `n + 1`. -/
theorem mono_mayerVietorisδ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ)
    (hU : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of U)))
    (hV : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of V))) :
    Mono (mayerVietorisδ R U V hUV n) :=
  (mayerVietoris_exact₃ R U V hUV n).mono_g
    (((biprod_isZero_iff _ _).2 ⟨hU, hV⟩).eq_of_src _ _)

/-- In the Mayer-Vietoris sequence, the connecting morphism `H_(n+1)(X) ⟶ H_n(U ∩ V)` is an
epimorphism when `U` and `V` have no homology in degree `n`. -/
theorem epi_mayerVietorisδ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ)
    (hU : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of U)))
    (hV : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of V))) :
    Epi (mayerVietorisδ R U V hUV n) :=
  (mayerVietoris_exact₁ R U V hUV n).epi_f
    (((biprod_isZero_iff _ _).2 ⟨hU, hV⟩).eq_of_tgt _ _)

/-- In the Mayer-Vietoris sequence, the connecting morphism `H_(n+1)(X) ⟶ H_n(U ∩ V)` is an
isomorphism when `U` and `V` have no homology in degrees `n` and `n + 1`. -/
theorem isIso_mayerVietorisδ (hUV : interior U ∪ interior V = Set.univ) (n : ℕ)
    (hU : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of U)))
    (hV : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of V)))
    (hU' : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of U)))
    (hV' : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of V))) :
    IsIso (mayerVietorisδ R U V hUV n) :=
  have := mono_mayerVietorisδ R U V hUV n hU' hV'
  have := epi_mayerVietorisδ R U V hUV n hU hV
  isIso_of_mono_of_epi _

end MayerVietoris

section Embedding

variable {P A B Y : TopCat.{w}}

/-- A singular simplex with image in the range of an inducing map comes from a singular simplex
of the source of that map. -/
theorem exists_toSSet_map_app_eq_of_isInducing (j : A ⟶ Y) (hj : Topology.IsInducing j.hom)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj Y).obj n)
    (hσ : Set.range (TopCat.toSSetObjEquiv Y n σ) ⊆ Set.range j.hom) :
    ∃ τ : (TopCat.toSSet.obj A).obj n, (TopCat.toSSet.map j).app n τ = σ := by
  choose f hf using fun z => hσ ⟨z, rfl⟩
  have hc : Continuous f := by
    rw [hj.continuous_iff]
    have : (j.hom : A → Y) ∘ f = TopCat.toSSetObjEquiv Y n σ := funext hf
    rw [this]
    exact (TopCat.toSSetObjEquiv Y n σ).continuous
  refine ⟨(TopCat.toSSetObjEquiv A n).symm ⟨f, hc⟩, ?_⟩
  apply (TopCat.toSSetObjEquiv Y n).injective
  rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
  ext z
  exact hf z

/-- The singular simplices in the range of a map into `Y` are small for any family of subsets
of `Y` having the range of the map as a member. -/
theorem range_toSSet_map_le {𝒰 : Set (Set Y)} (j : A ⟶ Y) (hj : Set.range j.hom ∈ 𝒰) :
    SSet.Subcomplex.range (TopCat.toSSet.map j) ≤ smallSubcomplex Y 𝒰 := by
  rintro n _ ⟨τ, rfl⟩
  refine ⟨_, hj, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨TopCat.toSSetObjEquiv A n τ z, rfl⟩

variable (a : P ⟶ A) (b : P ⟶ B) (ja : A ⟶ Y) (jb : B ⟶ Y)

/-- The map from the singular simplicial set of the source of the first of two maps into `Y` to
the simplicial set of singular simplices of `Y` lying in the range of one of the two maps. -/
noncomputable def rangeMapLeft :
    TopCat.toSSet.obj A ⟶ (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map ja) (range_toSSet_map_le ja (Set.mem_insert _ _))

/-- The map from the singular simplicial set of the source of the second of two maps into `Y` to
the simplicial set of singular simplices of `Y` lying in the range of one of the two maps. -/
noncomputable def rangeMapRight :
    TopCat.toSSet.obj B ⟶ (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map jb)
    (range_toSSet_map_le jb (Set.mem_insert_of_mem _ rfl))

/-- The first range map followed by the inclusion of the small simplices is the map induced on
singular simplices. -/
@[reassoc (attr := simp)]
theorem rangeMapLeft_ι :
    rangeMapLeft ja jb ≫ (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι
      = TopCat.toSSet.map ja :=
  rfl

/-- The second range map followed by the inclusion of the small simplices is the map induced on
singular simplices. -/
@[reassoc (attr := simp)]
theorem rangeMapRight_ι :
    rangeMapRight ja jb ≫ (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι
      = TopCat.toSSet.map jb :=
  rfl

/-- Let `ja : A ⟶ Y` and `jb : B ⟶ Y` be embeddings of topological spaces and let `a : P ⟶ A`,
`b : P ⟶ B` exhibit `P` as the intersection of `A` and `B` in `Y`, with the topology induced from
`A`.  Then the singular simplicial sets of `P`, `A`, `B` and the simplicial set of singular
simplices of `Y` lying in the image of `A` or in the image of `B` form a union square. -/
theorem isUnionSquare_of_isEmbedding (w : a ≫ ja = b ≫ jb) (ha : Topology.IsEmbedding a.hom)
    (hja : Topology.IsEmbedding ja.hom) (hjb : Topology.IsEmbedding jb.hom)
    (hP : ∀ x y, ja.hom x = jb.hom y → ∃ p, a.hom p = x ∧ b.hom p = y) :
    IsUnionSquare (TopCat.toSSet.map a) (TopCat.toSSet.map b) (rangeMapLeft ja jb)
      (rangeMapRight ja jb) where
  comm := by
    rw [← cancel_mono (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι, Category.assoc,
      Category.assoc, rangeMapLeft_ι, rangeMapRight_ι, ← Functor.map_comp, ← Functor.map_comp, w]
  injective_iB n := by
    refine injective_toSSet_map_app _ ?_ _
    intro p p' h
    have hw : ∀ q, ja.hom (a.hom q) = jb.hom (b.hom q) := fun q =>
      congrArg (fun f : P ⟶ Y => f.hom q) w
    exact ha.injective (hja.injective ((hw p).trans ((congrArg jb.hom h).trans (hw p').symm)))
  injective_jA n := fun x x' h =>
    injective_toSSet_map_app ja hja.injective _ (congrArg Subtype.val h)
  injective_jB n := fun x x' h =>
    injective_toSSet_map_app jb hjb.injective _ (congrArg Subtype.val h)
  exists_of_eq n x y h := by
    have h' : (TopCat.toSSet.map ja).app _ x = (TopCat.toSSet.map jb).app _ y :=
      congrArg Subtype.val h
    have h'' := congrArg (TopCat.toSSetObjEquiv Y (op ⦋n⦌)) h'
    rw [toSSetObjEquiv_map_app, toSSetObjEquiv_map_app] at h''
    have hz : ∀ z, ja.hom (TopCat.toSSetObjEquiv A (op ⦋n⦌) x z)
        = jb.hom (TopCat.toSSetObjEquiv B (op ⦋n⦌) y z) :=
      fun z => DFunLike.congr_fun h'' z
    choose f hf using fun z => hP _ _ (hz z)
    have hc : Continuous f := by
      rw [ha.isInducing.continuous_iff]
      have : (a.hom : P → A) ∘ f = TopCat.toSSetObjEquiv A (op ⦋n⦌) x := funext fun z => (hf z).1
      rw [this]
      exact (TopCat.toSSetObjEquiv A (op ⦋n⦌) x).continuous
    refine ⟨(TopCat.toSSetObjEquiv P (op ⦋n⦌)).symm ⟨f, hc⟩, ?_, ?_⟩
    · apply (TopCat.toSSetObjEquiv A (op ⦋n⦌)).injective
      rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
      ext z
      exact (hf z).1
    · apply (TopCat.toSSetObjEquiv B (op ⦋n⦌)).injective
      rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
      ext z
      exact (hf z).2
  exists_or n t := by
    obtain ⟨σ, W, hW, hσ⟩ := t
    rcases hW with rfl | hW
    · obtain ⟨τ, hτ⟩ := exists_toSSet_map_app_eq_of_isInducing ja hja.isInducing _ σ hσ
      exact Or.inl ⟨τ, Subtype.ext hτ⟩
    · obtain rfl : W = Set.range jb.hom := hW
      obtain ⟨τ, hτ⟩ := exists_toSSet_map_app_eq_of_isInducing jb hjb.isInducing _ σ hσ
      exact Or.inr ⟨τ, Subtype.ext hτ⟩

end Embedding

section Excision

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {P A B Y : TopCat.{w}} (a : P ⟶ A) (b : P ⟶ B) (ja : A ⟶ Y) (jb : B ⟶ Y)

/-- **Excision, on chains of singular simplicial sets.**  Let `ja : A ⟶ Y` and `jb : B ⟶ Y` be
embeddings of topological spaces such that the interiors of their images cover `Y`, and let
`a : P ⟶ A`, `b : P ⟶ B` exhibit `P` as the intersection of `A` and `B`.  Then the map from the
quotient of the chains of `A` by the chains of `P` to the quotient of the chains of `Y` by the
chains of `B` is a quasi-isomorphism. -/
theorem quasiIso_cokernel_map_chainComplexMap_toSSet (w : a ≫ ja = b ≫ jb)
    (ha : Topology.IsEmbedding a.hom) (hja : Topology.IsEmbedding ja.hom)
    (hjb : Topology.IsEmbedding jb.hom)
    (hP : ∀ x y, ja.hom x = jb.hom y → ∃ p, a.hom p = x ∧ b.hom p = y)
    (hcov : interior (Set.range ja.hom) ∪ interior (Set.range jb.hom) = Set.univ)
    (w' : SSet.chainComplexMap (TopCat.toSSet.map a) R
        ≫ SSet.chainComplexMap (TopCat.toSSet.map ja) R
      = SSet.chainComplexMap (TopCat.toSSet.map b) R
        ≫ SSet.chainComplexMap (TopCat.toSSet.map jb) R) :
    QuasiIso (cokernel.map (SSet.chainComplexMap (TopCat.toSSet.map a) R)
      (SSet.chainComplexMap (TopCat.toSSet.map jb) R)
      (SSet.chainComplexMap (TopCat.toSSet.map b) R)
      (SSet.chainComplexMap (TopCat.toSSet.map ja) R) w') := by
  have hsq := isUnionSquare_of_isEmbedding a b ja jb w ha hja hjb hP
  have h1 := hsq.isIso_cokernel_map R
  have hmono1 : Mono (SSet.chainComplexMap (rangeMapRight ja jb) R) :=
    mono_chainComplexMap R _ hsq.injective_jB
  have hmono2 : Mono (SSet.chainComplexMap (TopCat.toSSet.map jb) R) :=
    mono_chainComplexMap R _ fun n => injective_toSSet_map_app jb hjb.injective _
  have hι : QuasiIso (SSet.chainComplexMap
      (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι R) :=
    (smallSimplicesHomotopyEquiv Y {Set.range ja.hom, Set.range jb.hom}
      (iUnion_interior_pair_eq_univ _ _ hcov) R).quasiIso_hom
  have w2 : SSet.chainComplexMap (rangeMapRight ja jb) R
      ≫ SSet.chainComplexMap (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι R
      = 𝟙 _ ≫ SSet.chainComplexMap (TopCat.toSSet.map jb) R := by
    rw [Category.id_comp, ← Functor.map_comp, rangeMapRight_ι]
  have h2 := quasiIso_cokernel_map _ _ _ _ w2 inferInstance hι
  have hcomp : cokernel.map (SSet.chainComplexMap (TopCat.toSSet.map a) R)
      (SSet.chainComplexMap (TopCat.toSSet.map jb) R)
      (SSet.chainComplexMap (TopCat.toSSet.map b) R)
      (SSet.chainComplexMap (TopCat.toSSet.map ja) R) w'
      = cokernel.map (SSet.chainComplexMap (TopCat.toSSet.map a) R)
          (SSet.chainComplexMap (rangeMapRight ja jb) R)
          (SSet.chainComplexMap (TopCat.toSSet.map b) R)
          (SSet.chainComplexMap (rangeMapLeft ja jb) R) (hsq.isPushout_chainComplexMap R).w
        ≫ cokernel.map _ _ _ _ w2 := by
    refine coequalizer.hom_ext ?_
    rw [cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
      ← Category.assoc, ← Functor.map_comp, rangeMapLeft_ι]
  rw [hcomp]
  infer_instance

/-- **Excision for singular chains.**  Let `ja : A ⟶ Y` and `jb : B ⟶ Y` be embeddings of
topological spaces such that the interiors of their images cover `Y`, and let `a : P ⟶ A`,
`b : P ⟶ B` exhibit `P` as the intersection of `A` and `B`.  Then the map of relative singular
chain complexes `S(A) / S(P) ⟶ S(Y) / S(B)`, with coefficients in any object of an abelian
category with coproducts, is a quasi-isomorphism. -/
theorem quasiIso_cokernel_map_singularChainComplexFunctor (w : a ≫ ja = b ≫ jb)
    (ha : Topology.IsEmbedding a.hom) (hja : Topology.IsEmbedding ja.hom)
    (hjb : Topology.IsEmbedding jb.hom)
    (hP : ∀ x y, ja.hom x = jb.hom y → ∃ p, a.hom p = x ∧ b.hom p = y)
    (hcov : interior (Set.range ja.hom) ∪ interior (Set.range jb.hom) = Set.univ) :
    QuasiIso (cokernel.map (((singularChainComplexFunctor C).obj R).map a)
      (((singularChainComplexFunctor C).obj R).map jb)
      (((singularChainComplexFunctor C).obj R).map b)
      (((singularChainComplexFunctor C).obj R).map ja)
      (by rw [← Functor.map_comp, ← Functor.map_comp, w])) :=
  quasiIso_cokernel_map_chainComplexMap_toSSet R a b ja jb w ha hja hjb hP hcov _

end Excision

end SingularHomology


end

section

/-!
# The reduced end of the Mayer-Vietoris sequence

For two path-connected subsets `U`, `V` of a space `X` whose interiors cover `X`, the map
`H_0(U ∩ V) ⟶ H_0(U) ⊞ H_0(V)` of the Mayer-Vietoris sequence is the augmentation
`H_0(U ∩ V) ⟶ R` followed by a monomorphism.  Hence the sequence `H_1(X) ⟶ H_0(U ∩ V) ⟶ R`, made
of the connecting morphism and the augmentation, is exact
(`SingularHomology.mayerVietoris_exact_singularHomology₀ε`): the first homology of `X` maps onto
the reduced zeroth homology of `U ∩ V`.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace SingularHomology

section MayerVietoris

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {X : Type w} [TopologicalSpace X] (U V : Set X)
  [PathConnectedSpace U] [PathConnectedSpace V]

/-- For path-connected `U` and `V`, the map `H_0(U ∩ V) ⟶ H_0(U) ⊞ H_0(V)` of the
Mayer-Vietoris sequence is the augmentation of `U ∩ V` followed by a monomorphism. -/
theorem lift_map_subspaceInclusion_eq :
    biprod.lift
        (((singularHomologyFunctor C 0).obj R).map
          (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor C 0).obj R).map
          (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
      = (TopCat.of ↥(U ∩ V)).singularHomology₀ε R
        ≫ biprod.lift (inv ((TopCat.of U).singularHomology₀ε R))
          (inv ((TopCat.of V).singularHomology₀ε R)) := by
  ext
  · rw [biprod.lift_fst, Category.assoc, biprod.lift_fst, IsIso.eq_comp_inv]
    exact singularHomologyFunctor_map_singularHomology₀ε _ R
  · rw [biprod.lift_snd, Category.assoc, biprod.lift_snd, IsIso.eq_comp_inv]
    exact singularHomologyFunctor_map_singularHomology₀ε _ R

/-- For path-connected `U` and `V` whose interiors cover the space, the connecting morphism
`H_1(X) ⟶ H_0(U ∩ V)` followed by the augmentation of `U ∩ V` is zero. -/
theorem mayerVietorisδ_comp_singularHomology₀ε (hUV : interior U ∪ interior V = Set.univ) :
    mayerVietorisδ R U V hUV 0 ≫ (TopCat.of ↥(U ∩ V)).singularHomology₀ε R = 0 := by
  have h := mayerVietorisδ_comp_lift R U V hUV 0
  rw [lift_map_subspaceInclusion_eq, ← Category.assoc] at h
  have hm : Mono (biprod.lift (inv ((TopCat.of U).singularHomology₀ε R))
      (inv ((TopCat.of V).singularHomology₀ε R))) :=
    mono_of_mono_fac (biprod.lift_fst _ _)
  rw [← cancel_mono (biprod.lift (inv ((TopCat.of U).singularHomology₀ε R))
    (inv ((TopCat.of V).singularHomology₀ε R))), h, zero_comp]

/-- For path-connected `U` and `V` whose interiors cover the space, the sequence
`H_1(X) ⟶ H_0(U ∩ V) ⟶ R` formed by the connecting morphism and the augmentation is exact. -/
theorem mayerVietoris_exact_singularHomology₀ε (hUV : interior U ∪ interior V = Set.univ) :
    (ShortComplex.mk _ _ (mayerVietorisδ_comp_singularHomology₀ε R U V hUV)).Exact := by
  have hm : Mono (biprod.lift (inv ((TopCat.of U).singularHomology₀ε R))
      (inv ((TopCat.of V).singularHomology₀ε R))) :=
    mono_of_mono_fac (biprod.lift_fst _ _)
  let φ : ShortComplex.mk _ _ (mayerVietorisδ_comp_singularHomology₀ε R U V hUV)
      ⟶ ShortComplex.mk _ _ (mayerVietorisδ_comp_lift R U V hUV 0) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := biprod.lift (inv ((TopCat.of U).singularHomology₀ε R))
        (inv ((TopCat.of V).singularHomology₀ε R))
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (lift_map_subspaceInclusion_eq R U V) }
  have h1 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h2 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h3 : Mono φ.τ₃ := hm
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (mayerVietoris_exact₁ R U V hUV 0)

end MayerVietoris

end SingularHomology


end


end


end
