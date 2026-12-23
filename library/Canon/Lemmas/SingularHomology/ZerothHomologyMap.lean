/-
Naturality of the description of zeroth singular homology by path components.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# The map induced on zeroth singular homology, in terms of path components

The linear equivalence `AlgebraicTopology.singularHomologyZeroLinearEquiv A X` identifies the
zeroth singular homology of a space `X` with coefficients in a module `A` with the finitely
supported `A`-valued functions on the set of path components of `X`.  This file describes the
map induced by a continuous map in these terms.

* `TopCat.liftCycles_ιChainComplex_homologyπ_singularHomology₀Iso_hom`,
  `AlgebraicTopology.singularHomologyZeroLinearEquiv_liftCycles`: the class of a point
  corresponds to the functions supported at its path component.
* `AlgebraicTopology.singularHomologyZeroLinearEquiv_symm_single_map`: a continuous map `f`
  sends the class of a point `x`, with any coefficient, to the class of `f x`.
* `AlgebraicTopology.mapDomain_singularHomologyZeroLinearEquiv_map`: the same statement for
  arbitrary classes, after any labelling of the path components compatible with `f`.
-/

universe w v u t

open CategoryTheory Limits Simplicial

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- Under the identification of the zeroth singular homology of a space with a coproduct of
copies of the coefficient object indexed by the path components, the class of a point
corresponds to the summand of its path component. -/
@[reassoc]
theorem liftCycles_ιChainComplex_homologyπ_singularHomology₀Iso_hom (X : TopCat.{w}) (R : C)
    (x : (toSSet.obj X) _⦋0⦌) :
    ((toSSet.obj X).chainComplex R).liftCycles ((toSSet.obj X).ιChainComplex x) 0
          (by simp) (by simp) ≫
        ((toSSet.obj X).chainComplex R).homologyπ 0 ≫ (X.singularHomology₀Iso R).hom =
      Sigma.ι (fun _ : ZerothHomotopy X => R) (ZerothHomotopy.mk (toSSetObj₀Equiv x)) := by
  dsimp only [singularHomology₀Iso, Iso.trans_hom, Functor.mapIso_hom]
  erw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc]
  simp [sigmaConst]

end TopCat

namespace AlgebraicTopology

variable {R : Type v} [Ring R]

/-- Under the identification of the zeroth singular homology of a space with the finitely
supported functions on its path components, the class of a point with coefficient `a`
corresponds to the function with value `a` at the path component of the point, and zero
elsewhere. -/
theorem singularHomologyZeroLinearEquiv_liftCycles (A : ModuleCat.{max w t} R) (X : Type w)
    [TopologicalSpace X] (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) (a : A) :
    singularHomologyZeroLinearEquiv A X
        ((((TopCat.toSSet.obj (TopCat.of X)).chainComplex A).liftCycles
            ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x) 0 (by simp) (by simp) ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex A).homologyπ 0).hom a) =
      Finsupp.single (ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv x)) a := by
  have h := congrArg (fun φ => φ.hom a)
    (TopCat.liftCycles_ιChainComplex_homologyπ_singularHomology₀Iso_hom (TopCat.of X) A x)
  exact (congrArg (sigmaConstLinearEquivFinsupp (ZerothHomotopy X) A) h).trans
    (sigmaConstLinearEquivFinsupp_ι _ A _ a)

/-- A continuous map `f` sends the class of a point `x` in zeroth singular homology to the
class of `f x`. -/
theorem singularHomologyZeroLinearEquiv_symm_single_map (A : ModuleCat.{max w t} R)
    {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X, X')) (x : X) (a : A) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).map (TopCat.ofHom f)).hom
        ((singularHomologyZeroLinearEquiv A X).symm (Finsupp.single (ZerothHomotopy.mk x) a)) =
      (singularHomologyZeroLinearEquiv A X').symm
        (Finsupp.single (ZerothHomotopy.mk (f x)) a) := by
  have hX := singularHomologyZeroLinearEquiv_liftCycles A X (TopCat.toSSetObj₀Equiv.symm x) a
  have hX' := singularHomologyZeroLinearEquiv_liftCycles A X'
    ((TopCat.toSSet.map (TopCat.ofHom f)).app _ (TopCat.toSSetObj₀Equiv.symm x)) a
  rw [Equiv.apply_symm_apply] at hX
  have hf : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (TopCat.ofHom f)).app _
      (TopCat.toSSetObj₀Equiv.symm x)) = f x := rfl
  rw [hf] at hX'
  refine (congrArg _ ((LinearEquiv.symm_apply_eq _).mpr hX.symm)).trans
    (Eq.trans ?_ ((LinearEquiv.symm_apply_eq _).mpr hX'.symm).symm)
  -- the induced map on the classes of vertices of the singular simplicial set
  have hmap : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex A).liftCycles
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)) 0
        (by simp) (by simp) ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex A).homologyπ 0 ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) A 0 =
      ((TopCat.toSSet.obj (TopCat.of X')).chainComplex A).liftCycles
        ((TopCat.toSSet.obj (TopCat.of X')).ιChainComplex
          ((TopCat.toSSet.map (TopCat.ofHom f)).app _ (TopCat.toSSetObj₀Equiv.symm x))) 0
        (by simp) (by simp) ≫
        ((TopCat.toSSet.obj (TopCat.of X')).chainComplex A).homologyπ 0 := by
    dsimp only [SSet.homologyMap]
    rw [HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
    simp only [SSet.ι_chainComplexMap_f]
  exact congrArg (fun φ => φ.hom a) hmap

/-- Naturality of the description of zeroth singular homology by path components, for any
relabelling of the path components: if `φ` and `ψ` are maps from the path components of `X'`
and of `X` to a type `S` such that `φ [f x] = ψ [x]` for all points `x` of `X`, then the
coordinates of `H_0(f) z`, pushed forward along `φ`, are those of `z`, pushed forward along
`ψ`. -/
theorem mapDomain_singularHomologyZeroLinearEquiv_map (A : ModuleCat.{max w t} R)
    {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X, X')) {S : Type*}
    (φ : ZerothHomotopy X' → S) (ψ : ZerothHomotopy X → S)
    (h : ∀ x, φ (ZerothHomotopy.mk (f x)) = ψ (ZerothHomotopy.mk x))
    (z : ((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of X)) :
    Finsupp.mapDomain φ (singularHomologyZeroLinearEquiv A X'
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).map
          (TopCat.ofHom f)).hom z)) =
      Finsupp.mapDomain ψ (singularHomologyZeroLinearEquiv A X z) := by
  obtain ⟨v, rfl⟩ := (singularHomologyZeroLinearEquiv A X).symm.surjective z
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, Finsupp.mapDomain_add, h₁, h₂]
  | single c a =>
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    rw [singularHomologyZeroLinearEquiv_symm_single_map, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single, h]

end AlgebraicTopology
