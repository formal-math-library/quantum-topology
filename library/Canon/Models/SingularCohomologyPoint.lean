import Canon.Models.SingularCohomologySequence
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Singular cohomology of a point

The normalized singular chain complex of a one-point space is homotopy equivalent to the ring
placed in degree zero. Passing to duals computes its cohomology, which is the coefficient module
in degree zero and vanishes in all other degrees. This is the dimension axiom.

## Main results

* `SingularCohomology.subsingleton_coeff`: a point has no cohomology in nonzero degrees.
* `SingularCohomology.coeffEquiv`: the degree zero cohomology of a point is the coefficient module.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open Simplicial Opposite TopPair SingularExcision

namespace SingularCohomology

variable (k : Type u) [CommRing k]
variable (V : ModuleCat.{u} k)

section Dual

variable {C D : ChainComplex (ModuleCat.{u} k) ℕ}

/-- Dualising two homotopic chain maps yields the same map on cohomology. -/
theorem homologyMap_homFunctor_eq
    {a b : C ⟶ D} (H : Homotopy a b) (i : ℕ) :
    HomologicalComplex.homologyMap
        ((homFunctor k V).map a.op) i =
      HomologicalComplex.homologyMap
        ((homFunctor k V).map b.op) i := by
  refine Homotopy.homologyMap_eq ?_ i
  exact Functor.mapHomotopy _ H.op

/-- A homotopy equivalence of chain complexes induces, after dualising, an isomorphism on
cohomology in each degree. -/
def homologyIsoOfHomotopyEquiv
    (w : HomotopyEquiv C D) (i : ℕ) :
    ((homFunctor k V).obj (op D)).homology i ≅
      ((homFunctor k V).obj (op C)).homology i where
  hom :=
    HomologicalComplex.homologyMap ((homFunctor k V).map w.hom.op) i
  inv :=
    HomologicalComplex.homologyMap ((homFunctor k V).map w.inv.op) i
  hom_inv_id := by
    have hw := homologyMap_homFunctor_eq k V w.homotopyInvHomId i
    rw [CategoryTheory.op_comp, CategoryTheory.op_id, CategoryTheory.Functor.map_comp,
      HomologicalComplex.homologyMap_comp, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id] at hw
    exact hw
  inv_hom_id := by
    have hw := homologyMap_homFunctor_eq k V w.homotopyHomInvId i
    rw [CategoryTheory.op_comp, CategoryTheory.op_id, CategoryTheory.Functor.map_comp,
      HomologicalComplex.homologyMap_comp, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id] at hw
    exact hw

/-- The zeroth cohomology of a cochain complex whose first module is zero is its zeroth module:
all zeroth cochains are cocycles, and only zero is a coboundary. -/
def homologyZeroIso
    (E : HomologicalComplex (ModuleCat.{u} k) (ComplexShape.down ℕ).symm)
    (hE : IsZero (E.X 1)) :
    E.homology 0 ≅ E.X 0 :=
  have hd : E.d _ 0 = 0 := E.shape _ 0 fun r => Nat.succ_ne_zero _ r
  have hnext : (ComplexShape.down ℕ).symm.next 0 = 1 :=
    ComplexShape.next_eq' (ComplexShape.down ℕ).symm (i := 0) (j := 1) rfl
  have : IsIso (E.homologyπ 0) := E.isIso_homologyπ _ 0 rfl hd
  have : IsIso (E.iCycles 0) := E.isIso_iCycles 0 1 hnext (hE.eq_of_tgt _ _)
  Iso.trans (asIso (E.homologyπ 0)).symm (asIso (E.iCycles 0))

/-- The dual of a complex supported in degree zero is zero in every positive degree. -/
theorem isZero_homFunctor_single₀_X
    (P : ModuleCat.{u} k) (i : ℕ) :
    IsZero (((homFunctor k V).obj
      (op ((ChainComplex.single₀ (ModuleCat.{u} k)).obj P))).X (i + 1)) := by
  have hP : IsZero (((ChainComplex.single₀ (ModuleCat.{u} k)).obj P).X (i + 1)) :=
    HomologicalComplex.isZero_single_obj_X
      _ 0 P _ (Nat.succ_ne_zero i)
  exact ((linearYoneda k (ModuleCat.{u} k)).obj V).map_isZero hP.op

end Dual

/-- The one-point topological space. -/
abbrev pt : TopCat.{u} :=
  TopCat.of PUnit.{u + 1}

/-- The free module on the single point of `pt`, which is its module of zeroth chains. -/
abbrev ptChains : ModuleCat.{u} k :=
  ∐ fun (_ : pt.{u}) ↦ ModuleCat.of k k

/-- A homotopy equivalence from the chains of a point to the free module on that point, placed in
degree zero. It exists because a totally disconnected space has a chain complex whose
differentials are alternately zero and the identity. -/
def ptHomotopyEquiv :
    HomotopyEquiv
      ((chainFunctor k).obj (incl.obj pt))
      ((ChainComplex.single₀ (ModuleCat.{u} k)).obj (ptChains k)) :=
  let altern := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{u} k)
    (ModuleCat.of k k) pt
  (HomotopyEquiv.ofIso ((absIso k pt).symm ≪≫ altern)).trans <|
    ChainComplex.alternatingConstHomotopyEquiv (ptChains k)

/-- Off degree zero, a point has trivial cohomology. -/
theorem subsingleton_coeff
    (q : ℤ) (hq : q ≠ 0) :
    Subsingleton
      ((incl.op ⋙ cohomology k V q).obj (op pt)) := by
  rcases q with (_ | j) | j
  · exact (hq rfl).elim
  · -- Compare with the dual of the complex concentrated in degree zero.
    have hvan := ShortComplex.isZero_homology_of_isZero_X₂ (HomologicalComplex.sc
      ((homFunctor k V).obj (op ((ChainComplex.single₀ _).obj (ptChains k)))) (j + 1))
      (isZero_homFunctor_single₀_X k V (ptChains k) j)
    exact ModuleCat.subsingleton_of_isZero <| hvan.of_iso
      (homologyIsoOfHomotopyEquiv k V (ptHomotopyEquiv k) (j + 1)).symm
  · -- Cohomology in negative degrees is trivial by definition.
    exact inferInstanceAs (Subsingleton PUnit)

/-- Evaluation at the point identifies maps out of the free module on one point with elements of
the target. -/
def homPtChainsEquiv :
    (ptChains k ⟶ V) ≃+ V where
  toFun f := (Sigma.ι (fun _ : pt.{u} => ModuleCat.of k k) PUnit.unit ≫ f).hom 1
  invFun v := Sigma.desc fun _ => ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
  left_inv f := by
    refine Sigma.hom_ext _ _ fun _ => ?_
    rw [Sigma.ι_desc]
    ext
    simp
  right_inv v := by
    simp only [ModuleCat.hom_ofHom, Sigma.ι_desc]
    exact LinearMap.toSpanSingleton_apply_one k V v
  map_add' f g := by
    simp only [Preadditive.comp_add]
    rfl

/-- In degree zero, the cohomology of a point is identified with the coefficients. -/
def coeffEquiv :
    (incl.op ⋙ cohomology k V 0).obj (op pt) ≃+ V :=
  let toCoeff :=
    (homologyIsoOfHomotopyEquiv k V (ptHomotopyEquiv k) 0).symm ≪≫ homologyZeroIso k _
      (isZero_homFunctor_single₀_X k V (ptChains k) 0)
  toCoeff.toLinearEquiv.toAddEquiv.trans (homPtChainsEquiv k V)

end SingularCohomology
