import Canon.Models.SingularCohomologyAdditive
import Canon.Models.SingularCohomologyHomotopy
import Canon.Models.SingularCohomologyPoint
import Canon.Models.WeakEquivalence.CubeHelp
import Canon.Models.WeakEquivalence.Lifting
import Canon.Models.WeakEquivalence.SimplexHelp
import Canon.Models.WeakEquivalence.TrivialFibration

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open Simplicial Opposite TopPair SingularExcision

namespace WeakEquivalence

variable (R : Type u) [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The inclusion `X → E_f`. -/
abbrev pathIncl : X ⟶ pathSpace f := TopCat.ofHom (PathSpace.incl f.hom)

/-- The retraction `E_f → X`. -/
abbrev pathRetr : pathSpace f ⟶ X := TopCat.ofHom (PathSpace.retr f.hom)

/-- `X → E_f` is a homotopy equivalence on singular chains. -/
def pathInclHomotopyEquiv : HomotopyEquiv ((TopCat.singularChainComplex R).obj X)
    ((TopCat.singularChainComplex R).obj (pathSpace f)) where
  hom := (TopCat.singularChainComplex R).map (pathIncl f)
  inv := (TopCat.singularChainComplex R).map (pathRetr f)
  homotopyHomInvId := Homotopy.ofEq (by
    rw [← Functor.map_comp, show pathIncl f ≫ pathRetr f = 𝟙 X from rfl,
      CategoryTheory.Functor.map_id])
  homotopyInvHomId := (Homotopy.ofEq ((TopCat.singularChainComplex R).map_comp _ _).symm).trans
    ((TopCat.Homotopy.singularChainComplexFunctorObjMap
      (f := pathRetr f ≫ pathIncl f) (g := 𝟙 (pathSpace f)) (PathSpace.shrink f.hom)
      (ModuleCat.of R R)).trans (Homotopy.ofEq ((TopCat.singularChainComplex R).map_id _)))

/-- A weak homotopy equivalence is a homotopy equivalence on singular chains. -/
theorem exists_homotopyEquiv_chains (hf : f.hom.IsWeakHomotopyEquiv) :
    ∃ e : HomotopyEquiv ((TopCat.singularChainComplex R).obj X)
      ((TopCat.singularChainComplex R).obj Y), e.hom = (TopCat.singularChainComplex R).map f := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_chainComplex (TopCat.toSSet.map (pathProj f))
    (ModuleCat.of R R) (hasLiftingProperty_boundary f (helpHomotopy_simplex hf))
  refine ⟨(pathInclHomotopyEquiv R f).trans e, ?_⟩
  change (TopCat.singularChainComplex R).map (pathIncl f) ≫ e.hom = _
  rw [he]
  exact ((TopCat.singularChainComplex R).map_comp (pathIncl f) (pathProj f)).symm

end WeakEquivalence

namespace SingularCohomology

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- A weak homotopy equivalence `f : X → Y` induces `Hⁿ(Y) ≅ Hⁿ(X)` (both are trivial for
`n < 0`). -/
theorem weakEquiv (n : ℤ) {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : f.hom.IsWeakHomotopyEquiv) :
    IsIso ((cohomology R M n).map (incl.map f).op) := by
  cases n with
  | ofNat k =>
    obtain ⟨e, he⟩ := WeakEquivalence.exists_homotopyEquiv_chains R f hf
    let e' : HomotopyEquiv ((chainFunctor R).obj (incl.obj X))
        ((chainFunctor R).obj (incl.obj Y)) :=
      ((HomotopyEquiv.ofIso (absIso R X).symm).trans e).trans (HomotopyEquiv.ofIso (absIso R Y))
    have he' : e'.hom = (chainFunctor R).map (incl.map f) := by
      change ((absIso R X).inv ≫ e.hom) ≫ (absIso R Y).hom = _
      rw [he, Category.assoc, ← absIso_hom_naturality, Iso.inv_hom_id_assoc]
    have hiso : IsIso (HomologicalComplex.homologyMap ((homFunctor R M).map e'.hom.op) k) :=
      inferInstanceAs (IsIso (homologyIsoOfHomotopyEquiv R M e' k).hom)
    rw [he'] at hiso
    have hforget : IsIso ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
      (HomologicalComplex.homologyMap
        ((homFunctor R M).map ((chainFunctor R).map (incl.map f)).op) k)) := inferInstance
    exact hforget
  | negSucc k =>
    have htriv : IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})) := inferInstance
    exact htriv

end SingularCohomology
