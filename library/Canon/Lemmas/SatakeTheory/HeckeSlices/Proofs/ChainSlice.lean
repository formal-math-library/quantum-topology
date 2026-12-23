import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.ModificationSlice

/-!
# Chains with a given last bundle as modifications

The chains with roots by which one colour acts, whose last bundle with its root and whose points of
the curve are given, are modifications of this bundle at the points.

## Main definitions

* `SatakeTheory.HeckeSlices.tupleAt`: a bundle with a root and a tuple of points of the curve.
* `SatakeTheory.HeckeSlices.chainSlice`: the modification of a chain with given last bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.HeckeSlices

open SatakeTheory.Tori SatakeTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (b₀ : (squareRootGerbe L).obj)

/-- The bundle of a bundle with a root. -/
abbrev bundleAt : BunPoint X (hopfGroup k H) := (squareRootGerbeProj L).obj b₀

variable {ρ : ModuleOperation.{u + 1}} (x : ULift.{u} (Fin ρ.tgt.size) →
  ((algSpec (CommRingCat.of k)).obj (op (bundleAt b₀).algebra) ⟶ X))

/-- A bundle with a root and a tuple of points of the curve. -/
def tupleAt : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj where
  fst := b₀
  snd := ⟨(bundleAt b₀).algebra, x⟩
  iso := Iso.refl _
  isHomLift := IsHomLift.id rfl

variable {b₀ x} in
/-- The map of the tuple is over that of the bundle. -/
theorem snd_val_eq {a : (rootedCurveFibre L ρ).obj} {D : GlobalCut ρ}
    (m : tupleAt b₀ x ⟶ (cutTuple L D).obj a) :
    (ClassicalPrestack.FiberProductPoint.Hom.snd m).1 =
      ((squareRootGerbeProj L).map (ClassicalPrestack.FiberProductPoint.Hom.fst m)).map :=
  ((Category.id_comp _).symm.trans (ClassicalPrestack.FiberProductPoint.Hom.w m).symm).trans
    (Category.comp_id _)

variable [IsAlgClosed k] {ι : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size} (h : IsStep l)

variable (L) in
/-- The modification of a chain with roots by which one colour acts. -/
abbrev chainStep : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (heckeStack X (hopfGroup k H) ι).toBasedCategory :=
  (forgetCurveRoots L ρ).comp (stepFunctor X H h)

/-- The modified bundle of a chain is its last one. -/
theorem heckeModified_map_chainStep {a a' : (rootedCurveFibre L ρ).obj} (φ : a ⟶ a') :
    (heckeModified X (hopfGroup k H) ι).map ((chainStep L h).map φ) =
      (squareRootGerbeProj L).map ((rootFunctor L (finish ρ)).map φ) :=
  (rootHom_point φ (finish ρ)).symm

/-- **The chains with given last bundle by which one colour acts**, as modifications of this
bundle. -/
def chainSlice : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b₀ x)).toBasedCategory ⥤ᵇ
    (targetSlice (bundleAt b₀) fun i => x ⟨l i⟩).toBasedCategory where
  obj z := ⟨(chainStep L h).obj z.1,
    ⟨(squareRootGerbeProj L).map (ClassicalPrestack.FiberProductPoint.Hom.fst z.2), by
      have h := (ClassicalPrestack.FiberProductPoint.Hom.snd z.2).2
      rw [snd_val_eq] at h
      exact funext fun i => (congrFun h ⟨l i⟩).symm⟩⟩
  map {z z'} φ := CategoryOfElements.homMk _ _ ((chainStep L h).map φ.1) (by
      refine Subtype.ext ?_
      have h := congrArg (fun m => (squareRootGerbeProj L).map
        (ClassicalPrestack.FiberProductPoint.Hom.fst m)) φ.2
      refine Eq.trans ?_ h
      refine Eq.trans ?_ ((squareRootGerbeProj L).map_comp
        (ClassicalPrestack.FiberProductPoint.Hom.fst z.2)
        ((rootFunctor L (finish ρ)).map φ.1)).symm
      exact congrArg ((squareRootGerbeProj L).map
        (ClassicalPrestack.FiberProductPoint.Hom.fst z.2) ≫ ·)
          (heckeModified_map_chainStep _ φ.1))
  map_id z := CategoryOfElements.ext _ _ _ ((chainStep L h).map_id z.1)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ ((chainStep L h).map_comp φ.1 ψ.1)
  w := rfl

end SatakeTheory.HeckeSlices

end
