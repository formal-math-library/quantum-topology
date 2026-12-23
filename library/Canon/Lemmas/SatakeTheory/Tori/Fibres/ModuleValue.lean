import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ForgettingOperator
import Canon.Lemmas.SatakeTheory.Tori.Fibres.FamilyPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModulePart

/-!
# Sheaves at the module among colours

Forgetting the colours of an object of the spectral family keeps its sheaf at the module, on local
systems with a tuple of points, and pulls it back along the map of labels.

## Main results

* `SatakeTheory.carries_forgetting`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry LanglandsTheory.ModuleLabels
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)
open LanglandsSpectral (vertexSections toFamily sectionsOn)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}}

variable {Y : HeckeActionOperad.{u + 1}} {t : ℕ} {f : Y ⟶ HeckeActionOperad.moduleObject t}
  {a : K ⟶ (vertexSections (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  {M : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin Y.size))) : SSet.{u + 1})}
  (hM : a ≫ valueAt _ _ _ _ (ModuleOperation.modulePosition Y) =
    M ≫ positionSections (moduleFamilyProj k) (moduleSystems Y X W) (moduleSystems_algebra Y X W))

/-- Sheaves on local systems with a tuple as the value at the module. -/
abbrev moduleValue : PositionValue a (ModuleOperation.modulePosition Y) where
  space := _
  base := Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin Y.size)))
  map := moduleSystems Y X W
  map_base := moduleSystems_algebra Y X W
  sections := M
  valueAt_eq := hM

variable {g : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1})}
  (hg : g ≫ (fibre _ _).ι = a ≫ toFamily _ _ _ _)
  {N : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin t))) : SSet.{u + 1})}

include hM hg in
/-- **Forgetting the colours** keeps the sheaf at the module, pulled back along the map of
labels. -/
theorem carries_forgetting (hY : Y.scalars.card = 0) (hf : ∀ a, f.act a = none)
    (e : AreNaturallyEquivalent
      (M ≫ Prestack.underlyingPullback (tupleChange X W (moduleLabelMap f))) N) :
    Carries (spectralFamily.proj X W) f g (N ≫ fromTupleSheaves X W t) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  obtain ⟨x, pr, u, hu⟩ :=
    exists_isUniversalTransformation (isCoCartesianFibration_moduleFamilyProj k) e
  have hi : ∀ i : Fin (toFinPtd.obj Y).card, positionMap toFinPtd f i = some (labelRoot.{u} t) ↔
      i ∈ Set.range fun _ : Fin 1 => ModuleOperation.modulePosition Y := fun i =>
    (LanglandsTheory.positionsMap_forgetting_iff f hY hf i _).trans
      ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  refine carries_fromTupleSheaves (r := 1) hg (i₀ := fun _ => ModuleOperation.modulePosition Y)
    (Subsingleton.strictMono _) hi (fun _ => moduleValue hM)
    (g := fun _ => Prestack.dgPointsMap (tupleChange X W (moduleLabelMap f)))
    (fun _ => Prestack.dgPointsMap_algebra _) (fun _ => isTransportedMap_moduleSystems f _)
    (x := x) (pr := pr) (t := u) ?_
  exact (congrArg (fun V => IsUniversalTransformation (fun _ => V) _ _ _ x pr u)
    (comp_underlyingPullback_ι _ M)).mp hu

end SatakeTheory

end
