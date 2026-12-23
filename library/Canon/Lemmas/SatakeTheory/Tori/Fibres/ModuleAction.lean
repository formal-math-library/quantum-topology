import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.SatakeTheory.GivenTransport.OutputEdges
import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceFamilies
import Canon.Lemmas.SatakeTheory.GivenTransport.TensorTransformation
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuplesDescent
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition

/-!
# The action on the module with labels on the spectral side

Quasi-coherent sheaves on local systems with a tuple of points are the fibre of the spectral family
over the module with as many labels.  An operation that acts on the module takes colours and a
module to the tensor product of the pullbacks of their values, along the maps from the local systems
with tuples to the spaces of these values.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `SatakeTheory.exists_moduleSections`: sheaves as sections over the module with labels.
* `SatakeTheory.carries_fromTupleSheaves`, `SatakeTheory.carries_fromTupleSheaves_of_tensor`: the action
  is the tensor product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration
open LanglandsTheory.Sections (toParts)
open LanglandsSpectral (vertexSections toFibre toFamily sectionsOn sectionsPullback)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (n : ℕ)

/-- **Sheaves on local systems with a tuple as sections over the module with labels.** -/
theorem exists_moduleSections :
    ∃ R : (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        vertexSections (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
          (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} n)),
      R ≫ toFibre _ _ _ _ = fromTupleSheaves X W n ∧
      R ≫ valueAt _ _ _ (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} n))
          (labelRoot.{u} n) = positionSections (ω := dgOperations X W) (β := dgAlgebrasOf X W)
            (σ₀ := ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} n))
            (r := labelRoot.{u} n) (moduleFamilyProj k) (labelPointsToDgPoints X W n)
            (labelPointsToDgPoints_algebra X W n) := by
  refine exists_vertexSections_of_one (eq_labelRoot.{u} n) (dgOperations X W) (dgAlgebrasOf X W)
    (moduleFamilyProj k) _ (labelPointsToDgPoints X W n) (labelPointsToDgPoints_algebra X W n)
    _ ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ labelPointsToDgPoints X W n) ?_)).trans
    (Category.id_comp _)
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (toParts _ _ _ ≫ ·)
    (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))

variable {X W n} {Y : HeckeActionOperad.{u + 1}} {f : Y ⟶ HeckeActionOperad.moduleObject n}
  {K : SSet.{u + 1}} {a : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1})}
  {a' : K ⟶ (vertexSections (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  (ha : a ≫ (fibre _ _).ι = a' ≫ toFamily _ _ _ _) {r : ℕ}
  {i₀ : Fin r → Fin (HeckeActionOperad.toFinPtd.obj Y).card} (hi₀ : StrictMono i₀)
  (hi : ∀ i, positionMap HeckeActionOperad.toFinPtd f i = some (labelRoot.{u} n) ↔
    i ∈ Set.range i₀) (v : ∀ j, PositionValue a' (i₀ j))
  {g : ∀ j, (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    (v j).space}
  (hg : ∀ j, g j ≫ (v j).base =
    Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))))
  (hgv : ∀ j, IsTransportedMap (dgAlgebrasOf X W) (toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) (v j).base
    (operationSystems X W f ≫ g j) (v j).map)
  {N : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1})}
  {x : K ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra
    (localSystemsWithTuples X W (ULift.{u} (Fin n))))}
  {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra
    (localSystemsWithTuples X W (ULift.{u} (Fin n)))))}
  {t : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra
    (localSystemsWithTuples X W (ULift.{u} (Fin n))))}

include hi₀ hi ha hgv

/-- **The action on the module**: the universal sheaf with a transformation from the pullbacks of
the values at the inputs. -/
theorem carries_fromTupleSheaves
    (h : IsUniversalTransformation (fun j => ((v j).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (g j) (hg j)) (N ≫ (underlying _).ι) (𝟙 _)
      (Category.id_comp _) x pr t) :
    Carries (spectralFamily.proj X W) f a (N ≫ fromTupleSheaves X W n) := by
  obtain ⟨R, hR, hRv⟩ := exists_moduleSections X W n
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hd := descends_operationSystems (X := X) (W := W) f
    (isCoCartesianFibration_moduleFamilyProj k).1 (lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt 1)))
  rw [comp_lift, Category.comp_id, SSet.comp_const] at hd
  obtain ⟨F, hF, hF₀, hF₁, hu⟩ := exists_family_of_spaces (ω := dgOperations X W)
    (β := dgAlgebrasOf X W) (leftFibrations_dgPointsOver X W) (c := labelRoot.{u} n)
    (fun i => eq_labelRoot.{u} n i) (card_leaves_startPart hi₀ hi) hi₀
    (fun j => toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) v (b' := N ≫ R)
    { space := _
      base := Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n)))
      map := labelPointsToDgPoints X W n
      map_base := labelPointsToDgPoints_algebra X W n
      sections := N
      valueAt_eq := (Category.assoc _ _ _).trans (congrArg (N ≫ ·) hRv) }
    (LanglandsTheory.SpectralFibre.descends_of_hasLiftingProperty
      (isCoCartesianFibration_moduleFamilyProj k).1 _ _
      (hasLiftingProperty_labelPointsToDgPoints X W n))
    (J := operationSystems X W f) (operationSystems_algebra f) hd hg hgv (g' := 𝟙 _)
    (Category.id_comp _) (by rw [Category.comp_id]; exact isTransportedMap_operationSystems f) h
  refine ⟨F, ⟨hF, fun l => isCoCartesianEdge_of_isUniversalEdge
    (isCoCartesianFamily_moduleFamilyProj k) (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_localSystemPoints X W) (hu l)⟩, hF₀.trans ha.symm, hF₁.trans ?_⟩
  rw [← hR]
  exact (Category.assoc _ _ _).trans ((congrArg (N ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (R ≫ ·) (Subcomplex.lift_ι _ _)))).symm.trans (Category.assoc _ _ _).symm)

/-- **The action on the module is the tensor product** of the pullbacks of the values at the
inputs. -/
theorem carries_fromTupleSheaves_of_tensor
    {V : Fin r → (K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
      SSet.{u + 1}))}
    (hV : ∀ j, V j ≫ (underlying _).ι = ((v j).sections ≫ (underlying _).ι) ≫
      sectionsPullback (moduleFamilyProj k) (g j) (hg j))
    (h : IsPointwiseTensorOf (coCartesianSectionsProj (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))) ▷
        NFin.{u + 1})) V x pr N t) :
    Carries (spectralFamily.proj X W) f a (N ≫ fromTupleSheaves X W n) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hu := isUniversalTransformation_of_isPointwiseTensorOf
    (isCoCartesianFibration_moduleFamilyProj k) h
  exact carries_fromTupleSheaves ha hi₀ hi v hg hgv (funext hV ▸ hu)

end SatakeTheory

end
