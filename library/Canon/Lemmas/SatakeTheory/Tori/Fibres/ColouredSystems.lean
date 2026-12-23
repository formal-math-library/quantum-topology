import Canon.Lemmas.LanglandsTheory.Family.KeptSections
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ForgettingOperator
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.KeptAndOne
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModulePart
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SpreadColour
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition

/-!
# Sheaves at a Hecke colour beside a module

Quasi-coherent sheaves on the formal neighbourhoods of tuples of points and on local systems with a
tuple of points are the values of an object of the spectral family over a Hecke colour beside the
module with labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.colourSystems`: the spectral points at the colour.
* `SatakeTheory.exists_colouredSystems`: the object with given values.
* `SatakeTheory.comp_coloursAt_eq_fromSpreadSheaves`: its colours.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples AlgebraicGeometry
  LanglandsTheory.ModuleLabels LanglandsStatement.HeckeActionOperad
open LanglandsTheory (keptPosition)
open LanglandsTheory.Sections (positionPoints positionBase toParts)
open LanglandsTheory.SpectralFibration (SeesGraphs dgOperations dgAlgebrasOf)
open LanglandsSpectral (vertexSections toFibre toFamily keepSections)

noncomputable section

namespace SatakeTheory

section Restriction

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {B E W W' C : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w}) {σ : ComposableArrows O 0}
  {σ' : ComposableArrows O' 0} {r : Fin (π.obj (σ.obj 0)).card} {r' : Fin (π'.obj (σ'.obj 0)).card}
  {a : C ⟶ B} (j : positionPoints ω σ r ⟶ C) (hj : j ≫ a = pullback.snd _ _ ≫ β)
  (c : positionPoints ω' σ' r' ⟶ positionPoints ω σ r)
  (hc : c ≫ positionBase ω β σ r = positionBase ω' β' σ' r') {j' : positionPoints ω' σ' r' ⟶ C}
  (hj' : j' ≫ a = pullback.snd _ _ ≫ β')

/-- Sections given along a space, restricted to other points. -/
theorem positionSections_restriction (h : c ≫ j = j') :
    positionSections p j hj ≫ MarkedPair.restriction p c hc = positionSections p j' hj' := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  rw [whiskerLeft_comp_restriction, positionSections_family, positionSections_family,
    ← comp_whiskerRight_assoc, h]

end Restriction

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}}

section Positions

variable (n s : ℕ)

/-- A Hecke colour beside the module with labels. -/
abbrev besideColour : HeckeActionOperad.{u + 1} :=
  ModuleFibre.withModule (wholeObj.{u} n) s

/-- The position of the colour. -/
abbrev colourPosition : Fin (toFinPtd.obj (besideColour.{u} n s)).card :=
  keptPosition algebraEmbedding (ComposableArrows.mk₀ (besideColour.{u} n s)) (0 : Fin 1)

/-- The colour is before the module. -/
theorem colourPosition_lt :
    colourPosition.{u} n s < ModuleOperation.modulePosition (besideColour.{u} n s) :=
  Nat.zero_lt_one

/-- There are no other positions. -/
theorem eq_colourPosition_or (i : Fin (toFinPtd.obj (besideColour.{u} n s)).card) :
    i = colourPosition.{u} n s ∨ i = ModuleOperation.modulePosition (besideColour.{u} n s) := by
  obtain ⟨a, h⟩ | h := LanglandsTheory.eq_colour_or_modulePosition (Y := besideColour.{u} n s) rfl i
  · exact Or.inl (h.trans (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) a 0)))
  · exact Or.inr h

/-- The labels of the colour form one cluster. -/
theorem sameCluster_colourBesideModule
    (i j : Fin (outputSlot (colourBesideModule.{u} n s).whole').labels) :
    (outputSlot (colourBesideModule.{u} n s).whole').SameCluster i j :=
  ((colourBesideModule.{u} n s).sameCluster_iff i j).2 trivial

/-- The colour sees graphs. -/
theorem seesGraphs_colourBesideModule :
    SeesGraphs (outputSlot (colourBesideModule.{u} n s).whole') :=
  ⟨_, (colourBesideModule.{u} n s).outputSlot_whole', rfl⟩

variable (X W)

/-- The restriction of local systems with a tuple to the formal neighbourhoods of some of its
points. -/
abbrev restrictToPoints {n t : ℕ} (e : Fin (n + 1) → Fin t) :
    localSystemsWithTuples X W (ULift.{u} (Fin t)) ⟶ spreadPrestack X W (Labels.{u} n) :=
  tupleChange X W (fun i : Labels n => ULift.up (e i.down)) ≫ restrictToTuple X W (Labels n)

/-- **The spectral points at the colour** on the formal neighbourhoods of their tuples. -/
def colourSystems : positionPoints (dgOperations X W) (ComposableArrows.mk₀ (besideColour.{u} n s))
    (colourPosition.{u} n s) ⟶ (Prestack.dgPoints (spreadPrestack X W (Labels n)) : SSet.{u + 1}) :=
  spreadTuples X W (sameCluster_colourBesideModule n s) (seesGraphs_colourBesideModule n s)
    (colourLabels n s)

/-- They keep the dg algebras. -/
theorem colourSystems_algebra :
    colourSystems X W n s ≫ Prestack.dgPoints.algebra _ = pullback.snd _ _ ≫ dgAlgebrasOf X W :=
  spreadTuples_algebra _ _ _ _ _

variable {n s X W}

/-- **Transport of the spectral points at a colour that acts** restricts the local systems to the
formal neighbourhoods of the points at which it acts. -/
theorem isTransportedMap_colourSystems {t : ℕ} {f : besideColour.{u} n s ⟶
    HeckeActionOperad.moduleObject t} {e} (he : f.act (0 : Fin 1) = some e)
    (h : positionMap toFinPtd f (colourPosition.{u} n s) = some (labelRoot.{u} t)) :
    IsTransportedMap (dgAlgebrasOf X W) (toInput h)
      (Prestack.dgPoints.algebra (spreadPrestack X W (Labels n)))
      (operationSystems X W f ≫ Prestack.dgPointsMap (restrictToPoints X W e))
      (colourSystems X W n s) :=
  isTransportedMap_spreadTuples (f := toInput h) (outputSlot_labelIdentity t)
    (sameCluster_colourBesideModule n s) (seesGraphs_colourBesideModule n s) (operationLabels f)
    (colourLabels n s) (fun i => congrArg ULift.up (slotLabel_colour_module f
      (colourBesideModule.{u} n s).outputSlot_whole' (outputSlot_labelIdentity t)
        (slotMap_outputSlot ((SubOperation.toOperation (ComposableArrows.mk₁ f)).map (toInput h)))
          he i))

end Positions

variable [CharZero k] {n : ℕ}

/-- **Sheaves at a Hecke colour and at the module** are the values of sections over both. -/
theorem exists_colouredSystems {s : ℕ}
    (V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}))
    (M : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin s))) : SSet.{u + 1})) :
    ∃ a : K ⟶ vertexSections (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
        (ComposableArrows.mk₀ (besideColour.{u} n s)),
      a ≫ valueAt _ _ _ _ (colourPosition.{u} n s) =
        V ≫ positionSections (moduleFamilyProj k) (colourSystems X W n s)
          (colourSystems_algebra X W n s) ∧
      a ≫ valueAt _ _ _ _ (ModuleOperation.modulePosition (besideColour.{u} n s)) =
        M ≫ positionSections (moduleFamilyProj k) (moduleSystems (besideColour.{u} n s) X W)
          (moduleSystems_algebra (besideColour.{u} n s) X W) := by
  obtain ⟨F, hF, hM⟩ := exists_family_of_range_or
    (T := fun i => K ⟶ MarkedPair.sectionsOver (moduleFamilyProj k) (positionBase (dgOperations X W)
      (dgAlgebrasOf X W) (ComposableArrows.mk₀ (besideColour.{u} n s)) i))
    (f := fun _ : PUnit.{1} => colourPosition.{u} n s)
    (b := ModuleOperation.modulePosition (besideColour.{u} n s)) (fun _ _ _ => rfl)
    (fun _ => (colourPosition_lt.{u} n s).ne)
    (fun i hi => ⟨⟨⟩, ((eq_colourPosition_or.{u} n s i).resolve_right hi).symm⟩)
    (fun _ => V ≫ positionSections (moduleFamilyProj k) (colourSystems X W n s)
      (colourSystems_algebra X W n s))
    (M ≫ positionSections (moduleFamilyProj k) (moduleSystems (besideColour.{u} n s) X W)
      (moduleSystems_algebra (besideColour.{u} n s) X W))
  obtain ⟨G, hG⟩ := exists_hom_vertexSections F
  exact ⟨G, (hG _).trans (hF ⟨⟩), (hG _).trans hM⟩

/-- **The colours** of such sections are the sheaves at the Hecke colour. -/
theorem comp_coloursAt_eq_fromSpreadSheaves {s : ℕ}
    {V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
    {a : K ⟶ vertexSections (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (besideColour.{u} n s))}
    (ha : a ≫ valueAt _ _ _ _ (colourPosition.{u} n s) =
      V ≫ positionSections (moduleFamilyProj k) (colourSystems X W n s)
        (colourSystems_algebra X W n s))
    {g : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm (besideColour.{u} n s)) :
      SSet.{u + 1})} (hg : g ≫ (fibre _ _).ι = a ≫ toFamily _ _ _ _) :
    g ≫ coloursAt (spectralFamily.keepColours_proj X W) (besideColour.{u} n s) =
      V ≫ fromSpreadSheaves X W n := by
  let ω' := pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
    representationPoints.toOperation X W
  let hr : ∀ r : Fin (FactorisationOperad.toFinPtd.obj (wholeObj.{u} n)).card, r = (0 : Fin 1) :=
    fun _ => Subsingleton.elim (α := Fin 1) _ _
  let z : positionPoints ω' (ComposableArrows.mk₀ (wholeObj.{u} n)) (0 : Fin 1) ⟶
      colourPoints X W n :=
    toParts ω' (ComposableArrows.mk₀ (wholeObj.{u} n)) (0 : Fin 1) ≫ partPoints.toIdentity hr ω' 0
  have hz : z ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))
  obtain ⟨R, hR, hRv⟩ := exists_vertexSections_of_one hr ω'
    (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (spreadPrestack X W (Labels n))) (colourPoints.toDgPoints X W n)
    (colourPoints.toDgPoints_algebra X W n) (j' := z ≫ colourPoints.toDgPoints X W n)
    (by rw [Category.assoc, colourPoints.toDgPoints_algebra, ← Category.assoc, hz])
    (Category.assoc _ _ _).symm
  let κ := keepSections algebraEmbedding (moduleFamilyProj k) (spectralFamily.colourPoints X W)
    (spectralFamily.colourPoints_toOperation X W) (pullback.lift_snd _ _ _)
    (ComposableArrows.mk₀ (besideColour.{u} n s))
  have e : a ≫ κ = V ≫ R := by
    refine vertexSections_hom_ext fun (r : Fin 1) => ?_
    obtain rfl : r = 0 := Subsingleton.elim _ _
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (V ≫ ·) hRv)).symm)
    refine (congrArg (a ≫ ·) (keepSections_valueAt _ _ _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans ((Category.assoc _ _ _).trans
        (congrArg (V ≫ ·) ?_))))
    exact positionSections_restriction _ _ _ _ _ _ (keptPointsAt_spreadTuples
      (sameCluster_colourBesideModule n s) hz (seesGraphs_colourBesideModule n s))
  have hκ := LanglandsTheory.toFamily_keep algebraEmbedding (moduleFamilyProj k)
    (spectralFamily.colourPoints X W) (spectralFamily.colourPoints_toOperation X W)
    (pullback.lift_snd _ _ _) (ComposableArrows.mk₀ (besideColour.{u} n s)) (G := κ)
    (LanglandsSpectral.whiskerLeft_keepSections _ _ _ _ _ _)
  refine (cancel_mono (fibre (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} n))).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (coloursAt_ι _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spectralFamily.keepColours X W) hg).trans
      ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hκ).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
          (Eq.trans (congrArg (V ≫ ·) ?_) (Category.assoc _ _ _).symm)))))))))
  exact ((congrArg (· ≫ (fibre _ _).ι) hR.symm).trans ((Category.assoc _ _ _).trans
    (congrArg (R ≫ ·) (Subcomplex.lift_ι _ _)))).symm

end SatakeTheory

end
