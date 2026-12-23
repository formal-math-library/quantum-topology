import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColouredSystems
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleValue
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.SpectralIdentifies

/-!
# The action of Hecke colours on the spectral side

A Hecke colour acts on quasi-coherent sheaves on local systems with a tuple of points at some of its
labels.  The action is the tensor product with the pullback of the sheaf that gives the colour,
along the restriction of local systems to the formal neighbourhoods of the points with these labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.carries_heckeAction`: the action of a Hecke colour, with a change of labels.
* `SatakeTheory.carries_colourAction`: the action on a module whose labels are kept.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples AlgebraicGeometry
  LanglandsTheory.ModuleLabels LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf
  isCoCartesianFibration_spectralFamily)
open LanglandsSpectral (vertexSections toFamily sectionsOn)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}}

section Action

variable {n s t : ℕ} {f : besideColour.{u} n s ⟶ HeckeActionOperad.moduleObject t}
  {e : Fin (n + 1) → Fin t} (he : f.act (0 : Fin 1) = some e)
  {V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
  {M : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin s))) : SSet.{u + 1})}
  {g : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm (besideColour.{u} n s)) :
    SSet.{u + 1})}

variable (M) in
/-- Sheaves pulled back along the identity of the labels. -/
theorem comp_tupleChange_id :
    M ≫ Prestack.underlyingPullback (tupleChange X W (id : ULift.{u} (Fin s) → _)) = M :=
  (congrArg (fun φ => M ≫ Prestack.underlyingPullback φ) (tupleChange_id X W)).trans
    ((congrArg (M ≫ ·) (Prestack.underlyingPullback_id _)).trans (Category.comp_id M))

include he in
/-- A colour that acts goes to the module, as does the module. -/
theorem positionMap_of_act (i : Fin (toFinPtd.obj (besideColour.{u} n s)).card) :
    positionMap toFinPtd f i = some (labelRoot.{u} t) := by
  obtain rfl | rfl := eq_colourPosition_or.{u} n s i
  · have h : positionsMap f (Fin.castAdd (0 + 1) (0 : Fin 1)) =
        some (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} t)) := by
      rw [positionsMap, Fin.addCases_left]
      exact if_pos (Option.isSome_iff_exists.2 ⟨e, he⟩)
    exact h
  · exact ModuleOperation.positionsMap_modulePosition f

include he in
/-- **The action of a Hecke colour is the tensor product** with the pullback of its sheaf. -/
theorem carries_heckeAction
    (hg : IsPair (spectralFamily.keepColours_proj X W) (ModuleFibre.forgetColours (wholeObj n) s)
      (V ≫ fromSpreadSheaves X W n) (M ≫ fromTupleSheaves X W s) g)
    {N : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin t))) : SSet.{u + 1})}
    {x pr u}
    (h : IsPointwiseTensorOf (Prestack.qcohProj (localSystemsWithTuples X W (ULift.{u} (Fin t))))
      ![V ≫ Prestack.underlyingPullback (restrictToPoints X W e),
        M ≫ Prestack.underlyingPullback (tupleChange X W (moduleLabelMap f))] x pr N u) :
    Carries (spectralFamily.proj X W) f g (N ≫ fromTupleSheaves X W t) := by
  obtain ⟨a, hV, hM⟩ := exists_colouredSystems V M
  let g' : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm (besideColour.{u} n s)) :
    SSet.{u + 1}) := a ≫ LanglandsSpectral.toFibre _ _ _ _
  have ha : g' ≫ (fibre _ _).ι = a ≫ toFamily _ _ _ _ :=
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Subcomplex.lift_ι _ _))
  have hq := isCoCartesianFibration_spectralFamily X W
  have := hq.1
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hR.1
  have hg' : IsPair (spectralFamily.keepColours_proj X W)
      (ModuleFibre.forgetColours (wholeObj.{u} n) s) (V ≫ fromSpreadSheaves X W n)
      (M ≫ fromTupleSheaves X W s) g' := by
    refine ⟨?_, carries_forgetting hM ha rfl (fun _ => rfl) ?_⟩
    · rw [comp_coloursAt_eq_fromSpreadSheaves hV ha]
      exact areNaturallyEquivalent_refl _
    · refine (congrArg (fun M' => AreNaturallyEquivalent M' M) (comp_tupleChange_id M)).mpr
        (areNaturallyEquivalent_refl _)
  have h' : Carries (spectralFamily.proj X W) f g' (N ≫ fromTupleSheaves X W t) := by
    let i₀ : Fin 2 → Fin (toFinPtd.obj (besideColour.{u} n s)).card :=
      ![colourPosition.{u} n s, ModuleOperation.modulePosition (besideColour.{u} n s)]
    have hi₀ : StrictMono i₀ := Fin.strictMono_iff_lt_succ.2 fun (i : Fin 1) => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact colourPosition_lt.{u} n s
    have hi : ∀ i, positionMap toFinPtd f i = some (labelRoot.{u} t) ↔ i ∈ Set.range i₀ :=
      fun i => ⟨fun _ => (eq_colourPosition_or.{u} n s i).elim (fun h => ⟨0, h.symm⟩)
        fun h => ⟨1, h.symm⟩, fun _ => positionMap_of_act he i⟩
    let v : ∀ j : Fin 2, PositionValue a (i₀ j) := fun j => match j with
      | 0 =>
        { space := _
          base := Prestack.dgPoints.algebra (spreadPrestack X W (Labels n))
          map := colourSystems X W n s
          map_base := colourSystems_algebra X W n s
          sections := V
          valueAt_eq := hV }
      | 1 => moduleValue hM
    refine carries_fromTupleSheaves_of_tensor ha hi₀ hi v (g := fun j => match j with
      | 0 => Prestack.dgPointsMap (restrictToPoints X W e)
      | 1 => Prestack.dgPointsMap (tupleChange X W (moduleLabelMap f))) ?_ ?_ ?_ h
    · exact fun j => match j with
        | 0 => Prestack.dgPointsMap_algebra _
        | 1 => Prestack.dgPointsMap_algebra _
    · exact fun j => match j with
        | 0 => isTransportedMap_colourSystems he _
        | 1 => isTransportedMap_moduleSystems f _
    · exact fun j => match j with
        | 0 => comp_underlyingPullback_ι _ V
        | 1 => comp_underlyingPullback_ι _ M
  exact h'.of_source (hg.unique hq hR.1 (identifiesFibre_spectralFamily X W _ rfl (fun _ => rfl)
    Function.bijective_id) hg')

/-- **A Hecke colour acts on the module with labels** by the tensor product with the pullback of its
sheaf to the points at which it acts. -/
theorem carries_colourAction {e : Fin (n + 1) → Fin s}
    (hg : IsPair (spectralFamily.keepColours_proj X W) (ModuleFibre.forgetColours (wholeObj n) s)
      (V ≫ fromSpreadSheaves X W n) (M ≫ fromTupleSheaves X W s) g)
    {N : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin s))) : SSet.{u + 1})}
    {x pr u}
    (h : IsPointwiseTensorOf (Prestack.qcohProj (localSystemsWithTuples X W (ULift.{u} (Fin s))))
      ![V ≫ Prestack.underlyingPullback (restrictToPoints X W e), M] x pr N u) :
    Carries (spectralFamily.proj X W) (ModuleFibre.colourAction n e) g
      (N ≫ fromTupleSheaves X W s) :=
  carries_heckeAction (f := ModuleFibre.colourAction n e) rfl hg
    ((congrArg (fun M' => IsPointwiseTensorOf (Prestack.qcohProj _) ![_, M'] x pr N u)
      (comp_tupleChange_id M)).mpr h)

end Action

end SatakeTheory

end
