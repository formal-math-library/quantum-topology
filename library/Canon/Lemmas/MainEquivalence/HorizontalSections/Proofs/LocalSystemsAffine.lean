import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.HorizontalSectionsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LiftsAreSections

/-!
# Local systems with values in an affine family

Let `f : Z ⟶ W` be an affine left fibration of prestacks and `X` a smooth proper connected curve.
A local system with values in `Z` is a local system with values in `W` with a horizontal section of
the pullback of `f`, so local systems with values in `Z` are affine over those with values in `W`.

## Main definitions and results

* `LanglandsSpectral.relativeSections.isoOfIsPullback`: sections of a pullback.
* `MainEquivalence.exists_isEquivalenceOver_horizontalSections`: the comparison.
* `MainEquivalence.isAffineMorphism_localSystemsMap`: affineness.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral

noncomputable section

/-- Sections of a pullback are sections of the map. -/
def LanglandsSpectral.relativeSections.isoOfIsPullback {K Γ Y Y' P P' : SSet.{u}} {z : Γ ⟶ K}
    {g : Γ ⟶ Y'} {t : P' ⟶ P} {p' : P' ⟶ Y'} {p : P ⟶ Y} {w : Y' ⟶ Y}
    (sq : IsPullback t p' p w) : relativeSections z g p' ≅ relativeSections z (g ≫ w) p where
  hom := lift _ (value (𝟙 _) ≫ t) (by
    rw [Category.assoc, sq.w, value_comp_assoc])
  inv := lift _ (sq.lift (value (𝟙 _)) (SSet.ArrowRetraction.tripleEnd _ z ≫ g)
    ((value_comp _).trans (Category.assoc _ _ _).symm)) (sq.lift_snd _ _ _)
  hom_inv_id := by
    refine hom_ext (sq.hom_ext ?_ ?_)
    · rw [value_naturality, value_lift, Category.assoc, sq.lift_fst, ← value_naturality,
        Category.comp_id, value_lift]
    · rw [value_comp, value_comp]
  inv_hom_id := by
    refine hom_ext ?_
    rw [value_naturality, value_lift, ← Category.assoc, ← value_naturality, Category.comp_id,
      value_lift, sq.lift_fst]

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z W E : Prestack k}
  {f : Z ⟶ W}

/-- **Local systems with values in a family** over the values are the horizontal sections of its
pullback along the universal local system. -/
theorem exists_isEquivalenceOver_horizontalSections (hf : SSet.leftFibrations (Hom.points f))
    {q : E ⟶ Prestack.prod (localSystems X W) (schemeDeRham X)}
    (hq : SSet.leftFibrations (Hom.points q)) {t : E.points ⟶ Z.points}
    (sq : IsPullback t (Hom.points q) (Hom.points f) (universalLocalSystem X W).left) :
    ∃ x, IsEquivalenceOver (Hom.points (localSystemsMap X f)) (Hom.points (horizontalBase X q hq))
      x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points (localSystems X W)
  have := quasicategory_points (localSystems X Z)
  have := quasicategory_points (horizontalSections X q hq)
  let z := Limits.pullback.fst (localSystems X W).proj (schemeDeRham X).proj
  have h : IsPullback z _ _ _ := IsPullback.of_hasPullback _ _
  let Γ := Limits.pullback (localSystems X W).proj (schemeDeRham X).proj
  have e : valueOfMaps (𝟙 (localSystems X W).obj) h.w = 𝟙 Γ ≫ (universalLocalSystem X W).left :=
    congrArg (· ≫ (universalLocalSystem X W).left) (Limits.pullback.hom_ext
      ((Limits.pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm))
      ((Limits.pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  have hx := exists_isEquivalenceOver_lifts (𝟙 (localSystems X W).obj)
    (IsPullback.of_id_fst (f := Hom.points (localSystemsMap X f))) h Z.property W.property hf
    (localSystems X W).property
  rw [e] at hx
  obtain ⟨x, hx⟩ := hx
  let i := relativeSections.isoOfIsPullback (z := z) (g := 𝟙 Γ) sq
  have := quasicategory_of_leftFibrations
    (relativeSections.leftFibrations_hom (z := z) (g := 𝟙 Γ ≫ (universalLocalSystem X W).left) hf)
  have hi : InfinityCat.IsEquivalence i.inv.left :=
    have : IsIso i.inv.left := ((Over.forget _).mapIso i).isIso_inv
    isEquivalence_of_isIso _
  exact ⟨x ≫ i.inv.left, (hx.isEquivalence.comp hi).isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration (mappingFibration.leftFibrations_postcomp hf))
    (SSet.leftFibrations.isCoCartesianFibration (leftFibrations_sectionsBase _ _ q hq))
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Over.w i.inv)).trans hx.1))⟩

/-- **Local systems with values in an affine family** are affine over local systems with values in
the base. -/
theorem isAffineMorphism_localSystemsMap [CharZero k] [GeometricallyConnected X.hom]
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
    (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f)) :
    IsAffineMorphism (Hom.points (localSystemsMap X f)) := by
  have := animatedAlgebras.quasicategory k
  let P := Prestack.prod (localSystems X W) (schemeDeRham X)
  let v : P ⟶ W := ObjectProperty.homMk (universalLocalSystem X W)
  have sq := IsPullback.of_hasPullback (Hom.points f) (Hom.points v)
  have hq : SSet.leftFibrations (Limits.pullback.snd (Hom.points f) (Hom.points v)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hf
  let E : Prestack k := ⟨Over.mk (Limits.pullback.snd (Hom.points f) (Hom.points v) ≫ P.proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ hq P.property⟩
  let q : E ⟶ P := ObjectProperty.homMk (Over.homMk (Limits.pullback.snd _ _) rfl)
  have hv : SSet.leftFibrations (Hom.points v ≫ W.proj) := by
    have := P.property
    rwa [← Over.w v.hom] at this
  obtain ⟨x, hx⟩ := exists_isEquivalenceOver_horizontalSections (q := q) hf hq sq
  have := quasicategory_points (localSystems X Z)
  have := quasicategory_points (horizontalSections X q hq)
  have h := (isAffineMorphism_of_isEquivalence hx.isEquivalence).comp
    (isAffineMorphism_horizontalBase (q := q) hq (ha.of_isPullback_over hf W.property hv sq))
  rwa [hx.1] at h

end MainEquivalence

end
