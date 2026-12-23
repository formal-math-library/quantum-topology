import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ProjectionStarAdjunction

/-!
# The twist of a projection and base change of the second factor

Componentwise shifts commute with each other and with inverse images.  So the shift of `X × Y` by
numbers attached to the dimensions of `X` commutes with the extraordinary inverse image along
every map `X × Y' → X × Y` over `X`.

## Main results

* `ClassicalLanglands.componentShiftCommIso`.
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holFstShift_comm`.
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.exists_projectionTwist`: the
  automorphism that base change along projections needs.
-/

noncomputable section

universe w u t t'

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

section

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  {ι : Type t} {W : ι → Opens X} {κ : Type t'} {V : κ → Opens X}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
  (hdisj' : Pairwise fun i j => V i ⊓ V j = ⊥) (hcov' : ⨆ i, V i = ⊤)

/-- Componentwise shifts along any two covers commute. -/
def componentShiftCommIso (d : ι → ℤ) (e : κ → ℤ) :
    componentShift R hdisj hcov d ⋙ componentShift R hdisj' hcov' e ≅
      componentShift R hdisj' hcov' e ⋙ componentShift R hdisj hcov d :=
  letI : ∀ p : ι × κ, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (W p.1 ⊓ V p.2) R)) :=
    fun _ => HasDerivedCategory.standard _
  let hd := pairwise_disjoint_inf hdisj hdisj'
  let hc := iSup_inf_eq_top hcov hcov'
  let a := componentShiftRefineIso (R := R) hdisj hcov hd hc Prod.fst (fun _ => inf_le_left) d
  let b := componentShiftRefineIso (R := R) hdisj' hcov' hd hc Prod.snd (fun _ => inf_le_right) e
  Functor.isoWhiskerRight a _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫ componentShiftAddIso hd hc _ _ ≪≫
    componentShiftCongr hd hc (fun _ _ => add_comm _ _) ≪≫
    (componentShiftAddIso hd hc (fun p => e p.2) fun p => d p.1).symm ≪≫
    Functor.isoWhiskerLeft _ a.symm ≪≫ Functor.isoWhiskerRight b.symm _

end

namespace ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- **The twist commutes with inverse images over the first factor.** -/
theorem nonempty_holFstShift_comm {X Y Y' : SmoothVariety k} (d : ℕ → ℤ)
    (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y))
    (hq : q ≫ pullbackFst _ _ = pullbackFst _ _) :
    Nonempty (holFstShift X Y d ⋙ P.holPull q ≅ P.holPull q ⋙ holFstShift X Y' d) := by
  have : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  have : CompactSpace (pullbackVariety (toPoint X) (toPoint Y')).obj.left :=
    compactSpace_of_quasiCompact _
  let : ∀ i, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (fstDimensionLocus X Y' i)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y')).obj))) :=
    fun _ => HasDerivedCategory.standard _
  have hle : ∀ i, fstDimensionLocus X Y' i ≤ q.hom.left ⁻¹ᵁ fstDimensionLocus X Y i := fun i =>
    (congrArg (fun f : _ ⟶ X => f.hom.left ⁻¹ᵁ dimensionLocus X.obj i) hq).ge
  exact ⟨((holonomicComplexes _).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (holonomicComplexes (pullbackVariety (toPoint X) (toPoint Y)).obj).ι
      (Functor.isoWhiskerRight
          (derivedInverseImageShiftIso q.hom (pairwise_disjoint_fstDimensionLocus X Y)
            (iSup_fstDimensionLocus X Y) d)
          (componentShift _ (pairwise_disjoint_dimensionPairLocus q.hom)
            (iSup_dimensionPairLocus q.hom) fun p => (p.1 : ℤ) - p.2) ≪≫
        Functor.isoWhiskerLeft (derivedInverseImage q.hom)
          (Functor.isoWhiskerRight (componentShiftRefineIso
              (pairwise_disjoint_preimage q.hom (pairwise_disjoint_fstDimensionLocus X Y))
              (iSup_preimage q.hom (iSup_fstDimensionLocus X Y))
              (pairwise_disjoint_fstDimensionLocus X Y') (iSup_fstDimensionLocus X Y') id hle d)
              _ ≪≫
            componentShiftCommIso (pairwise_disjoint_fstDimensionLocus X Y')
              (iSup_fstDimensionLocus X Y') (pairwise_disjoint_dimensionPairLocus q.hom)
              (iSup_dimensionPairLocus q.hom) d fun p => (p.1 : ℤ) - p.2)))⟩

/-- **The inputs of base change along projections**, from `p^* ⊣ p_*` and duality commuting with
`Lp^*`. -/
theorem exists_projectionTwist
    (hcomm : ∀ X Y : SmoothVariety k, Nonempty (ProjectionDual.{w} X Y))
    (adj : ∀ X Y : SmoothVariety k,
      Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
        P.holPush (pullbackSnd (toPoint X) (toPoint Y)))) :
    ∃ twist : ∀ X Y : SmoothVariety k, Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) ⥤
        Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)),
      (∀ X Y, (twist X Y).IsEquivalence) ∧
      (∀ X Y, Nonempty (P.holPull (pullbackSnd (toPoint X) (toPoint Y)) ⊣
        twist X Y ⋙ P.holPush (pullbackSnd (toPoint X) (toPoint Y)))) ∧
      ∀ (X Y Y' : SmoothVariety k) (h : Y' ⟶ Y)
        (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y)),
        q ≫ pullbackFst _ _ = pullbackFst _ _ → q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h →
          Nonempty (twist X Y ⋙ P.holPull q ≅ P.holPull q ⋙ twist X Y') :=
  ⟨fun X Y => holFstShift X Y fun i => -2 * (i : ℤ),
    fun X Y => (holFstShiftEquivalence X Y _).isEquivalence_functor,
    fun X Y => P.nonempty_projectionPullAdjunction (hcomm X Y) (adj X Y),
    fun _ _ _ _ q hq _ => P.nonempty_holFstShift_comm _ q hq⟩

end ProperComparison.HolonomicPreservation

end SatakePackage.ClassicalLanglands
