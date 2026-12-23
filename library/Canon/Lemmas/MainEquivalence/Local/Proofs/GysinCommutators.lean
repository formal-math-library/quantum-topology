import Canon.Lemmas.MainEquivalence.Commutators.Proofs.DiagonalOfLine
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.MainEquivalence.Local.KilledFamilyMaps
import Canon.Lemmas.MainEquivalence.Local.Proofs.ApartColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.AttachedColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.ColourImages
import Canon.Lemmas.MainEquivalence.Local.Proofs.GysinArrow
import Canon.Lemmas.MainEquivalence.Local.Proofs.SatakeStrictness
import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictFullness
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Differences of maps of Hecke colours that agree on distinct points

A Satake functor takes sheaves for two labels to Hecke colours.  Let two maps of such colours agree
where the labels are apart.  If the source is a representation at one of the labels, and the target
is on the diagonal a representation in degree two, then the difference of the maps comes from a map
of sheaves.  It goes through the class of the diagonal.

## Main results

* `SatakeTheory.MainEquivalence.exists_colourImage_map_eq_sub`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SSet LanglandsTheory InfinityCat FactorisationOperad Simplicial LanglandsSpectral
  SatakeTheory.OneLabelFunctor
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack
open Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor (hoPull unitObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (θ : CanonicalSquareRoot X.hom) (hG : HopfAlgebra.IsReductive k H)
  (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hΨ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} 1))]
  {V W : FDComod.{u, u} k Hd}
  {A₀ B₀ : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  (hV : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V)
    ((fromSpreadSheaves X BG 0).app _ A₀).1)
  (hW : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule W)
    ((fromSpreadSheaves X BG 0).app _ B₀).1) (j : Labels.{u} 1)
  {B : sheafColours (spreadPrestack X BG (Labels.{u} 1))}
  (b : Nonempty ((atDiagonal X BG).obj B ≅ (toColours _).obj ((hoObj B₀ :
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))))⟦(2 : ℤ)⟧)))

include θ hG hGd hdual hη hS hV hW b

/-- The class of the diagonal as a map of sheaves. -/
theorem exists_colourImage_map_eq_sub_of_ne_zero
    {T : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1)))}
    (hT : ∀ G, Function.Bijective ((hoPull (tuplesDiagonal X joinTwo)).map : (T ⟶ G) → _))
    (e : (hoPull (tuplesDiagonal X joinTwo)).obj T ≅ (unitObject _)⟦(2 : ℤ)⟧)
    {τ : unitObject _ ⟶ T} (hτ : τ ≠ 0)
    {f g : (colourImage (spreadReading X BG) hΨ 1).obj
        ((atLabel j).obj ((toColours _).obj (hoObj A₀)) ⊗
          (toColours _).obj ((hoPull (spreadProj X BG _)).obj (unitObject _))) ⟶
      (colourImage (spreadReading X BG) hΨ 1).obj B} {z} {u : _ ⟶ z}
    (hu : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
      (separateLabels 1) u) (hfg : f.1 ≫ u = g.1 ≫ u) :
    ∃ g', (colourImage (spreadReading X BG) hΨ 1).map
      ((atLabel j).obj ((toColours _).obj (hoObj A₀)) ◁
        (toColours _).map ((hoPull (spreadProj X BG _)).map τ) ≫ g') = f - g := by
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  have := hGd.isSemisimple_comod
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k Hd) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  let _ : RightRigidCategory (FDComod.{u, u} k Hd) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hG
  have hr := isCoCartesianFibration_representationFamily X BG
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hq.1
  have := hr.1
  have := hA.1
  have := quasicategory_localHeckeSheaves (X := X) hG
  have hP := hasTuples_localHeckeSheaves (X := X) hG
  have hι := preservesValuesAndColimits_automorphicInclusion (X := X) hG
  have hΦ := preservesValuesAndColimits_comp hS.1 hι
  obtain ⟨R, -, _, hRl, hR⟩ := exists_representationLabels X hη
  have := preservesFiniteCoproducts_imageFunctor hq hP hΦ (F := R)
  -- the values are strict, so the functor of one label is fully faithful
  obtain ⟨hF, hFu, hFl⟩ := hasStrictValues_of_isSatakeMap (hL := (leftFibrations_chains hG).1)
    (hH := hG) (hq := hq) θ hGd hdual hη hRl hR hS hΦ hP
  have hF𝒬 (V) : halfTwisted k H X ((imageFunctor hq hP R hΦ).toFunctor.obj V) :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (S.app _ (R.toFunctor.obj V).as.as).2
  set_option backward.isDefEq.respectTransparency false in
  have hFf := hF.isFullyFaithful hFl hF𝒬 hFu
  -- `V` is joined after the maps of colours of crystals
  obtain ⟨i, hi, hn⟩ := exists_attachStep_representation hη hR hV
    (isCoCartesianFamily_moduleFamilyProj k) j.down
  obtain ⟨i', hi', hn'⟩ := exists_attach_of_comp_eq (toColours_comp_colour hr 1)
    (fun a => (spreadReading X BG).isHomLift_colour a) (T := tensorLeft _) hi hn
  -- where the labels coincide, `B` is the second shift of `W`
  obtain ⟨b⟩ := b
  obtain ⟨b'⟩ := nonempty_hoPull_inv_iso _ b
  have hJ : R.IsValueJoin (fun _ => 𝟙_ _) (joinSteps 1 (Equiv.refl _))
      (((spectralRealisation hr).incl _).obj ((hoSpread X BG 1).obj
        ((hoPull (spreadProj X BG _)).obj (unitObject _)))) := by
    rw [CoarseFunctor.hoPull_obj_unitObject]
    exact isValueJoin_hoSpread_unitObject hr hη (hR _) _
  have key := fun φ hφ => exists_hoColours_map_comp_eq (R := R) (hΦ := hΦ) (hr := hr) hF hF𝒬 hFu hFf
    hJ (isGysinValue_hoSpread hr hη (hR _) hT e)
      (hoColours_map_hoSpread_ne_zero hG hS hΦ hT e hτ) (hi' _) (hi' _) (hn' _)
        (exists_iso_mergeLabels hr hη (hR W) hW b') φ hφ
  -- maps that agree where the labels are apart do so for all sheaves on local Hecke spaces
  obtain ⟨ε₁⟩ := nonempty_hoSatake_comp_iso hG hS.1 hΦ 1
  obtain ⟨ε⟩ := nonempty_comp_inv_iso (K := toColours _)
    (toSheafColours_comp_colourImage hG 1 hS.1 hΨ) ε₁
  have : (hoHalfTwisted X hG (oneColour.{u} 1 true)).Faithful :=
    faithful_map_fullSubfamily (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (LocalHecke.halfTwistedObjects k H X) _ _ _
  have := StableHomotopy.isEquivalence_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_fibreQCat (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG) (oneColour.{u} 1 true))
    (isEquivalence_fromSpreadSheaves X BG 1)
  have hZ : (hoHalfTwisted X hG (oneColour.{u} 1 true)).Additive :=
    (StableHomotopy.isExactFunctor_map.{u, u + 1} (hι.choose_spec.2 _)).additive
  exact exists_map_comp_eq_of_comp_iso ε key (map_inv_sub_eq_zero hZ
    (isExactFunctor_sheafTransport (localLabelledSpace (leftFibrations_chains hG).1 hG) hq
      (isUnaryMap_separateLabels 1)).additive (fibreFunctor_map_eq _ _ _ hq
        (fun _ => isCoCartesianEdge_of_preservesValuesAndColimits hA hq hι)
          (fibreTransport_inv_map_eq _ hA hu hfg)))

/-- **Differences of maps of Hecke colours** that agree where the labels are apart. -/
theorem exists_colourImage_map_eq_sub {T : sheafColours (tuplesDeRham X (Labels.{u} 1))}
    {ℓ L : sheafColours (point k)} {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
    {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj L} {c : ℓ ⟶ L}
    (hτ : IsDiagonalClass τ χ h c)
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
    {A : sheafColours (spreadPrestack X BG (Labels.{u} 1))}
    (a : A ≅ (atLabel j).obj ((toColours _).obj (hoObj A₀)))
    {f g : (colourImage (spreadReading X BG) hΨ 1).obj A ⟶
      (colourImage (spreadReading X BG) hΨ 1).obj B} {z} {u : _ ⟶ z}
    (hu : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
      (separateLabels 1) u) (hfg : f.1 ≫ u = g.1 ≫ u) :
    ∃ g', (colourImage (spreadReading X BG) hΨ 1).map (a.hom ≫ (ρ_ _).inv ≫
      (atLabel j).obj ((toColours _).obj (hoObj A₀)) ◁ (ε (colourPullback (spreadProj X BG _)) ≫
        (colourPullback (spreadProj X BG _)).map τ) ≫ g') = f - g := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let I := colourImage (spreadReading X BG) hΨ 1
  let π := colourPullback (spreadProj X BG (Labels.{u} 1))
  let M := (atLabel j).obj ((toColours _).obj (hoObj A₀))
  let v := (toColours (tuplesDeRham X (Labels.{u} 1))).objObjPreimageIso T
  obtain ⟨o⟩ := CoarseFunctor.nonempty_toColours_unitObject_iso hm (tuplesDeRham X (Labels.{u} 1))
  obtain ⟨τ₀, hτ₀⟩ := (toColours _).map_surjective (o.hom ≫ τ ≫ v.inv)
  obtain ⟨e⟩ := hτ.nonempty_iso hℓ v
  let p := CoarseFunctor.toColoursPull hm (spreadProj X BG (Labels.{u} 1))
  let w := p.app (unitObject _) ≪≫ π.mapIso o ≪≫ (Functor.Monoidal.εIso π).symm
  refine exists_map_whiskerLeft_eq I (map_map_eq_of_map_eq p o v hτ₀) a ?_
  have h₀ : τ₀ ≠ 0 := fun h => hτ.ne_zero hℓ (by
    rw [h, Functor.map_zero] at hτ₀
    exact (cancel_epi o.hom).1 ((cancel_mono v.inv).1 (by simpa using hτ₀.symm)))
  have key := exists_colourImage_map_eq_sub_of_ne_zero θ hG hGd hdual hη hS hΨ hV hW j b
    (bijective_map_of_keptMaps (CoarseFunctor.toColoursPull hm _) v fun G => by
      simpa only [Category.id_comp] using hτ.isUniversalArrowTo_id G) e h₀
    (f := I.map (M ◁ w.hom ≫ (ρ_ M).hom ≫ a.inv) ≫ f)
    (g := I.map (M ◁ w.hom ≫ (ρ_ M).hom ≫ a.inv) ≫ g) hu
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfg).trans (Category.assoc _ _ _).symm))
  rw [← Preadditive.comp_sub] at key
  exact key

end SatakeTheory.MainEquivalence

end
