import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualGenerators

/-!
# Direct images along smooth proper schemes see compact sheaves

Let a sheaf `A` on a prestack `W` be the direct image, by the left adjoint of pullback, of a sheaf
`G` on the product of `W` with the de Rham prestack of a smooth proper scheme. A compact sheaf on
`W` has no maps to `A` if its exterior products with crystals on the scheme have no maps to `G`.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.isUniversallyLeftAdjointable_toPoint_deRham`: direct images.
* `SatakeTheory.CoarseFunctor.Vanishing.subsingleton_hom_of_exterior`: maps to them.
-/

universe u

open CategoryTheory Limits Triangulated Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k : Type u} [Field k] [CharZero k]

/-- The de Rham prestack of a proper scheme is universally left adjointable over the point. -/
theorem isUniversallyLeftAdjointable_toPoint_deRham (X : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] : IsUniversallyLeftAdjointable (toPoint (schemePrestack X).deRham) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let q : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk X.hom
  have : IsProper q.left := ‹_›
  have hq : IsUniversallyLeftAdjointable ((Prestack.schemeDeRham k).map q) :=
    LanglandsTheory.isUniversallyLeftAdjointable_schemeDeRham_of_isProper q
      ⟨inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
        inferInstanceAs (QuasiCompact (𝟙 _))⟩
  let Z := (Prestack.schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hZ : IsIso Z.proj := isIso_proj_schemeDeRham_final
  let b : point k ⟶ Z :=
    ObjectProperty.homMk (Over.homMk (@inv _ _ _ _ Z.proj hZ) (@IsIso.inv_hom_id _ _ _ _ Z.proj hZ))
  have hb : IsPointwiseEquivalence b :=
    isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points b) := @IsIso.inv_isIso _ _ _ _ Z.proj hZ
      MorphismProperty.rlp_of_isIso _ _)
  refine hq.of_square (isPointwiseEquivalence_id _) hb
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  exact (cancel_mono Z.proj).1
    ((Hom.points_proj (𝟙 _ ≫ (Prestack.schemeDeRham k).map q)).trans
      (Hom.points_proj (toPoint (schemePrestack X).deRham ≫ b)).symm)

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {W Z : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  isTriangulatedRightColours isTriangulatedColours commShiftPullback hasCoproductsColours
  isTriangulated_pullbackColourMap preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- **Direct images along smooth proper schemes see compact sheaves**: let `A` on `W` be the direct
image of a sheaf `G` on the product of `W` with the de Rham prestack of a smooth proper scheme. If
the exterior products of a compact sheaf `C` with crystals have no maps to `G`, then `C` has no maps
to `A`. -/
theorem subsingleton_hom_of_exterior (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] {w : Z ⟶ W} {p : Z ⟶ (schemePrestack X).deRham} (hZ : IsIso (prod.lift w p))
    {G : ColoursQCoh hm Z} {A : ColoursQCoh hm W} {ζ : G ⟶ (pullbackColourMap hm w).obj A}
    (hζ : (pullbackColourMap hm w).IsUniversalArrowTo ζ) {C : ColoursQCoh hm W}
    (hC : factorsFiniteSums.{u} (ColoursQCoh hm W) C)
    (h : ∀ N : ColoursQCoh hm (schemePrestack X).deRham,
      Subsingleton ((pullbackColourMap hm w).obj C ⊗ (pullbackColourMap hm p).obj N ⟶ G)) :
    Subsingleton (C ⟶ A) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hw : IsUniversallyLeftAdjointable w :=
    (isUniversallyLeftAdjointable_toPoint_deRham X).of_isPullback (a := p) (g := toPoint W)
      (schemePrestack X).deRham.property (isPullback_points_of_isIso hZ)
  let w' := pullbackColourMap hm w
  let p' := pullbackColourMap hm p
  have : w'.IsRightAdjoint := isRightAdjoint_colourPullback hm hw
  let adj := Adjunction.ofIsRightAdjoint w'
  let _ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have : w'.leftAdjoint.IsTriangulated := adj.isTriangulated_leftAdjoint
  let Φ := p' ⋙ tensorRight G ⋙ w'.leftAdjoint
  obtain ⟨Y, q, hq, Q, E, ⟨_⟩, hQ⟩ := exists_dualityCover_schemeDeRham hm X
  obtain ⟨L, N, -, hdet, hN⟩ := hQ.exists_generators (E := E) hq
  let S l := (hoToColours hm (schemePrestack X).deRham).obj (hoObj (N l))
  have h₁ (l) : factorsFiniteSums.{u} _ (S l) := by
    obtain ⟨P, P', η, ⟨_⟩, hη⟩ := hN l
    exact hη.factorsFiniteSums (Triangulated.factorsFiniteSums_obj (tensorRightAdjunction Q E)
      (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack P' P))
  let q' := pullbackColourMap hm q
  have : q'.IsRightAdjoint := isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let adjq := Adjunction.ofIsRightAdjoint q'
  have h₂ {M V : _} {B : ColoursQCoh hm W} (e : M ≅ V) {ξ : V ⟶ w'.obj B}
      (hξ : w'.IsUniversalArrowTo ξ) : Nonempty (w'.leftAdjoint.obj M ≅ B) :=
    LanglandsTheory.nonempty_iso_of_universalArrows (adj.isUniversalArrowTo_unit M)
      (η' := e.hom ≫ ξ) fun D => by
        refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
          (e.symm.homFromEquiv.bijective.comp (hξ D))
        simp
  have h₃ (l) (n : ℤ) : Subsingleton (C ⟶ Φ.obj ((S l)⟦n⟧)) := by
    obtain ⟨P, P', η, ⟨_⟩, hη⟩ := hN l
    let N₀ := q'.leftAdjoint.obj P
    let η₀ : P ⟶ q'.obj N₀ := adjq.unit.app P
    have hη₀ : q'.IsUniversalArrowTo η₀ := adjq.isUniversalArrowTo_unit P
    obtain ⟨A₀, θ, hθ⟩ := exists_couniversal_of_isPerfectCover (P' := P') hq hη₀ hZ G
    obtain ⟨ζ₀, hζ₀⟩ := hQ.exists_isUniversalArrowTo hq hη₀ hη hZ hθ
    obtain ⟨e⟩ : Nonempty (Φ.obj (S l) ≅ A₀) := h₂ (β_ _ _) hζ₀
    let i : (w'.obj C) ⊗ p'.obj (N₀⟦-n⟧) ≅ w'.obj (C⟦-n⟧) ⊗ p'.obj N₀ :=
      whiskerLeftIso _ ((p'.commShiftIso (-n)).app N₀) ≪≫ β_ _ _ ≪≫
        ((tensorRight (w'.obj C)).commShiftIso (-n)).app (p'.obj N₀) ≪≫
        (shiftFunctor _ (-n)).mapIso (β_ _ _) ≪≫
        (((tensorRight (p'.obj N₀)).commShiftIso (-n)).app (w'.obj C)).symm ≪≫
        whiskerRightIso ((w'.commShiftIso (-n)).app C).symm _
    have h₄ : Subsingleton (C⟦-n⟧ ⟶ A₀) :=
      (Equiv.ofBijective _ (hθ (C⟦-n⟧))).subsingleton_congr.2
        (i.homFromEquiv.subsingleton_congr.1 (h _))
    let e' : Φ.obj ((S l)⟦n⟧) ≅ A₀⟦n⟧ := (Φ.commShiftIso n).app (S l) ≪≫ (shiftFunctor _ n).mapIso e
    refine e'.homToEquiv.subsingleton_congr.2 ⟨fun f g => (shiftFunctor _ (-n)).map_injective ?_⟩
    exact (cancel_mono (shiftShiftNeg A₀ n).hom).1 (Subsingleton.elim _ _)
  obtain ⟨_, hX⟩ := RankOne.exists_isPresentable_qcoh_deRham_schemePrestack (k := k) X
  have := locallySmallColours_of_isPresentable hm hX
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) Φ :=
    have : PreservesColimitsOfShape (Discrete J) w'.leftAdjoint := inferInstance
    comp_preservesColimitsOfShape _ _
  have h₄ (M) : Subsingleton (C ⟶ Φ.obj M) := by
    have h₅ := bijective_of_compact_generators (G := Φ) (H := Φ) (X := C)
      (Y := (0 : ColoursQCoh hm W)) (t := fun _ => 0)
      (fun _ _ => zero_comp.symm) hC (fun _ _ _ _ => ⟨∅, (isZero_zero _).eq_of_src _ _⟩) S
      (fun l n => CompactLocalizing.finitelySupported_of_factorsFiniteSums
        (ObjectProperty.le_shift _ n _ (h₁ l)))
      (fun M hM => ?_) (fun l n => ⟨fun f g _ => (h₃ l n).elim f g, fun f =>
        ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩) M
    · exact ⟨fun f g => h₅.1 rfl⟩
    · let F := hoToColours hm (schemePrestack X).deRham
      have : F.IsEquivalence := isEquivalence_underlyingToColours _
      refine (Tori.isZero_obj_of_isEquivalence F (hdet (F.objPreimage M) fun l => ⟨fun f g =>
        F.map_injective ((cancel_mono (F.objObjPreimageIso M).hom).1 ?_)⟩)).of_iso
          (F.objObjPreimageIso M).symm
      exact (cancel_epi ((shiftFunctorZero _ ℤ).app (S l)).hom).1
        ((hM l 0 _).trans (hM l 0 _).symm)
  obtain ⟨e⟩ : Nonempty (Φ.obj (𝟙_ _) ≅ A) :=
    h₂ (whiskerRightIso (Functor.Monoidal.εIso p').symm G ≪≫ λ_ G) hζ
  exact e.homToEquiv.subsingleton_congr.1 (h₄ _)

end SatakeTheory.CoarseFunctor.Vanishing

end
