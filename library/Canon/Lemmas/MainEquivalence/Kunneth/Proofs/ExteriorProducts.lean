import Canon.Lemmas.MainEquivalence.Action.StableExterior
import Canon.Lemmas.MainEquivalence.Kunneth.FunctorSums
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CompactProducts
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Exterior products with a part of the sheaves

Let `T` be a prestack with a perfect cover.  We consider the exterior products of sheaves on `T`
with the objects of a full subcategory of the sheaves on a prestack `W`, closed under small
colimits, as functors of two variables between triangulated categories.  They satisfy a Künneth
formula, exterior products of compact objects are compact, and exterior products generate if they
detect zero objects.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main definitions and results

* `MainEquivalence.IsFullPart`: full subcategories closed under small colimits.
* `MainEquivalence.IsExteriorProduct`: the exterior products.
* `MainEquivalence.IsKunnethFamily`, `MainEquivalence.exists_isKunnethFamily`: the Künneth formula.
* `MainEquivalence.IsExteriorProduct.factorsFiniteSums_map₂`: compactness.
* `MainEquivalence.IsExteriorProduct.localizingClosure_products`: generation.
-/

universe u

open CategoryTheory Function Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor ExteriorProduct CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W T Z : Prestack k} {A B : SSet.{u + 1}}

/-- **A part of the sheaves**: a full subcategory closed under small colimits. -/
structure IsFullPart (hA : IsStableCategory A) (ι : A ⟶ (QCoh W : SSet.{u + 1})) : Prop where
  isCocomplete : SSet.IsCocomplete.{u} A
  preservesSmallColimits : SSet.PreservesSmallColimits.{u} ι
  full : (StableHomotopy.map hA (isStableCategory_qcoh W) ι).Full
  faithful : (StableHomotopy.map hA (isStableCategory_qcoh W) ι).Faithful

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Exterior products**: `b` is the exterior product of the sheaves on `T` with the objects of a
part `A` of the sheaves on `W`, with values in a part `B` of the sheaves on the product `Z`. -/
structure IsExteriorProduct (w : Z ⟶ W) (p : Z ⟶ T) (hA : IsStableCategory A)
    (hB : IsStableCategory B) (ιA : A ⟶ (QCoh W : SSet.{u + 1}))
    (ιB : B ⟶ (QCoh Z : SSet.{u + 1})) (b : (QCoh T : SSet.{u + 1}) ⊗ A ⟶ B) : Prop where
  isIso_lift : IsIso (prod.lift w p)
  comp_ι : ∃ m, (qcohMonoidal hm Z).IsTensorProduct m ∧ b ≫ ιB =
    lift (fst _ _ ≫ underlyingPullback p) (snd _ _ ≫ ιA ≫ underlyingPullback w) ≫ m
  left : IsFullPart hA ιA
  right : IsFullPart hB ιB
  preservesColimits : PreservesColimitsInEachVariable.{u} b
  compact (K : StableHomotopy hA) : factorsFiniteSums.{u} _ K →
    factorsFiniteSums.{u} _ ((StableHomotopy.map hA (isStableCategory_qcoh W) ιA).obj K)

/-- The exterior product of sheaves in the monoidal homotopy categories. -/
abbrev exteriorColours (w : Z ⟶ W) (p : Z ⟶ T) :
    ColoursQCoh hm T ⥤ ColoursQCoh hm W ⥤ ColoursQCoh hm Z :=
  pullbackColourMap hm p ⋙ curriedTensor _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (pullbackColourMap hm w)

/-- The objects of a part of the sheaves in the monoidal homotopy category. -/
abbrev partColours (hA : IsStableCategory A) (ι : A ⟶ (QCoh W : SSet.{u + 1})) :
    StableHomotopy hA ⥤ ColoursQCoh hm W :=
  StableHomotopy.map hA (isStableCategory_qcoh W) ι ⋙ toColours hm W

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable {hm} {w : Z ⟶ W} {p : Z ⟶ T} {hA : IsStableCategory A} {hB : IsStableCategory B}
  {ιA : A ⟶ (QCoh W : SSet.{u + 1})} {ιB : B ⟶ (QCoh Z : SSet.{u + 1})}
  {b : (QCoh T : SSet.{u + 1}) ⊗ A ⟶ B}

theorem IsFullPart.full_faithful_additive (h : IsFullPart hA ιA) : (partColours hm hA ιA).Full ∧
    (partColours hm hA ιA).Faithful ∧ (partColours hm hA ιA).Additive := by
  have := h.full
  have := h.faithful
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hA)
    (hD := isStableCategory_qcoh W) h.preservesSmallColimits
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- An object of a part of the sheaves is compact if it is a compact sheaf. -/
theorem IsFullPart.factorsFiniteSums (h : IsFullPart hA ιA) {K : StableHomotopy hA}
    (hK : factorsFiniteSums.{u} _ ((partColours hm hA ιA).obj K)) : factorsFiniteSums.{u} _ K := by
  obtain ⟨_, _, _⟩ := h.full_faithful_additive (hm := hm)
  have (J : Type u) : Limits.PreservesColimitsOfShape (Discrete J) (partColours hm hA ιA) :=
    have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (hC := hA)
      (hD := isStableCategory_qcoh W) h.isCocomplete h.preservesSmallColimits J
    inferInstance
  exact factorsFiniteSums_of_fullyFaithful hK

/-- Compact sheaves in the monoidal homotopy category. -/
theorem factorsFiniteSums_toColours {F : StableHomotopy (isStableCategory_qcoh T)}
    (hF : factorsFiniteSums.{u} _ F) : factorsFiniteSums.{u} _ ((toColours hm T).obj F) :=
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh T)
    (isCocomplete_qcoh T)
  have := Functor.additive_of_preserves_binary_products (toColours hm T).asEquivalence.inverse
  factorsFiniteSums_obj (toColours hm T).asEquivalence.toAdjunction hF

namespace IsExteriorProduct

variable (h : IsExteriorProduct hm w p hA hB ιA ιB b)

include h

/-- **Exterior products** in the monoidal homotopy categories. -/
theorem nonempty_exteriorColours_iso :
    Nonempty (StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b ⋙
        (Functor.whiskeringRight _ _ _).obj (partColours hm hB ιB) ≅
      toColours hm T ⋙ exteriorColours hm w p ⋙
        (Functor.whiskeringLeft _ _ _).obj (partColours hm hA ιA)) := by
  obtain ⟨m, hm', hb⟩ := h.comp_ι
  obtain ⟨t⟩ := nonempty_hoPair_tensor_iso hm' (underlyingPullback p) (ιA ≫ underlyingPullback w)
  have hb' : mapHo b ⋙ mapHo ιB = mapHo
      (lift (fst _ _ ≫ underlyingPullback p) (snd _ _ ≫ ιA ≫ underlyingPullback w) ≫ m) := by
    rw [← hb]
    exact (mapHo_comp b ιB).symm
  let δ : mapHo (ιA ≫ underlyingPullback w) ⋙ hoToColours hm Z ≅
      (mapHo ιA ⋙ hoToColours hm W) ⋙ pullbackColourMap hm w :=
    eqToIso (congrArg (· ⋙ hoToColours hm Z) (mapHo_comp ιA (underlyingPullback w))) ≪≫
      Functor.isoWhiskerLeft (mapHo ιA) (Tori.hoToColoursSquare hm w)
  let e := Functor.isoWhiskerLeft (hoPair _ _) (Functor.isoWhiskerRight (eqToIso hb')
    (hoToColours hm Z)) ≪≫ t.symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod (Tori.hoToColoursSquare hm p) δ) (tensor _)
  let i : Functor.curry.obj ((hoToColours hm T).prod (mapHo ιA ⋙ hoToColours hm W) ⋙
      (pullbackColourMap hm p).prod (pullbackColourMap hm w) ⋙ tensor _) ≅
        hoToColours hm T ⋙ exteriorColours hm w p ⋙
          (Functor.whiskeringLeft _ _ _).obj (mapHo ιA ⋙ hoToColours hm W) :=
    NatIso.ofComponents fun X => NatIso.ofComponents fun Y => Iso.refl _
  exact ⟨Functor.curry.mapIso e ≪≫ i⟩

theorem additive (M : StableHomotopy (isStableCategory_qcoh T)) :
    ((StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b).obj M).Additive := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map₂_obj (hA := isStableCategory_qcoh T)
    (hC := hA) (hD := hB) h.preservesColimits M
  infer_instance

/-- **Exterior products of compact sheaves are compact.** -/
theorem factorsFiniteSums_map₂ {Y : Prestack k} {q : Y ⟶ T} (hq : IsPerfectCover q)
    [LocallySmall.{u} (ColoursQCoh hm T)] {M : StableHomotopy (isStableCategory_qcoh T)}
    (hM : factorsFiniteSums.{u} _ M) {K : StableHomotopy hA} (hK : factorsFiniteSums.{u} _ K) :
    factorsFiniteSums.{u} _
      (((StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b).obj M).obj K) := by
  obtain ⟨e⟩ := h.nonempty_exteriorColours_iso
  exact h.right.factorsFiniteSums (hm := hm) ((factorsFiniteSums.{u} _).prop_of_iso
    ((e.app M).app K).symm (hq.factorsFiniteSums_exterior h.isIso_lift
      (factorsFiniteSums_toColours (h.compact K hK)) (factorsFiniteSums_toColours hM)))

end IsExteriorProduct

variable (hm) in
/-- **Künneth formula**: with every part of the sheaves on another prestack, the maps between the
exterior products are sums of exterior products with the maps of the family in one way. -/
def IsKunnethFamily {N M : StableHomotopy (isStableCategory_qcoh T)} {I : Type*}
    (f : I → (N ⟶ M)) : Prop :=
  ∀ {W Z : Prestack k} [LocallySmall.{u} (ColoursQCoh hm W)] {w : Z ⟶ W} {p : Z ⟶ T}
    {A B : SSet.{u + 1}} {hA : IsStableCategory A} {hB : IsStableCategory B}
    {ιA : A ⟶ (QCoh W : SSet.{u + 1})} {ιB : B ⟶ (QCoh Z : SSet.{u + 1})}
    {b : (QCoh T : SSet.{u + 1}) ⊗ A ⟶ B} (_ : IsExteriorProduct hm w p hA hB ιA ιB b)
    [∀ M, ((StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b).obj M).Additive] {K},
      factorsFiniteSums.{u} _ K → ∀ L,
        Bijective (sumMap (StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b) f K L)

variable (hm) in
/-- **Compact sheaves with maps in degree zero only** satisfy a Künneth formula. -/
theorem exists_isKunnethFamily {Y : Prestack k} {q : Y ⟶ T} (hq : IsPerfectCover q)
    (hT : IsUniversallyLeftAdjointable (toPoint T))
    {N M : StableHomotopy (isStableCategory_qcoh T)} (hN : factorsFiniteSums.{u} _ N)
    (hNM : MapsInDegreeZero N M) :
    ∃ (I : Type (u + 1)) (f : I → (N ⟶ M)), IsKunnethFamily hm f := by
  let E := toColours hm T
  let : E.CommShift ℤ := (chosenColours hm T).commShift
  have : E.Additive := inferInstance
  obtain ⟨I, f, hf⟩ := exists_bijective_exteriorSum hq hT
    (factorsFiniteSums_toColours (hm := hm) hN) (N := E.obj M) fun n hn f => by
      obtain ⟨g, hg⟩ := E.map_surjective (f ≫ (E.commShiftIso n).inv.app M)
      rw [hNM n hn g, E.map_zero] at hg
      exact (cancel_mono ((E.commShiftIso n).inv.app M)).1 (hg.symm.trans Limits.zero_comp.symm)
  refine ⟨I, fun i => E.preimage (f i),
    fun {W Z _ w p A B hA hB ιA ιB b} h _ K hK L => ?_⟩
  obtain ⟨e⟩ := h.nonempty_exteriorColours_iso
  obtain ⟨_, _, _⟩ := h.left.full_faithful_additive (hm := hm)
  obtain ⟨_, _, _⟩ := h.right.full_faithful_additive (hm := hm)
  have (M : ColoursQCoh hm T) : ((exteriorColours hm w p).obj M).Additive :=
    inferInstanceAs (pullbackColourMap hm w ⋙ tensorLeft ((pullbackColourMap hm p).obj M)).Additive
  have hE : (fun i => E.map (E.preimage (f i))) = f := funext fun i => E.map_preimage _
  have h' : Bijective (sumMap (exteriorColours hm w p) f ((partColours hm hA ιA).obj K)
      ((partColours hm hA ιA).obj L)) :=
    hf h.isIso_lift _ (factorsFiniteSums_toColours (h.compact K hK)) _
  rw [← hE] at h'
  exact (bijective_sumMap_iff e (fun i => E.preimage (f i)) K L).2 h'

section Generation

variable (h : IsExteriorProduct hm w p hA hB ιA ιB b) (hdet : ∀ F : StableHomotopy hB, (∀ M K
  (f : ((StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b).obj M).obj K ⟶ F), f = 0) →
    Limits.IsZero F) {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))}
  (hS : ∀ M, S.localizingClosure.{u} M)

include h hdet hS

/-- **Exterior products generate** if they detect zero objects. -/
theorem IsExteriorProduct.localizingClosure_products {Y : Prestack k} {q : Y ⟶ T}
    (hq : IsPerfectCover q) (hT : HasCompactGenerators.{u} (ColoursQCoh hm T))
    (hA' : HasCompactGenerators.{u} (StableHomotopy hA)) [LocallySmall.{u} (StableHomotopy hB)]
    (F : StableHomotopy hB) :
    (products (StableHomotopy.map₂ (isStableCategory_qcoh T) hA hB b) S).localizingClosure.{u}
      F := by
  have := hT.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh T)
    (isCocomplete_qcoh T)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hA) h.left.isCocomplete
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hB) h.right.isCocomplete
  choose _ _ using StableHomotopy.exists_isTriangulated_map₂_obj (hA := isStableCategory_qcoh T)
    (hC := hA) (hD := hB) h.preservesColimits
  choose _ _ using StableHomotopy.exists_isTriangulated_map₂_flip_obj
    (hA := isStableCategory_qcoh T) (hC := hA) (hD := hB) h.preservesColimits
  have := StableHomotopy.preservesCoproducts_map₂_flip_obj (hA := isStableCategory_qcoh T)
    (hC := hA) (hD := hB) h.preservesColimits (isCocomplete_qcoh T)
  have := StableHomotopy.preservesCoproducts_map₂_obj (hA := isStableCategory_qcoh T)
    (hD₀ := hA) (hD₁ := hB) h.preservesColimits h.left.isCocomplete
  exact MainEquivalence.localizingClosure_products hdet hT.of_colours hA'
    (fun M K hM hK => h.factorsFiniteSums_map₂ hq hM hK) hS F

end Generation

end MainEquivalence
