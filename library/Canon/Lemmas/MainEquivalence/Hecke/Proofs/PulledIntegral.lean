import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Canon.Lemmas.MainEquivalence.Hecke.CompactSums
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.MainEquivalence.Hecke.ShiftedVariables
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingIntegrals
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Integrals of pulled back half-twisted crystals

A half-twisted crystal on the bundles, pulled back to the bundles with a tuple of points of a smooth
projective curve, has an integral over the tuples: the tensor product with the homology of the power
of the curve.  It is a sum of shifts of the crystal, naturally.  So a natural transformation out of
these integrals that vanishes on the shifts of a compact object kills the maps from this object.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 3, 3.2.

## Main results

* `SatakeTheory.MainEquivalence.exists_constantTensor`: tensor products with complexes.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_constant`: the integrals.
* `SatakeTheory.MainEquivalence.comp_app_eq_zero_of_integral`: maps from compact objects.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor InfinityCat.Operators
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums comp_app_eq_zero_of_shifts)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Constants

variable {A B C D D₁ D₂ : SSet.{u}} {e : A ⊗ B ⟶ C} {i : C ⟶ D} {f : A ⟶ D₁} {g : B ⟶ D₂}
  {T : D₁ ⊗ D₂ ⟶ D} (he : e ≫ i = lift (fst _ _ ≫ f) (snd _ _ ≫ g) ≫ T)

include he

/-- The first variable is fixed. -/
theorem lift_const_id_comp (a : A _⦋0⦌) :
    (lift (SSet.const a) (𝟙 B) ≫ e) ≫ i = lift (SSet.const (f.app _ a)) g ≫ T := by
  rw [Category.assoc, he, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, SSet.const_comp,
    Category.id_comp]

/-- The second variable is fixed. -/
theorem lift_id_const_comp (b : B _⦋0⦌) :
    (lift (𝟙 A) (SSet.const b) ≫ e) ≫ i = lift f (SSet.const (g.app _ b)) ≫ T := by
  rw [Category.assoc, he, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, SSet.const_comp,
    Category.id_comp]

end Constants

section Units

variable {k : Type u} [Field k] [CharZero k]

/-- Tensor products with a unit sheaf. -/
theorem areNaturallyEquivalent_unit_tensor {Y : Prestack k} {T}
    (hT : (sheafTensor Y).IsTensorProduct T) {O : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = 1) {K : SSet.{u + 1}} (f : K ⟶ (QCoh Y : SSet.{u + 1})) :
    AreNaturallyEquivalent (lift (SSet.const O) f ≫ T) f := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh Y
  have h := (RK1.areNaturallyEquivalent_tensor_of_eq_one
    (isCoCartesianFamily_moduleFamilyProj k) hO hT).comp_left f
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h
  exact (areNaturallyEquivalent_tensor_comm hT _ _).trans h

/-- The structure sheaf pulls back to a unit sheaf. -/
theorem sheafClass_pullback_structureSheaf {Y Z : Prestack k} (f : Y ⟶ Z) :
    sheafClass ((underlyingPullback f).app _ (structureSheaf Z)) = 1 :=
  (congrArg sheafClass (Subtype.ext (pullback_structureSheaf f))).trans
    (Prestack.sheafClass_structureSheaf Y)

/-- **Half-twisted crystals have tensor products with complexes of vector spaces.** -/
theorem exists_constantTensor {B : ClassicalPrestack k} (L : StackLine B) {T}
    (hT : (sheafTensor (squareRootGerbe L).deRham).IsTensorProduct T) :
    ∃ b : (QCoh (point k) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L,
      b ≫ (halfTwisted L).ι = lift (fst _ _ ≫ underlyingPullback (toPoint _))
        (snd _ _ ≫ (halfTwisted L).ι) ≫ T ∧
      PreservesColimitsInEachVariable.{u} b ∧
      AreNaturallyEquivalent (lift (SSet.const (structureSheaf (point k))) (𝟙 _) ≫ b) (𝟙 _) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let W := (squareRootGerbe L).deRham
  obtain ⟨b, hb⟩ := exists_constantFamily (hq := hm) hT (fst _ (halfTwisted L : SSet.{u + 1}))
    (snd (QCoh (point k) : SSet.{u + 1}) _)
  have hr := preservesSmallColimits_underlyingPullback_field (toPoint W)
  have hι : SSet.PreservesSmallColimits.{u} (halfTwisted L).ι :=
    preservesSmallColimits_negatedSheaves_ι (gerbeCentre L) (gerbeCentre_mul_self L)
  have hP := preservesColimitsInEachVariable_qcoh_of_field hm W hT
  refine ⟨b, hb, ⟨fun F => Generation.preservesSmallColimits_of_comp_ι _ _ ?_, fun V =>
    Generation.preservesSmallColimits_of_comp_ι _ _ ?_⟩, areNaturallyEquivalent_of_comp_ι ?_⟩
  · have e : lift (underlyingPullback (toPoint W)) (SSet.const F.1) ≫ T =
        underlyingPullback (toPoint W) ≫ lift (𝟙 _) (SSet.const F.1) ≫ T := by
      rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
    exact Eq.mpr (congrArg _ ((lift_id_const_comp hb F).trans e))
      (PresentableObj.preservesSmallColimits_comp hr (hP.1 F.1))
  · have e : lift (SSet.const ((underlyingPullback (toPoint W)).app _ V)) (halfTwisted L).ι ≫ T =
        (halfTwisted L).ι ≫ lift (SSet.const ((underlyingPullback (toPoint W)).app _ V)) (𝟙 _) ≫
          T := by
      rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
    exact Eq.mpr (congrArg _ ((lift_const_id_comp hb V).trans e))
      (PresentableObj.preservesSmallColimits_comp hι (hP.2 _))
  · exact (congrArg₂ AreNaturallyEquivalent (lift_const_id_comp hb _) (Category.id_comp _)).mpr
      (areNaturallyEquivalent_unit_tensor hT (sheafClass_pullback_structureSheaf _) _)

end Units

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))} {ι : Type u}
  [Finite ι]

section Exterior

variable {T₀} (hT₀ : (sheafTensor (squareRootGerbe L).deRham).IsTensorProduct T₀)
  {b : (QCoh (point k) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  (hb : b ≫ (halfTwisted L).ι = lift (fst _ _ ≫ underlyingPullback (toPoint _))
    (snd _ _ ≫ (halfTwisted L).ι) ≫ T₀)

include hT₀ hb

variable (ι) in
omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]
  [Algebra.FiniteType k H] [Finite ι] in
/-- **Exterior products with sheaves on the tuples**: pullbacks of tensor products with complexes
are exterior products with constant sheaves. -/
theorem exists_exteriorTensor {T₁}
    (hT₁ : (sheafTensor ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T₁) :
    ∃ e : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X ι),
      e ≫ (halfTwistedProd L (pointsStack X ι)).ι =
        lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
          (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫
            (halfTwistedProd L (pointsStack X ι)).ι) ≫ T₁ ∧
      AreNaturallyEquivalent (b ≫ halfTwistedFst L (pointsStack X ι))
        (underlyingPullback (toPoint (tuplesDeRham X ι)) ▷ _ ≫ e) ∧
      AreNaturallyEquivalent (lift (SSet.const (structureSheaf (tuplesDeRham X ι))) (𝟙 _) ≫ e)
        (halfTwistedFst L (pointsStack X ι)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let W := (squareRootGerbe L).deRham
  let Y := tuplesDeRham X ι
  let P := halfTwistedFst L (pointsStack X ι)
  let w : ((squareRootGerbe L).prod (pointsStack X ι)).deRham ⟶ W :=
    Tori.bundlePart X (squareRootGerbe L) ι
  let q : ((squareRootGerbe L).prod (pointsStack X ι)).deRham ⟶ Y :=
    Tori.tuplePart (squareRootGerbe L) ι
  obtain ⟨e, he⟩ := exists_exteriorFamily (hq := hm) (L := L) hT₁
    (fst (QCoh Y : SSet.{u + 1}) (halfTwisted L : SSet.{u + 1})) (snd _ _ ≫ P)
  rw [Category.assoc] at he
  refine ⟨e, he, ?_, ?_⟩
  · have a : underlyingPullback (toPoint Y) ≫ underlyingPullback q =
        underlyingPullback (toPoint W) ≫ underlyingPullback w :=
      (Prestack.underlyingPullback_comp _ _).symm.trans ((congrArg underlyingPullback
        (toPoint_ext _ _)).trans (Prestack.underlyingPullback_comp _ _))
    refine areNaturallyEquivalent_comp_of_tensor (hq := hm) (CoarseFunctor.halfTwistedFst_ι L _)
      hT₀ hT₁ hb ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans ?_))
    rw [comp_lift_assoc, whiskerRight_fst_assoc, a, whiskerRight_snd_assoc,
      CoarseFunctor.halfTwistedFst_ι, Category.assoc, Category.assoc]
    rfl
  · exact areNaturallyEquivalent_of_comp_ι ((congrArg (AreNaturallyEquivalent · _)
      (lift_const_id_comp he _)).mpr
        (areNaturallyEquivalent_unit_tensor hT₁ (sheafClass_pullback_structureSheaf q) _))

include hG

/-- **Exterior products with a half-twisted crystal** keep universal arrows to constant sheaves on
the tuples of points. -/
theorem isUniversalArrowTo_exteriorTensor {T₁}
    (hT₁ : (sheafTensor ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T₁)
    {e : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (he : e ≫ (halfTwistedProd L (pointsStack X ι)).ι =
      lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
        (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫
          (halfTwistedProd L (pointsStack X ι)).ι) ≫ T₁)
    {I : sheafColours (tuplesDeRham X ι) ⥤
      StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))}
    (ε : I ⋙ toSheafColours (tuplesDeRham X ι) ≅ 𝟭 _)
    {I₀ : sheafColours (point k) ⥤ StableHomotopy (isStableCategory_qcoh (point k))}
    (ε₀ : I₀ ⋙ toSheafColours (point k) ≅ 𝟭 _) {F : HoHalfTwisted L}
    (ν : colourPullback (toPoint (tuplesDeRham X ι)) ⋙ I ⋙
        (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) e).flip.obj F ≅
      (I₀ ⋙ (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) b).flip.obj F) ⋙ hoHalfTwistedFst L (pointsStack X ι))
    {N : sheafColours (tuplesDeRham X ι)} {H : sheafColours (point k)}
    {h : N ⟶ (colourPullback (toPoint (tuplesDeRham X ι))).obj H}
    (hh : (colourPullback (toPoint (tuplesDeRham X ι))).IsUniversalArrowTo h) :
    (hoHalfTwistedFst L (pointsStack X ι)).IsUniversalArrowTo
      (((StableHomotopy.map₂ _ _ _ e).map (I.map h)).app F ≫ ν.hom.app H) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let W := (squareRootGerbe L).deRham
  let Q := ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  let w : Q ⟶ W := Tori.bundlePart X (squareRootGerbe L) ι
  have h₀ := isStableCategory_halfTwisted L
  have h₁ := isStableCategory_halfTwistedProd L (pointsStack X ι)
  obtain ⟨F, rfl⟩ : ∃ F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj F' = F :=
    HomotopyCategory.mk_surjective F
  have hP₀ := full_faithful_partColours (hS := h₀) rfl
  have hP₁ := full_faithful_partColours (hS := h₁) rfl
  have := hP₀.1
  have := hP₀.2
  have := hP₁.1
  have := hP₁.2
  obtain ⟨_, hL'⟩ := (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have : LocallySmall.{u} (sheafColours W) := locallySmallColours_of_isPresentable (hm := hm) hL'
  have hι := CoarseFunctor.halfTwistedFst_ι L (pointsStack X ι)
  obtain ⟨π⟩ := nonempty_partColours_iso (hS := h₁) (hR := h₀) hι
  let x := (toSheafColours W).obj (hoObj F.1)
  have hx : (toSheafColours Q).obj (hoObj ((halfTwistedFst L (pointsStack X ι)).app _ F).1) =
      (colourPullback w).obj x :=
    congrArg (fun f : (halfTwisted L : SSet.{u + 1}) ⟶ _ =>
      (toSheafColours Q).obj (hoObj (f.app _ F))) hι
  obtain ⟨u⟩ := nonempty_partColours_tensor_iso (hS := h₁) ε hT₁
    (f := Tori.tuplePart (squareRootGerbe L) ι)
    (K := ((halfTwistedFst L (pointsStack X ι)).app _ F).1) (lift_id_const_comp he F)
  obtain ⟨g⟩ := nonempty_partColours_tensor_iso (hS := h₀) ε₀ hT₀
    (f := toPoint W) (K := F.1) (lift_id_const_comp hb F)
  rw [hx] at u
  refine isUniversalArrowTo_of_fullyFaithful (.ofFullyFaithful (partColours h₀))
    (.ofFullyFaithful (partColours h₁)) π ?_
  exact isUniversalArrowTo_constant_comp
    (isPullback_bundlePart (X := X) (squareRootGerbe L)).flip x π
    (F := I ⋙ (StableHomotopy.map₂ _ h₀ h₁ e).flip.obj (hoObj F))
    (L := I₀ ⋙ (StableHomotopy.map₂ _ h₀ h₀ b).flip.obj (hoObj F)) ν
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft I
      (eqToIso (StableHomotopy.map₂_flip_obj e F))) (partColours h₁) ≪≫ u)
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft I₀
      (eqToIso (StableHomotopy.map₂_flip_obj b F))) (partColours h₀) ≪≫ g) hh

/-- **Integrals of pulled back half-twisted crystals** are tensor products with one complex,
naturally. -/
theorem exists_isUniversalArrowTo_constant :
    ∃ (C : StableHomotopy (isStableCategory_qcoh (point k)))
      (η : hoHalfTwistedFst L (pointsStack X ι) ⟶
        (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwisted L) b).obj C ⋙ hoHalfTwistedFst L (pointsStack X ι)),
      ∀ F, (hoHalfTwistedFst L (pointsStack X ι)).IsUniversalArrowTo (η.app F) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let W := (squareRootGerbe L).deRham
  let Q := ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  let Y := tuplesDeRham X ι
  let P := halfTwistedFst L (pointsStack X ι)
  let w : Q ⟶ W := Tori.bundlePart X (squareRootGerbe L) ι
  let q : Q ⟶ Y := Tori.tuplePart (squareRootGerbe L) ι
  have h₀ := isStableCategory_halfTwisted L
  have h₁ := isStableCategory_halfTwistedProd L (pointsStack X ι)
  have hY := isStableCategory_qcoh Y
  have hp := isStableCategory_qcoh (point k)
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hm Q)
  obtain ⟨e, he, e₁, e₂⟩ := exists_exteriorTensor ι hT₀ hb hT₁
  -- the functors of two variables
  let I := toSheafColours Y
  let I₀ := toSheafColours (point k)
  have : I.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  have : I₀.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  let p := hoHalfTwistedFst L (pointsStack X ι)
  let B := StableHomotopy.map₂ hp h₀ h₀ b
  let E := StableHomotopy.map₂ hY h₀ h₁ e
  let R := StableHomotopy.map hp hY (underlyingPullback (toPoint Y))
  obtain ⟨α⟩ := StableHomotopy.nonempty_map₂_iso (hA := hp) (hC := h₀) (hD := h₁) e₁
  rw [StableHomotopy.map₂_comp (hD := h₀), StableHomotopy.map₂_whiskerRight (hA := hY)] at α
  obtain ⟨β⟩ := StableHomotopy.nonempty_iso (hC := h₀) (hD := h₁) e₂
  rw [← StableHomotopy.map₂_obj (hA := hY)] at β
  let δ : colourPullback (toPoint Y) ⋙ I.inv ≅ I₀.inv ⋙ R :=
    Functor.isoWhiskerRight I₀.asEquivalence.counitIso.symm
        (colourPullback (toPoint Y) ⋙ I.inv) ≪≫
      Functor.isoWhiskerLeft I₀.inv (Functor.isoWhiskerRight
        (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (toPoint Y))) I.inv ≪≫
          Functor.isoWhiskerLeft R I.asEquivalence.unitIso.symm)
  let ν : colourPullback (toPoint Y) ⋙ I.inv ⋙ E ≅
      (I₀.inv ⋙ B) ⋙ (Functor.whiskeringRight _ _ _).obj p :=
    Functor.isoWhiskerRight δ E ≪≫ Functor.isoWhiskerLeft I₀.inv α.symm
  -- the universal arrow
  have : (colourPullback (toPoint Y)).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine ι)
  let adj := Adjunction.ofIsRightAdjoint (colourPullback (toPoint Y))
  let N := I.obj (hoObj (structureSheaf Y))
  let H₀ := (colourPullback (toPoint Y)).leftAdjoint.obj N
  let t : p ≅ (I.inv ⋙ E).obj N :=
    β.symm ≪≫ E.mapIso (I.asEquivalence.unitIso.app (hoObj (structureSheaf Y)))
  refine ⟨I₀.inv.obj H₀, t.hom ≫ (I.inv ⋙ E).map (adj.unit.app N) ≫ ν.hom.app H₀, fun F => ?_⟩
  refine (Functor.IsUniversalArrowTo.precomp_iff (t.hom.app _) _).2 ?_
  let νF : colourPullback (toPoint Y) ⋙ I.inv ⋙ E.flip.obj F ≅
      (I₀.inv ⋙ B.flip.obj F) ⋙ p :=
    NatIso.ofComponents (fun K => (ν.app K).app F) fun f => congr_app (ν.hom.naturality f) F
  exact isUniversalArrowTo_exteriorTensor hG hT₀ hb hT₁ he I.asEquivalence.counitIso
    I₀.asEquivalence.counitIso νF (adj.isUniversalArrowTo_unit N)

end Exterior

include hG

/-- **Maps from compact objects to integrals of pullbacks.** A natural transformation out of the
integrals of pulled back half-twisted crystals kills the maps from a compact object if it vanishes
on the shifts of this object. -/
theorem comp_app_eq_zero_of_integral {J : HoHalfTwistedProd L (pointsStack X ι) ⥤ HoHalfTwisted L}
    (adj : J ⊣ hoHalfTwistedFst L (pointsStack X ι)) {Ψ : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {τ : hoHalfTwistedFst L (pointsStack X ι) ⋙ J ⟶ Ψ} {y : HoHalfTwisted L}
    (hy : factorsFiniteSums.{u} (HoHalfTwisted L) y) (hτ : ∀ m : ℤ, τ.app (y⟦m⟧) = 0)
    {F : HoHalfTwisted L} (f : y ⟶ J.obj ((hoHalfTwistedFst L (pointsStack X ι)).obj F)) :
    f ≫ τ.app F = 0 := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have h₀ := isStableCategory_halfTwisted L
  have hp := isStableCategory_qcoh (point k)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hm (squareRootGerbe L).deRham)
  obtain ⟨b, hb, hb', hb₁⟩ := exists_constantTensor L hT
  obtain ⟨C, η, hη⟩ := exists_isUniversalArrowTo_constant hG (ι := ι) hT hb
  let B := StableHomotopy.map₂ hp h₀ h₀ b
  obtain ⟨s, -⟩ := Functor.IsUniversalArrowTo.exists_natIso (Iso.refl _) hη
    (J' := hoHalfTwistedFst L (pointsStack X ι) ⋙ J)
    (η' := { app F := adj.unit.app _, naturality _ _ f := adj.unit.naturality _ })
    fun F => adj.isUniversalArrowTo_unit _
  -- the complex is a sum of shifts
  obtain ⟨O, hO, hs, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ := exists_scalars_structureSheaf_point hm
  have : HasCoproducts.{u} (StableHomotopy hp) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  let O' : StableHomotopy hp := O
  obtain ⟨I, n, i, ⟨hi⟩⟩ : ∃ (I : Type u) (n : I → ℤ) (i : ∀ j, O'⟦n j⟧ ⟶ C),
      Nonempty (IsColimit (Cofan.mk C i)) := by
    have : LocallySmall.{u} (StableHomotopy hp) := hs
    exact exists_isColimit_shifts (C := StableHomotopy hp) hρ hc hgen hsh C
  have a (n : ℤ) : Nonempty (B.obj (O'⟦n⟧) ≅ shiftFunctor (HoHalfTwisted L) n) := by
    obtain ⟨j⟩ := StableHomotopy.nonempty_map₂_shift_fst (hA := hp) (hC := h₀) (hD := h₀) hb'.1 O' n
    obtain ⟨j'⟩ := StableHomotopy.nonempty_iso (hC := h₀) (hD := h₀) hb₁
    have e : B.obj O' = StableHomotopy.map h₀ h₀ _ :=
      (congrArg B.obj hO).trans (StableHomotopy.map₂_obj b _)
    have e' : StableHomotopy.map h₀ h₀ (𝟙 _) = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
    exact ⟨j ≪≫ Functor.isoWhiskerRight (eqToIso e ≪≫ j' ≪≫ eqToIso e') _ ≪≫
      Functor.leftUnitor _⟩
  have := StableHomotopy.preservesCoproducts_map₂_flip_obj (hA := hp) (hC := h₀) (hD := h₀) hb'
    (isCocomplete_qcoh _) F I
  have h := comp_app_eq_zero_of_shifts hy (τ := s.hom ≫ τ)
    (fun m => by rw [NatTrans.comp_app, hτ, comp_zero]) (fun j => (a (n j)).some)
    (fun j => B.map (i j)) (isColimitCofanMkObjOfIsColimit (B.flip.obj F) _ i hi)
    (f ≫ s.inv.app F)
  rwa [NatTrans.comp_app, Category.assoc, s.inv_hom_id_app_assoc] at h

end SatakeTheory.MainEquivalence

end
