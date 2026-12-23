import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImagePush
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CompactWords
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LeftAdjointValues

/-!
# Bounds for words of labels

Let a Langlands functor with left adjoint `e` kill the part of negative degrees of the values of the
representations at the points of the curve.  Then there is one bound for the values of `e` at the
words in a crystal, some moving labels and any label at a point.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_labelWords`: words of compact crystals are compact.
* `SatakeTheory.MainEquivalence.exists_forall_le_leftAdjoint_labelWords`: one bound for all labels at
  the point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands
  MonoidalCategory Triangulated SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

namespace CategoryTheory

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- **The projection formula** for an object with a dual. -/
theorem Adjunction.nonempty_tensorLeft_comp_iso {I : C ⥤ D} {F : D ⥤ C} [F.Monoidal] (a : I ⊣ F)
    (A A' : D) [ExactPairing A' A] : Nonempty (tensorLeft (F.obj A) ⋙ I ≅ I ⋙ tensorLeft A) :=
  have := Functor.Monoidal.mapExactPairing F A' A
  ⟨(((tensorLeftAdjunction (F.obj A') (F.obj A)).comp a).ofNatIsoRight
    (Functor.Monoidal.commTensorLeft F A')).leftAdjointUniq (a.comp (tensorLeftAdjunction A' A))⟩

/-- The product of a tuple of objects with duals has a dual. -/
theorem exists_exactPairing_tensorTuple {n : ℕ} {A : Fin n → C}
    (hA : ∀ j, ∃ A', Nonempty (ExactPairing A' (A j))) :
    ∃ B, Nonempty (ExactPairing B (tensorTuple A)) := by
  induction n with
  | zero => exact ⟨𝟙_ C, ⟨exactPairingUnit⟩⟩
  | succ n ih =>
    obtain ⟨B, ⟨_⟩⟩ := ih fun j => hA j.succ
    obtain ⟨A', ⟨_⟩⟩ := hA 0
    exact ⟨B ⊗ A', ⟨inferInstanceAs (ExactPairing (B ⊗ A') (A 0 ⊗ tensorTuple fun j => A j.succ))⟩⟩

end CategoryTheory

namespace SatakeTheory.MainEquivalence

section Colours

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours
  commShiftPullback isTriangulated_pullbackColourMap Tori.preservesCoproducts_pullbackColourMap
  monoidalPreadditiveColours commShiftLeftColours isTriangulatedLeftColours
  Tori.preservesCoproducts_tensorLeft

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T Y Z : Prestack k}

/-- **Integrals of compact sheaves**, times a sheaf with a dual, are compact. -/
theorem compactColours_integral {I : ColoursQCoh hm Z ⥤ ColoursQCoh hm T} {p : Z ⟶ T}
    (a : I ⊣ pullbackColourMap hm p) {q : Z ⟶ Y} {S : ColoursQCoh hm Z ⥤ ColoursQCoh hm Y}
    (b : pullbackColourMap hm q ⊣ S) (hS : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) S)
    {W W' : ColoursQCoh hm Z} [ExactPairing W' W] {C : ColoursQCoh hm Y}
    (hC : compactColours hm Y C) :
    compactColours hm T (I.obj (W ⊗ (pullbackColourMap hm q).obj C)) := by
  rw [compactColours_eq] at hC ⊢
  have := b.right_adjoint_additive
  exact factorsFiniteSums_obj ((b.comp (tensorLeftAdjunction W' W)).comp a) hC

end Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {BG : Prestack k}

/-- Inverse images of sheaves with duals have duals. -/
theorem exists_exactPairing_colourPullback {Y : Prestack k} (f : Y ⟶ BG) {A : sheafColours BG}
    (hA : ∃ W, Nonempty (ExactPairing A W)) :
    ∃ W, Nonempty (ExactPairing W ((LanglandsSpectral.colourPullback f).obj A)) := by
  obtain ⟨W, ⟨_⟩⟩ := hA
  have := BraidedCategory.exactPairing_swap A W
  exact ⟨_, ⟨Functor.Monoidal.mapExactPairing (LanglandsSpectral.colourPullback f) W A⟩⟩

/-- The sheaf of a product, by the class of a factor. -/
theorem nonempty_ofSheafColours_tensor_iso {Y : Prestack k} (A K : sheafColours Y) :
    Nonempty ((ofSheafColours Y).obj (A ⊗ K) ≅
      (hoTensor (toSkeleton A)).obj ((ofSheafColours Y).obj K)) := by
  have := quasicategory_qcoh Y
  have := InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  have : (toSheafColours Y).IsEquivalence := this
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso A
  let e := (toSheafColours Y).asEquivalence
  exact ⟨e.inverse.mapIso (β_ A K ≪≫ whiskerRightIso (e.counitIso.app K).symm A ≪≫
    i.app (e.inverse.obj K)) ≪≫ (e.unitIso.app _).symm⟩

/-- Integrals of compact crystals over tuples of points, times a sheaf with a dual, are compact. -/
theorem factorsFiniteSums_integrate [IsProper X.hom] (hY : IsPerfectArtinStack (localSystems X BG))
    {n : ℕ} {W W' : sheafColours (prod (localSystems X BG) (pointTuples X n))} [ExactPairing W' W]
    {C : sheafColours (pointTuples X n)} (hC : compactCrystals X n C) :
    factorsFiniteSums.{u} _ ((ofSheafColours _).obj ((integrate X (localSystems X BG) _).obj
      (W ⊗ (LanglandsSpectral.colourPullback (prod.snd _ _)).obj C))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨S, b, hS, -⟩ := exists_pushforward_prodSnd (hm := hm) hY (pointTuples X n)
  exact compactColours_integral (hm := hm) (integrateAdjunction X (localSystems X BG) _) b hS
    (W := W) (W' := W') hC

/-- **Words of compact crystals** in labels with dualisable values are compact. -/
theorem factorsFiniteSums_labelWords [IsProper X.hom] {𝒱 𝒲 : Type*} [Category* 𝒱]
    [MonoidalCategory 𝒱] [Category* 𝒲] {V : 𝒱 ⥤ sheafColours BG} {E : 𝒲 ⥤ 𝒱}
    (hY : IsPerfectArtinStack (localSystems X BG))
    (hV : ∀ U, ∃ W, Nonempty (ExactPairing (V.obj U) W)) {n : ℕ} (L : 𝒱 × (Fin n → 𝒲))
    {C : sheafColours (pointTuples X n)} (hC : compactCrystals X n C) :
    factorsFiniteSums.{u} _ ((ofSheafColours _).obj ((labelWords x V E n).obj (L, C))) := by
  obtain ⟨A, ⟨_⟩⟩ := exists_exactPairing_colourPullback
    (prod.fst (localSystems X BG) (pointTuples X n) ≫ evaluationAt x BG) (hV L.1)
  obtain ⟨B, ⟨_⟩⟩ := exists_exactPairing_tensorTuple fun j =>
    exists_exactPairing_colourPullback (universalValue X BG j) (hV (E.obj (L.2 j)))
  exact factorsFiniteSums_integrate hY (W' := B ⊗ A) (W := (LanglandsSpectral.colourPullback
    (prod.fst _ _ ≫ evaluationAt x BG)).obj (V.obj L.1) ⊗ tensorTuple fun j =>
      (LanglandsSpectral.colourPullback (universalValue X BG j)).obj (V.obj (E.obj (L.2 j)))) hC

attribute [local instance] uniqueLabels

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (ht : ∀ A, factorsFiniteSums.{u} _ A → ∃ n, t.IsLE A n)
  (hex : ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG' : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
    IsColourValue hS.1 hG' b → ∀ p (O : RepresentationSheaf X η) F, t.ge 0 F →
      IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj ((t.truncLT 0).obj
          ((StableHomotopy.map _ _ (actionAtPoint b p O.1)).obj F))))

include hG hGd hη hc hc' adj ht hex in
/-- **One bound** for the words in a crystal, some moving labels and any label at a point. -/
theorem exists_forall_le_leftAdjoint_labelWords {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
    (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U))) {𝒲 : Type*}
    [Category* 𝒲] {E : 𝒲 ⥤ FDComod.{u, u} k Hd} {n : ℕ} (W : Fin n → 𝒲)
    {C : sheafColours (pointTuples X n)} (hC : compactCrystals X n C) :
    ∃ a, ∀ U, t.le a (e.obj ((ofSheafColours _).obj ((labelWords x V E n).obj ((U, W), C)))) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hV' U : ∃ W, Nonempty (ExactPairing (V.obj U) W) := by
    obtain ⟨W, -, hW⟩ := exists_exactPairing_of_isRepresentationClass hη U
    exact ⟨_, hW (hV U) (hV W)⟩
  -- the integral of the moving values and the crystal, which is compact
  obtain ⟨B, ⟨_⟩⟩ := exists_exactPairing_tensorTuple fun j =>
    exists_exactPairing_colourPullback (universalValue X BG j) (hV' (E.obj (W j)))
  let T := tensorTuple fun j =>
    (LanglandsSpectral.colourPullback (universalValue X BG j)).obj (V.obj (E.obj (W j)))
  let M := T ⊗ (LanglandsSpectral.colourPullback (prod.snd _ _)).obj C
  let K := (ofSheafColours _).obj ((integrate X (localSystems X BG) _).obj M)
  have hK : factorsFiniteSums.{u} _ K := factorsFiniteSums_integrate
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) (W' := B) hC
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_qcoh (localSystems X BG)
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_halfTwisted L)
    (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c) :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_halfTwisted L) fun S hS =>
      (preservesSmallColimits_iff _).1 hc _ fun _ => hS
  obtain ⟨a, ha⟩ := ht _ (Triangulated.factorsFiniteSums_obj adj hK)
  refine ⟨a, fun U => ?_⟩
  -- the word is the product with the value at the fixed point
  let A := (LanglandsSpectral.colourPullback (evaluationAt x BG)).obj (V.obj U)
  obtain ⟨A', ⟨_⟩⟩ := exists_exactPairing_colourPullback (evaluationAt x BG) (hV' U)
  obtain ⟨i⟩ := (integrateAdjunction X (localSystems X BG)
    (ULift.{u} (Fin n))).nonempty_tensorLeft_comp_iso A A'
  have hA : (LanglandsSpectral.colourPullback (prod.fst _ (pointTuples X n) ≫
      evaluationAt x BG)).obj (V.obj U) = (LanglandsSpectral.colourPullback (prod.fst _ _)).obj A :=
    colourPullback_obj_of_comp rfl _
  obtain ⟨j⟩ := nonempty_ofSheafColours_tensor_iso A ((integrate X (localSystems X BG) _).obj M)
  have h := le_leftAdjoint_evaluation hG hGd hη hS hc hc' adj hex x ha.le (hV U)
  rw [← toSkeleton_colourPullback] at h
  refine (t.le a).prop_of_iso (e.mapIso (?_ ≪≫ j).symm) h
  exact (ofSheafColours _).mapIso ((integrate X (localSystems X BG) _).mapIso
    (whiskerRightIso (whiskerRightIso (eqToIso hA) T) _ ≪≫ α_ _ _ _) ≪≫ i.app M)

end SatakeTheory.MainEquivalence

end
