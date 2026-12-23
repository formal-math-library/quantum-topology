import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledAdjoints
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FibreAtPoint
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ValuesAtPoint

/-!
# Hecke actions at a point as functors

Sheaves on the spread of a classifying stack act at a point of the curve on half-twisted crystals
on bundles.  These functors are restrictions of actions over the curve, and restriction to the point
has a fully faithful left adjoint.  So tensor products act in turn, naturally, and dual
representations act by adjoint functors.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.nonempty_action_atConstant_iso`: actions restrict to points.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_comp_iso`: tensor products act in turn.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_iso_id`: structure sheaves act trivially.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_adjunction`: dual sheaves.
* `SatakeTheory.MainEquivalence.representationActions`: the actions of the representations.
* `SatakeTheory.MainEquivalence.exists_representationActions_comp_iso`: tensor products.
* `SatakeTheory.MainEquivalence.exists_representationActions_adjunction`: dual representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad Pretriangulated
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh SheafClasses)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- An exact functor `A` factors through an exact functor `I` that has a fully faithful left adjoint
and a section if its values at an object depend only on the value of `I`. -/
theorem nonempty_iso_comp_of_forall {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasZeroObject D] [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] {J : C ⥤ D} {I : D ⥤ C} [I.CommShift ℤ]
    [I.IsTriangulated] (adj : J ⊣ I) [IsIso adj.unit] {P : C ⥤ D} (e : P ⋙ I ≅ 𝟭 C) {A : D ⥤ C}
    [A.CommShift ℤ] [A.IsTriangulated] {B : C ⥤ C} [B.PreservesZeroMorphisms]
    (h : ∀ M, Nonempty (A.obj M ≅ B.obj (I.obj M))) (j : P ⋙ A ≅ B) : Nonempty (A ≅ I ⋙ B) := by
  obtain ⟨i⟩ := nonempty_iso_comp_of_isIso_unit adj e (B := A) fun {M N} f hf => by
    obtain ⟨Z, g, d, hT⟩ := distinguished_cocone_triangle f
    have h₁ := (Triangle.isZero₃_iff_isIso₁ _ (I.map_distinguished _ hT)).2 hf
    obtain ⟨i⟩ := h Z
    exact (Triangle.isZero₃_iff_isIso₁ _ (A.map_distinguished _ hT)).1
      ((B.map_isZero h₁).of_iso i)
  exact ⟨i.symm ≪≫ Functor.isoWhiskerLeft I j⟩

/-- Adjunctions descend along a functor that has a fully faithful left adjoint. -/
theorem nonempty_adjunction_of_comp_iso {C D : Type*} [Category* C] [Category* D] {J : C ⥤ D}
    {I : D ⥤ C} (adj : J ⊣ I) [IsIso adj.unit] {A A' : D ⥤ D} (h : A ⊣ A') {B B' : C ⥤ C}
    (i : A ⋙ I ≅ I ⋙ B) (i' : A' ⋙ I ≅ I ⋙ B') : Nonempty (B ⊣ B') := by
  have := adj.fullyFaithfulLOfIsIsoUnit.full
  have := adj.fullyFaithfulLOfIsIsoUnit.faithful
  have := adj.isLocalization'
  let _ : CatCommSq A I I B := ⟨i⟩
  let _ : CatCommSq A' I I B' := ⟨i'⟩
  exact ⟨h.localization I ((MorphismProperty.isomorphisms C).inverseImage I) I
    ((MorphismProperty.isomorphisms C).inverseImage I) B B'⟩

section Restriction

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : ClassicalPrestack k} (L : StackLine W) {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- Restriction of half-twisted crystals with a tuple of points to a fixed tuple. -/
abbrev hoAtConstant : HoHalfTwistedProd L (pointsStack X ι) ⥤ HoHalfTwisted L :=
  StableHomotopy.map _ _ (atConstant L x)

/-- Crystals pulled back from the bundles restrict to themselves, naturally. -/
theorem hoHalfTwistedFst_comp_hoAtConstant :
    hoHalfTwistedFst L _ ⋙ hoAtConstant L x = 𝟭 (HoHalfTwisted L) :=
  (StableHomotopy.map_comp _ _).symm.trans ((congrArg (StableHomotopy.map _ _)
    (halfTwistedFst_comp_atConstant L x)).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))

/-- Functors on half-twisted crystals are determined on restrictions. -/
theorem nonempty_iso_of_hoAtConstant {E : Type*} [Category* E] {F G : HoHalfTwisted L ⥤ E}
    (i : hoAtConstant L x ⋙ F ≅ hoAtConstant L x ⋙ G) : Nonempty (F ≅ G) := by
  let e : hoHalfTwistedFst L _ ⋙ hoAtConstant L x ≅ 𝟭 (HoHalfTwisted L) :=
    eqToIso (hoHalfTwistedFst_comp_hoAtConstant L x)
  exact ⟨F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.symm F ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e G ≪≫
      G.leftUnitor⟩

end Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

section Actions

variable (hb : IsColourValue hS hG b)
  {O O' O'' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))}

include hH hb

/-- The action of a sheaf, restricted to a point. -/
theorem nonempty_atConstant_action (ha : IsSheafAction hS hG O a)
    (M : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj ((atConstant L x).app _ (a.app _ M)) ≅
      hoObj ((actionAtPoint b x O).app _ ((atConstant L x).app _ M))) := by
  have h : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
    (crystalsToFibre hG (0 + 1)) (a ≫ crystalsToFibre hG (0 + 1)) := ha
  have e₁ : (SSet.const M : Δ[0] ⟶ _) ≫ SSet.const O ≫ fromSpreadSheaves X BG 0 ≫
      fibreMap S hS.choose _ = SSet.const ((fibreMap S hS.choose _).app _
        ((fromSpreadSheaves X BG 0).app _ O)) := by
    rw [← Category.assoc, SSet.comp_const]
    exact SSet.const_comp _ _
  have e₂ : (SSet.const M : Δ[0] ⟶ _) ≫ a ≫ crystalsToFibre hG (0 + 1) =
      SSet.const (a.app _ M) ≫ crystalsToFibre hG (0 + 1) := by
    rw [← Category.assoc, SSet.const_comp]
  exact nonempty_iso_actionAtPoint x hH hb
    ((congrArg₂ (IsAction χ hχ id · _ ·) e₁ e₂).mp (h.precomp (SSet.const M : Δ[0] ⟶ _)))

omit hb in
/-- Sheaves act by functors that preserve small colimits. -/
theorem preservesSmallColimits_of_isSheafAction (ha : IsSheafAction hS hG O a) :
    SSet.PreservesSmallColimits.{u} a := by
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))).quasicategory
  have h : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
    (𝟙 _ ≫ crystalsToFibre hG (0 + 1)) (a ≫ crystalsToFibre hG (0 + 1)) :=
      (Category.id_comp (crystalsToFibre hG (0 + 1))).symm ▸ ha
  exact preservesSmallColimits_of_isAction (hS := hS) hH
    (PresentableObj.preservesSmallColimits_id _) h

/-- **Actions of sheaves restrict to points**, naturally. -/
theorem nonempty_action_atConstant_iso (ha : IsSheafAction hS hG O a) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a ⋙ hoAtConstant L x ≅
      hoAtConstant L x ⋙ StableHomotopy.map _ _ (actionAtPoint b x O)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hP := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  have hC := isStableCategory_halfTwisted L
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hP) (hD := hP)
    (preservesSmallColimits_of_isSheafAction hH ha)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hP) (hD := hC)
    (preservesSmallColimits_atConstant L x)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hC)
    (preservesSmallColimits_actionAtPoint x O hH hb)
  obtain ⟨J, adj, _⟩ := exists_adjunction_atConstant x L
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hC)
    ((hb.areNaturallyEquivalent_action hL hA ha).comp_right (atConstant L x))
  let I := hoAtConstant L x
  let A := StableHomotopy.map hP hP a
  let B := StableHomotopy.map hC hC (actionAtPoint b x O)
  let P := hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))
  have h (M : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))) :
      Nonempty ((A ⋙ I).obj M ≅ B.obj (I.obj M)) := nonempty_atConstant_action hH x hb ha M.as.as
  have e : StableHomotopy.map hC hC
      (halfTwistedFst L (pointsStack X (Labels.{u} 0)) ≫ a ≫ atConstant L x) = P ⋙ A ⋙ I :=
    (StableHomotopy.map_comp (hD := hP) _ _).trans
      (congrArg (P ⋙ ·) (StableHomotopy.map_comp (hD := hP) _ _))
  exact nonempty_iso_comp_of_forall adj (eqToIso (hoHalfTwistedFst_comp_hoAtConstant L x)) h
    (eqToIso e.symm ≪≫ eqToIso (congrArg (StableHomotopy.map hC hC) (Category.assoc _ _ _).symm) ≪≫
      j.symm)

/-- **Tensor products of sheaves act in turn at a point.** -/
theorem nonempty_actionAtPoint_comp_iso (h : sheafClass O'' = sheafClass O * sheafClass O') :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint b x O'') ≅
      StableHomotopy.map _ (isStableCategory_halfTwisted L) (actionAtPoint b x O) ⋙
        StableHomotopy.map _ _ (actionAtPoint b x O')) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨a, ha⟩ := exists_isSheafAction hS hG hL hA O
  obtain ⟨a', ha'⟩ := exists_isSheafAction hS hG hL hA O'
  obtain ⟨a'', ha''⟩ := exists_isSheafAction hS hG hL hA O''
  obtain ⟨i⟩ := nonempty_action_atConstant_iso hH x hb ha
  obtain ⟨i'⟩ := nonempty_action_atConstant_iso hH x hb ha'
  obtain ⟨i''⟩ := nonempty_action_atConstant_iso hH x hb ha''
  obtain ⟨j⟩ := nonempty_action_comp_iso hH h ha ha' ha''
  exact nonempty_iso_of_hoAtConstant L x (i''.symm ≪≫ Functor.isoWhiskerRight j _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i' ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _)

variable (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
    ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
        (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

include hone

/-- **Structure sheaves act trivially at a point.** -/
theorem nonempty_actionAtPoint_iso_id (hO : sheafClass O = 1) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint b x O) ≅ 𝟭 _) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨a, ha⟩ := exists_isSheafAction hS hG hL hA O
  obtain ⟨i⟩ := nonempty_action_atConstant_iso hH x hb ha
  obtain ⟨j⟩ := nonempty_action_iso_id hH hone hO ha
  exact nonempty_iso_of_hoAtConstant L x (i.symm ≪≫ Functor.isoWhiskerRight j _ ≪≫
    Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)

/-- **Dual sheaves act by adjoint functors at a point.** -/
theorem nonempty_actionAtPoint_adjunction (V A : sheafColours BG) [ExactPairing V A]
    (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) (toSkeleton V))
    (hO' : sheafClass O' = pullbackClass (entryValue X BG ⟨0⟩) (toSkeleton A)) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint b x O) ⊣ StableHomotopy.map _ _ (actionAtPoint b x O')) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨a, ha⟩ := exists_isSheafAction hS hG hL hA O
  obtain ⟨a', ha'⟩ := exists_isSheafAction hS hG hL hA O'
  obtain ⟨i⟩ := nonempty_action_atConstant_iso hH x hb ha
  obtain ⟨i'⟩ := nonempty_action_atConstant_iso hH x hb ha'
  obtain ⟨h⟩ := nonempty_dualAdjunction hH hone ⟨0⟩ V A hO hO' ha ha'
  obtain ⟨J, adj, _⟩ := exists_adjunction_atConstant x L
  exact nonempty_adjunction_of_comp_iso adj h i i'

end Actions

section Representations

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}

/-- The actions of the representations at a point of the curve on half-twisted crystals. -/
abbrev representationActions (η : classifyingPoints k Hd ⟶ BG.obj)
    (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) (O : RepresentationSheaf X η) :
    HoHalfTwisted L ⥤ HoHalfTwisted L :=
  StableHomotopy.map _ _ (actionAtPoint b x O.1)

include hH in
/-- **Two representations act in turn at a point as their tensor product.** -/
theorem exists_representationActions_comp_iso (hη : IsClassifyingStack k Hd η)
    (hb : IsColourValue hS hG b) (O O' : RepresentationSheaf X η) :
    ∃ O'' : RepresentationSheaf X η, Nonempty (representationActions η b x O'' ≅
      representationActions η b x O ⋙ representationActions η b x O') := by
  obtain ⟨O, V, c, hc, hO⟩ := O
  obtain ⟨O', V', c', hc', hO'⟩ := O'
  obtain ⟨φ, hφ, hm⟩ := exists_representationClass hη
  obtain rfl := IsRepresentationClass.unique hη hc (hφ V)
  obtain rfl := IsRepresentationClass.unique hη hc' (hφ V')
  obtain ⟨O'', hO''⟩ := Prestack.exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (φ (V ⊗ V')))
  exact ⟨⟨O'', V ⊗ V', φ (V ⊗ V'), hφ (V ⊗ V'), hO''⟩,
    nonempty_actionAtPoint_comp_iso hH x hb (by rw [hO, hO', hO'', hm, map_mul])⟩

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}

include hH in
/-- **The dual of a representation acts at a point by an adjoint functor**, on both sides. -/
theorem exists_representationActions_adjunction (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) (hb : IsColourValue hS.1 hG b) (O : RepresentationSheaf X η) :
    ∃ O' : RepresentationSheaf X η,
      Nonempty (representationActions η b x O ⊣ representationActions η b x O') ∧
        Nonempty (representationActions η b x O' ⊣ representationActions η b x O) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨O, V, c, hc, hO⟩ := O
  obtain ⟨φ, hφ, -⟩ := exists_representationClass hη
  obtain ⟨V', -, hV⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨O', hO'⟩ := Prestack.exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (φ V'))
  obtain ⟨v, rfl⟩ : ∃ v : sheafColours BG, toSkeleton v = c := ⟨_, toSkeleton_fromSkeleton_obj c⟩
  obtain ⟨v', hv'⟩ : ∃ v : sheafColours BG, toSkeleton v = φ V' :=
    ⟨_, toSkeleton_fromSkeleton_obj (φ V')⟩
  obtain ⟨_⟩ := hV hc (hv' ▸ hφ V')
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
      (hO : sheafClass O = 1) (N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1})) :=
    isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO
  refine ⟨⟨O', V', φ V', hφ V', hO'⟩, ?_, ?_⟩
  · exact nonempty_actionAtPoint_adjunction hH x hb hone v v' hO (hO'.trans (by rw [hv']))
  · let _ := BraidedCategory.exactPairing_swap v v'
    exact nonempty_actionAtPoint_adjunction hH x hb hone v' v (hO'.trans (by rw [hv'])) hO

end Representations

end SatakeTheory.MainEquivalence

end
