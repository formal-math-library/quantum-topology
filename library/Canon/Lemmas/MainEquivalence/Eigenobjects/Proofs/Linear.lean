import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CrystalRules
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# Algebras that act on values of representations

A representation of the dual group takes half-twisted crystals on the stack of bundles to crystals
on bundles with a point of the curve. This functor is linear over the field, because the arrow that
is universal to it is natural. So an algebra that acts on a half-twisted crystal acts on its values,
and crystals that do not vary along the curve are closed under triangles.

## Main results

* `SatakeTheory.MainEquivalence.linear_valuesAlong`: values of colours are linear.
* `SatakeTheory.MainEquivalence.exists_valuesAction`: algebras act on values of colours.
* `SatakeTheory.MainEquivalence.HasNoCodirectionFor.of_distTriang`: triangles of crystals that do not
  vary along the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open LanglandsTheory.RanTuples (Labels)

noncomputable section

/-- A functor with a natural universal arrow from a linear functor is linear. -/
theorem CategoryTheory.Functor.linear_of_isUniversalArrowTo {K C D E : Type*} [Ring K]
    [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D] [Preadditive E]
    [CategoryTheory.Linear K C] [CategoryTheory.Linear K D] [CategoryTheory.Linear K E]
    {T : C ⥤ E} {U : C ⥤ D} {P : D ⥤ E} [T.Linear K] [P.Linear K] (η : T ⟶ U ⋙ P)
    (hη : ∀ F, P.IsUniversalArrowTo (η.app F)) : U.Linear K where
  map_smul {X Y} f c := (hη X (U.obj Y)).injective (by
    have h (g : X ⟶ Y) : η.app X ≫ P.map (U.map g) = T.map g ≫ η.app Y := (η.naturality g).symm
    change η.app X ≫ P.map (U.map (c • f)) = η.app X ≫ P.map (c • U.map f)
    rw [h, T.map_smul, P.map_smul, Linear.smul_comp, Linear.comp_smul, h])

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

/-- A functor to sheaves with a natural universal arrow from a linear one is linear. -/
theorem linear_of_naturalArrow {k : Type u} [Field k] [CharZero k] {C D : SSet.{u + 1}}
    {hC : IsStableCategory C} [CategoryTheory.Linear k (StableHomotopy hC)] {Y Z : Prestack k}
    {M N : C ⟶ D} {j : D ⟶ QCoh Y} {S T : Z ⟶ Y} {K : sheafColours Z}
    (hM : (StableHomotopy.map hC (isStableCategory_qcoh Y) (M ≫ j)).Linear k)
    (η : (hoFunctor.map M).toFunctor ⋙ ((hoFunctor.map j).toFunctor ⋙ toSheafColours Y) ⋙
        colourPullback S ⋙ tensorRight K ⟶
      (hoFunctor.map N).toFunctor ⋙ ((hoFunctor.map j).toFunctor ⋙ toSheafColours Y) ⋙
        colourPullback T)
    (hη : ∀ F, (colourPullback T).IsUniversalArrowTo (η.app F)) :
    (StableHomotopy.map hC (isStableCategory_qcoh Y) (N ≫ j)).Linear k := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let R (F : C ⟶ D) : StableHomotopy hC ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
    (hoFunctor.map F).toFunctor ⋙ (hoFunctor.map j).toFunctor
  have e (F : C ⟶ D) : StableHomotopy.map hC _ (F ≫ j) = R F :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F j)
  have key {P Q : StableHomotopy hC ⥤ StableHomotopy (isStableCategory_qcoh Y)} (hP : P.Linear k)
      (η : P ⋙ toColours hm Y ⋙ pullbackColourMap hm S ⋙ tensorRight K ⟶
        (Q ⋙ toColours hm Y) ⋙ pullbackColourMap hm T)
      (hη : ∀ F, (pullbackColourMap hm T).IsUniversalArrowTo (η.app F)) : Q.Linear k := by
    have : (Q ⋙ toColours hm Y).Linear k :=
      CategoryTheory.Functor.linear_of_isUniversalArrowTo η hη
    exact linear_of_comp_iso (Iso.refl (Q ⋙ toColours hm Y))
  rw [e] at hM ⊢
  exact key (P := R M) hM η hη

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

/-- Values of colours are triangulated functors. -/
theorem exists_isTriangulated_valuesAlong (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hG b)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ _ : (valuesAlong b O).CommShift ℤ, (valuesAlong b O).IsTriangulated :=
  StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) (PresentableObj.preservesSmallColimits_comp
      ((hb.preservesColimitsInEachVariable hH).2 O)
      (preservesSmallColimits_negatedSheaves_ι (prodNegCentre (k := .of k) L _)
        (prodNegCentre_mul_self L _)))

/-- **Values of colours are linear.** -/
theorem linear_valuesAlong (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    (valuesAlong b O).Linear k := by
  have := (isStableCategory_halfTwisted L).quasicategory
  obtain ⟨v₀, hv₀, h₀⟩ := SatakeTheory.Tori.exists_colourSection
    ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O))
  have e₁ : SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _ =
      SSet.const (X := (halfTwisted L : SSet.{u + 1})) ((fibreMap S hS.choose _).app _
        ((fromSpreadSheaves X BG 0).app _ O)) := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  obtain ⟨η, hη⟩ := SatakeTheory.Tori.exists_naturalArrow_of_isAction hG hv₀
    (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) h₀
    ((congrArg (fun c => IsAction χ hχ id c _ _) e₁).mp (hb.isAction O))
  refine linear_of_naturalArrow ?_ η hη
  rw [halfTwistedFst_ι]
  exact (StableHomotopy.map_comp (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (halfTwisted L).ι _) ▸ inferInstanceAs ((ofHalfTwisted L ⋙ hoPull _).Linear k)

/-- **An algebra that acts on a half-twisted crystal acts on the values of colours.** -/
theorem exists_valuesAction {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u}
    [CommRing A] [Algebra k A] (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
    (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) :
    ∃ β : A →ₐ[k] End ((valuesAlong b O).obj N), ∀ (a : A) (f : N ⟶ N),
      (ofHalfTwisted L).map f = α a → β a = (valuesAlong b O).map f := by
  have := linear_valuesAlong hH hb O
  obtain ⟨_, _⟩ := exists_isTriangulated_valuesAlong hH hb O
  let e : End N ≃ₐ[k] End ((ofHalfTwisted L).obj N) :=
    AlgEquiv.ofBijective ((ofHalfTwisted L).mapEndAlgHom N)
      ⟨(ofHalfTwisted L).map_injective, (ofHalfTwisted L).map_surjective⟩
  refine ⟨((valuesAlong b O).mapEndAlgHom N).comp (e.symm.toAlgHom.comp α), fun a f h => ?_⟩
  exact congrArg (valuesAlong b O).map (e.symm_apply_eq.2 h.symm)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}

open Pretriangulated in
/-- **Triangles of crystals that do not vary along the curve.** -/
theorem HasNoCodirectionFor.of_distTriang {A : Type u} [CommRing A] [Algebra k A]
    [IsNoetherianRing A] (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
    {T : Triangle (StableHomotopy (isStableCategory_halfTwisted L))} (hT : T ∈ distTriang _)
    {α₁ : A →ₐ[k] End ((ofHalfTwisted L).obj T.obj₁)}
    {α₂ : A →ₐ[k] End ((ofHalfTwisted L).obj T.obj₂)}
    {α₃ : A →ₐ[k] End ((ofHalfTwisted L).obj T.obj₃)}
    (h₁ : ∀ a, α₁ a ≫ (ofHalfTwisted L).map T.mor₁ = (ofHalfTwisted L).map T.mor₁ ≫ α₂ a)
    (h₂ : ∀ a, α₂ a ≫ (ofHalfTwisted L).map T.mor₂ = (ofHalfTwisted L).map T.mor₂ ≫ α₃ a)
    (hα₁ : HasNoCodirectionFor η b α₁) (hα₃ : HasNoCodirectionFor η b α₃) :
    HasNoCodirectionFor η b α₂ := by
  intro V c hV O hO β₂ hβ₂ z _ χ ξ hξ v g D w m hD
  obtain ⟨β₁, hβ₁⟩ := exists_valuesAction hH hb O α₁
  obtain ⟨β₃, hβ₃⟩ := exists_valuesAction hH hb O α₃
  obtain ⟨_, _⟩ := exists_isTriangulated_valuesAlong hH hb O
  have key {M N : StableHomotopy (isStableCategory_halfTwisted L)} {f : M ⟶ N}
      {α : A →ₐ[k] End ((ofHalfTwisted L).obj M)} {α' : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
      (h : ∀ a, α a ≫ (ofHalfTwisted L).map f = (ofHalfTwisted L).map f ≫ α' a)
      {β : A →ₐ[k] End ((valuesAlong b O).obj M)} {β' : A →ₐ[k] End ((valuesAlong b O).obj N)}
      (hβ : ∀ (a : A) g, (ofHalfTwisted L).map g = α a → β a = (valuesAlong b O).map g)
      (hβ' : ∀ (a : A) g, (ofHalfTwisted L).map g = α' a → β' a = (valuesAlong b O).map g) (a : A) :
      β a ≫ (valuesAlong b O).map f = (valuesAlong b O).map f ≫ β' a := by
    obtain ⟨g, hg⟩ := (ofHalfTwisted L).map_surjective (α a)
    obtain ⟨g', hg'⟩ := (ofHalfTwisted L).map_surjective (α' a)
    rw [hβ a g hg, hβ' a g' hg', ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ((ofHalfTwisted L).map_injective ?_)
    rw [Functor.map_comp, Functor.map_comp, hg, hg', h]
  obtain h | h := hξ.of_distTriang ((valuesAlong b O).map_distinguished T hT)
    (key h₁ hβ₁ hβ₂) (key h₂ hβ₂ hβ₃)
  · exact hα₁ hV hO β₁ hβ₁ h g D m hD
  · exact hα₃ hV hO β₃ hβ₃ h g D m hD

/-- **Translates of crystals that do not vary along the curve.** -/
theorem HasNoCodirectionFor.shift {A : Type u} [CommRing A] [Algebra k A]
    (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} (hα : HasNoCodirectionFor η b α) {n : ℤ}
    {α' : A →ₐ[k] End ((ofHalfTwisted L).obj (N⟦n⟧))}
    (h : ∀ (a : A) (f : N ⟶ N), (ofHalfTwisted L).map f = α a →
      α' a = (ofHalfTwisted L).map (f⟦n⟧' )) : HasNoCodirectionFor η b α' := by
  intro V c hV O hO β' hβ' z _ χ ξ hξ v g D w m hD
  obtain ⟨β, hβ⟩ := exists_valuesAction hH hb O α
  obtain ⟨_, _⟩ := exists_isTriangulated_valuesAlong hH hb O
  refine hα hV hO β hβ ((Joint.isCharacteristic_shift_iff n).1 ((Joint.isCharacteristic_iff_of_iso
    (((valuesAlong b O).commShiftIso n).app N) fun a => ?_).1 hξ)) g D m hD
  obtain ⟨f, hf⟩ := (ofHalfTwisted L).map_surjective (α a)
  rw [hβ' a _ (h a f hf).symm]
  refine ((valuesAlong b O).commShiftIso_hom_naturality f n).trans ?_
  exact congrArg (_ ≫ (shiftFunctor _ n).map ·) (hβ a f hf).symm

end SatakeTheory.MainEquivalence

end
