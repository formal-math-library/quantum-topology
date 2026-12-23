import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RepresentationFunctor
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic

/-!
# Values of irreducible representations

Representations of a reductive group are sums of irreducible ones, and the values of colours are
additive in the colour.  So the values of all representations lie in a subcategory that is closed
under triangles if those of the irreducible ones do.

## Main results

* `SatakeTheory.MainEquivalence.prop_obj_of_simple`: values of additive functors.
* `SatakeTheory.MainEquivalence.valuesAlong_of_subrepresentations`: values of colours.
-/

noncomputable section

universe w v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Limits AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor TensorCat
open LanglandsTheory.RanTuples (Labels)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

/-- The value of an additive functor at an object of a semisimple category has a property closed
under finite products if those at its simple subobjects do. -/
theorem prop_obj_of_simple {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive D] (T : C ⥤ D) [T.Additive] (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {K : ObjectProperty D} [K.IsClosedUnderFiniteProducts]
    [K.IsClosedUnderIsomorphisms] {V : C}
    (h : ∀ {U : C}, Simple U → ∀ i : U ⟶ V, Mono i → K (T.obj U)) : K (T.obj V) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k V
  refine K.prop_of_iso (T.mapIso e).symm ?_
  refine K.prop_of_isLimit (isBilimitOfPreserves T hb).isLimit fun i => h (hS _) (b.ι _ ≫ e.inv) ?_
  have := (SplitMono.mk (b.π i.as) (bicone_ι_π_self b i.as)).mono
  exact mono_comp _ _

/-- The same for the value of a functor at an object that corresponds to one of a semisimple
category along an equivalence. -/
theorem prop_obj_of_simple_of_iso {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive D] {A : Type u₃} [Category.{v₃} A] [Preadditive A]
    {B : Type u₄} [Category.{v₄} B] [Preadditive B] (W : C ⥤ B) [W.Additive] (M : A ⥤ B)
    [M.Additive] [M.IsEquivalence] (T : A ⥤ D) [T.Additive] (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {K : ObjectProperty D} [K.IsClosedUnderFiniteProducts]
    [K.IsClosedUnderIsomorphisms] {V : C} {a : A}
    (h : ∀ {U : C}, Simple U → ∀ i : U ⟶ V, Mono i → ∀ a : A, Nonempty (M.obj a ≅ W.obj U) →
      K (T.obj a)) (e : Nonempty (M.obj a ≅ W.obj V)) : K (T.obj a) := by
  obtain ⟨e⟩ := e
  have : M.asEquivalence.functor.Additive := ‹M.Additive›
  refine K.prop_of_iso (T.mapIso (M.asEquivalence.inverse.mapIso e.symm ≪≫
    M.asEquivalence.unitIso.symm.app a)) ?_
  exact prop_obj_of_simple (W ⋙ M.asEquivalence.inverse ⋙ T) k fun hU i hi => h hU i hi _
    ⟨M.asEquivalence.counitIso.app (W.obj _)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

attribute [local instance] additiveColours

/-- **The values of a representation** have a property closed under triangles if those of its
irreducible subrepresentations do. -/
theorem valuesAlong_of_subrepresentations (hH : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hb : IsColourValue hS hG' b) {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {K : ObjectProperty (StableHomotopy (isStableCategory_qcoh
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham))} [K.IsTriangulated]
    [K.IsClosedUnderIsomorphisms] {V : FDComod.{u, u} k Hd}
    (h : ∀ {U : FDComod.{u, u} k Hd}, Simple U → ∀ i : U ⟶ V, Mono i → ∀ {c : SheafClasses BG},
      IsRepresentationClass η (degreeZero U) c →
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
          sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
            K ((valuesAlong b O).obj F))
    {c : SheafClasses BG} (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c) :
    K ((valuesAlong b O).obj F) := by
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  have : IsLocallyFinite k (FDComod.{u, u} k Hd) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : IsSemisimple (FDComod.{u, u} k Hd) :=
    ⟨fun N => (hGd.isActSemisimple N).isSemisimpleObject⟩
  obtain ⟨W, -, hW, hW'⟩ := exists_representationFunctor hη
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_dgAlgebra k
  obtain ⟨F, rfl⟩ : ∃ F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj F' = F :=
    HomotopyCategory.mk_surjective F
  let q := Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)
  let Φ : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))) ⥤
      StableHomotopy (isStableCategory_qcoh
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham) :=
    StableHomotopy.map _ _ ((lift (𝟙 _) (SSet.const F) ≫ b) ≫ (halfTwistedProd L _).ι)
  obtain ⟨_, _⟩ : ∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _) (PresentableObj.preservesSmallColimits_comp
        ((hb.preservesColimitsInEachVariable hH).1 F) (preservesSmallColimits_negatedSheaves_ι
          (prodNegCentre (k := .of k) L _) (prodNegCentre_mul_self L _)))
  let M : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))) ⥤
      sheafColours (spreadPrestack X BG (Labels.{u} 0)) := toSheafColours _
  have : M.IsEquivalence := InfinityCat.Operators.isEquivalence_underlyingToColours _
  have : M.Additive :=
    LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) _
  have := additive_colourPullback q
  have key {V : FDComod.{u, u} k Hd} {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) :
      SSet.{u + 1}) _⦋0⦌} : sheafClass O = pullbackClass q (toSkeleton (W.obj V)) ↔
      Nonempty (M.obj (hoObj O) ≅ (W ⋙ colourPullback q).obj V) := by
    rw [← Tori.toSkeleton_colourPullback]
    exact CategoryTheory.toSkeleton_eq_toSkeleton_iff
  have hΦ (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
      Φ.obj (hoObj O) = (valuesAlong b O).obj (hoObj F) :=
    congrArg (fun z => hoObj ((halfTwistedProd L (pointsStack X (Labels.{u} 0))).ι.app _
      (b.app _ z))) (Prod.ext (InfinityCat.const_app_zero O F).symm
        (InfinityCat.const_app_zero F O))
  obtain rfl := hV.unique hη (hW' V)
  refine hΦ O ▸ prop_obj_of_simple_of_iso (W ⋙ colourPullback q) M Φ k (fun {U} hU i hi a e => ?_)
    (a := hoObj O) (key.1 hO)
  obtain ⟨O', rfl⟩ : ∃ O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
    hoObj O' = a := HomotopyCategory.mk_surjective a
  exact (hΦ O').symm ▸ h hU i hi (hW' U) (key.2 e)

/-- **Values of all representations** have a property closed under triangles if those of the
irreducible ones do. -/
theorem valuesAlong_of_simple (hH : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hb : IsColourValue hS hG' b) {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {K : ObjectProperty (StableHomotopy (isStableCategory_qcoh
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham))} [K.IsTriangulated]
    [K.IsClosedUnderIsomorphisms]
    (h : ∀ {V : FDComod.{u, u} k Hd}, Simple V → ∀ {c : SheafClasses BG},
      IsRepresentationClass η (degreeZero V) c →
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
          sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
            K ((valuesAlong b O).obj F))
    {V : FDComod.{u, u} k Hd} {c : SheafClasses BG} (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c) :
    K ((valuesAlong b O).obj F) :=
  valuesAlong_of_subrepresentations hH hGd hη hb (fun hU _ _ => h hU) hV hO

end SatakeTheory.MainEquivalence

end
