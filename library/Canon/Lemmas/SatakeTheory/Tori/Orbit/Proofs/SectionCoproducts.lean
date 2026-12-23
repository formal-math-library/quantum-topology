import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTransform
import Canon.Lemmas.SatakeTheory.Tori.Orbit.CoproductTransposes

/-!
# Exterior products with a sheaf whose sections are a coproduct

Let `W` be a perfect stack and `F` a sheaf on it with arrows from the structure sheaf that exhibit
the complex of its global sections as a coproduct of copies of the field.  By base change and the
projection formula the pushforward to a prestack `D` of the exterior product of a sheaf `N` on `D`
with `F` is then a coproduct of copies of `N`, by the transposes of the arrows.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.Tori.nonempty_isColimit_exteriorSections`: the coproduct.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral.RankOne

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {X Y : Prestack k}

/-- Tensoring with a sheaf preserves coproducts. -/
theorem preservesCoproducts_tensorLeft (N : ColoursQCoh hq Y) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorLeft N) := by
  have := quasicategory_underlyingSSet_qcohMonoidal hq Y
  let := preadditive_hoQCoh hq Y
  let := hasShift_hoQCoh hq Y
  have := hasZeroObject_hoQCoh hq Y
  have := additive_shift_hoQCoh hq Y
  let := pretriangulated_hoQCoh hq Y
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, _, _, hJ, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (C := qcohMonoidal hq Y) (isCocomplete_qcoh Y)
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hq Y hT)
      (isStableCategory_underlyingSSet_qcohMonoidal hq Y).exists_zero (suspensionHoQCoh hq Y)
      (fun _ => Iff.rfl)
  have := hJ N J
  exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N).symm

/-- Pullback preserves coproducts. -/
theorem preservesCoproducts_pullbackColourMap (f : X ⟶ Y) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (pullbackColourMap hq f) := by
  let G : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq X)) :=
    (hoFunctor.map (underlyingPullback f)).toFunctor
  have : PreservesColimitsOfShape (Discrete J) G :=
    preservesCoproducts_hoFunctor_underlyingPullback f J
  let e : hoToColours hq Y ⋙ pullbackColourMap hq f ≅ G ⋙ hoToColours hq X :=
    underlyingToColoursIso (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq f)
  have : (hoToColours hq Y).IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq Y)
  have : (hoToColours hq X).IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq X)
  let E := (hoToColours hq Y).asEquivalence
  exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft E.inverse e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
      Functor.leftUnitor _)

/-- **Exterior products with a sheaf whose global sections are a coproduct.** -/
theorem nonempty_isColimit_exteriorSections {W D : Prestack k} (hW : IsPerfectArtinStack W)
    {R₀ : ColoursQCoh hq W ⥤ ColoursQCoh hq (point k)}
    (adj₀ : pullbackColourMap hq (toPoint W) ⊣ R₀)
    {R : ColoursQCoh hq (prod W D) ⥤ ColoursQCoh hq D}
    (adj : pullbackColourMap hq (prod.snd W D) ⊣ R) {A : Type u} {F : ColoursQCoh hq W}
    {v : A → (𝟙_ (ColoursQCoh hq W) ⟶ F)}
    (hv : Nonempty (IsColimit (Cofan.mk (R₀.obj F) fun a => adj₀.homEquiv _ _
      (η (pullbackColourMap hq (toPoint W)) ≫ v a)))) (N : ColoursQCoh hq D) :
    Nonempty (IsColimit (Cofan.mk (R.obj ((pullbackColourMap hq (prod.snd W D)).obj N ⊗
      (pullbackColourMap hq (prod.fst W D)).obj F)) fun a => adj.homEquiv N _
        ((ρ_ _).inv ≫ _ ◁ (ε (pullbackColourMap hq (prod.fst W D)) ≫
          (pullbackColourMap hq (prod.fst W D)).map (v a))))) := by
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hq W hW.2.1 hW.2.2
  obtain ⟨S, a, hS⟩ := exists_projectionFormula_prodSnd (hq := hq) hW D
  have hw : prod.fst W D ≫ toPoint W = prod.snd W D ≫ toPoint D := toPoint_ext _ _
  have hw' : pullback (toPoint D) ≫ pullback (prod.snd W D) =
      pullback (toPoint W) ≫ pullback (prod.fst W D) := by
    rw [← pullback_comp, ← pullback_comp, hw]
  have hQ : underlyingPullback (toPoint W) ≫ underlyingPullback (prod.fst W D) =
      underlyingPullback (toPoint D) ≫ underlyingPullback (prod.snd W D) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hw]
  obtain ⟨e, _, he⟩ := exists_strictColourSquare (Y := qcohMonoidal hq (point k))
    (X₁ := qcohMonoidal hq W) (X₂ := qcohMonoidal hq D) (X := qcohMonoidal hq (prod W D))
    (isSymMonFunctor_pullback hq (toPoint W)) (isSymMonFunctor_pullback hq (toPoint D))
    (isSymMonFunctor_pullback hq (prod.fst W D)) (isSymMonFunctor_pullback hq (prod.snd W D)) hw'
  have := isIso_exchangeMap_of_isExchangeEquivalence (Y := qcohMonoidal hq (point k))
    (X₁ := qcohMonoidal hq W) (X₂ := qcohMonoidal hq D) (X := qcohMonoidal hq (prod W D))
    (isSymMonFunctor_pullback hq (toPoint W)) (isSymMonFunctor_pullback hq (toPoint D))
    (isSymMonFunctor_pullback hq (prod.fst W D)) (isSymMonFunctor_pullback hq (prod.snd W D)) hw'
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal a₀ a
      (ObjectProperty.homMk (underlyingPullback (toPoint D)))
      (ObjectProperty.homMk (underlyingPullback (prod.fst W D))) hQ fun d =>
        isStronglyFinal_mapSquare_of_leftFibration hq.1 hq₁ (toPoint W) W.property
          (hasPointwisePushforward_toPoint hq W hW.2.1 hW.2.2) a₀ (toPoint D)
          (isPullback_dgPointsMap_of_points (t := prod.fst W D) (b := toPoint W) (s := toPoint D)
            (LanglandsTheory.isPullback_points_prodFst W D) hw) hQ d)
    adj₀ adj e he F
  have := isIso_projectionMap (C := qcohMonoidal hq D) (D := qcohMonoidal hq (prod W D))
    (isSymMonFunctor_pullback hq (prod.snd W D)) a hS adj N
    ((pullbackColourMap hq (prod.fst W D)).obj F)
  have := preservesCoproducts_tensorLeft N A
  have := preservesCoproducts_pullbackColourMap (hq := hq) (toPoint D) A
  exact nonempty_isColimit_homEquiv_square adj e adj₀ N hv

end SatakeTheory.Tori

end
