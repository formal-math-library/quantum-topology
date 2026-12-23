import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.MainEquivalence.Isogeny.KeptColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KeptCoordinates

/-!
# Chains with coordinates over operations with a colour as output

The chains of Hecke actions with a point of affine space over an operation with a colour as output
are the chains on discs with such a point.  So are those with any datum that is given, over colours,
by a datum on the chains on discs.

## Main results

* `MainEquivalence.isPullback_keptCoordinates`
* `MainEquivalence.isIso_keptPointsAt_keptDatumDgPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace MainEquivalence

section Elements

variable {B B' : Type (u + 1)} [Category.{u} B] [Category.{u} B'] (J : B' ⥤ B)
  (F : B ⥤ Type (u + 1))

/-- **Elements of a composite are a pullback** of elements. -/
theorem isPullback_elementsPrecomp :
    IsPullback (nerveMap (elementsPrecomp J F)) (nerveMap (CategoryOfElements.π (J ⋙ F)))
      (nerveMap (CategoryOfElements.π F)) (nerveMap J) := by
  have := isIso_nerveElementsPrecomp (𝟙 (nerve B')) J F
  have h := (IsPullback.of_hasPullback (𝟙 (nerve B') ≫ nerveMap J)
    (nerveMap (CategoryOfElements.π F))).flip
  refine IsPullback.of_iso h ((asIso (nerveElementsPrecomp (𝟙 (nerve B')) J F)).symm ≪≫
    asIso (pullback.snd (𝟙 (nerve B')) (nerveMap (CategoryOfElements.π (J ⋙ F))))) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← nerveElementsPrecomp_snd]
  · simp [← pullback.condition, ← nerveElementsPrecomp_fst (𝟙 (nerve B')) J F]
  · simp
  · simp

end Elements

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (n : ℕ)

/-- The chains on discs with coordinates are chains on discs with a chain over a colour with
coordinates. -/
theorem isPullback_colourCoordinates : IsPullback (colourCoordinates k H X n)
    (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl)
    (nerveMap (CategoryOfElements.π _)) (keptColourChains k H X) := by
  have h₁ : IsPullback (pullback.snd _ _) (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1}
      (g' := (coordinateSpace k H X n).hom) (ω₂' := automorphicPoints.toOperation k H X) rfl)
      (coordinateSpace k H X n).hom (pullback.snd _ _) :=
    IsPullback.of_bot (by
      have h := (IsPullback.of_hasPullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        ((coordinateSpace k H X n).hom ≫ automorphicPoints.toOperation k H X)).flip
      rw [← pullback.lift_fst (f := nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (g := automorphicPoints.toOperation k H X) (pullback.fst _ _)
          (pullback.snd _ _ ≫ (coordinateSpace k H X n).hom)
            (pullback.condition.trans (Category.assoc _ _ _).symm)] at h
      exact h) (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback _ _).flip
  have h₂ := h₁.paste_horiz (IsPullback.of_hasPullback (automorphicPoints.toChains k H X)
    (nerveMap (CategoryOfElements.π (chainCoordinates k H X n)))).flip
  rw [← colourCoordinates_toPoint] at h₂
  exact IsPullback.of_right h₂ (colourCoordinates_π k H X n) (isPullback_elementsPrecomp _ _)

/-- **The chains on discs with coordinates are chains on discs with coordinates among all
chains.** -/
theorem isPullback_keptCoordinates : IsPullback (keptCoordinates χ hχ n)
    (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl)
    (globalCoordinateSpace χ hχ n).hom (globalAutomorphicPoints.keptColour χ hχ) := by
  have h := (isPullback_colourCoordinates (k := k) (H := H) (X := X) n).paste_horiz
    (isPullback_elementsPrecomp (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight)
      (globalCoordinates χ hχ n))
  refine IsPullback.of_right ?_ (keptCoordinates_hom χ hχ n)
    (IsPullback.of_hasPullback (globalAutomorphicPoints.toChains χ hχ)
      (nerveMap (CategoryOfElements.π (globalCoordinates χ hχ n)))).flip
  have e₁ : keptCoordinates χ hχ n ≫ pullback.snd _ _ = colourCoordinates k H X n ≫
    nerveMap (includeCoordinates χ hχ n) := pullback.lift_snd _ _ _
  have e₂ : globalAutomorphicPoints.keptColour χ hχ ≫ globalAutomorphicPoints.toChains χ hχ = _ :=
    keptColour_toChains
  rw [e₁, e₂]
  exact h

section Data

variable {χ hχ} {M M₁ : SSet.{u + 1}} {g : M ⟶ (globalAutomorphicPoints χ hχ).left}
  {g₁ : M₁ ⟶ (automorphicPoints k H X).left}
  {α : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (g₁ ≫ automorphicPoints.toOperation k H X) ⟶ M}
  (hα : IsPullback α (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl) g
    (globalAutomorphicPoints.keptColour χ hχ))

include hα

/-- The chains on discs with a datum embed into all chains with a datum. -/
theorem mono_keptDatumDgPoints : Mono (keptDatumDgPoints α hα.w) := by
  have : Mono (globalAutomorphicPoints.keptColour χ hχ) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 (keptColour_app_injective χ hχ d)
  have : Mono α := ⟨fun a b h => hα.hom_ext h ((cancel_mono (globalAutomorphicPoints.keptColour χ
    hχ)).1 (by rw [Category.assoc, Category.assoc, ← hα.w, ← Category.assoc, h, Category.assoc]))⟩
  refine ⟨fun a b h => ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst _ _) h
  have h₂ := congrArg (· ≫ pullback.snd _ _) h
  simp only [Category.assoc, keptDatumDgPoints, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  have h₃ := (cancel_mono α).1 ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
  have h₄ := congrArg (· ≫ pullback.fst _ _) h₃
  have h₅ := congrArg (· ≫ pullback.snd _ _) h₃
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₄ h₅
  exact pullback.hom_ext h₄ (pullback.hom_ext ((Category.assoc _ _ _).trans (h₅.trans
    (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans (h₂.trans
      (Category.assoc _ _ _).symm)))

/-- Chains with a datum over operations with colours as outputs are chains on discs with one. -/
theorem exists_keptDatumDgPoints_eq (d : SimplexCategoryᵒᵖ)
    (w : (dgPointsOver (g ≫ globalAutomorphicPoints.toAlgebras χ hχ)).obj d)
    (τ : ComposableArrows ColourOperation.{u + 1} d.unop.len)
    (h : (globalDatumOperations g).app d w = τ ⋙ KeptOperation.toWhole _) :
    ∃ a, (keptDatumDgPoints α hα.w).app d a = w := by
  let m := (pullback.fst (g ≫ globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app d w
  let R := (pullback.snd (g ≫ globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app d w
  obtain ⟨x, hx⟩ := exists_keptColour_eq χ hχ (g.app d m) τ h
  obtain ⟨y, hy, -⟩ := exists_app_of_isPullback hα m x hx.symm
  have hR := (ConcreteCategory.congr_hom (NatTrans.congr_app (keptDatum_toAlgebras α hα.w) d)
    y).symm.trans ((congrArg ((g ≫ globalAutomorphicPoints.toAlgebras χ hχ).app d) hy).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := g ≫ globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) d) w))
  obtain ⟨z, hz₁, hz₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (g₁ ≫ automorphicPoints.toAlgebras k H X) (toAnimated k)) _ R hR
  have hop := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (g := g₁ ≫ automorphicPoints.toOperation k H X)) d) y
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback
      (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.fst (g₁ ≫ automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        g₁ ≫ automorphicPoints.toOperation k H X))
    ((pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (g₁ ≫ automorphicPoints.toOperation k H X)).app d y) z
    (hop.trans (congrArg ((g₁ ≫ automorphicPoints.toOperation k H X).app d) hz₁).symm)
  let j := pullback.lift (pullback.fst (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) _)
    (pullback.snd _ (pullback.fst (g₁ ≫ automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      g₁ ≫ automorphicPoints.toOperation k H X) ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hj : j.app d a = y := app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      j ≫ pullback.fst _ _ = _) d) a).trans ha₁)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      j ≫ pullback.snd _ _ = _) d) a).trans ((congrArg ((pullback.fst (g₁ ≫
        automorphicPoints.toAlgebras k H X) (toAnimated k)).app d) ha₂).trans hz₁))
  refine ⟨a, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      keptDatumDgPoints α hα.w ≫ pullback.fst _ _ = j ≫ α) d) a).trans
        ((congrArg (α.app d) hj).trans hy)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      keptDatumDgPoints α hα.w ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _) d)
        a).trans ((congrArg ((pullback.snd (g₁ ≫ automorphicPoints.toAlgebras k H X)
          (toAnimated k)).app d) ha₂).trans hz₂)

/-- **The chains with a datum over an operation with a colour as output are those on discs.** -/
theorem isIso_keptPointsAt_keptDatumDgPoints
    (κ : KeptOperation HeckeActionOperad.algebraEmbedding.{u + 1}) :
    IsIso (keptPointsAt HeckeActionOperad.algebraEmbedding (keptDatumDgPoints α hα.w)
      (keptDatumDgPoints_operations α hα.w) κ) := by
  have := mono_keptDatumDgPoints hα
  refine isIso_keptPointsAt _ _ _ (exists_keptDatumDgPoints_eq hα) (fun h => ?_) κ
  have : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).Faithful :=
    ⟨fun e => e⟩
  exact nerveMap_app_injective (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1})
    (fun _ _ e => colourOperation_whole_injective e) (op ⦋_⦌) h

end Data

end MainEquivalence

end
