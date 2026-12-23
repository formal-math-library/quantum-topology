import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.OpenParts

/-!
# Crystals supported on a locally closed part

Crystals on a scheme of finite type that are supported on a locally closed subscheme are the same
as crystals on it.

## Main results

* `SatakeTheory.Transforms.isEquivalence_pull_of_isImmersion`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Pretriangulated DerivedGeometry SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec IsSeparated QuasiCompact IsOpenImmersion IsClosedImmersion IsImmersion
  LocallyOfFiniteType algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {A Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

section Adjunction

variable {i : A ⟶ Y} [IsClosedImmersion i.left]
  {L : Crystals (schemePoints A) ⥤ Crystals (schemePoints Y)}
  (adj : L ⊣ Crystals.pull (schemeMap i))

/-- **Crystals supported on a closed part** are direct images from it. -/
theorem isIso_counit_app_of_isSupportedOn {M : Crystals (schemePoints Y)}
    (hM : IsSupportedOn i M) : IsIso (adj.counit.app M) := by
  obtain ⟨C, f, d, hT⟩ := distinguished_cocone_triangle (adj.counit.app M)
  have hη := adj.isUniversalArrowTo_unit ((Crystals.pull (schemeMap i)).obj M)
  have hC := (isZero_pull_and_isIso_map hη (adj.right_triangle_components M) hT).1
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_forall_point fun K _ _ y => ?_)
  obtain hy | ⟨y, rfl⟩ := disjoint_or_exists_comp_eq i y
  · exact Triangle.isZero₃_of_isZero₁₂ _ ((Crystals.pull _).map_distinguished _ hT)
      (isZero_pull_of_disjoint (hasDirectImages_schemeMap i) ⟨_, hη⟩ y hy) (hM K y hy)
  · exact (isZero_pull_pull_iff y i).1 ((Crystals.pull (schemeMap y)).map_isZero hC)

include adj in
/-- Maps from crystals supported on a closed part are given on it. -/
theorem bijective_map_of_isClosedImmersion {M : Crystals (schemePoints Y)}
    (hM : IsSupportedOn i M) (N : Crystals (schemePoints Y)) :
    Function.Bijective ((Crystals.pull (schemeMap i)).map : (M ⟶ N) → _) := by
  have := isIso_counit_app_of_isSupportedOn adj hM
  have h : ((Crystals.pull (schemeMap i)).map : (M ⟶ N) → _) =
      (adj.homEquiv _ N) ∘ (asIso (adj.counit.app M)).symm.homCongr (Iso.refl N) := by
    ext f
    simp [Adjunction.homEquiv_unit]
  exact h ▸ (adj.homEquiv _ N).bijective.comp (Equiv.bijective _)

end Adjunction

/-- **Crystals supported on a closed part** of a scheme are the same as crystals on it. -/
theorem isEquivalence_pull_of_isClosedImmersion (i : A ⟶ Y) [IsClosedImmersion i.left] :
    ((IsSupportedOn i).ι ⋙ Crystals.pull (schemeMap i)).IsEquivalence := by
  have : Mono i := Over.mono_of_mono_left i
  have hi := hasDirectImages_schemeMap i
  have := hi.isRightAdjoint_pull
  let adj := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap i))
  have hb (M N : (IsSupportedOn i).FullSubcategory) :=
    bijective_map_of_isClosedImmersion adj M.2 N.obj
  exact {
    faithful := ⟨fun {M N} _ _ h => (IsSupportedOn i).ι.map_injective ((hb M N).1 h)⟩
    full := ⟨fun {M N} g => (hb M N).2 g |>.imp' (IsSupportedOn i).ι.preimage fun f hf => by
      rw [← hf, Functor.comp_map, Functor.map_preimage]⟩
    essSurj := ⟨fun P => by
      have hP := adj.isUniversalArrowTo_unit P
      have := isIso_of_isUniversalArrowTo_of_mono hi hP
      exact ⟨⟨_, fun K _ _ y hy => isZero_pull_of_disjoint hi ⟨_, hP⟩ y hy⟩,
        ⟨(asIso (adj.unit.app P)).symm⟩⟩⟩ }

/-- **Crystals supported on a locally closed part** of a scheme are the same as crystals on
this part. -/
theorem isEquivalence_pull_of_isImmersion (a : A ⟶ Y) [IsImmersion a.left] :
    ((IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a)).IsEquivalence := by
  let O : Over (Spec (.of k)) := Over.mk (a.left.coborderRange.ι ≫ Y.hom)
  let i : A ⟶ O :=
    Over.homMk a.left.liftCoborder ((a.left.liftCoborder_ι_assoc Y.hom).trans (Over.w a))
  let j : O ⟶ Y := Over.homMk a.left.coborderRange.ι
  have hij : i ≫ j = a := Over.OverMorphism.ext a.left.liftCoborder_ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion a.left.coborderRange.ι)
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion a.left.liftCoborder)
  clear_value O i j
  subst hij
  have := quasiCompact_hom_of_isImmersion j
  have : LocallyOfFiniteType O.hom := Over.w j ▸ inferInstance
  have : IsSeparated O.hom := Over.w j ▸ inferInstance
  have := isEquivalence_pull_of_isOpenImmersion j
  have := isEquivalence_pull_of_isClosedImmersion i
  have hr : Set.range (i ≫ j).left = j.left '' Set.range i.left := Set.range_comp j.left i.left
  have h₀ : IsSupportedOn (i ≫ j) ≤ IsSupportedOn j := fun M hM K _ _ y hy =>
    hM K y (hy.mono_right (hr ▸ Set.image_subset_range _ _))
  have h₁ (M : (IsSupportedOn j).FullSubcategory) :
      IsSupportedOn (i ≫ j) M.obj ↔ IsSupportedOn i ((Crystals.pull (schemeMap j)).obj M.obj) := by
    have h {K : Type u} [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ O) :
        Disjoint (Set.range (y ≫ j).left) (Set.range (i ≫ j).left) ↔
          Disjoint (Set.range y.left) (Set.range i.left) := by
      rw [hr, show Set.range (y ≫ j).left = _ from Set.range_comp j.left y.left,
        Set.disjoint_image_iff j.left.isOpenEmbedding.injective]
    refine ⟨fun hM K _ _ y hy => (isZero_pull_pull_iff y j).2 (hM K _ ((h y).2 hy)),
      fun hM K _ _ y hy => ?_⟩
    obtain hy' | ⟨y, rfl⟩ := disjoint_or_exists_comp_eq j y
    · exact M.2 K y hy'
    · exact (isZero_pull_pull_iff y j).1 (hM K y ((h y).1 hy))
  let P : (IsSupportedOn (i ≫ j)).FullSubcategory ⥤ (IsSupportedOn i).FullSubcategory :=
    (IsSupportedOn i).lift (ObjectProperty.ιOfLE h₀ ⋙
      ((IsSupportedOn j).ι ⋙ Crystals.pull (schemeMap j))) fun M => (h₁ ⟨M.obj, h₀ _ M.2⟩).1 M.2
  have : P.EssSurj := ⟨fun N => by
    let Φ := (IsSupportedOn j).ι ⋙ Crystals.pull (schemeMap j)
    let e : Φ.obj (Φ.objPreimage N.obj) ≅ N.obj := Φ.objObjPreimageIso N.obj
    exact ⟨⟨_, (h₁ (Φ.objPreimage N.obj)).2 ((IsSupportedOn i).prop_of_iso e.symm N.2)⟩,
      ⟨(IsSupportedOn i).isoMk e⟩⟩⟩
  have : P.IsEquivalence := {}
  let e : P ⋙ (IsSupportedOn i).ι ⋙ Crystals.pull (schemeMap i) ≅
      (IsSupportedOn (i ≫ j)).ι ⋙ Crystals.pull (schemeMap (i ≫ j)) :=
    Functor.isoWhiskerLeft (IsSupportedOn (i ≫ j)).ι (pullComp i j)
  exact Functor.isEquivalence_of_iso e

end SatakeTheory.Transforms
