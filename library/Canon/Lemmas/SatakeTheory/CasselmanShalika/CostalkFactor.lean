import Canon.Lemmas.LanglandsSatake.ExternalProduct.PointPushforward
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ConstantFactor
import Canon.Lemmas.SatakeTheory.CasselmanShalika.HolonomicAmplitude
import Canon.Lemmas.SatakeTheory.CasselmanShalika.PointExtensions

/-!
# Inverse images of external products at a point of the first factor

Let `x : T ⟶ C × Y` be constant in the first factor, at a point `p`, and let `b : T ⟶ Y` be the
other component.  Then `x^! (A ⊠ B)` is an extension of the `H^i (p^! A) ⊗ b^! B`, so a triangulated
functor takes it to degrees at least `m + β`, if `p^! A` is in degrees at least `m` and the functor
takes `b^! B` to degrees at least `β`.

## Main results

* `SatakeTheory.isGE_obj_externalProduct_of_costalk`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry ClassicalLanglands
  ZeroObject
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake TopologicalSpace

namespace SatakeTheory

attribute [local instance] smooth_prod smooth_prodVariety quasiCompact_prodVariety
  smoothOfRelativeDimension_isStableUnderBaseChange

variable {k : Type u} [Field k]

/-- The inclusion of a point changes the dimensions by one number, also times a variety. -/
theorem exists_dimension_difference {C : SmoothVariety k} (p : point ⟶ C) (Y : SmoothVariety k) :
    ∃ c : ℤ, (∀ q, dimensionPairLocus p.hom q ≠ ⊥ → (q.1 : ℤ) - q.2 = c) ∧
      ∀ q, dimensionPairLocus (prod.map p.hom (𝟙 Y.obj)) q ≠ ⊥ → (q.1 : ℤ) - q.2 = c := by
  have := C.property.1
  have := Y.property.1
  obtain ⟨q₀, hq₀⟩ := Opens.mem_iSup.1 ((iSup_dimensionPairLocus p.hom).ge
    (trivial : (default : (point (k := k)).obj.left) ∈ ⊤))
  have huniq {q : ℕ × ℕ} {z : (point (k := k)).obj.left} (hz : z ∈ dimensionPairLocus p.hom q) :
      q = q₀ := by
    by_contra h
    exact (pairwise_disjoint_dimensionPairLocus p.hom h).le ⟨hz, Subsingleton.elim default z ▸ hq₀⟩
  refine ⟨q₀.1 - q₀.2, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨z, hz⟩ := (Opens.ne_bot_iff_nonempty _).1 hq
    rw [huniq hz]
  · obtain ⟨z, hz⟩ := (Opens.ne_bot_iff_nonempty _).1 hq
    obtain ⟨t, ht⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus Y.obj).ge
      (trivial : (prod.snd : (point (k := k)).obj ⨯ Y.obj ⟶ Y.obj).left z ∈ ⊤))
    have hz' := inf_le_dimensionPairLocus_prod_map p.hom q₀ t
      ⟨(congrArg (· ∈ dimensionPairLocus p.hom q₀) (Subsingleton.elim default
        ((prod.fst : (point (k := k)).obj ⨯ Y.obj ⟶ _).left z))).mp hq₀, ht⟩
    obtain rfl : q = (q₀.1 + t, q₀.2 + t) := by
      by_contra h
      exact (pairwise_disjoint_dimensionPairLocus (prod.map p.hom (𝟙 Y.obj)) h).le ⟨hz, hz'⟩
    push_cast
    ring

variable [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] in
/-- Isomorphic holonomic complexes have the same lower bounds. -/
theorem isGE_of_hol_iso {Z : SmoothVariety k} {K L : Hol.{w} Z} (e : K ≅ L) {n : ℤ}
    (h : K.obj.IsGE n) : L.obj.IsGE n :=
  TStructure.t.isGE_of_iso (show K.obj ≅ L.obj from (holonomicComplexes _).ι.mapIso e) n

/-- **The cohomology of `(p × 1)^! (A ⊠ B)`** at a point `p` is that of `p^! A`, times `B`. -/
theorem nonempty_homology_shriekPullback_externalProduct_iso {C Y : SmoothVariety k}
    [Smooth C.obj.hom] [Smooth Y.obj.hom] [Smooth (point (k := k)).obj.hom]
    [QuasiCompact (point (k := k)).obj.hom] [QuasiCompact ((point (k := k)).obj ⨯ Y.obj).hom]
    (p : point ⟶ C) (A : SheafOfModules.{u} (differentialOperatorSheaf C.obj))
    (B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)) (n : ℤ) :
    Nonempty ((homologyFunctor _ n).obj ((shriekPullback (prod.map p.hom (𝟙 Y.obj))).obj
        ((singleFunctor _ 0).obj (((externalProduct C.obj Y.obj).obj A).obj B))) ≅
      ((externalProduct (point (k := k)).obj Y.obj).obj ((homologyFunctor _ n).obj
        ((shriekPullback p.hom).obj ((singleFunctor _ 0).obj A)))).obj B) := by
  obtain ⟨c, h₁, h₂⟩ := exists_dimension_difference p Y
  obtain ⟨σ₁⟩ := nonempty_shriekPullback_iso_of_difference p.hom c h₁
  obtain ⟨σ₂⟩ := nonempty_shriekPullback_iso_of_difference (prod.map p.hom (𝟙 Y.obj)) c h₂
  obtain ⟨e⟩ := nonempty_homology_derivedInverseImage_externalProduct p.hom B A (c + n)
  exact ⟨(homologyFunctor _ n).mapIso (σ₂.app _) ≪≫
    ((homologyFunctor _ 0).shiftIso c n (c + n) rfl).app _ ≪≫ e ≪≫
    ((externalProduct (point (k := k)).obj Y.obj).flip.obj B).mapIso
      (((homologyFunctor _ 0).shiftIso c n (c + n) rfl).app _).symm ≪≫
    ((externalProduct (point (k := k)).obj Y.obj).flip.obj B).mapIso
      ((homologyFunctor _ n).mapIso (σ₁.app _)).symm⟩

/-- A lower bound for `O ⊠ B` holds for `M ⊠ B`, for all holonomic modules `M` on the point. -/
theorem isGE_obj_pointExternalProduct {Y Z : SmoothVariety k}
    (F : Hol.{w} (prodVariety (point (k := k)) Y) ⥤ Hol.{w} Z) [F.CommShift ℤ] [F.IsTriangulated]
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hB : IsHolonomicDModule B) {β : ℤ}
    (hO : ∀ h, (F.obj ⟨(singleFunctor _ 0).obj (((externalProduct (point (k := k)).obj Y.obj).obj
      (structureModule (point (k := k)).obj)).obj B), h⟩).obj.IsGE β)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (point (k := k)).obj)}
    (hM : IsHolonomicDModule M) (h) :
    (F.obj ⟨(singleFunctor _ 0).obj
      (((externalProduct (point (k := k)).obj Y.obj).obj M).obj B), h⟩).obj.IsGE β := by
  have := (point (k := k)).property.1
  have hpY : Smooth ((point (k := k)).obj ⨯ Y.obj).hom := (prodVariety point Y).property.1
  have := Y.property.1
  let G := (externalProduct (point (k := k)).obj Y.obj).flip.obj B
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (point (k := k)).obj)) :=
    fun M => IsHolonomicDModule M ∧ ∀ h, (F.obj ⟨(singleFunctor _ 0).obj (G.obj M), h⟩).obj.IsGE β
  have hG (M : SheafOfModules.{u} (differentialOperatorSheaf (point (k := k)).obj))
      (hM : IsHolonomicDModule M) : holonomicComplexes _ ((singleFunctor _ 0).obj (G.obj M)) :=
    holonomicComplexes_single _ (isHolonomicDModule_externalProduct hpY hM hB)
  have hiso : S.IsClosedUnderIsomorphisms := ⟨fun {M M'} e hM => by
    have hM' := IsHolonomicDModule.prop_of_iso e hM.1
    refine ⟨hM', fun h => ?_⟩
    have := hM.2 (hG M hM.1)
    let i : (F.obj ⟨_, hG M hM.1⟩).obj ≅ (F.obj ⟨_, h⟩).obj :=
      (holonomicComplexes _).ι.mapIso (F.mapIso ((holonomicComplexes _).ι.preimageIso
        (X := ⟨_, hG M hM.1⟩) (Y := ⟨_, h⟩) ((singleFunctor _ 0).mapIso (G.mapIso e))))
    exact TStructure.t.isGE_of_iso i β⟩
  have hzero {M : SheafOfModules.{u} (differentialOperatorSheaf (point (k := k)).obj)}
      (hM : IsZero M) : S M := by
    refine ⟨IsHolonomicDModule.prop_of_isZero hM, fun h => ?_⟩
    have h0 : IsZero (⟨(singleFunctor _ 0).obj (G.obj M), h⟩ : Hol.{w} (prodVariety point Y)) := by
      rw [IsZero.iff_id_eq_zero]
      exact ObjectProperty.hom_ext _
        (((singleFunctor _ 0).map_isZero (G.map_isZero hM)).eq_of_src _ _)
    exact (isGE_iff _ _).2 fun j _ =>
      (homologyFunctor _ j).map_isZero ((holonomicComplexes _).ι.map_isZero (F.map_isZero h0))
  have : S.ContainsZero := ⟨0, isZero_zero _, hzero (isZero_zero _)⟩
  have : S.IsClosedUnderExtensions := ⟨fun {K} hK h₁ h₃ => by
    have h₂ : IsHolonomicDModule K.X₂ := IsHolonomicDModule.prop_X₂_of_shortExact hK h₁.1 h₃.1
    refine ⟨h₂, fun h => ?_⟩
    obtain ⟨f, g, δ, hd⟩ := (holonomicComplexes _).exists_distinguished_of_prop
      (hK.map_of_exact G).singleTriangle_distinguished (hG _ h₁.1) h (hG _ h₃.1)
    exact isGE_obj₂ ((F ⋙ (holonomicComplexes _).ι).map_distinguished _ hd) _ (h₁.2 _) (h₃.2 _)⟩
  exact (Point.prop_of_isHolonomicDModule obj_point S ⟨isHolonomicDModule_structureModule, hO⟩
    hM).2 h

/-- On the product with the point `O ⊠ B` is the inverse image of `B`. -/
theorem nonempty_pointExternalProduct_iso {Y : SmoothVariety k} [Smooth Y.obj.hom]
    [Smooth (point (k := k)).obj.hom] [QuasiCompact (prodVariety (point (k := k)) Y).obj.hom]
    (B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)) :
    Nonempty ((shriekPullback (prodVarietySnd (point (k := k)) Y).hom).obj
        ((singleFunctor _ 0).obj B) ≅
      (singleFunctor _ 0).obj (((externalProduct (point (k := k)).obj Y.obj).obj
        (structureModule (point (k := k)).obj)).obj B)) := by
  have : SmoothOfRelativeDimension 0 (toSchemeHom (toPoint (point (k := k)))) := by
    rw [hom_ext_point (toPoint (point (k := k))) (𝟙 _)]
    exact inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  have : SmoothOfRelativeDimension 0 (toSchemeHom (prodVarietySnd (point (k := k)) Y)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 0)
      (isPullback_prodVariety point Y) this
  obtain ⟨b⟩ := nonempty_shriekPullback_single_shift_iso (prodVarietySnd (point (k := k)) Y) 0 B
  exact ⟨b ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫
    (singleFunctor _ 0).mapIso (structureExternalIso (point (k := k)).obj Y.obj B).symm⟩

variable (P : HolonomicPreservation.{w} k)

/-- A lower bound for `b^! B` holds for `p^! A ⊠ B`, moved by one for `p^! A`. -/
theorem isGE_obj_holPull_pointMap {C Y Z : SmoothVariety k} (p : point ⟶ C)
    {A : SheafOfModules.{u} (differentialOperatorSheaf C.obj)} (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hB : IsHolonomicDModule B)
    (hAB : IsHolonomicDModule (((externalProduct C.obj Y.obj).obj A).obj B)) {m β : ℤ}
    (hm : ((P.holPull p).obj (moduleComplex C hA)).obj.IsGE m)
    (F : Hol.{w} (prodVariety (point (k := k)) Y) ⥤ Hol.{w} Z) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : (F.obj ((P.holPull (prodVarietySnd point Y)).obj (moduleComplex Y hB))).obj.IsGE β) :
    (F.obj ((P.holPull (prodVarietyMap p Y)).obj
      (moduleComplex (prodVariety C Y) hAB))).obj.IsGE (m + β) := by
  have := C.property.1
  have := Y.property.1
  have := (point (k := k)).property.1
  have := (point (k := k)).property.2.2
  have := (prodVariety (point (k := k)) Y).property.2.2
  have hK (n : ℤ) := nonempty_homology_shriekPullback_externalProduct_iso p A B n
  refine isGE_obj_of_homology (Q := holonomicComplexes (prodVariety (point (k := k)) Y).obj)
    IsHolonomicDModule rfl (F ⋙ (holonomicComplexes _).ι)
    (K := (P.holPull (prodVarietyMap p Y)).obj (moduleComplex (prodVariety C Y) hAB))
      ((isGE_iff _ _).2 fun n hn => ?_) fun i h => ?_
  · obtain ⟨e⟩ := hK n
    exact (((externalProduct (point (k := k)).obj Y.obj).flip.obj B).map_isZero
      ((isGE_iff _ _).1 hm n hn)).of_iso e
  · obtain ⟨e⟩ := hK i
    have h' : holonomicComplexes (prodVariety (point (k := k)) Y).obj ((singleFunctor _ 0).obj
        (((externalProduct (point (k := k)).obj Y.obj).obj ((homologyFunctor _ i).obj
          ((shriekPullback p.hom).obj ((singleFunctor _ 0).obj A)))).obj B)) :=
      (holonomicComplexes _).prop_of_iso ((singleFunctor _ 0).mapIso e) h
    exact isGE_of_hol_iso (F.mapIso ((holonomicComplexes _).ι.preimageIso
        (X := ⟨_, h'⟩) (Y := ⟨_, h⟩) ((singleFunctor _ 0).mapIso e.symm)))
      (isGE_obj_pointExternalProduct F hB (fun h₀ => isGE_of_hol_iso (F.mapIso
        ((holonomicComplexes _).ι.preimageIso
          (X := (P.holPull (prodVarietySnd point Y)).obj (moduleComplex Y hB)) (Y := ⟨_, h₀⟩)
          (nonempty_pointExternalProduct_iso (Y := Y) B).some)) hF)
        (((P.holPull p).obj (moduleComplex C hA)).property.2 i) h')

/-- **One constant factor.** If `x` is constant in the first factor, at `p`, lower bounds for
`p^! A` and for the image of `b^! B` add up to one for the image of `x^! (A ⊠ B)`. -/
theorem isGE_obj_externalProduct_of_costalk {C Y T Z : SmoothVariety k} (x : T ⟶ prodVariety C Y)
    (p : point ⟶ C) (hx : x ≫ prodVarietyFst C Y = toPoint T ≫ p)
    {A : SheafOfModules.{u} (differentialOperatorSheaf C.obj)} (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hB : IsHolonomicDModule B)
    (hAB : IsHolonomicDModule (((externalProduct C.obj Y.obj).obj A).obj B)) {m β : ℤ}
    (hm : ((P.holPull p).obj (moduleComplex C hA)).obj.IsGE m)
    (Φ : Hol.{w} T ⥤ Hol.{w} Z) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : (Φ.obj ((P.holPull (x ≫ prodVarietySnd C Y)).obj (moduleComplex Y hB))).obj.IsGE β) :
    (Φ.obj ((P.holPull x).obj (moduleComplex (prodVariety C Y) hAB))).obj.IsGE (m + β) := by
  let s : T ⟶ prodVariety point Y :=
    ObjectProperty.homMk (prod.lift (toPoint T).hom (x ≫ prodVarietySnd C Y).hom)
  have hs₁ : s ≫ prodVarietyMap p Y = x := ObjectProperty.hom_ext _ (by
    change prod.lift (toPoint T).hom (x ≫ prodVarietySnd C Y).hom ≫ prod.map p.hom (𝟙 Y.obj) = x.hom
    rw [prod.lift_map, Category.comp_id]
    refine Eq.trans ?_ ((prod.comp_lift x.hom prod.fst prod.snd).symm.trans
      ((congrArg (x.hom ≫ ·) prod.lift_fst_snd).trans (Category.comp_id _)))
    exact congrArg (prod.lift · _) (congrArg InducedCategory.Hom.hom hx).symm)
  have hs₂ : s ≫ prodVarietySnd point Y = x ≫ prodVarietySnd C Y :=
    ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  obtain ⟨c₁⟩ := P.nonempty_holPullComp s (prodVarietyMap p Y)
  rw [hs₁] at c₁
  obtain ⟨c₂⟩ := P.nonempty_holPullComp s (prodVarietySnd point Y)
  rw [hs₂] at c₂
  have h := isGE_obj_holPull_pointMap P p hA hB hAB hm (P.holPull s ⋙ Φ) (β := β)
    (isGE_of_hol_iso (Φ.mapIso (c₂.app (moduleComplex Y hB)).symm) hΦ)
  exact isGE_of_hol_iso (Φ.mapIso (c₁.app (moduleComplex (prodVariety C Y) hAB))) h

end SatakeTheory

end
