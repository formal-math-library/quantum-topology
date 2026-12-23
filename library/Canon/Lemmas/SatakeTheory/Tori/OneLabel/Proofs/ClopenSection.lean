import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.ClopenLifts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Pieces
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.UniversalSection

/-!
# Universal arrows of D-modules at a point with clopen lifts

Let `T` be a morphism of prestacks in groupoids whose pullback of D-modules has left adjoints stable
under base change, and let `c` be a point at which `T` is faithful and has clopen lifts.  The points
of the source with an identification of the image of `c` with their image then decompose into the
morphisms out of `c` and a part that meets no such morphism.  So a universal arrow to pullback along
`T` is, at `c`, a split monomorphism, and an isomorphism when its source vanishes on the other part.

## Main definitions

* `SatakeTheory.Tori.sliceSection T c`

## Main results

* `SatakeTheory.Tori.isSplitMono_map_of_hasClopenLifts`
* `SatakeTheory.Tori.isIso_map_of_hasClopenLifts`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp sheafPullback_square qcohHo)

noncomputable section

namespace SatakeTheory.Tori

section Section

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}
  (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (c : W.obj)

/-- The morphisms out of a point as points with an identification of its image. -/
def sliceSection : (sliceBase c).toBasedCategory ⥤ᵇ (sliceTotal T (T.obj c)).toBasedCategory where
  toFunctor := CategoryOfElements.map
    { app _ := ↾fun g => T.map g
      naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun g => T.map_comp g φ }
  w := rfl

/-- The points with an identification of the image of `c` with their image that is nowhere the image
of a morphism out of `c`. -/
def offSection : ObjectProperty (sliceTotal T (T.obj c)).obj := fun a =>
  ∀ (b : W.obj) (ψ : a.1 ⟶ b), IsReduced (W.p.obj b) → Nontrivial (W.p.obj b) →
    ∀ g : c ⟶ b, T.map g ≠ a.2 ≫ T.map ψ

variable {T c}

/-- The points off the section pass to targets. -/
theorem offSection_of_hom {a b : (sliceTotal T (T.obj c)).obj} (φ : a ⟶ b)
    (ha : offSection T c a) : offSection T c b := fun b' ψ hr hn g hg =>
  ha b' (φ.1 ≫ ψ) hr hn g (hg.trans ((congrArg (· ≫ T.map ψ) φ.2.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (a.2 ≫ ·) (T.map_comp φ.1 ψ).symm))))

variable (T c) in
/-- The section and the part off it. -/
def sectionPiece (i : Bool) : ClassicalPrestack k :=
  match i with
  | true => sliceBase c
  | false => restrictPoints _ (offSection T c) offSection_of_hom

variable (T c) in
/-- The maps of the section and the part off it. -/
def sectionPieceMap (i : Bool) :
    (sectionPiece T c i).toBasedCategory ⥤ᵇ (sliceTotal T (T.obj c)).toBasedCategory :=
  match i with
  | true => sliceSection T c
  | false => restrictPointsι _ (offSection T c) offSection_of_hom

variable [Algebra ℚ k]

/-- **D-modules on the slice decompose** into those on the section and those off it. -/
theorem isEquivalence_pi'_sectionPieceMap (hc : HasClopenLifts T c)
    (hf : ∀ b, IsReduced (W.p.obj b) → Nontrivial (W.p.obj b) →
      Function.Injective (T.map : (c ⟶ b) → _)) :
    (Functor.pi' fun i => sheafPullback (deRhamMap (sectionPieceMap T c i))).IsEquivalence := by
  refine isEquivalence_pi'_sheafPullback _ ?_ ?_ ?_
  · rintro (_ | _) z z' hr hn
    · exact ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
    · exact ⟨fun a b h => CategoryOfElements.ext _ _ _ (congrArg (fun t => t.1) h), fun f =>
        ⟨CategoryOfElements.homMk _ _ f.1 (hf _ hr hn ((T.map_comp _ _).trans f.2)), rfl⟩⟩
  · rintro (_ | _) (_ | _) z z' hr hn ⟨f⟩
    · rfl
    · exact (z.property z'.1 f.1 hr hn z'.2 f.2.symm).elim
    · exact (z'.property _ (𝟙 _) hr hn (z.2 ≫ f.1) ((T.map_comp _ _).trans (f.2.trans
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (T.map_id _).symm))))).elim
    · rfl
  · intro a ha
    obtain ⟨n, e, he, h⟩ := hc a.1 a.2 ha
    refine ⟨n, e, he, fun l b φ hr hl => ?_⟩
    obtain ⟨g, hg⟩ | hn := h l b.1 φ.1 hr hl
    · exact ⟨true, ⟨b.1, g⟩, ⟨CategoryOfElements.homMk _ _ (𝟙 _)
        ((congrArg (_ ≫ ·) (T.map_id _)).trans ((Category.comp_id _).trans (hg.trans φ.2)))⟩⟩
    · exact ⟨false, ⟨b, fun b' ψ hr hn' g hg => hn b' ψ hr hn' g (hg.trans
        ((congrArg (· ≫ T.map ψ) φ.2.symm).trans (Category.assoc _ _ _)))⟩, ⟨𝟙 _⟩⟩

omit [Algebra ℚ k] in
/-- Morphisms under a point are those under its image. -/
theorem bijective_map_under {a b : W.obj} (φ : c ⟶ a) (φ' : c ⟶ b) :
    Function.Bijective fun χ : {χ : a ⟶ b // φ ≫ χ = φ'} =>
      (⟨T.map χ.1, (T.map_comp _ _).symm.trans (congrArg T.map χ.2)⟩ :
        {χ : T.obj a ⟶ T.obj b // T.map φ ≫ χ = T.map φ'}) := by
  have hw : ∀ {x y : W.obj} (χ : x ⟶ y), V.p.map (T.map χ) =
      eqToHom (T.w_obj x) ≫ W.p.map χ ≫ eqToHom (T.w_obj y).symm := fun χ =>
    Functor.congr_hom T.w χ
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h' : T.map x = T.map y := congrArg Subtype.val h
    have h₁ : W.p.map x = W.p.map y := by
      have h₂ := congrArg V.p.map h'
      rw [hw, hw] at h₂
      exact (cancel_mono _).1 ((cancel_epi _).1 h₂)
    exact Subtype.ext ((W.existsUnique_factor φ φ' (W.p.map x)
      (by rw [← hx, W.p.map_comp])).unique ⟨rfl, hx⟩ ⟨h₁.symm, hy⟩)
  · rintro ⟨χ, hχ⟩
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := W.existsUnique_factor φ φ'
      (eqToHom (T.w_obj a).symm ≫ V.p.map χ ≫ eqToHom (T.w_obj b)) (by
        have := congrArg V.p.map hχ
        rw [V.p.map_comp, hw, hw] at this
        simpa using congrArg (fun t => eqToHom (T.w_obj c).symm ≫ t ≫ eqToHom (T.w_obj b)) this)
    refine ⟨⟨x, hx'⟩, Subtype.ext ((V.existsUnique_factor (T.map φ) (T.map φ') (V.p.map χ)
      (by rw [← hχ, V.p.map_comp])).unique ⟨?_, ?_⟩ ⟨rfl, hχ⟩)⟩
    · rw [hw, hx]
      simp
    · rw [← T.map_comp, hx']

omit [Algebra ℚ k] in
/-- Morphisms out of the image of a point lift, up to isomorphism. -/
theorem exists_lift_under {a : V.obj} (m : T.obj c ⟶ a) :
    ∃ (b : W.obj) (g : c ⟶ b) (θ : T.obj b ⟶ a), T.map g ≫ θ = m := by
  have hw : ∀ {x y : W.obj} (χ : x ⟶ y), V.p.map (T.map χ) =
      eqToHom (T.w_obj x) ≫ W.p.map χ ≫ eqToHom (T.w_obj y).symm := fun χ =>
    Functor.congr_hom T.w χ
  obtain ⟨b, g, hg⟩ := W.exists_lift c (eqToHom (T.w_obj c).symm ≫ V.p.map m)
  have hb : W.p.obj b = V.p.obj a :=
    IsHomLift.codomain_eq W.p (eqToHom (T.w_obj c).symm ≫ V.p.map m) g
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := V.existsUnique_factor (T.map g) m
    (eqToHom ((T.w_obj b).trans hb)) (by
      have hg' : W.p.map g = (eqToHom (T.w_obj c).symm ≫ V.p.map m) ≫ eqToHom hb.symm := by
        simpa using IsHomLift.fac' W.p (eqToHom (T.w_obj c).symm ≫ V.p.map m) g
      rw [hw, hg']
      simp)
  exact ⟨b, g, θ, hθ⟩

variable (T c) in
/-- **The section of a slice** is an equivalence on D-modules. -/
theorem isEquivalence_dmodPullback_sliceSection :
    InfinityCat.IsEquivalence (dmodPullback ((sliceSection T c).comp (sliceMap T (T.obj c)))) := by
  refine isEquivalence_dmodPullback_of_clopen _ (fun z z' _ _ => ?_) fun a _ => ?_
  · exact bijective_map_under (T := T) z.2 z'.2
  · obtain ⟨b, g, θ, h⟩ := exists_lift_under (T := T) a.2
    exact ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ _ φ _ _ =>
      ⟨⟨b, g⟩, ⟨CategoryOfElements.homMk _ _ θ h ≫ φ⟩⟩⟩

end Section

section Restriction

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {c : W.obj} (hc : HasClopenLifts T c)
  (hf : ∀ b, IsReduced (W.p.obj b) → Nontrivial (W.p.obj b) →
    Function.Injective (T.map : (c ⟶ b) → _))
  (A B : qcohHo.obj (op (deRham (sliceTotal T (T.obj c)))))

include hc hf

/-- The restriction to the section is surjective on classes of maps. -/
theorem surjective_map_sliceSection :
    Function.Surjective ((sheafPullback (deRhamMap (sliceSection T c))).map : (A ⟶ B) → _) := by
  have := isEquivalence_pi'_sectionPieceMap hc hf
  have hz := Prestack.isStableCategory_qcoh (deRham (sectionPiece T c false))
  have := hz.quasicategory
  have : HasZeroObject (qcohHo.obj (op (deRham (sectionPiece T c false)))) :=
    hasZeroObject_hoFunctor hz.exists_zero
  let _ : HasZeroMorphisms (qcohHo.obj (op (deRham (sectionPiece T c false)))) :=
    HasZeroObject.zeroMorphismsOfZeroObject
  intro x
  obtain ⟨f, hf⟩ := (Functor.pi' fun i =>
    sheafPullback (deRhamMap (sectionPieceMap T c i))).map_surjective (X := A) (Y := B)
      (Bool.rec (0 : (sheafPullback (deRhamMap (sectionPieceMap T c false))).obj A ⟶
        (sheafPullback (deRhamMap (sectionPieceMap T c false))).obj B) x)
  exact ⟨f, congrFun hf true⟩

/-- The restriction to the section is bijective on classes of maps from a sheaf that vanishes off
it. -/
theorem bijective_map_sliceSection
    (hA : IsZero ((sheafPullback (deRhamMap (sectionPieceMap T c false))).obj A)) :
    Function.Bijective ((sheafPullback (deRhamMap (sliceSection T c))).map : (A ⟶ B) → _) := by
  refine ⟨fun f g h => ?_, surjective_map_sliceSection hc hf A B⟩
  have := isEquivalence_pi'_sectionPieceMap hc hf
  refine (Functor.pi' fun i => sheafPullback (deRhamMap (sectionPieceMap T c i))).map_injective
    (funext fun i => ?_)
  cases i
  · exact hA.eq_of_src _ _
  · exact h

end Restriction

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {c : W.obj}

/-- Restricting first to the slice and then to the section is restriction to the point. -/
theorem sheafPullback_elementsProj_comp_sliceSection :
    sheafPullback (deRhamMap (elementsProj W (T.toFunctor ⋙ coyoneda.obj (op (T.obj c))))) ⋙
        sheafPullback (deRhamMap (sliceSection T c)) =
      sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op c)))) := by
  rw [← sheafPullback_comp]
  exact congrArg sheafPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))

variable (T c) in
/-- The section of the slice inverts pullback along the slice of the morphism. -/
theorem isEquivalence_sliceMap_comp_sliceSection :
    (sheafPullback (deRhamMap (sliceMap T (T.obj c))) ⋙
      sheafPullback (deRhamMap (sliceSection T c))).IsEquivalence := by
  have h : (sheafPullback (deRhamMap ((sliceSection T c).comp
      (sliceMap T (T.obj c))))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_sliceSection T c)
  rwa [show deRhamMap ((sliceSection T c).comp (sliceMap T (T.obj c))) =
      deRhamMap (sliceSection T c) ≫ deRhamMap (sliceMap T (T.obj c)) from
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl), sheafPullback_comp] at h

variable (hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap T))
  {M : qcohHo.obj (op (deRham W))} {N : qcohHo.obj (op (deRham V))}
  {η : M ⟶ (sheafPullback (deRhamMap T)).obj N}
  (hη : (sheafPullback (deRhamMap T)).IsUniversalArrowTo η)

include hT hη in
/-- A universal arrow restricts to the slice. -/
theorem isKeptUniversal_sliceMap (v : V.obj) :
    Prestack.IsKeptUniversal (deRhamMap_sliceMap_comp T v).symm η :=
  LanglandsTheory.isKeptUniversal_of_isPullback_right hT
    (leftFibrations_points_deRhamMap _
      (leftFibrations_pointsMap_elementsProj V (coyoneda.obj (op v))))
    (isPullback_points_deRhamMap (isPullback_pointsMap_sliceMap T v).flip
      (deRhamMap_sliceMap_comp T v).symm) (deRhamMap_sliceMap_comp T v).symm hη

variable (hc : HasClopenLifts T c) (hf : ∀ b, IsReduced (W.p.obj b) → Nontrivial (W.p.obj b) →
    Function.Injective (T.map : (c ⟶ b) → _))

include hT hη hc hf

/-- **A universal arrow at a point with clopen lifts is a split monomorphism.** -/
theorem isSplitMono_map_of_hasClopenLifts :
    IsSplitMono ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op c))))).map η) := by
  have := isEquivalence_sliceMap_comp_sliceSection T c
  have h := isSplitMono_map_of_surjective _ (sheafPullback (deRhamMap (sliceSection T c))) _
    (isKeptUniversal_sliceMap hT hη (T.obj c)) fun _ => surjective_map_sliceSection hc hf _ _
  rw [← sheafPullback_elementsProj_comp_sliceSection (T := T) (c := c)]
  rw [Functor.map_comp] at h
  exact ⟨⟨_, (Category.assoc _ _ _).symm.trans h.exists_splitMono.some.id⟩⟩

/-- **A universal arrow at a point with clopen lifts is an isomorphism** when its source vanishes
off the section. -/
theorem isIso_map_of_hasClopenLifts
    (hM : IsZero ((sheafPullback (deRhamMap (sectionPieceMap T c false))).obj
      ((sheafPullback (deRhamMap (elementsProj W
        (T.toFunctor ⋙ coyoneda.obj (op (T.obj c)))))).obj M))) :
    IsIso ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op c))))).map η) := by
  have := isEquivalence_sliceMap_comp_sliceSection T c
  have h := isIso_map_of_bijective _ (sheafPullback (deRhamMap (sliceSection T c))) _
    (isKeptUniversal_sliceMap hT hη (T.obj c)) fun _ => bijective_map_sliceSection hc hf _ _ hM
  rw [← sheafPullback_elementsProj_comp_sliceSection (T := T) (c := c)]
  rw [Functor.map_comp] at h
  exact (isIso_comp_right_iff _ _).1 h

end SatakeTheory.Tori
