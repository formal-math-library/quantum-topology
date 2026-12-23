/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.BaseChange.Exchange
import Canon.Lemmas.SatakeTheory.BaseChange.Mates

/-!
# Base-change maps exist and are invertible

Every cartesian square of smooth separated schemes of finite type has a base-change map on
holonomic complexes, and every base-change map is invertible, so the choices in it are harmless.

## Main results

* `SatakeTheory.BaseChange.exists_isBaseChangeMap`
* `SatakeTheory.BaseChange.isIso_of_isBaseChangeMap`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands ProperComparison

noncomputable section

namespace SatakeTheory.BaseChange

section Formal

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- An adjunction between equal functors. -/
theorem nonempty_adjunction_of_eq {F F' : A ⥤ B} {G G' : B ⥤ A} (hF : F = F') (hG : G = G')
    (adj : F ⊣ G) : Nonempty (F' ⊣ G') := by
  subst hF hG
  exact ⟨adj⟩

/-- A comparison isomorphism between composites of equal functors. -/
theorem nonempty_comp_iso_of_eq {F F' : A ⥤ B} {G G' : B ⥤ C} {H H' : A ⥤ C} (hF : F = F')
    (hG : G = G') (hH : H = H') (a : F ⋙ G ≅ H) : Nonempty (F' ⋙ G' ≅ H') := by
  subst hF hG hH
  exact ⟨a⟩

/-- A comparison isomorphism for a square of equal functors. -/
theorem nonempty_square_iso_of_eq {F F' : A ⥤ B} {G G' : B ⥤ D} {H H' : A ⥤ C} {K K' : C ⥤ D}
    (hF : F = F') (hG : G = G') (hH : H = H') (hK : K = K') (b : F ⋙ G ≅ H ⋙ K) :
    Nonempty (F' ⋙ G' ≅ H' ⋙ K') := by
  subst hF hG hH hK
  exact ⟨b⟩

/-- A square with invertible mate for equal functors. -/
theorem exists_isIso_mate_of_eq {L L' : A ⥤ B} {R R' : B ⥤ A} {L₁ L₁' : C ⥤ D} {R₁ R₁' : D ⥤ C}
    {F F' : A ⥤ C} {G G' : B ⥤ D} (hL : L = L') (hR : R = R') (hL₁ : L₁ = L₁') (hR₁ : R₁ = R₁')
    (hF : F = F') (hG : G = G') (adj : L ⊣ R) (adj₁ : L₁ ⊣ R₁) (c : F ⋙ L₁ ≅ L ⋙ G)
    (h : IsIso (mateEquiv adj adj₁ (TwoSquare.mk _ _ _ _ c.hom)).natTrans) :
    ∃ (adj₁ : L₁' ⊣ R₁') (adj : L' ⊣ R') (c : F' ⋙ L₁' ≅ L' ⋙ G'),
      IsIso (mateEquiv adj adj₁ (TwoSquare.mk _ _ _ _ c.hom)).natTrans := by
  subst hL hR hL₁ hR₁ hF hG
  exact ⟨adj₁, adj, c, h⟩

/-- Restricting a functor to full subcategories does not see how it is shown to preserve them. -/
theorem lift_ι_comp_eq (P : ObjectProperty A) (Q : ObjectProperty B) (F : A ⥤ B)
    (h : ∀ M : P.FullSubcategory, Q (F.obj (P.ι.obj M)))
    (h' : ∀ M : P.FullSubcategory, Q (F.obj M.obj)) : Q.lift (P.ι ⋙ F) h = Q.lift (P.ι ⋙ F) h' :=
  rfl

end Formal

variable {k : Type u} [Field k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [CharZero k] {P : HolonomicPreservation.{w} k}

section Restrict

variable (P) {X Y : SmoothVariety k} (f : X ⟶ Y)

/-- The direct image on holonomic complexes, for any proof that it preserves them. -/
theorem holPush_eq (h : ∀ M, holonomicComplexes X.obj M →
    holonomicComplexes Y.obj ((directImage f.hom).obj M)) : P.holPush f = holonomicRestrict h :=
  lift_ι_comp_eq _ _ (directImage f.hom) (fun M => P.push f _ M.property)
    fun M => h M.obj M.property

/-- The extraordinary inverse image on holonomic complexes, for any proof that it preserves
them. -/
theorem holPull_eq (h : ∀ M, holonomicComplexes Y.obj M →
    holonomicComplexes X.obj ((shriekPullback f.hom).obj M)) : P.holPull f = holonomicRestrict h :=
  lift_ι_comp_eq _ _ (shriekPullback f.hom) (fun M => P.pull f _ M.property)
    fun M => h M.obj M.property

/-- The inverse image on holonomic complexes, for any proof that it preserves them. -/
theorem holStar_eq (h : ∀ M, holonomicComplexes Y.obj M →
    holonomicComplexes X.obj ((starPullback f.hom).obj M)) : P.holStar f = holonomicRestrict h :=
  lift_ι_comp_eq _ _ (starPullback f.hom) (fun M => P.star f _ M.property)
    fun M => h M.obj M.property

end Restrict

/-- A base-change map is an exchange map for the direct image and the two inverse images. -/
theorem isBaseChangeMap_iff {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [QuasiCompact Y.hom] [Smooth Y'.hom] [QuasiCompact Y'.hom] [Smooth Y''.hom]
    [QuasiCompact Y''.hom] [Smooth Z.hom] [QuasiCompact Z.hom] {g' : Z ⟶ Y} {f' : Z ⟶ Y''}
    {f : Y ⟶ Y'} {g : Y'' ⟶ Y'} {e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
      (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f'} :
    IsBaseChangeMap.{w} g' f' f g e ↔ IsExchangeMap (@directImage k _ _) (@shriekPullback k _)
      (@starPullback k _ _) g' f' f g e :=
  Iff.rfl

variable [IsAlgClosed k] (I : HolonomicInputs P)

include I in
/-- Along a projection every mate is invertible, for functors equal to the direct and inverse
images. -/
theorem isIso_mate_of_eq {W X Y Pr Q : SmoothVariety k} (f : X ⟶ Y) (q : Pr ⟶ W)
    (p : Pr ⟶ Y) (p₁ : Q ⟶ X) (f₁ : Q ⟶ Pr)
    (hP : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint W))
      (toSchemeHom (toPoint Y)))
    (hQ : IsPullback (toSchemeHom p₁) (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom p))
    {A : Hol.{w} Y ⥤ Hol.{w} X} {B : Hol.{w} X ⥤ Hol.{w} Y} {A₁ : Hol.{w} Pr ⥤ Hol.{w} Q}
    {B₁ : Hol.{w} Q ⥤ Hol.{w} Pr} {C : Hol.{w} Y ⥤ Hol.{w} Pr} {C₁ : Hol.{w} X ⥤ Hol.{w} Q}
    (hA : P.holStar f = A) (hB : P.holPush f = B) (hA₁ : P.holStar f₁ = A₁)
    (hB₁ : P.holPush f₁ = B₁) (hC : P.holPull p = C) (hC₁ : P.holPull p₁ = C₁)
    (adj : A ⊣ B) (adj₁ : A₁ ⊣ B₁) (b : C ⋙ A₁ ≅ A ⋙ C₁) :
    IsIso (mateEquiv adj adj₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans := by
  subst hA hB hA₁ hB₁ hC hC₁
  exact isIso_mate I f q p p₁ f₁ hP hQ adj adj₁ b

include I in
/-- **Every base-change map is invertible**, so the choices made in one are harmless. -/
theorem isIso_of_isBaseChangeMap {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
    [QuasiCompact Y'.hom] [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
    [Smooth Z.hom] [QuasiCompact Z.hom] {g' : Z ⟶ Y} {f' : Z ⟶ Y''} {f : Y ⟶ Y'} {g : Y'' ⟶ Y'}
    {e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
      (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f'}
    (h : IsBaseChangeMap.{w} g' f' f g e) : IsIso e :=
  (isBaseChangeMap_iff.1 h).isIso fun f q p p₁ f₁ hP hQ hf hf₁ hp hp₁ hs hs₁ =>
    isIso_mate_of_eq I f q p p₁ f₁ hP hQ (holStar_eq P f hs) (holPush_eq P f hf)
      (holStar_eq P f₁ hs₁) (holPush_eq P f₁ hf₁) (holPull_eq P p hp) (holPull_eq P p₁ hp₁)

include I in
/-- Base-change maps exist, for smooth varieties. -/
theorem exists_isBaseChangeMap_of_smoothVariety {X Y W V : SmoothVariety k} (g' : V ⟶ X)
    (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    ∃ e, IsBaseChangeMap.{w} g'.hom f'.hom f.hom g.hom e :=
  (exists_lift (toPoint W) (toPoint Y) (𝟙 W) g ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun γ ⟨hγ₁, hγ₂⟩ =>
  (exists_lift (toPoint W) (toPoint Y) (pullbackFst (toPoint W) (toPoint X))
    (pullbackSnd (toPoint W) (toPoint X) ≫ f) ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun f₁ ⟨hf₁, hf₂⟩ =>
  (exists_lift (toPoint W) (toPoint X) f' g' ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun γ' ⟨hγ'₁, hγ'₂⟩ => by
  let O := I.operations
  let r := pullbackSnd (toPoint W) (toPoint Y)
  let r₁ := pullbackSnd (toPoint W) (toPoint X)
  have hsq : IsPullback (toSchemeHom r₁) (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom r) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hf₂).symm
      (isPullback_pullbackVariety (toPoint W) (toPoint Y)).flip
    rw [show toSchemeHom f₁ ≫ toSchemeHom (pullbackFst (toPoint W) (toPoint Y)) =
        toSchemeHom (pullbackFst (toPoint W) (toPoint X)) from congrArg toSchemeHom hf₁,
      show toSchemeHom f ≫ toSchemeHom (toPoint Y) = toSchemeHom (toPoint X) from
        congrArg toSchemeHom (eq_toPoint (f ≫ toPoint Y))]
    exact (isPullback_pullbackVariety (toPoint W) (toPoint X)).flip
  have hw : γ' ≫ f₁ = f' ≫ γ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hf₁, hγ'₁, Category.assoc, hγ₁, Category.comp_id])
    (by rw [Category.assoc, hf₂, ← Category.assoc, hγ'₂, Category.assoc, hγ₂]
        exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w))
  have hl : IsPullback (toSchemeHom γ') (toSchemeHom f') (toSchemeHom f₁) (toSchemeHom γ) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hw) hsq
    rw [show toSchemeHom γ' ≫ toSchemeHom r₁ = toSchemeHom g' from congrArg toSchemeHom hγ'₂,
      show toSchemeHom γ ≫ toSchemeHom r = toSchemeHom g from congrArg toSchemeHom hγ₂]
    exact h
  have hc : IsClosedImmersion (toSchemeHom γ) := isClosedImmersion_of_comp_eq_id hγ₁
  have hc' : IsClosedImmersion (toSchemeHom γ') := MorphismProperty.of_isPullback hl.flip hc
  have iW := (pullbackVariety (toPoint W) (toPoint Y)).property
  have iX := (pullbackVariety (toPoint W) (toPoint X)).property
  have adjf := nonempty_adjunction_of_eq (holStar_eq P f (P.star f)) (holPush_eq P f (P.push f))
    (O.starAdj f)
  have adjf₁ := nonempty_adjunction_of_eq (holStar_eq P f₁ (P.star f₁))
    (holPush_eq P f₁ (P.push f₁)) (O.starAdj f₁)
  have ha := nonempty_comp_iso_of_eq (holPull_eq P r (P.pull r)) (holPull_eq P γ (P.pull γ))
    (holPull_eq P g (P.pull g)) ((O.pullComp γ r).some ≪≫ eqToIso (congrArg P.holPull hγ₂))
  have ha' := nonempty_comp_iso_of_eq (holPull_eq P r₁ (P.pull r₁)) (holPull_eq P γ' (P.pull γ'))
    (holPull_eq P g' (P.pull g')) ((O.pullComp γ' r₁).some ≪≫ eqToIso (congrArg P.holPull hγ'₂))
  have hb := nonempty_square_iso_of_eq (holPull_eq P r (P.pull r)) (holStar_eq P f₁ (P.star f₁))
    (holStar_eq P f (P.star f)) (holPull_eq P r₁ (P.pull r₁))
    (I.exists_isIso_mate_projection f f₁ hf₁ hf₂).choose
  have hm := exists_isIso_mate_of_eq (holPush_eq P γ' (P.push γ')) (holPull_eq P γ' (P.pull γ'))
    (holPush_eq P γ (P.push γ)) (holPull_eq P γ (P.pull γ)) (holPush_eq P f' (P.push f'))
    (holPush_eq P f₁ (P.push f₁)) (I.closedAdj γ' hc').choose (I.closedAdj γ hc).choose
    ((O.pushComp f' γ).some ≪≫ eqToIso (congrArg P.holPush hw.symm) ≪≫
      (O.pushComp γ' f₁).some.symm)
    (P.isIso_holMate (fun f g => I.nonempty_pushComp f g) I.closedAdj γ' f' f₁ γ hl _ _ _)
  exact (exists_isExchangeMap iW.1 iW.2.1 iW.2.2 iX.1 iX.2.1 iX.2.2
    (isPullback_pullbackVariety (toPoint W) (toPoint Y))
    (congrArg (fun m : W ⟶ W => m.hom) hγ₁) (congrArg (fun m : W ⟶ Y => m.hom) hγ₂) hsq hl
    (congrArg (fun m : V ⟶ X => m.hom) hγ'₂)
    (exists_isMateComposite _ adjf adjf₁ ha ha' hb hm)).imp fun _ => isBaseChangeMap_iff.2

include I in
/-- **Every cartesian square has a base-change map.** -/
theorem exists_isBaseChangeMap {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
    [QuasiCompact Y'.hom] [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
    [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
    (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y')
    (h : IsPullback g'.left f'.left f.left g.left) : ∃ e, IsBaseChangeMap.{w} g' f' f g e :=
  exists_isBaseChangeMap_of_smoothVariety I (X := ⟨Y, ‹_›, ‹_›, ‹_›⟩) (Y := ⟨Y', ‹_›, ‹_›, ‹_›⟩)
    (W := ⟨Y'', ‹_›, ‹_›, ‹_›⟩) (V := ⟨Z, ‹_›, ‹_›, ‹_›⟩) (ObjectProperty.homMk g')
    (ObjectProperty.homMk f') (ObjectProperty.homMk f) (ObjectProperty.homMk g) h

end SatakeTheory.BaseChange
