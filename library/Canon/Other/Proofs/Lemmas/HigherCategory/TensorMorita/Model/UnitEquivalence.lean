import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitIcon
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitMorita

/-!
# Morphisms of canonical diagrams are morphisms of collages

Evaluation at the point is an equivalence from the morphisms between canonical diagrams on one
point to the morphisms of their collages, so morphisms and icons between such diagrams are
determined by, and extend uniquely from, that component. The extension is strictly compatible
with identities, composition and restriction.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B B' B'' : Collage k P}

/-- A colour of one point is empty or is the point. -/
theorem IsColourEmpty.or_eq_const (S : Fin 1 → Bool) : IsColourEmpty S ∨ S = fun _ ↦ true := by
  cases h : S 0
  · exact Or.inl fun i ↦ by rwa [Subsingleton.elim i 0]
  · exact Or.inr (funext fun i ↦ by rw [Subsingleton.elim i 0, h])

/-- The colour of the point is not empty. -/
theorem not_isColourEmpty_true : ¬ IsColourEmpty (fun _ : Fin 1 ↦ true) :=
  fun h ↦ Bool.noConfusion (h 0)

/-- The colours split off an empty one on at least one side. -/
theorem IsColourSum.isColourEmpty_or {T U W : Fin 1 → Bool} (s : IsColourSum T U W) :
    (IsColourEmpty T ∧ U = W) ∨ (IsColourEmpty U ∧ T = W) := by
  obtain ⟨h₁, h₂⟩ := s 0
  cases hT : T 0
  · refine Or.inl ⟨fun i ↦ by rwa [Subsingleton.elim i 0], funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, h₂, hT, Bool.false_or]
  · have hU : U 0 = false := by simpa [hT] using h₁
    refine Or.inr ⟨fun i ↦ by rwa [Subsingleton.elim i 0], funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, h₂, hU, Bool.or_false]

namespace LevelHom

section General

variable {m : ℕ} {L L' M M' : LevelData k m P}

/-- Morphisms of level diagrams with equal ends and equal data are equal. -/
theorem heq_of_data (e : L = M) (e' : L' = M') {F : LevelHom L L'} {G : LevelHom M M'}
    (hom : ∀ S, HEq (F.hom S) (G.hom S))
    (ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j),
      HEq (F.ν s h) (G.ν s h))
    (one : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j),
      HEq (F.oneIso hS h) (G.oneIso hS h)) : HEq F G := by
  subst e e'
  obtain ⟨Fh, Fν, Fo⟩ := F
  obtain ⟨Gh, Gν, Go⟩ := G
  obtain rfl : Fh = Gh := funext fun S ↦ eq_of_heq (hom S)
  obtain rfl : @Fν = @Gν := by
    funext T U W s i j h
    exact eq_of_heq (ν s h)
  obtain rfl : @Fo = @Go := by
    funext S hS i j h
    exact eq_of_heq (one hS h)
  rfl

end General

open LevelData UnitVect

variable (B B') in
/-- Evaluation at the point. -/
def atPoint : LevelHom (ofCollage B) (ofCollage B') ⥤ CollageHom B B' where
  obj F := F.hom fun _ ↦ true
  map η := η.app fun _ ↦ true

/-- Icons between canonical diagrams are determined at the point. -/
instance : (atPoint B B').Faithful where
  map_injective {F G} η θ e := LevelHom.hom_ext fun S ↦ by
    rcases IsColourEmpty.or_eq_const S with hS | rfl
    · refine app_ext_of_isUnitCollage (isUnitCollage_ofCollage B) hS fun i j h ↦ ?_
      rw [← cancel_epi (F.oneIso hS h).hom, η.oneIso_comm, θ.oneIso_comm]
    · exact e

open scoped Classical in
/-- Icons of collages extend to canonical diagrams. -/
instance : (atPoint B B').Full where
  map_surjective {F G} θ := by
    choose unit hunit using fun (S : Fin 1 → Bool) (hS : IsColourEmpty S) ↦
      exists_unit_icon (isUnitCollage_ofCollage B) hS F G
    let η : ∀ S, F.hom S ⟶ G.hom S := fun S ↦
      if hS : IsColourEmpty S then unit S hS
      else ((IsColourEmpty.or_eq_const S).resolve_left hS).symm ▸ θ
    have hη : ∀ {S} (hS : IsColourEmpty S), η S = unit S hS := fun hS ↦ dif_pos hS
    have hone : ∀ {S} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j), (F.oneIso hS h).hom ≫
        ((η S).app i j h).app (((ofCollage B).one hS).cell i j h) = (G.oneIso hS h).hom :=
      fun {S} hS {i j} h ↦ by rw [hη hS]; exact hunit S hS i j h
    refine ⟨{ app := η, ν_comm := fun {T U W} s {i j} h X Y ↦ ?_, oneIso_comm := hone },
      dif_neg not_isColourEmpty_true⟩
    rcases s.isColourEmpty_or with ⟨hT, rfl⟩ | ⟨hU, rfl⟩
    · exact ν_comm_of_isColourEmpty_left η (isUnitCollage_ofCollage B) hT s h (hone hT h) X Y
    · exact ν_comm_of_isColourEmpty_right η (isUnitCollage_ofCollage B) hU s h (hone hU h) X Y

/-- Morphisms of collages extend to canonical diagrams. -/
instance : (atPoint B B').EssSurj where
  mem_essImage F := ⟨ofCollageHom F, ⟨Iso.refl _⟩⟩

/-- Evaluation at the point is an equivalence. -/
instance : (atPoint B B').IsEquivalence where

end LevelHom

namespace UnitVect

open Copower

variable {t u w' b : Bool}

/-- The comparison of products for an identity is the identity. -/
theorem colourν_id (p : ColourSplit t u w') {i j : P} (h : i ≤ j) :
    HEq (colourν (CollageHom.id B) p h) fun (X : (colourCollage B t).Cell i j h)
      (Y : (colourCollage B u).Cell i j h) ↦ Iso.refl ((colourProd B p).obj h X Y) := by
  cases p
  · cases u
    · rfl
    · refine heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext ?_)
      refine (copower (B.hom i j h)).hom_ext fun v ↦ ?_
      exact (ι_mapIso_hom _ _ _ _ X Y v).trans (Category.comp_id _).symm
  · refine heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext ?_)
    refine (rightCopower (B.hom i j h)).hom_ext fun v ↦ ?_
    exact (ι_mapIso_hom _ _ _ _ Y X v).trans (Category.comp_id _).symm

/-- The comparison of units for an identity is the identity. -/
theorem colourOneIso_id (hb : b = false) {i j : P} (h : i ≤ j) :
    HEq (colourOneIso (CollageHom.id B) hb h) (Iso.refl ((colourOne B hb).cell i j h)) := by
  subst hb
  rfl

/-- The comparison of products for a composite is the composite comparison. -/
theorem colourν_comp_hom (F : CollageHom B B') (G : CollageHom B' B'') (p : ColourSplit t u w')
    {i j : P} (h : i ≤ j) :
    HEq (colourν (F.comp G) p h) fun (X : (colourCollage B t).Cell i j h)
      (Y : (colourCollage B u).Cell i j h) ↦ colourν G p h (((colourHom F t).app i j h).obj X)
        (((colourHom F u).app i j h).obj Y) ≪≫
          ((colourHom G w').app i j h).mapIso (colourν F p h X Y) := by
  cases p
  · cases u
    · exact heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext (Category.id_comp _).symm)
    · refine heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext ?_)
      refine (copower (B''.hom i j h)).hom_ext fun v ↦ ?_
      refine (ι_mapIso_hom ((F.comp G).app i j h) _ _ _ X Y v).trans (Eq.symm ?_)
      change _ ≫ (mapIso (G.app i j h) _ _ _ X ((F.app i j h).obj Y)).hom ≫
        (G.app i j h).map (mapIso (F.app i j h) _ _ _ X Y).hom = _
      refine (ι_mapIso_hom_assoc (G.app i j h) _ (copower (B'.hom i j h)) _ X _ v _).trans ?_
      exact ((G.app i j h).map_comp _ _).symm.trans (congrArg (G.app i j h).map
        (ι_mapIso_hom (F.app i j h) _ _ _ X Y v))
  · refine heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext ?_)
    refine (rightCopower (B''.hom i j h)).hom_ext fun v ↦ ?_
    refine (ι_mapIso_hom ((F.comp G).app i j h) _ _ _ Y X v).trans (Eq.symm ?_)
    change _ ≫ (mapIso (G.app i j h) _ _ _ Y ((F.app i j h).obj X)).hom ≫
      (G.app i j h).map (mapIso (F.app i j h) _ _ _ Y X).hom = _
    refine (ι_mapIso_hom_assoc (G.app i j h) _ (rightCopower (B'.hom i j h)) _ Y _ v _).trans ?_
    exact ((G.app i j h).map_comp _ _).symm.trans (congrArg (G.app i j h).map
      (ι_mapIso_hom (F.app i j h) _ _ _ Y X v))

/-- The comparison of units for a composite is the composite comparison. -/
theorem colourOneIso_comp_hom (F : CollageHom B B') (G : CollageHom B' B'') (hb : b = false)
    {i j : P} (h : i ≤ j) :
    HEq (colourOneIso (F.comp G) hb h)
      (colourOneIso G hb h ≪≫ ((colourHom G b).app i j h).mapIso (colourOneIso F hb h)) := by
  subst hb
  exact heq_of_eq (Iso.ext (Category.id_comp _).symm)

/-- The comparison of products restricts to that of the restricted morphism. -/
theorem colourν_restrict (F : CollageHom B B') (f : Q →o P) (p : ColourSplit t u w') {i j : Q}
    (h : i ≤ j) : HEq (colourν F p (f.monotone h)) (colourν (F.restrict f) p h) := by
  cases p
  · cases u <;> rfl
  · rfl

/-- The comparison of units restricts to that of the restricted morphism. -/
theorem colourOneIso_restrict (F : CollageHom B B') (f : Q →o P) (hb : b = false) {i j : Q}
    (h : i ≤ j) : HEq (colourOneIso F hb (f.monotone h)) (colourOneIso (F.restrict f) hb h) := by
  subst hb
  rfl

end UnitVect

namespace LevelHom

open LevelData UnitVect

/-- The extension of an identity is the identity. -/
theorem ofCollageHom_id (B : Collage k P) :
    ofCollageHom (CollageHom.id B) = LevelHom.id (ofCollage B) := by
  refine eq_of_heq (heq_of_data rfl rfl (fun S ↦ ?_) (fun s _ _ h ↦ colourν_id _ h)
    fun hS _ _ h ↦ colourOneIso_id _ h)
  change HEq (colourHom (CollageHom.id B) (S 0)) (CollageHom.id (colourCollage B (S 0)))
  cases S 0 <;> rfl

/-- The extension of a composite is the composite of the extensions. -/
theorem ofCollageHom_comp (F : CollageHom B B') (G : CollageHom B' B'') :
    ofCollageHom (F.comp G) = (ofCollageHom F).comp (ofCollageHom G) := by
  refine eq_of_heq (heq_of_data rfl rfl (fun S ↦ ?_) (fun s _ _ h ↦ colourν_comp_hom F G _ h)
    fun hS _ _ h ↦ colourOneIso_comp_hom F G _ h)
  change HEq (colourHom (F.comp G) (S 0)) ((colourHom F (S 0)).comp (colourHom G (S 0)))
  cases S 0
  · exact heq_of_eq (CollageHom.id_comp _).symm
  · rfl

/-- The extension of a morphism restricts to that of its restriction. -/
theorem pullback_ofCollageHom (F : CollageHom B B') (f : Q →o P) :
    HEq ((ofCollageHom F).pullback (ColourMap.id 1) f) (ofCollageHom (F.restrict f)) := by
  refine heq_of_data (pullback_id_ofCollage B f) (pullback_id_ofCollage B' f) (fun S ↦ ?_)
    (fun s _ _ h ↦ colourν_restrict F f _ h) fun hS _ _ h ↦ colourOneIso_restrict F f _ h
  change HEq ((colourHom F (S 0)).restrict f) (colourHom (F.restrict f) (S 0))
  cases S 0 <;> rfl

end LevelHom

end Canon

end
