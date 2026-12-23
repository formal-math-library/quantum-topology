import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Whiskering

/-!
# Functors through descent and extension

Let `u : 𝒬 ⥤ 𝒲` restrict to an equivalence onto a full subcategory of `𝒲`, as descent along an atlas
does, and `r : 𝒜 ⥤ ℬ` to one from a full subcategory of `𝒜` to `ℬ`, as restriction to a closed part
does.  With a functor `w : 𝒬 ⥤ ℬ` these give from a functor to `𝒲` one to `𝒜`, up to one
isomorphism.

## Main definitions and results

* `SatakeTheory.OneLabel.IsEquivalenceOnto F Z L`: `F` is an equivalence from `Z` to `L`.
* `SatakeTheory.OneLabel.SpreadFunctor`: the functors to `𝒜`, with `SpreadFunctor.nonempty`,
  `SpreadFunctor.existsUnique_iso` and `SpreadFunctor.change`.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Functor

namespace SatakeTheory.OneLabel

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] {𝒬 : Type u₃}
  [Category.{v₃} 𝒬] {𝒲 : Type u₄} [Category.{v₄} 𝒲] {𝒞 : Type u₅} [Category.{v₅} 𝒞]

/-- A functor restricts to an equivalence from the objects with the property `Z` to those with the
property `L`. -/
structure IsEquivalenceOnto (F : 𝒜 ⥤ ℬ) (Z : ObjectProperty 𝒜) (L : ObjectProperty ℬ) : Prop where
  bijective {a b : 𝒜} (ha : Z a) (hb : Z b) : Function.Bijective (F.map : (a ⟶ b) → _)
  exists_iso {b : ℬ} (hb : L b) : ∃ a, Z a ∧ Nonempty (F.obj a ≅ b)

namespace IsEquivalenceOnto

variable {r : 𝒜 ⥤ ℬ} {Z : ObjectProperty 𝒜} {L : ObjectProperty ℬ} (hr : IsEquivalenceOnto r Z L)

include hr

/-- Isomorphisms of functors are seen in `L`. -/
theorem existsUnique_isoWhiskerRight {F F' : 𝒞 ⥤ 𝒜} (hF : ∀ c, Z (F.obj c))
    (hF' : ∀ c, Z (F'.obj c)) (α : F ⋙ r ≅ F' ⋙ r) :
    ∃! β : F ≅ F', isoWhiskerRight β r = α := by
  choose f hf using fun c => (hr.bijective (hF c) (hF' c)).2 (α.hom.app c)
  choose g hg using fun c => (hr.bijective (hF' c) (hF c)).2 (α.inv.app c)
  refine ⟨NatIso.ofComponents (fun c => ⟨f c, g c, (hr.bijective (hF c) (hF c)).1 ?_,
      (hr.bijective (hF' c) (hF' c)).1 ?_⟩) fun {c d} m => (hr.bijective (hF c) (hF' d)).1 ?_, ?_,
    fun β hβ => ?_⟩
  · rw [r.map_comp, hf, hg, α.hom_inv_id_app, r.map_id]
    rfl
  · rw [r.map_comp, hf, hg, α.inv_hom_id_app, r.map_id]
    rfl
  · exact ((r.map_comp _ _).trans (congrArg (r.map (F.map m) ≫ ·) (hf d))).trans
      ((α.hom.naturality m).trans ((congrArg (· ≫ r.map (F'.map m)) (hf c)).symm.trans
        (r.map_comp _ _).symm))
  · ext c
    exact hf c
  · ext c
    refine (hr.bijective (hF c) (hF' c)).1 (Eq.trans ?_ (hf c).symm)
    rw [← hβ]
    rfl

/-- Functors to `L` lift. -/
theorem exists_lift {C : 𝒞 ⥤ ℬ} (hC : ∀ c, L (C.obj c)) :
    ∃ D : 𝒞 ⥤ 𝒜, (∀ c, Z (D.obj c)) ∧ Nonempty (D ⋙ r ≅ C) := by
  have : (Z.ι ⋙ r).Full := ⟨fun {a b} f => by
    obtain ⟨g, hg⟩ := (hr.bijective a.property b.property).2 f
    exact ⟨Z.homMk g, hg⟩⟩
  have : (Z.ι ⋙ r).Faithful := ⟨fun {a b} f g h => Z.hom_ext
    ((hr.bijective a.property b.property).1 h)⟩
  have h (c : 𝒞) : (Z.ι ⋙ r).essImage (C.obj c) :=
    (hr.exists_iso (hC c)).elim fun a ha => ⟨⟨a, ha.1⟩, ha.2⟩
  exact ⟨essImage.liftFunctor C (Z.ι ⋙ r) h ⋙ Z.ι,
    fun c => ((essImage.liftFunctor C (Z.ι ⋙ r) h).obj c).property,
    ⟨associator _ _ _ ≪≫ essImage.liftFunctorCompIso C (Z.ι ⋙ r) h⟩⟩

end IsEquivalenceOnto

/-- Values of composite functors that agree. -/
theorem nonempty_obj_iso {ℳ : Type u₆} [Category.{v₆} ℳ] {F : 𝒞 ⥤ 𝒜} {C : 𝒞 ⥤ 𝒲} {p : 𝒜 ⥤ ℳ}
    {v : 𝒲 ⥤ ℳ} (e : Nonempty (F ⋙ p ≅ C ⋙ v)) {a : 𝒜} {c : 𝒞} (i : a ≅ F.obj c) :
    Nonempty (p.obj a ≅ v.obj (C.obj c)) :=
  e.map fun e => p.mapIso i ≪≫ e.app c

/-- A functor to `𝒜` that comes from a functor `C` to `𝒲` by descent along `u`, pullback along `w`
and extension along `r`. -/
structure SpreadFunctor (r : 𝒜 ⥤ ℬ) (w : 𝒬 ⥤ ℬ) (u : 𝒬 ⥤ 𝒲) (Z : ObjectProperty 𝒜)
    (C : 𝒞 ⥤ 𝒲) where
  /-- The functor. -/
  functor : 𝒞 ⥤ 𝒜
  property (c : 𝒞) : Z (functor.obj c)
  /-- The descended functor. -/
  descended : 𝒞 ⥤ 𝒬
  /-- It descends `C`. -/
  descendedIso : descended ⋙ u ≅ C
  /-- The restriction of the functor. -/
  iso : functor ⋙ r ≅ descended ⋙ w

namespace SpreadFunctor

variable {r : 𝒜 ⥤ ℬ} {w : 𝒬 ⥤ ℬ} {u : 𝒬 ⥤ 𝒲} {Z : ObjectProperty 𝒜} {K : ObjectProperty 𝒲}
  {C C' : 𝒞 ⥤ 𝒲}

/-- An isomorphism of spread functors that comes from one of the functors to `𝒲`. -/
def IsSpread (S : SpreadFunctor r w u Z C) (S' : SpreadFunctor r w u Z C') (κ : C ≅ C')
    (e : S.functor ≅ S'.functor) : Prop :=
  ∃ d : S.descended ≅ S'.descended,
    isoWhiskerRight d u ≪≫ S'.descendedIso = S.descendedIso ≪≫ κ ∧
      isoWhiskerRight e r ≪≫ S'.iso = S.iso ≪≫ isoWhiskerRight d w

section

variable (hr : IsEquivalenceOnto r Z ⊤) (hu : IsEquivalenceOnto u (K.inverseImage u) K)
  (hC : ∀ c, K (C.obj c))

include hr hu hC

/-- **Spread functors exist.** -/
theorem nonempty : Nonempty (SpreadFunctor r w u Z C) := by
  obtain ⟨D, -, ⟨d⟩⟩ := hu.exists_lift hC
  obtain ⟨E, hE, ⟨e⟩⟩ := hr.exists_lift (C := D ⋙ w) fun _ => trivial
  exact ⟨⟨E, hE, D, d, e⟩⟩

/-- **Spread functors are unique up to one isomorphism.** -/
theorem existsUnique_iso [K.IsClosedUnderIsomorphisms] (S : SpreadFunctor r w u Z C)
    (S' : SpreadFunctor r w u Z C') (κ : C ≅ C') : ∃! e, IsSpread S S' κ e := by
  obtain ⟨d, hd, hdu⟩ := hu.existsUnique_isoWhiskerRight (F := S.descended) (F' := S'.descended)
    (fun c => K.prop_of_iso (S.descendedIso.symm.app c) (hC c))
    (fun c => K.prop_of_iso ((κ ≪≫ S'.descendedIso.symm).app c) (hC c))
    (S.descendedIso ≪≫ κ ≪≫ S'.descendedIso.symm)
  obtain ⟨e, he, heu⟩ := hr.existsUnique_isoWhiskerRight S.property S'.property
    (S.iso ≪≫ isoWhiskerRight d w ≪≫ S'.iso.symm)
  refine ⟨e, ⟨d, ?_, ?_⟩, fun e' ⟨d', hd', he'⟩ => heu e' ?_⟩
  · rw [hd]
    simp
  · rw [he]
    simp
  · obtain rfl : d' = d := hdu d' (by
      rw [← Iso.trans_assoc, ← hd', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl])
    rw [← Iso.trans_assoc, ← he', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end

section

variable {ℳ : Type u₆} [Category.{v₆} ℳ] {l : ℬ ⥤ ℳ} {v : 𝒲 ⥤ ℳ} {p : 𝒜 ⥤ ℳ} {d d' : 𝒬 ⥤ ℳ}
  (S : SpreadFunctor r w u Z C) (hp : p = r ⋙ l) (hd : d = w ⋙ l) (hd' : d' = u ⋙ v)
  (e : Nonempty (d ≅ d'))

include hp hd hd' e

/-- **Functors that factor through `r` and `u`** are on the spread functor given by `C`. -/
theorem nonempty_comp_iso : Nonempty (S.functor ⋙ p ≅ C ⋙ v) := by
  subst hp hd hd'
  exact e.map fun e => (associator _ _ _).symm ≪≫ isoWhiskerRight S.iso l ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft S.descended e ≪≫ (associator _ _ _).symm ≪≫ isoWhiskerRight S.descendedIso v

end

/-- The spread functor after a functor. -/
def precomp {𝒞' : Type u₆} [Category.{v₆} 𝒞'] (S : SpreadFunctor r w u Z C) (G : 𝒞' ⥤ 𝒞) :
    SpreadFunctor r w u Z (G ⋙ C) where
  functor := G ⋙ S.functor
  property _ := S.property _
  descended := G ⋙ S.descended
  descendedIso := associator _ _ _ ≪≫ isoWhiskerLeft G S.descendedIso
  iso := associator _ _ _ ≪≫ isoWhiskerLeft G S.iso ≪≫ (associator _ _ _).symm

/-- A spread functor is one along other functors that factor through the given ones. -/
def change {ℬ' 𝒬' 𝒲' : Type*} [Category* ℬ'] [Category* 𝒬'] [Category* 𝒲'] {r' : 𝒜 ⥤ ℬ'}
    {w' : 𝒬' ⥤ ℬ'} {u' : 𝒬' ⥤ 𝒲'} {Z' : ObjectProperty 𝒜} (S : SpreadFunctor r w u Z C) {s : ℬ ⥤ ℬ'}
    {t : 𝒬 ⥤ 𝒬'} {i : 𝒲 ⥤ 𝒲'} (hs : r' ≅ r ⋙ s) (hw : t ⋙ w' ≅ w ⋙ s) (hu : t ⋙ u' ≅ u ⋙ i)
    (hZ : ∀ c, Z' (S.functor.obj c)) : SpreadFunctor r' w' u' Z' (C ⋙ i) where
  functor := S.functor
  property := hZ
  descended := S.descended ⋙ t
  descendedIso := associator _ _ _ ≪≫ isoWhiskerLeft _ hu ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight S.descendedIso i
  iso := isoWhiskerLeft _ hs ≪≫ (associator _ _ _).symm ≪≫ isoWhiskerRight S.iso s ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ hw.symm ≪≫ (associator _ _ _).symm

end SpreadFunctor

end SatakeTheory.OneLabel
