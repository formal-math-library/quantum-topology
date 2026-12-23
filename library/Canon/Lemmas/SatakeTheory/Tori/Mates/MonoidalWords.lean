import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingCopowers

/-!
# Words that act by tensor products

Let a family of words act on a category by tensor products, read through an equivalence with a
monoidal category.  Then the values on the unit are the objects of the family, invertible objects
act by equivalences, and colocal arrows stay colocal if they do under tensor products.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.nonempty_wordValues_iso`: the values on the unit.
* `SatakeTheory.isEquivalence_act_of_tensor`: invertible objects.
* `SatakeTheory.isColocal_wordValues_iff`, `SatakeTheory.isColocal_map_valueMap_iff`: colocal arrows.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor MonoidalCategory SegalAction

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {hr : IsTensored q r o T} {𝒢 M : Type*} [Category* 𝒢]
  [Category* M] [MonoidalCategory M] {w : 𝒢 ⥤ Word q o T} {κ : 𝒢 ⥤ M}

/-- **Objects that act on themselves by tensor products**, as words and read through equivalences,
do so on all objects. -/
theorem exists_wordAction_tensor_iso {J : 𝒢 ⥤ (r ⋙ q).Fiber o} (hJ : J.IsEquivalence) {C : Type*}
    [Category* C] {P : 𝒢 × 𝒢 ⥤ C} {F S N : C ⥤ 𝒢} (hF : P ⋙ F = CategoryTheory.Prod.fst _ _)
    (hS : P ⋙ S = CategoryTheory.Prod.snd _ _) (i : (P ⋙ N) ⋙ J ≅ wordAction hr w J)
    (hκ : κ.IsEquivalence) (j : (S ⋙ κ).prod' (F ⋙ κ) ⋙ tensor M ≅ N ⋙ κ) :
    ∃ Φ : (r ⋙ q).Fiber o ⥤ M, Φ.IsEquivalence ∧ Nonempty (J ⋙ Φ ≅ κ) ∧ Nonempty
      (wordAction hr w (𝟭 _) ⋙ Φ ≅ CategoryTheory.Prod.swap _ _ ⋙ Φ.prod κ ⋙ tensor M) :=
  let e : J ⋙ J.inv ⋙ κ ≅ κ := isoWhiskerRight J.asEquivalence.unitIso.symm κ ≪≫ κ.leftUnitor
  let a : P ⋙ (S ⋙ κ).prod' (F ⋙ κ) ≅ CategoryTheory.Prod.swap _ _ ⋙ κ.prod κ :=
    eqToIso (congrArg₂ (fun F S => (S ⋙ κ).prod' (F ⋙ κ)) hF hS)
  ⟨J.inv ⋙ κ, inferInstance, ⟨e⟩,
    ⟨(isoWhiskerRight (isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 𝒢)) J.asEquivalence.counitIso)
      (wordAction hr w (𝟭 _))) (J.inv ⋙ κ)).symm ≪≫ isoWhiskerLeft ((𝟭 𝒢).prod J.inv)
        (isoWhiskerRight i.symm (J.inv ⋙ κ) ≪≫ isoWhiskerLeft (P ⋙ N) e ≪≫
          isoWhiskerLeft P j.symm ≪≫ isoWhiskerRight a (tensor M))⟩⟩

variable {Φ : (r ⋙ q).Fiber o ⥤ M}
  (β : wordAction hr w (𝟭 _) ⋙ Φ ≅ CategoryTheory.Prod.swap _ _ ⋙ Φ.prod κ ⋙ tensor M)
  {x : (r ⋙ q).Fiber o}

include β

/-- A family of objects that act by tensor products. -/
theorem nonempty_comp_wordAction_iso {C : Type*} [Category* C] (F : C ⥤ 𝒢) :
    Nonempty (wordAction hr (F ⋙ w) (𝟭 _) ⋙ Φ ≅
      CategoryTheory.Prod.swap _ _ ⋙ Φ.prod (F ⋙ κ) ⋙ tensor M) :=
  ⟨isoWhiskerLeft (F.prod (𝟭 _)) β⟩

/-- **The values on the unit** are the objects of the family. -/
theorem nonempty_wordValues_iso (u : Φ.obj x ≅ 𝟙_ M) : Nonempty (wordValues hr w x ⋙ Φ ≅ κ) :=
  ⟨NatIso.ofComponents (fun G => β.app (G, x) ≪≫ whiskerRightIso u _ ≪≫ λ_ _) fun {G G'} t => by
    have h : Φ.map (valueMap hr (w.map t) (𝟙 x)) ≫ β.hom.app (G', x) =
        β.hom.app (G, x) ≫ (Φ.map (𝟙 x) ⊗ₘ κ.map t) := β.hom.naturality (Prod.mkHom t (𝟙 x))
    simp [reassoc_of% h, whisker_exchange_assoc]⟩

/-- **The values on the unit** are a full subcategory if the family is. -/
theorem fullyFaithful_wordValues [Φ.IsEquivalence] (u : Φ.obj x ≅ 𝟙_ M) (h : κ.FullyFaithful) :
    (wordValues hr w x).Full ∧ (wordValues hr w x).Faithful := by
  obtain ⟨i⟩ := nonempty_wordValues_iso β u
  have := h.full
  have := h.faithful
  exact ⟨Functor.Full.of_comp_faithful_iso i, Functor.Faithful.of_comp_iso i⟩

/-- The action of one object of the family. -/
theorem nonempty_act_comp_iso (G : 𝒢) :
    Nonempty (act hr (w.obj G) ⋙ Φ ≅ Φ ⋙ tensorRight (κ.obj G)) :=
  ⟨NatIso.ofComponents (fun V => β.app (G, V)) fun {V V'} v => by
    have h : Φ.map (valueMap hr (w.map (𝟙 G)) v) ≫ β.hom.app (G, V') = β.hom.app (G, V) ≫
        (Φ.map v ⊗ₘ (κ.map (𝟙 G) : κ.obj G ⟶ κ.obj G)) := β.hom.naturality (Prod.mkHom (𝟙 G) v)
    rw [w.map_id, κ.map_id] at h
    exact h.trans (congrArg (β.hom.app (G, V) ≫ ·) (tensorHom_id (Φ.map v) (κ.obj G)))⟩

/-- **Invertible objects** act by equivalences. -/
theorem isEquivalence_act_of_tensor [Φ.IsEquivalence] {G : 𝒢}
    (h : (tensorRight (κ.obj G)).IsEquivalence) : (act hr (w.obj G)).IsEquivalence := by
  obtain ⟨i⟩ := nonempty_act_comp_iso β G
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right _ Φ

/-- Colocal arrows for the values on the unit. -/
theorem isColocal_wordValues_iff [Φ.IsEquivalence] (u : Φ.obj x ≅ 𝟙_ M) {V V' : (r ⋙ q).Fiber o}
    {v : V ⟶ V'} : IsColocal (wordValues hr w x) v ↔ IsColocal κ (Φ.map v) := by
  obtain ⟨i⟩ := nonempty_wordValues_iso β u
  exact (isColocal_map_iff (E := 𝟭 𝒢) (i ≪≫ κ.leftUnitor.symm)).symm

/-- **The action on arrows** is the tensor product. -/
theorem isColocal_map_valueMap_iff {C : Type*} [Category* C] {t : C ⥤ M} {G : 𝒢}
    {V V' : (r ⋙ q).Fiber o} {v : V ⟶ V'} :
    IsColocal t (Φ.map (valueMap hr (𝟙 (w.obj G)) v)) ↔ IsColocal t (Φ.map v ▷ κ.obj G) := by
  obtain ⟨j⟩ := nonempty_act_comp_iso β G
  exact ⟨fun h => h.of_iso (j.symm.app V) (j.symm.app V') (j.inv.naturality v).symm,
    fun h => h.of_iso (j.app V) (j.app V') (j.hom.naturality v).symm⟩

end SatakeTheory
