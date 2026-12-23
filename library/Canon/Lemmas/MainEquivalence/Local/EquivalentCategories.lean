import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors between equivalent categories

Let functors on equivalent categories agree.  Then the values of one, its differences and the
objects whose maps it keeps are those of the other.

## Main results

* `SatakeTheory.nonempty_obj_inv_iso`, `SatakeTheory.nonempty_comp_inv_iso`: values.
* `SatakeTheory.map_inv_sub_eq_zero`: differences.
* `SatakeTheory.bijective_map_of_keptMaps`: objects whose maps a functor keeps.
* `SatakeTheory.map_map_eq_of_map_eq`, `SatakeTheory.exists_map_whiskerLeft_eq`: maps out of the unit of
  a monoidal category, and the maps through them.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory

section

variable {𝒮 𝒦 𝒮' 𝒦' : Type*} [Category* 𝒮] [Category* 𝒦] [Category* 𝒮'] [Category* 𝒦']
  {K : 𝒮 ⥤ 𝒦} {K' : 𝒮' ⥤ 𝒦'} [K'.Faithful] {F : 𝒮 ⥤ 𝒮'} {F' : 𝒦 ⥤ 𝒦'} (e : F ⋙ K' ≅ K ⋙ F')

include e

/-- Values of a functor at the objects of an equivalent category. -/
theorem nonempty_obj_inv_iso [K.IsEquivalence] [K'.Full] {B : 𝒦} {C : 𝒮'}
    (b : F'.obj B ≅ K'.obj C) : Nonempty (F.obj (K.inv.obj B) ≅ C) :=
  ⟨K'.preimageIso (e.app _ ≪≫ F'.mapIso (K.asEquivalence.counitIso.app B) ≪≫ b)⟩

/-- A functor that keeps the maps out of an object does so on equivalent categories. -/
theorem bijective_map_of_keptMaps [K.Full] [K.Faithful] {x : 𝒮} {y : 𝒦} (v : K.obj x ≅ y)
    (h : ∀ w, Function.Bijective (F'.map : (y ⟶ w) → _)) (z : 𝒮) :
    Function.Bijective (F.map : (x ⟶ z) → _) := by
  have he {w : 𝒮} (a : x ⟶ w) := e.hom.naturality a
  simp only [Functor.comp_map] at he
  refine ⟨fun a b hab => K.map_injective ((cancel_epi v.inv).1 ((h _).1 ?_)), fun c => ?_⟩
  · refine (F'.map_comp _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (F'.map_comp _ _).symm)
    refine (cancel_epi (e.hom.app x)).1 ?_
    rw [← he, ← he, hab]
  · obtain ⟨d, hd⟩ := (h _).2 (F'.map v.inv ≫ e.inv.app x ≫ K'.map c ≫ e.hom.app z)
    obtain ⟨a, ha⟩ := K.map_surjective (v.hom ≫ d)
    refine ⟨a, K'.map_injective ((cancel_mono (e.hom.app z)).1 ((he a).trans ?_))⟩
    rw [ha, Functor.map_comp, hd]
    simp [← Functor.map_comp_assoc]

end

/-- Functors before and after equivalences. -/
theorem nonempty_comp_inv_iso {𝒮 𝒦 𝒬 ℬ 𝒟 𝒮' : Type*} [Category* 𝒮] [Category* 𝒦] [Category* 𝒬]
    [Category* ℬ] [Category* 𝒟] [Category* 𝒮'] {K : 𝒮 ⥤ 𝒦} [K.IsEquivalence] {I : 𝒦 ⥤ 𝒬}
    {A : 𝒮 ⥤ ℬ} {J : ℬ ⥤ 𝒬} [J.IsEquivalence] (h : K ⋙ I = A ⋙ J) {Z : ℬ ⥤ 𝒟} {F : 𝒮 ⥤ 𝒮'}
    {G : 𝒮' ⥤ 𝒟} (e : A ⋙ Z ≅ F ⋙ G) : Nonempty (I ⋙ J.inv ⋙ Z ≅ (K.inv ⋙ F) ⋙ G) :=
  let a : I ≅ K.inv ⋙ A ⋙ J := (Functor.isoWhiskerRight K.asEquivalence.counitIso I).symm ≪≫
    Functor.isoWhiskerLeft K.inv (eqToIso h)
  ⟨Functor.isoWhiskerRight a (J.inv ⋙ Z) ≪≫ Functor.isoWhiskerLeft (K.inv ⋙ A)
    (Functor.isoWhiskerRight J.asEquivalence.unitIso.symm Z) ≪≫ Functor.isoWhiskerLeft K.inv e⟩

/-- The difference of two maps that agree after additive functors goes to zero. -/
theorem map_inv_sub_eq_zero {𝒬 ℬ 𝒟 ℰ : Type*} [Category* 𝒬] [Category* ℬ] [Category* 𝒟]
    [Category* ℰ] [Preadditive 𝒬] [Preadditive ℬ] [Preadditive 𝒟] [Preadditive ℰ] {J : ℬ ⥤ 𝒬}
    [J.IsEquivalence] [J.Additive] {Z : ℬ ⥤ 𝒟} (hZ : Z.Additive) {T : 𝒟 ⥤ ℰ} (hT : T.Additive)
    {a b : 𝒬} {f g : a ⟶ b} (h : T.map (Z.map (J.inv.map f)) = T.map (Z.map (J.inv.map g))) :
    T.map ((J.inv ⋙ Z).map (f - g)) = 0 := by
  have : J.asEquivalence.functor.Additive := ‹_›
  have : J.inv.Additive := inferInstanceAs J.asEquivalence.inverse.Additive
  rw [Functor.comp_map, Functor.map_sub, Functor.map_sub, Functor.map_sub, h, sub_self]

/-- The image of a map out of the unit under a functor that agrees with a monoidal one. -/
theorem map_map_eq_of_map_eq {𝒮 𝒮' 𝒦 ℒ : Type*} [Category* 𝒮] [Category* 𝒮'] [Category* 𝒦]
    [Category* ℒ] [MonoidalCategory 𝒦] [MonoidalCategory ℒ] {K : 𝒮 ⥤ 𝒦} {K' : 𝒮' ⥤ ℒ}
    {Q : 𝒮 ⥤ 𝒮'} {π : 𝒦 ⥤ ℒ} [π.Monoidal] (p : Q ⋙ K' ≅ K ⋙ π) {U N : 𝒮} {T : 𝒦}
    (o : K.obj U ≅ 𝟙_ 𝒦) (v : K.obj N ≅ T) {τ : 𝟙_ 𝒦 ⟶ T} {τ₀ : U ⟶ N}
    (h : K.map τ₀ = o.hom ≫ τ ≫ v.inv) :
    K'.map (Q.map τ₀) = (p.app U ≪≫ π.mapIso o ≪≫ (Functor.Monoidal.εIso π).symm).hom ≫
      (ε π ≫ π.map τ) ≫ π.map v.inv ≫ p.inv.app N := by
  refine (cancel_mono (p.hom.app _)).1 ((p.hom.naturality τ₀).trans ?_)
  simp [h]

/-- A map through `M ⊗ t₀` comes from one through `M ⊗ t` if `t₀` and `t` are isomorphic. -/
theorem exists_map_whiskerLeft_eq {𝒦 𝒬 : Type*} [Category* 𝒦] [MonoidalCategory 𝒦] [Category* 𝒬]
    (I : 𝒦 ⥤ 𝒬) {M A B T J N : 𝒦} {t : 𝟙_ 𝒦 ⟶ T} {t₀ : J ⟶ N} {w : J ≅ 𝟙_ 𝒦} {x : T ⟶ N}
    (ht : t₀ = w.hom ≫ t ≫ x) (a : A ≅ M) {f : I.obj A ⟶ I.obj B}
    (h : ∃ g : M ⊗ N ⟶ B, I.map (M ◁ t₀ ≫ g) =
      I.map (M ◁ w.hom ≫ (ρ_ M).hom ≫ a.inv) ≫ f) :
    ∃ g : M ⊗ T ⟶ B, I.map (a.hom ≫ (ρ_ M).inv ≫ M ◁ t ≫ g) = f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨M ◁ x ≫ g, (cancel_epi (I.map (M ◁ w.hom ≫ (ρ_ M).hom ≫ a.inv))).1 (Eq.trans ?_ hg)⟩
  rw [← I.map_comp, ht]
  simp

end SatakeTheory

end
