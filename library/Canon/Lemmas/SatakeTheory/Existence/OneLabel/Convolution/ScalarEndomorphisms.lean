/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Functors whose natural endomorphisms are scalars

A functor to a linear category whose only natural endomorphisms are the scalars: two natural
isomorphisms from such a functor to another one differ by a constant.  The property is shown for
functors of two variables from one value.

## Main definitions

* `SatakeTheory.HasScalarEndomorphisms`

## Main results

* `SatakeTheory.HasScalarEndomorphisms.prod_comp`: products of a functor with values of another one.
* `SatakeTheory.HasScalarEndomorphisms.exists_hom_eq`: two comparisons differ by a constant.
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory

/-- The natural endomorphisms of a functor to a linear category are the scalars. -/
def HasScalarEndomorphisms (k : Type*) [CommRing k] {A B : Type*} [Category* A] [Category* B]
    [Preadditive B] [Linear k B] (T : A ⥤ B) : Prop :=
  ∀ r : T ⟶ T, ∃ c : k, r = c • 𝟙 T

namespace HasScalarEndomorphisms

variable {k A B D : Type*} [CommRing k] [Category* A] [Category* B] [Category* D] [Preadditive B]
  [Linear k B]

/-- Isomorphic functors have the same endomorphisms. -/
theorem of_iso {T T' : A ⥤ B} (h : HasScalarEndomorphisms k T) (e : T ≅ T') :
    HasScalarEndomorphisms k T' := fun r => by
  obtain ⟨c, hc⟩ := h (e.hom ≫ r ≫ e.inv)
  refine ⟨c, ?_⟩
  rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, hc]
  simp

/-- Functors of two variables, by their values at one object. -/
theorem of_section {F : A × D ⥤ B} (o : D) (h : HasScalarEndomorphisms k (Prod.sectL A o ⋙ F))
    (h' : ∀ (a : A) (δ : Prod.sectR a D ⋙ F ⟶ Prod.sectR a D ⋙ F), δ.app o = 0 → δ = 0) :
    HasScalarEndomorphisms k F := fun r => by
  obtain ⟨c, hc⟩ := h (Functor.whiskerLeft (Prod.sectL A o) r)
  refine ⟨c, NatTrans.ext (funext fun x => ?_)⟩
  have := h' x.1 (Functor.whiskerLeft (Prod.sectR x.1 D) r - c • 𝟙 (Prod.sectR x.1 D ⋙ F))
    (sub_eq_zero.2 (NatTrans.congr_app hc x.1))
  exact sub_eq_zero.1 (NatTrans.congr_app this x.2)

/-- Products of a functor with values of another one, by the values at a unit. -/
theorem prod_comp {T : A ⥤ B} {G : D ⥤ B} {P : B × B ⥤ B} (o : D)
    (u : 𝟭 B ≅ (Functor.curry.obj P).flip.obj (G.obj o)) (h : HasScalarEndomorphisms k T)
    (h' : ∀ (b : B) (δ : G ⋙ (Functor.curry.obj P).obj b ⟶ G ⋙ (Functor.curry.obj P).obj b),
      δ.app o = 0 → δ = 0) : HasScalarEndomorphisms k (T.prod G ⋙ P) := by
  refine of_section o (h.of_iso (NatIso.ofComponents (fun a => u.app (T.obj a)) fun {a a'} f => ?_))
    fun a δ hδ => ?_
  · exact (u.hom.naturality (T.map f)).trans (congrArg (fun g : G.obj o ⟶ G.obj o =>
      u.hom.app _ ≫ P.map (Prod.mkHom (T.map f) g)) (G.map_id o).symm)
  · let δ' : G ⋙ (Functor.curry.obj P).obj (T.obj a) ⟶ G ⋙ (Functor.curry.obj P).obj (T.obj a) :=
      { app := fun d => δ.app d
        naturality := fun d d' g => by
          have h : (Prod.sectR a D ⋙ T.prod G ⋙ P).map g =
              P.map (Prod.mkHom (𝟙 (T.obj a)) (G.map g)) :=
            congrArg (fun f : T.obj a ⟶ T.obj a => P.map (Prod.mkHom f (G.map g))) (T.map_id a)
          exact (congrArg (· ≫ δ.app d') h.symm).trans ((δ.naturality g).trans
            (congrArg (δ.app d ≫ ·) h)) }
    exact NatTrans.ext (funext fun d => NatTrans.congr_app (h' _ δ' hδ) d)

/-- A natural automorphism is an invertible scalar. -/
theorem exists_unit {k : Type*} [Field k] [Linear k B] {T : A ⥤ B} (h : HasScalarEndomorphisms k T)
    (r : T ⟶ T) [∀ a, IsIso (r.app a)] : ∃ c : kˣ, ∀ a, r.app a = (c : k) • 𝟙 (T.obj a) := by
  obtain ⟨c, hc⟩ := h r
  by_cases h0 : c = 0
  · refine ⟨1, fun a => ?_⟩
    have h1 : r.app a = 0 := by
      rw [hc, h0, zero_smul]
      rfl
    have h2 : 𝟙 (T.obj a) = 0 := (IsIso.hom_inv_id (r.app a)).symm.trans
      ((congrArg (· ≫ inv (r.app a)) h1).trans Limits.zero_comp)
    rw [h1, h2, smul_zero]
  · exact ⟨Units.mk0 c h0, fun a => congrArg (fun r => NatTrans.app r a) hc⟩

/-- **Two comparisons with a functor with scalar endomorphisms differ by a constant.** -/
theorem exists_hom_eq {k H : Type*} [Field k] [Linear k B] [Category* H] {T : A ⥤ B} (K : B ⥤ H)
    [K.Full] [K.Faithful] (h : HasScalarEndomorphisms k T) {F : A ⥤ H} (i j : F ≅ T ⋙ K) :
    ∃ c : kˣ, ∀ a, j.hom.app a = i.hom.app a ≫ K.map ((c : k) • 𝟙 (T.obj a)) := by
  let hK := Functor.FullyFaithful.ofFullyFaithful K
  let e := ((Functor.FullyFaithful.whiskeringRight hK A).preimageIso (i.symm ≪≫ j) : T ≅ T)
  obtain ⟨c, hc⟩ := h.exists_unit e.hom
  refine ⟨c, fun a => ?_⟩
  have he : K.map (e.hom.app a) = i.inv.app a ≫ j.hom.app a := hK.map_preimage _
  rw [← hc, he, Iso.hom_inv_id_app_assoc]

end HasScalarEndomorphisms

end SatakeTheory
