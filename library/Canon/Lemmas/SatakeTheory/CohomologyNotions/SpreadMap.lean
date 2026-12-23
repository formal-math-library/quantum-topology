/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit

/-!
# Maps of stable systems from maps of their members

Let `S : C n ⥤ D` have a retraction `K` up to isomorphism, such as the inclusion of an abelian
category in its derived category. A map from `S X` to `Y`, `X` the member of a stable system at the
level `n`, gives one from the system to that of `K Y`. This is natural, and maps of members are
recovered when `S` is full and the functors between the levels are faithful.

## Main definitions

* `CategoryTheory.StableSystemCat.spreadMap`

## Main results

* `CategoryTheory.StableSystemCat.comp_spreadMap`
* `CategoryTheory.StableSystemCat.map_comp_eq_of_comp_spreadMap`
-/

noncomputable section

universe w v u v' u'

namespace CategoryTheory.StableSystemCat

open StableSystem

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, Nonempty (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {n : ℕ} {D : Type u'} [Category.{v'} D] {S : C n ⥤ D} {K : D ⥤ C n} (η : S ⋙ K ≅ 𝟭 (C n))
  {T T' : StableSystemCat R F} {Y Y' : D} (e : S.obj (StableSystem.obj T n) ⟶ Y)
  {e' : S.obj (StableSystem.obj T' n) ⟶ Y'}

open scoped Classical in
/-- The map of systems given by a map of the member at the level `n`, and zero at a level where the
system is not stable. -/
def spreadMap : T ⟶ (ofLevel R F n).obj (K.obj Y) :=
  if h : StableSystem.start T ≤ n then
    (ofLevelObjIso T h).inv ≫ (ofLevel R F n).map (η.inv.app _ ≫ K.map e) else 0

variable (h : StableSystem.start T ≤ n) (h' : StableSystem.start T' ≤ n)

include h in
theorem spreadMap_eq : spreadMap η e =
    (ofLevelObjIso T h).inv ≫ (ofLevel R F n).map (η.inv.app _ ≫ K.map e) :=
  dif_pos h

include h in
theorem isIso_spreadMap [IsIso e] : IsIso (spreadMap η e) := by
  rw [spreadMap_eq η e h]
  infer_instance

variable {e} {g : T ⟶ T'} {f : compatibleFamilies R T T'} (hg : Hom.mk f = g)
  (hf : StableSystem.CompatibleFrom T T' n f.1) {w : Y ⟶ Y'}

include h' hg hf in
private theorem hom_comp_spreadMap : g ≫ spreadMap η e' =
      (ofLevelObjIso T h).inv ≫ (ofLevel R F n).map (η.inv.app _ ≫ K.map (S.map (f.1 n) ≫ e')) := by
  have hη : f.1 n ≫ η.inv.app _ = η.inv.app _ ≫ K.map (S.map (f.1 n)) := η.inv.naturality (f.1 n)
  have hg : g ≫ (ofLevelObjIso T' h').inv =
      (ofLevelObjIso T h).inv ≫ (ofLevel R F n).map (f.1 n) := by
    rw [Iso.comp_inv_eq, Category.assoc, ofLevel_map_ofLevelObjIso h h', Iso.inv_hom_id_assoc]
    exact hg.symm.trans (germ_eq_extendHom h h' hf)
  rw [spreadMap_eq η e' h', reassoc_of% hg, ← Functor.map_comp, reassoc_of% hη, K.map_comp]

private theorem spreadMap_comp : spreadMap η e ≫ (ofLevel R F n).map (K.map w) =
    (ofLevelObjIso T h).inv ≫ (ofLevel R F n).map (η.inv.app _ ≫ K.map (e ≫ w)) := by
  rw [spreadMap_eq η e h, Category.assoc, ← Functor.map_comp, Category.assoc, K.map_comp]

include h h' hg hf in
/-- A square of members gives one of systems. -/
theorem comp_spreadMap (hw : S.map (f.1 n) ≫ e' = e ≫ w) :
    g ≫ spreadMap η e' = spreadMap η e ≫ (ofLevel R F n).map (K.map w) := by
  rw [hom_comp_spreadMap η h h' hg hf, spreadMap_comp η h, hw]

include h h' hg hf in
/-- A square of systems comes from one of members. -/
theorem map_comp_eq_of_comp_spreadMap [∀ n, (F n).Faithful] [S.Full] [IsIso e']
    (hw : g ≫ spreadMap η e' = spreadMap η e ≫ (ofLevel R F n).map (K.map w)) :
    S.map (f.1 n) ≫ e' = e ≫ w := by
  rw [hom_comp_spreadMap η h h' hg hf, spreadMap_comp η h] at hw
  obtain ⟨g, hg⟩ := S.map_surjective (e ≫ w ≫ inv e')
  have he : e ≫ w = S.map g ≫ e' := by
    rw [hg, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hK := (cancel_epi _).1 ((ofLevel R F n).map_injective ((cancel_epi _).1 hw))
  rw [he, K.map_comp, K.map_comp, cancel_mono] at hK
  have hη : ∀ f : StableSystem.obj T n ⟶ StableSystem.obj T' n,
      f ≫ η.inv.app _ = η.inv.app _ ≫ K.map (S.map f) := fun _ => η.inv.naturality _
  rw [he, (cancel_mono (η.inv.app _)).1 ((hη (f.1 n)).trans ((congrArg _ hK).trans (hη g).symm))]

end CategoryTheory.StableSystemCat

end
