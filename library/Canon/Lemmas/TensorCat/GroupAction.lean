/-
The unit isomorphism of a group action on a monoidal category, and its unit laws.
-/
import Canon.TensorCat.GroupAction
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The unit constraint of a group action

For an action `T` of a group on a monoidal category, the isomorphism `γ 1 1` and the fact that
`T.F 1` is an equivalence give a monoidal isomorphism `T.unitIso` from `T.F 1` to the identity
functor. The isomorphisms `γ 1 g` and `γ g 1` are expressed through it (the unit laws), and
the inverse of a group element acts by a quasi-inverse. With the unit isomorphism the functors
of the action are the data of a shift in the sense of Mathlib (`T.shiftMkCore`), by the additive
monoid of the opposite group.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- The isomorphism between the functors by which two equal elements act. -/
def congrIso {g g' : G} (h : g = g') : T.F g ≅ T.F g' :=
  eqToIso (congrArg T.F h)

/-- The components of `congrIso` are the morphisms `eqToHom`. -/
theorem congrIso_hom_app {g g' : G} (h : g = g') (X : C) :
    (T.congrIso h).hom.app X = eqToHom (congrArg (fun m => (T.F m).obj X) h) := by
  subst h
  simp [congrIso]

/-- The isomorphism between the functors of two equal elements is monoidal. -/
instance congrIso_isMonoidal {g g' : G} (h : g = g') :
    NatTrans.IsMonoidal (T.congrIso h).hom := by
  subst h
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (T.F g)))

/-- The isomorphisms `γ` at two equal pairs of elements agree up to `eqToHom`. -/
theorem γ_congr {g g' h h' : G} (hg : g = g') (hh : h = h') (X : C) :
    (T.γ g h).hom.app X =
      eqToHom (by rw [hg, hh]) ≫ (T.γ g' h').hom.app X ≫ eqToHom (by rw [hg, hh]) := by
  subst hg hh
  simp

/-- The isomorphism from the functor by which the unit element acts to the identity functor:
the one that `T.F 1` sends to `γ 1 1`. -/
noncomputable def unitIso : T.F 1 ≅ 𝟭 C :=
  Functor.fullyFaithfulCancelRight (T.F 1)
    (T.γ 1 1 ≪≫ T.congrIso (one_mul 1) ≪≫ (Functor.leftUnitor (T.F 1)).symm)

/-- The functor `T.F 1` sends the unit isomorphism to `γ 1 1`. -/
theorem map_unitIso_hom_app (X : C) :
    (T.F 1).map (T.unitIso.hom.app X) =
      ((T.γ 1 1).hom ≫ (T.congrIso (one_mul 1)).hom).app X := by
  simp [unitIso]

/-- The unit isomorphism of an action is an isomorphism of monoidal functors. -/
instance unitIso_isMonoidal : NatTrans.IsMonoidal T.unitIso.hom where
  unit := by
    apply (T.F 1).map_injective
    have h := NatTrans.IsMonoidal.unit (τ := (T.γ 1 1).hom ≫ (T.congrIso (one_mul 1)).hom)
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
    rw [Functor.map_comp, map_unitIso_hom_app, ← cancel_epi (ε (T.F 1)), h]
    simp
  tensor X Y := by
    apply (T.F 1).map_injective
    have h := NatTrans.IsMonoidal.tensor (τ := (T.γ 1 1).hom ≫ (T.congrIso (one_mul 1)).hom) X Y
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    have h' := μ_natural (T.F 1) (T.unitIso.hom.app X) (T.unitIso.hom.app Y)
    simp only [Functor.id_obj] at h'
    rw [Functor.map_comp, map_unitIso_hom_app, ← cancel_epi (μ (T.F 1) _ _), h,
      ← map_unitIso_hom_app, ← map_unitIso_hom_app, h']
    simp

/-- Left unit law: `γ 1 g` is the unit isomorphism at the translate by `g`. -/
theorem unitIso_hom_app_F (g : G) (X : C) :
    T.unitIso.hom.app ((T.F g).obj X) =
      (T.γ 1 g).hom.app X ≫ eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul g)) := by
  apply (T.F 1).map_injective
  have h := T.assoc 1 1 g X
  rw [T.γ_congr (one_mul 1) rfl X, T.γ_congr rfl (one_mul g) X] at h
  simp only [Category.assoc, eqToHom_trans] at h
  rw [map_unitIso_hom_app, NatTrans.comp_app, congrIso_hom_app, Functor.map_comp, eqToHom_map,
    ← cancel_mono ((T.γ 1 g).hom.app X ≫
      eqToHom (congrArg (fun m => (T.F m).obj X) (by simp : 1 * g = 1 * 1 * g)))]
  simp only [Category.assoc]
  exact h

/-- Right unit law: `γ g 1` is the translate by `g` of the unit isomorphism. -/
theorem γ_app_one (g : G) (X : C) :
    (T.γ g 1).hom.app X =
      (T.F g).map (T.unitIso.hom.app X) ≫
        eqToHom (congrArg (fun m => (T.F m).obj X) (mul_one g).symm) := by
  have h := T.assoc g 1 1 X
  rw [T.γ_congr (mul_one g) rfl X, T.γ_congr rfl (one_mul 1) X] at h
  simp only [Category.assoc, eqToHom_trans] at h
  have h2 := (T.γ g 1).hom.naturality (T.unitIso.hom.app X)
  have h3 := (T.congrIso (mul_one g)).hom.naturality (T.unitIso.hom.app X)
  simp only [Functor.comp_map, map_unitIso_hom_app, NatTrans.comp_app, congrIso_hom_app,
    Functor.map_comp, eqToHom_map, Functor.id_obj, Category.assoc] at h2 h3
  rw [← cancel_epi ((T.γ g 1).hom.app ((T.F 1).obj X) ≫
      eqToHom (congrArg (fun m => (T.F m).obj ((T.F 1).obj X)) (mul_one g))),
    ← cancel_mono (eqToHom (congrArg (fun m => (T.F m).obj X) (by simp : g * 1 = g * 1 * 1)))]
  simp only [Category.assoc, eqToHom_trans]
  rw [h, reassoc_of% h2, ← reassoc_of% h3, eqToHom_trans]

/-- Acting by `g⁻¹` and then by `g` is isomorphic to the identity functor. -/
noncomputable def invCompIso (g : G) : T.F g⁻¹ ⋙ T.F g ≅ 𝟭 C :=
  T.γ g g⁻¹ ≪≫ T.congrIso (mul_inv_cancel g) ≪≫ T.unitIso

/-- Acting by `g` and then by `g⁻¹` is isomorphic to the identity functor. -/
noncomputable def compInvIso (g : G) : T.F g ⋙ T.F g⁻¹ ≅ 𝟭 C :=
  T.γ g⁻¹ g ≪≫ T.congrIso (inv_mul_cancel g) ≪≫ T.unitIso

/-- The isomorphism `invCompIso` is monoidal. -/
instance invCompIso_isMonoidal (g : G) : NatTrans.IsMonoidal (T.invCompIso g).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((T.γ g g⁻¹).hom ≫ (T.congrIso (mul_inv_cancel g)).hom ≫ T.unitIso.hom))

/-- The isomorphism `compInvIso` is monoidal. -/
instance compInvIso_isMonoidal (g : G) : NatTrans.IsMonoidal (T.compInvIso g).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((T.γ g⁻¹ g).hom ≫ (T.congrIso (inv_mul_cancel g)).hom ≫ T.unitIso.hom))

open MulOpposite in
/-- The data of a shift of `C` by the additive monoid of the opposite group of `G`, in the sense
of Mathlib, given by an action `T` of `G` on `C`: the element `g` shifts by `T.F g`, the
isomorphism for a sum is the inverse of `T.γ`, and the one for zero is `T.unitIso`. -/
noncomputable def shiftMkCore : ShiftMkCore C (Additive Gᵐᵒᵖ) where
  F n := T.F n.toMul.unop
  zero := T.unitIso
  add n m := (T.γ m.toMul.unop n.toMul.unop).symm
  assoc_hom_app m₁ m₂ m₃ X := by
    have h := (T.assoc m₃.toMul.unop m₂.toMul.unop m₁.toMul.unop X).symm
    change (T.γ m₃.toMul.unop (m₂.toMul.unop * m₁.toMul.unop)).inv.app X ≫
      (T.F m₃.toMul.unop).map ((T.γ m₂.toMul.unop m₁.toMul.unop).inv.app X) =
      eqToHom _ ≫ (T.γ (m₃.toMul.unop * m₂.toMul.unop) m₁.toMul.unop).inv.app X ≫
        (T.γ m₃.toMul.unop m₂.toMul.unop).inv.app ((T.F m₁.toMul.unop).obj X)
    rw [← cancel_epi ((T.F m₃.toMul.unop).map ((T.γ m₂.toMul.unop m₁.toMul.unop).hom.app X) ≫
      (T.γ m₃.toMul.unop (m₂.toMul.unop * m₁.toMul.unop)).hom.app X)]
    rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      Functor.map_id, Category.assoc, reassoc_of% h, Iso.hom_inv_id_app_assoc,
      Iso.hom_inv_id_app]
    rfl
  zero_add_hom_app n X := by
    change (T.γ n.toMul.unop 1).inv.app X = eqToHom _ ≫ _
    rw [← cancel_epi ((T.γ n.toMul.unop 1).hom.app X), Iso.hom_inv_id_app, T.γ_app_one,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Functor.map_comp,
      Iso.hom_inv_id_app, Functor.map_id]
    rfl
  add_zero_hom_app n X := by
    change (T.γ 1 n.toMul.unop).inv.app X = eqToHom _ ≫ _
    rw [← cancel_mono (T.unitIso.hom.app ((T.F n.toMul.unop).obj X)), Category.assoc,
      Iso.inv_hom_id_app, T.unitIso_hom_app_F, Iso.inv_hom_id_app_assoc]
    simp

end GroupAction

end TensorCat
