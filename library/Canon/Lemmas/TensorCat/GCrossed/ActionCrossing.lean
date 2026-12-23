import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso

/-!
# The crossing of a group action

A group `G` acts on a monoidal category by functors `T_g` with `T_g T_h ≅ T_{gh}`.  The functors
`φ_g = T_{g⁻¹}` satisfy `φ_g φ_h ≅ φ_{hg}`: they are an action of the opposite group.

* `TensorCat.GroupAction.cancelIso`: acting by two elements whose product is `1` is the identity.
* `TensorCat.GroupAction.comap`: an action restricted along a homomorphism.
* `TensorCat.GroupAction.crossing`, `TensorCat.GroupAction.bijective_crossing`: the actions of a
  group are the actions of its opposite.
-/

open CategoryTheory MonoidalCategory MulOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

theorem mulIso_rfl (a b : G) : T.mulIso (rfl : a * b = a * b) = T.γ a b := by
  ext X
  simp [mulIso, congrIso]

/-- The two ways of multiplying three elements agree. -/
theorem mulIso_assoc {a b c p q r : G} (hp : a * b = p) (hr : p * c = r) (hq : b * c = q)
    (hr' : a * q = r) (X : C) :
    (T.mulIso hp).hom.app ((T.F c).obj X) ≫ (T.mulIso hr).hom.app X =
      (T.F a).map ((T.mulIso hq).hom.app X) ≫ (T.mulIso hr').hom.app X := by
  subst hp hr hq
  rw [mulIso_rfl, mulIso_rfl, mulIso_rfl]
  simp only [mulIso, Iso.trans_hom, NatTrans.comp_app, congrIso_hom_app]
  exact T.assoc a b c X

/-- Acting by `b` and then by `a` is the identity when `a * b = 1`. -/
def cancelIso {a b : G} (h : a * b = 1) : T.F b ⋙ T.F a ≅ 𝟭 C :=
  T.mulIso h ≪≫ T.unitIso

instance {a b : G} (h : a * b = 1) : NatTrans.IsMonoidal (T.cancelIso h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((T.mulIso h).hom ≫ T.unitIso.hom))

/-- Cancelling under the action of an element. -/
theorem map_cancelIso {a b c p : G} (h : b * c = 1) (hp : a * b = p) (ha : p * c = a) (X : C) :
    (T.F a).map ((T.cancelIso h).hom.app X) =
      (T.mulIso hp).hom.app ((T.F c).obj X) ≫ (T.mulIso ha).hom.app X := by
  rw [T.mulIso_assoc hp ha h (mul_one a)]
  simp only [cancelIso, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  congr 1
  simp only [mulIso, Iso.trans_hom, NatTrans.comp_app, congrIso_hom_app, γ_app_one, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Cancelling after the action of an element. -/
theorem cancelIso_app_F {a b c q : G} (h : a * b = 1) (hq : b * c = q) (hc : a * q = c) (X : C) :
    (T.cancelIso h).hom.app ((T.F c).obj X) =
      (T.F a).map ((T.mulIso hq).hom.app X) ≫ (T.mulIso hc).hom.app X := by
  rw [← T.mulIso_assoc h (one_mul c) hq hc]
  simp only [cancelIso, Iso.trans_hom, NatTrans.comp_app]
  congr 1
  rw [unitIso_hom_app_F]
  simp only [mulIso, Iso.trans_hom, NatTrans.comp_app, congrIso_hom_app]

/-- Acting by `g` sends the cancellation of `g⁻¹ g` to that of `g g⁻¹`. -/
theorem map_cancelIso_inv {a b : G} (h : b * a = 1) (h' : a * b = 1) (X : C) :
    (T.F a).map ((T.cancelIso h).hom.app X) = (T.cancelIso h').hom.app ((T.F a).obj X) := by
  rw [T.map_cancelIso h h' (one_mul a), T.cancelIso_app_F h' h (mul_one a),
    T.mulIso_assoc h' (one_mul a) h (mul_one a)]

theorem mulIso_cancelIso {a b c p q : G} (hp : a * b = p) (h : p * c = 1) (hq : b * c = q)
    (h' : a * q = 1) (X : C) :
    (T.mulIso hp).hom.app ((T.F c).obj X) ≫ (T.cancelIso h).hom.app X =
      (T.F a).map ((T.mulIso hq).hom.app X) ≫ (T.cancelIso h').hom.app X := by
  simp only [cancelIso, Iso.trans_hom, NatTrans.comp_app]
  rw [← Category.assoc, T.mulIso_assoc hp h hq h', Category.assoc]

theorem map_μ_cancelIso {a b : G} (h : a * b = 1) (X Y : C) :
    (T.F a).map (μ (T.F b) X Y) ≫ (T.cancelIso h).hom.app (X ⊗ Y) =
      δ (T.F a) ((T.F b).obj X) ((T.F b).obj Y) ≫
        ((T.cancelIso h).hom.app X ⊗ₘ (T.cancelIso h).hom.app Y) := by
  have h' := NatTrans.IsMonoidal.tensor (τ := (T.cancelIso h).hom) X Y
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at h'
  rw [← cancel_epi (μ (T.F a) ((T.F b).obj X) ((T.F b).obj Y)), h']
  simp

theorem inv_cancelIso_map_δ {a b : G} (h : a * b = 1) (X Y : C) :
    (T.cancelIso h).inv.app (X ⊗ Y) ≫ (T.F a).map (δ (T.F b) X Y) =
      ((T.cancelIso h).inv.app X ⊗ₘ (T.cancelIso h).inv.app Y) ≫
        μ (T.F a) ((T.F b).obj X) ((T.F b).obj Y) := by
  have h₁ : ((T.cancelIso h).inv.app (X ⊗ Y) ≫ (T.F a).map (δ (T.F b) X Y)) ≫
      δ (T.F a) ((T.F b).obj X) ((T.F b).obj Y) ≫
        ((T.cancelIso h).hom.app X ⊗ₘ (T.cancelIso h).hom.app Y) = 𝟙 _ := by
    rw [← T.map_μ_cancelIso h, Category.assoc, ← Functor.map_comp_assoc, Functor.Monoidal.δ_μ,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (T.cancelIso h).inv_hom_id_app _
  have h₂ : (((T.cancelIso h).inv.app X ⊗ₘ (T.cancelIso h).inv.app Y) ≫
      μ (T.F a) ((T.F b).obj X) ((T.F b).obj Y)) ≫ δ (T.F a) ((T.F b).obj X) ((T.F b).obj Y) ≫
        ((T.cancelIso h).hom.app X ⊗ₘ (T.cancelIso h).hom.app Y) = 𝟙 _ := by
    simp
  rw [← cancel_mono (δ (T.F a) ((T.F b).obj X) ((T.F b).obj Y) ≫
    ((T.cancelIso h).hom.app X ⊗ₘ (T.cancelIso h).hom.app Y)), h₁]
  exact h₂.symm

theorem mulIso_comp_eqToHom {a b c d : G} (h : a * b = c) (e : c = d) (h' : a * b = d) (X : C) :
    (T.mulIso h).hom.app X ≫ eqToHom (congrArg (fun m => (T.F m).obj X) e) =
      (T.mulIso h').hom.app X := by
  subst e
  simp

/-- An action of `G` restricted along a homomorphism to `G`. -/
def comap {H : Type w'} [Group H] (f : H →* G) : GroupAction H C where
  F a := T.F (f a)
  monoidal a := T.monoidal (f a)
  isEquivalence a := T.isEquivalence (f a)
  γ a b := T.mulIso (map_mul f a b).symm
  γ_monoidal a b := inferInstance
  assoc a b c X := by
    have h := T.mulIso_assoc (map_mul f a b).symm (map_mul f (a * b) c).symm (map_mul f b c).symm
      (by rw [← map_mul, mul_assoc]) X
    rw [h]
    congr 1
    simp [mulIso, congrIso_hom_app]

theorem comap_comap {H : Type w'} [Group H] {K : Type*} [Group K] (f : H →* G) (g : K →* H) :
    (T.comap f).comap g = T.comap (f.comp g) := by
  unfold comap
  congr 1
  funext a b
  ext X
  simp [mulIso, congrIso]

theorem comap_id : T.comap (MonoidHom.id G) = T := by
  cases T
  unfold comap
  congr 1
  funext a b
  ext X
  simp [mulIso, congrIso]

/-- The crossing `φ_g = T_{g⁻¹}` of an action `T` of the group `G`, an action of the opposite
group: `φ_g φ_h ≅ φ_{hg}`. -/
def crossing : GroupAction Gᵐᵒᵖ C := T.comap (MulEquiv.inv' G).symm.toMonoidHom

/-- Every action of the opposite group is the crossing of exactly one action. -/
theorem bijective_crossing :
    Function.Bijective (crossing : GroupAction G C → GroupAction Gᵐᵒᵖ C) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun Φ => Φ.comap (MulEquiv.inv' G).toMonoidHom, fun T => ?_, fun Φ => ?_⟩
  · refine (T.comap_comap _ _).trans ?_
    convert T.comap_id
    ext
    simp
  · refine (Φ.comap_comap _ _).trans ?_
    convert Φ.comap_id
    ext
    simp

end TensorCat.GroupAction
