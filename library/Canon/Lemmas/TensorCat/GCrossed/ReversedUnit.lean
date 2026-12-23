/-
The unit of an action on the monoidal opposite.
-/
import Canon.Lemmas.TensorCat.GCrossed.GBraidingModular
import Canon.Lemmas.TensorCat.GCrossed.Reversed

/-!
# The unit of the reversed action

The unit isomorphism `T_1 X ≅ X` of the action `T_g = φ_{g⁻¹}` of a crossing `φ` on the monoidal
opposite is that of the crossing.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite MulOpposite
open ComplementaryLemmas.PivotalFunctor (mopMapMonoidal)

universe w v u

noncomputable section

namespace TensorCat.GroupAction

attribute [local instance] mopMapMonoidal

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product isomorphisms of an action on the monoidal opposite are those of the action. -/
theorem mop_mulIso (T : GroupAction G C) {a b c : G} (h : a * b = c) (X : C) :
    (T.mop.mulIso h).hom.app (.mop X) = ((T.mulIso h).hom.app X).mop := by
  subst h
  rw [mulIso_rfl, mulIso_rfl]
  rfl

/-- The unit isomorphism of an action on the monoidal opposite is that of the action. -/
theorem mop_unitIso_hom_app (T : GroupAction G C) (X : C) :
    T.mop.unitIso.hom.app (.mop X) = (T.unitIso.hom.app X).mop := by
  have := T.mop.isEquivalence 1
  apply (T.mop.F 1).map_injective
  rw [map_unitIso_hom_app]
  refine Quiver.Hom.unmop_inj ?_
  exact (congrArg Quiver.Hom.unmop (T.mop_mulIso (one_mul 1) X)).trans
    (T.map_unitIso_hom_app X).symm

/-- The unit isomorphism of the reversed action is that of the crossing. -/
theorem reversed_unitIso_hom_app (φ : GroupAction Gᵐᵒᵖ C) (h : op (1 : G)⁻¹ = 1) (X : C) :
    φ.reversed.unitIso.hom.app (.mop X) =
      ((φ.congrIso h).hom.app X ≫ φ.unitIso.hom.app X).mop := by
  rw [congrIso_hom_app]
  exact (mop_unitIso_hom_app _ X).trans (congrArg Quiver.Hom.mop (φ.comap_unitIso_hom_app _ X))

/-- The inverse of the unit isomorphism of the reversed action is that of the crossing. -/
theorem reversed_unitIso_inv_app (φ : GroupAction Gᵐᵒᵖ C) (h : 1 = op (1 : G)⁻¹) (X : C) :
    φ.reversed.unitIso.inv.app (.mop X) =
      (φ.unitIso.inv.app X ≫ (φ.congrIso h).hom.app X).mop := by
  have h₁ : φ.reversed.unitIso.inv.app (.mop X) ≫ φ.reversed.unitIso.hom.app (.mop X) = 𝟙 _ :=
    φ.reversed.unitIso.inv_hom_id_app _
  rw [reversed_unitIso_hom_app φ h.symm] at h₁
  have h₂ : φ.unitIso.hom.app X ≫ φ.unitIso.inv.app X = 𝟙 _ := φ.unitIso.hom_inv_id_app X
  have h₃ : (φ.congrIso h.symm).hom.app X ≫ (φ.congrIso h).hom.app X = 𝟙 _ := by simp [congrIso]
  have h₄ : (((φ.congrIso h.symm).hom.app X ≫ φ.unitIso.hom.app X) ≫ φ.unitIso.inv.app X ≫
      (φ.congrIso h).hom.app X) = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% h₂, h₃]
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (congrArg Quiver.Hom.mop h₄).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))))

/-- An isomorphism `A ≅ φ_1 A` is that of the unit exactly when it is in the monoidal opposite. -/
theorem eq_unitIso_iff (φ : GroupAction Gᵐᵒᵖ C) {A : C}
    (i : ∀ b : G, 1 = b → (A ≅ (φ.F (op b)).obj A)) : i 1 rfl = (φ.unitIso.app A).symm ↔
      (i 1⁻¹ inv_one.symm).mop = (φ.reversed.unitIso.app (.mop A)).symm := by
  have key : ∀ b (h : 1 = b), i 1 rfl = (φ.unitIso.app A).symm ↔
      (i b h).hom = φ.unitIso.inv.app A ≫ (φ.congrIso (congrArg op h)).hom.app A := by
    rintro _ rfl
    refine Iso.ext_iff.trans (Eq.congr_right ?_)
    exact (Category.comp_id _).symm
  refine (key _ inv_one.symm).trans ⟨fun h => Iso.ext ?_, fun h => ?_⟩
  · exact (congrArg Quiver.Hom.mop h).trans (φ.reversed_unitIso_inv_app _ A).symm
  · exact congrArg Quiver.Hom.unmop
      ((congrArg Iso.hom h).trans (φ.reversed_unitIso_inv_app (congrArg op inv_one.symm) A))

/-- An isomorphism is a composite along the product of the crossing exactly when it is in the
monoidal opposite. -/
theorem eq_comp_iff (φ : GroupAction Gᵐᵒᵖ C) {A B D : C} {a b : G}
    (i : ∀ c : G, b⁻¹ * a⁻¹ = c → (A ≅ (φ.F (op c)).obj D)) (f : A ≅ (φ.F (op a⁻¹)).obj B)
    (g : B ≅ (φ.F (op b⁻¹)).obj D) :
    i (b⁻¹ * a⁻¹) rfl = f ≪≫ (φ.F (op a⁻¹)).mapIso g ≪≫ (φ.γ (op a⁻¹) (op b⁻¹)).app D ↔
      (i (a * b)⁻¹ (mul_inv_rev a b).symm).mop =
        f.mop ≪≫ (φ.reversed.F a).mapIso g.mop ≪≫ (φ.reversed.γ a b).app (.mop D) := by
  have key : ∀ c (h : b⁻¹ * a⁻¹ = c), i (b⁻¹ * a⁻¹) rfl =
      f ≪≫ (φ.F (op a⁻¹)).mapIso g ≪≫ (φ.γ (op a⁻¹) (op b⁻¹)).app D ↔ (i c h).hom =
        f.hom ≫ (φ.F (op a⁻¹)).map g.hom ≫ (φ.mulIso (congrArg op h)).hom.app D := by
    rintro _ rfl
    refine Iso.ext_iff.trans (Eq.congr_right ?_)
    rw [show φ.mulIso (congrArg op rfl) = φ.γ (op a⁻¹) (op b⁻¹) from φ.mulIso_rfl _ _]
    rfl
  refine (key _ (mul_inv_rev a b).symm).trans ⟨fun h => Iso.ext (congrArg Quiver.Hom.mop h),
    fun h => congrArg Quiver.Hom.unmop (congrArg Iso.hom h)⟩

end TensorCat.GroupAction

/-- A family over a group is given by its values at the inverses. -/
theorem exists_family_inv {G : Type*} [InvolutiveInv G] {T : G → Type*} (f : ∀ a, T a⁻¹) :
    ∃ i : ∀ b, T b, ∀ a, i a⁻¹ = f a := by
  refine ⟨fun b => cast (congrArg T (inv_inv b)) (f b⁻¹), fun a => ?_⟩
  have key : ∀ b (_ : b = a) (h : T b⁻¹ = T a⁻¹), cast h (f b) = f a := by
    rintro _ rfl _
    rfl
  exact key _ (inv_inv a) _
