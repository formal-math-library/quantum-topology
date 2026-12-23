/-
Module categories with generators are equivalent when the Homs out of the translates of the
generators correspond.
-/
import Canon.Lemmas.Ostrik.RigidAlgebra.RestrictAlong
import Canon.Lemmas.Ostrik.RightModule
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.ModuleEndEquivalence

/-!
# Equivalences from bijections of Homs out of translates of generators

* `TensorCat.KongZheng.TranslateEquiv`: bijections `(V ⊙ₗ n ⟶ n) ≃ (V ⊙ₗ n' ⟶ n')` respecting
  restriction, products and the unit.
* `TensorCat.KongZheng.TranslateEquiv.endMonIso`: the algebras of internal endomorphisms are
  then isomorphic.
* `TensorCat.KongZheng.isModuleEquivalent_of_translateEquiv`: when `n` and `n'` generate, the
  module categories are equivalent.
-/

universe w v₁ u₁ v₃ u₃ v₄ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open TensorCat.Ostrik (endMon toRightModule)

noncomputable section

namespace TensorCat.KongZheng

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction A M]
  {N : Type u₄} [Category.{v₄} N] [MonoidalLeftAction A N]

/-- Bijections between the endomorphisms out of the translates of `n` and of `n'` that respect
restriction, products and the unit. -/
structure TranslateEquiv (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
    [MonoidalLeftAction A M] [MonoidalLeftAction A N] (n : M) (n' : N) where
  /-- The bijections. -/
  equiv (V : A) : (V ⊙ₗ n ⟶ n) ≃ (V ⊙ₗ n' ⟶ n')
  map_precomp {V W : A} (u : V ⟶ W) (g : W ⊙ₗ n ⟶ n) :
    equiv V (u ⊵ₗ n ≫ g) = u ⊵ₗ n' ≫ equiv W g
  map_mul {V W : A} (g' : V ⊙ₗ n ⟶ n) (g : W ⊙ₗ n ⟶ n) :
    equiv (V ⊗ W) ((αₗ V W n).hom ≫ V ⊴ₗ g ≫ g') =
      (αₗ V W n').hom ≫ V ⊴ₗ equiv W g ≫ equiv V g'
  map_one : equiv (𝟙_ A) (λₗ n).hom = (λₗ n').hom

namespace TranslateEquiv

variable {n : M} {n' : N} (Q : TranslateEquiv A n n') (ih : ∀ p, InternalHom A n p)
  (ih' : ∀ p, InternalHom A n' p)

/-- The inverse bijections respect restriction. -/
theorem symm_map_precomp {V W : A} (u : V ⟶ W) (g : W ⊙ₗ n' ⟶ n') :
    (Q.equiv V).symm (u ⊵ₗ n' ≫ g) = u ⊵ₗ n ≫ (Q.equiv W).symm g := by
  rw [Equiv.symm_apply_eq, Q.map_precomp, Equiv.apply_symm_apply]

/-- The morphism between the objects of internal endomorphisms. -/
def endHom : (ih n).obj ⟶ (ih' n').obj :=
  (ih' n').homEquiv _ (Q.equiv _ (ih n).ev)

/-- The evaluation after `endHom`. -/
theorem endHom_ev : Q.endHom ih ih' ⊵ₗ n' ≫ (ih' n').ev = Q.equiv _ (ih n).ev :=
  (ih' n').homEquiv_actionHomLeft_comp_ev _

/-- The inverse morphism. -/
def endInv : (ih' n').obj ⟶ (ih n).obj :=
  (ih n).homEquiv _ ((Q.equiv _).symm (ih' n').ev)

/-- The evaluation after `endInv`. -/
theorem endInv_ev : Q.endInv ih ih' ⊵ₗ n ≫ (ih n).ev = (Q.equiv _).symm (ih' n').ev :=
  (ih n).homEquiv_actionHomLeft_comp_ev _

/-- The isomorphism between the objects of internal endomorphisms. -/
def endObjIso : (ih n).obj ≅ (ih' n').obj where
  hom := Q.endHom ih ih'
  inv := Q.endInv ih ih'
  hom_inv_id := (ih n).hom_ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, endInv_ev, ← symm_map_precomp, endHom_ev,
      Equiv.symm_apply_apply, id_actionHomLeft, Category.id_comp])
  inv_hom_id := (ih' n').hom_ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, endHom_ev, ← Q.map_precomp, endInv_ev,
      Equiv.apply_symm_apply, id_actionHomLeft, Category.id_comp])

/-- The isomorphism between the algebras of internal endomorphisms. -/
def endMonIso : endMon ih ≅ endMon ih' :=
  haveI : IsMonHom (M := (endMon ih).X) (N := (endMon ih').X) (Q.endObjIso ih ih').hom := by
    refine ⟨(ih' n').hom_ext_ev ?_, (ih' n').hom_ext_ev ?_⟩
    · change ((ih n).unit ≫ Q.endHom ih ih') ⊵ₗ n' ≫ (ih' n').ev = (ih' n').unit ⊵ₗ n' ≫ _
      rw [comp_actionHomLeft, Category.assoc, endHom_ev, ← Q.map_precomp, InternalHom.unit_ev,
        InternalHom.unit_ev, Q.map_one]
    · change (InternalHom.comp (ih n) (ih n) (ih n) ≫ Q.endHom ih ih') ⊵ₗ n' ≫ (ih' n').ev =
        ((Q.endHom ih ih' ⊗ₘ Q.endHom ih ih') ≫
          InternalHom.comp (ih' n') (ih' n') (ih' n')) ⊵ₗ n' ≫ (ih' n').ev
      rw [comp_actionHomLeft, Category.assoc, endHom_ev, ← Q.map_precomp, InternalHom.comp_ev,
        Q.map_mul, comp_actionHomLeft, Category.assoc, InternalHom.comp_ev,
        MonoidalCategory.tensorHom_def, ← endHom_ev Q ih ih']
      rw [action_exchange_assoc, actionHomLeft_action_assoc]
      simp
  Mon.mkIso' (M := (endMon ih).X) (N := (endMon ih').X) (Q.endObjIso ih ih')

end TranslateEquiv

section Equivalence

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Preadditive A] [Linear k A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultifusion k A]
  [Preadditive M] [Linear k M] [ActionLinear k A M] [Preadditive N] [Linear k N]
  [ActionLinear k A N]

omit [Preadditive N] [Linear k N] [ActionLinear k A N] in
/-- A finite semisimple module category is the category of right modules over the algebra of
internal endomorphisms of a generator. -/
theorem exists_toRightModule_equivalence [IsLocallyFinite k M] [IsSemisimple M] {n : M}
    (hgen : ∀ p : M, ∃ (X : A) (i : p ⟶ X ⊙ₗ n) (r : X ⊙ₗ n ⟶ p), i ≫ r = 𝟙 p)
    (ih : ∀ p : M, InternalHom A n p) :
    IsModuleEquivalent k A M (RightMod (endMon ih).X) := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  obtain ⟨D, hD⟩ := IsMultifusion.exists_averagingDatum_of_charZero k (C := A)
  obtain ⟨q, hqn, hq⟩ := Ostrik.exists_natural_section_ev k ih hgen
  have hdual : ∀ U : A, ∃ U' : A, Nonempty (ExactPairing U U') := fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩
  have hsep := Ostrik.isSeparableAlgebra_endMon_of_natural_section k ih hdual D hD q hqn hq
  have hiso : ∀ (X : A) (p : M), IsIso (Ostrik.tau ih X p) :=
    fun X p => Ostrik.isIso_tau ih X (Xᘁ) p
  have : IsIdempotentComplete M := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have hadd := Ostrik.toRightModule_additive k ih
  exact ⟨toRightModule ih, Ostrik.toRightModuleLeftLinear ih hiso, hadd,
    Ostrik.toRightModule_linear k ih,
    Ostrik.toRightModule_isEquivalence ih (fun X => hiso X n) hgen hsep⟩

/-- **Module categories with generators whose translates have corresponding endomorphisms are
equivalent.** -/
theorem isModuleEquivalent_of_translateEquiv [IsLocallyFinite k M] [IsSemisimple M]
    [IsLocallyFinite k N] [IsSemisimple N] {n : M} {n' : N}
    (hgen : ∀ p : M, ∃ (X : A) (i : p ⟶ X ⊙ₗ n) (r : X ⊙ₗ n ⟶ p), i ≫ r = 𝟙 p)
    (hgen' : ∀ p : N, ∃ (X : A) (i : p ⟶ X ⊙ₗ n') (r : X ⊙ₗ n' ⟶ p), i ≫ r = 𝟙 p)
    (Q : TranslateEquiv A n n') : IsModuleEquivalent k A M N := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have ih : ∀ p, InternalHom A n p := fun p => (nonempty_internalHom k n p).some
  have ih' : ∀ p, InternalHom A n' p := fun p => (nonempty_internalHom k n' p).some
  obtain ⟨G, hG, hGa, hGl, hGe⟩ :=
    RightMod.isModuleEquivalent_of_iso k (Q.endMonIso ih ih')
  obtain ⟨F, hF, hFa, hFl, hFe⟩ := exists_toRightModule_equivalence k hgen ih
  obtain ⟨H, hH, hHa, hHl, hHe⟩ := exists_toRightModule_equivalence k hgen' ih'
  let K := H.asEquivalence.inverse
  let _ : H.asEquivalence.functor.LeftLinear A := hH
  let _ : K.LeftLinear A := inverseLeftLinear H.asEquivalence
  let _ : (F ⋙ G).LeftLinear A := compModuleStructure F G
  have : H.asEquivalence.functor.Additive := hHa
  have : H.asEquivalence.functor.Linear k := hHl
  have : K.Additive := H.asEquivalence.inverse_additive
  have : K.Linear k := H.asEquivalence.inverseLinear k
  exact ⟨(F ⋙ G) ⋙ K, compModuleStructure (F ⋙ G) K, inferInstance, inferInstance, inferInstance⟩

end Equivalence

end TensorCat.KongZheng
