/-
The dual category of a finite semisimple module category over a multifusion category is
multifusion.
-/
import Canon.Lemmas.Ostrik.Functor
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.TensorCat.CentralAlgebra.NaturalSection
import Canon.Lemmas.TensorCat.Dual.CanonicalSeparable
import Canon.Lemmas.TensorCat.Dual.AveragingCharZero
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Fusion

/-!
# Dual categories over multifusion categories

Let `C` be a multifusion category over an algebraically closed field of characteristic zero and
`M` a semisimple module category over `C`.

* `TensorCat.Ostrik.nonempty_retractGenerator`: an object from which every object splits off, after
  the action, is a retraction generator: the evaluations of its internal Homs have natural
  sections, and averaging makes them compatible with the action.
* `TensorCat.exists_generator_of_isFiniteAbelian`: a finite semisimple `M` has such an object.
* `TensorCat.isMultifusion_moduleEnd`: the dual category is a multifusion category.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]

omit [MonoidalLinear k C] in
include k in
/-- An object of a semisimple module category from which every object splits off after the
action carries a natural retraction of every object that commutes with the action. -/
theorem Ostrik.nonempty_retractGenerator [IsLocallyFinite k M] [IsSemisimple M] (m : M)
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    Nonempty (RetractGenerator k C M) := by
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  have ih : ∀ n : M, InternalHom C m n := fun n => (nonempty_internalHom k m n).some
  obtain ⟨D, hD⟩ := IsMultifusion.exists_averagingDatum_of_charZero k (C := C)
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev k ih hgen
  have hiso : ∀ (X : C) (n : M), IsIso (tau ih X n) := fun X n => isIso_tau ih X (Xᘁ) n
  obtain ⟨σ, hσ, hσn, hσa⟩ := exists_action_section_ev k ih
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) D hD hiso q hqn hq
  have := ihom_additive (k := k) ih
  exact ⟨
    { p := m
      coord := ihom ih
      coord_additive := this
      coord_linear := ihom_linear (k := k) ih
      coordIso := fun c n => @asIso _ _ _ _ (tau ih c n) (hiso c n)
      incl := σ
      proj := fun n => (ih n).ev
      incl_proj := hσ
      incl_naturality := fun f => hσn f
      proj_naturality := fun f => ihomMap_ev ih f
      incl_action := fun c n => by rw [hσa c n, homActIso_hom]; rfl
      proj_action := fun c n => by
        change (αₗ c (ih n).obj m).inv ≫ tau ih c n ⊵ₗ m ≫ (ih (c ⊙ₗ n)).ev = c ⊴ₗ (ih n).ev
        rw [tau_ev, Iso.inv_hom_id_assoc] }⟩

omit [IsAlgClosed k] [CharZero k] [MonoidalLinear k C] [MonoidalPreadditive C] in
include k in
/-- In a finite semisimple category acted on, some object generates: every object splits off
from it after the action. -/
theorem exists_generator_of_isFiniteAbelian [IsFiniteAbelian k M] [IsSemisimple M] :
    ∃ m : M, ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k M
  obtain ⟨N, S, -, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  refine ⟨⨁ S, fun n => ?_⟩
  obtain ⟨t, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k n
  choose j hj using fun a => hall (T a) (hT a)
  have hsum : ∑ a, b.π a ≫ b.ι a = 𝟙 b.pt := by
    rw [← IsBilimit.total hb]
  let φ : ∀ a, T a ≅ S (j a) := fun a => (hj a).some
  let one : C := ⨁ fun _ : Fin t => 𝟙_ C
  refine ⟨one,
    e.hom ≫ ∑ a, b.π a ≫ (φ a).hom ≫ biproduct.ι S (j a) ≫ (λₗ (⨁ S)).inv ≫
      biproduct.ι (fun _ : Fin t => 𝟙_ C) a ⊵ₗ (⨁ S),
    (∑ a, biproduct.π (fun _ : Fin t => 𝟙_ C) a ⊵ₗ (⨁ S) ≫ (λₗ (⨁ S)).hom ≫
      biproduct.π S (j a) ≫ (φ a).inv ≫ b.ι a) ≫ e.inv, ?_⟩
  rw [Category.assoc, ← Category.assoc (∑ a, _) (∑ a, _)]
  have key : (∑ a, b.π a ≫ (φ a).hom ≫ biproduct.ι S (j a) ≫ (λₗ (⨁ S)).inv ≫
      biproduct.ι (fun _ : Fin t => 𝟙_ C) a ⊵ₗ (⨁ S)) ≫
      ∑ a, biproduct.π (fun _ : Fin t => 𝟙_ C) a ⊵ₗ (⨁ S) ≫ (λₗ (⨁ S)).hom ≫
        biproduct.π S (j a) ≫ (φ a).inv ≫ b.ι a = 𝟙 b.pt := by
    rw [Preadditive.sum_comp, ← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · simp only [Category.assoc]
      rw [← comp_actionHomLeft_assoc, biproduct.ι_π_self, id_actionHomLeft, Category.id_comp,
        Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc, Iso.hom_inv_id_assoc]
    · intro c _ hc
      simp only [Category.assoc]
      have h0 : (0 : 𝟙_ C ⟶ 𝟙_ C) ⊵ₗ (⨁ S) = 0 :=
        haveI : (actionRight C (⨁ S)).Additive :=
          ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g (⨁ S)⟩
        (actionRight C (⨁ S)).map_zero _ _
      rw [← comp_actionHomLeft_assoc, biproduct.ι_π_ne _ (Ne.symm hc), h0]
      simp
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [key, Category.id_comp, Iso.hom_inv_id]

omit [MonoidalLinear k C] in
/-- **The dual category of a finite semisimple module category over a multifusion category in
characteristic zero is multifusion.** -/
theorem isMultifusion_moduleEnd [IsFiniteAbelian k M] [IsSemisimple M] :
    IsMultifusion k (ModuleEnd k C M) := by
  obtain ⟨m, hm⟩ := exists_generator_of_isFiniteAbelian k (C := C) (M := M)
  obtain ⟨R⟩ := Ostrik.nonempty_retractGenerator k m hm
  exact R.isMultifusion_moduleEnd

end TensorCat
