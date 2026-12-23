import Canon.Lemmas.Bicategory.HomAction
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.Ostrik.Multifusion
import Canon.Lemmas.TensorCat.MoritaRestrict

/-!
# Evaluations with linear sections

A semisimple module category over a multifusion category has a generator `m`.  Let `A` be its
algebra of internal endomorphisms.  Averaging over the multifusion category gives a section of the
evaluation `A ⊙ₗ m ⟶ m` that is linear over `A`.

* `TensorCat.Ostrik.exists_module_section`: the evaluation and its section.
* `TensorCat.Ostrik.exists_hom_section`: those of the 1-morphisms between two objects of a
  bicategory, on which a multifusion category acts by endomorphisms of the source.
* `TensorCat.Ostrik.isFiniteAbelian_and_isSemisimple`: finite semisimple linear categories are
  finite abelian and semisimple.
-/

universe w v u v' u' w'

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat.Ostrik

/-- A finite semisimple linear category is a finite abelian category and a semisimple one. -/
theorem isFiniteAbelian_and_isSemisimple {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] (h : Linear.IsFiniteSemisimple k A) :
    IsFiniteAbelian k A ∧ IsSemisimple A := by
  have := h.1
  obtain ⟨s, hs⟩ := h.2.2
  have schur {S T : A} (hS : Simple S) (hT : Simple T) (t : S ⟶ T) (ht : t ≠ 0) : IsIso t :=
    h.isIso_of_ne_zero ht
  have dec (X : A) : ∃ (n : ℕ) (S : Fin n → A) (c : Limits.Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty c.IsBilimit ∧ Nonempty (X ≅ c.pt) := by
    obtain ⟨n, S, c, hS, hc, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, c, hS, hc, ⟨e.symm⟩⟩
  refine ⟨SemisimpleAbelian.isFiniteAbelian_of_schur k _ schur (fun S T _ _ => h.2.1 S T) dec
    (fun j => (s.equivFin.symm j).1) fun A hA => Or.inr ?_,
    SemisimpleAbelian.isSemisimple_of_schur A _ schur dec⟩
  obtain ⟨S, hS, hA⟩ := hs A hA
  exact ⟨s.equivFin ⟨S, hS⟩, by rwa [Equiv.symm_apply_apply]⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]

variable (C) in
include k in
/-- A semisimple module category over a multifusion category has a generator `m`, its algebra `A` of
internal endomorphisms, and a section of the evaluation that is linear over `A`. -/
theorem exists_module_section (N : Type u') [Category.{v'} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [ActionLinear k C N] [IsFiniteAbelian k N] [IsSemisimple N] :
    ∃ (m : N) (A : C) (q : A ⊗ A ⟶ A) (e : A ⊙ₗ m ⟶ m) (s : m ⟶ A ⊙ₗ m),
      (∀ d : N, ∃ X : C, Nonempty (Retract d (X ⊙ₗ m))) ∧
      (∀ X : C, Function.Bijective fun g : X ⟶ A => g ⊵ₗ m ≫ e) ∧
      q ⊵ₗ m ≫ e = (αₗ A A m).hom ≫ A ⊴ₗ e ≫ e ∧ s ≫ e = 𝟙 m ∧
      e ≫ s = A ⊴ₗ s ≫ (αₗ A A m).inv ≫ q ⊵ₗ m := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨m, hgen⟩ := exists_generator_of_isFiniteAbelian k (C := C) (M := N)
  have ih : ∀ n : N, InternalHom C m n := fun n => (nonempty_internalHom k m n).some
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  obtain ⟨Dat, hDat⟩ := exists_averagingDatum_of_isMultifusion k C
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev k ih hgen
  obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ := exists_action_section_ev k ih
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) Dat hDat (fun X n => isIso_tau ih X (Xᘁ) n) q hqn hq
  refine ⟨m, (ih m).obj, InternalHom.comp (ih m) (ih m) (ih m), (ih m).ev, σ m, fun d => ?_,
    fun X => ?_, InternalHom.comp_ev (ih m) (ih m) (ih m), hσ₁ m, ?_⟩
  · obtain ⟨X, i, r, hir⟩ := hgen d
    exact ⟨X, ⟨i, r, hir⟩⟩
  · exact (funext fun g : X ⟶ (ih m).obj => InternalHom.homEquiv_symm_apply (ih m) g) ▸
      ((ih m).homEquiv X).symm.bijective
  · rw [hσ₂ (ih m).ev, hσ₃ (ih m).obj m, homActIso_hom, comp_eq_tau_comp_ihomMap_ev,
      comp_actionHomLeft]
    simp only [Category.assoc]

open Bicategory

attribute [local instance] homLeftAction

variable {B : Type u'} [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {a b : B} (F : C ⥤ (a ⟶ a)) [F.Monoidal]
  [F.Additive] [F.Linear k]

include k in
/-- For a monoidal functor from a multifusion category to the endomorphisms of `a` there are a
generator `m` of the 1-morphisms `a ⟶ b`, its algebra `A` of internal endomorphisms and a linear
section of the evaluation. -/
theorem exists_hom_section (h : Linear.IsFiniteSemisimple k (a ⟶ b)) :
    ∃ (m : a ⟶ b) (A : C) (q : A ⊗ A ⟶ A) (e : F.obj A ≫ m ⟶ m) (s : m ⟶ F.obj A ≫ m),
      (∀ d : a ⟶ b, ∃ X : C, Nonempty (Retract d (F.obj X ≫ m))) ∧
      (∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ▷ m ≫ e) ∧
      (μ F A A ≫ F.map q) ▷ m ≫ e = (Bicategory.associator _ _ _).hom ≫ F.obj A ◁ e ≫ e ∧
      s ≫ e = 𝟙 m ∧
      e ≫ s = F.obj A ◁ s ≫ (Bicategory.associator _ _ _).inv ≫ (μ F A A ≫ F.map q) ▷ m := by
  have : ActionLinear k (a ⟶ a) (a ⟶ b) :=
    { add_actionHomLeft := fun f g m => LocallyLinear.add_whiskerRight (k := k) f g m
      actionHomRight_add := fun c _ _ f g => LocallyLinear.whiskerLeft_add (k := k) c f g
      smul_actionHomLeft := fun r _ _ f m => LocallyLinear.smul_whiskerRight r f m
      actionHomRight_smul := fun r c _ _ f => LocallyLinear.whiskerLeft_smul c r f }
  obtain ⟨_, _⟩ := isFiniteAbelian_and_isSemisimple h
  let N := RestrictAlong F (a ⟶ b)
  let _ : Preadditive N := inferInstanceAs (Preadditive (a ⟶ b))
  let _ : Linear k N := inferInstanceAs (Linear k (a ⟶ b))
  have : IsFiniteAbelian k N := inferInstanceAs (IsFiniteAbelian k (a ⟶ b))
  have : IsSemisimple N := inferInstanceAs (IsSemisimple (a ⟶ b))
  obtain ⟨m, A, q, e, s, h₁, h₂, h₃, h₄, h₅⟩ : ∃ (m : a ⟶ b) (A : C) (q : A ⊗ A ⟶ A)
      (e : F.obj A ≫ m ⟶ m) (s : m ⟶ F.obj A ≫ m),
      (∀ d : a ⟶ b, ∃ X : C, Nonempty (Retract d (F.obj X ≫ m))) ∧
      (∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ▷ m ≫ e) ∧
      F.map q ▷ m ≫ e = (δ F A A ▷ m ≫ (Bicategory.associator _ _ _).hom) ≫ F.obj A ◁ e ≫ e ∧
      s ≫ e = 𝟙 m ∧
      e ≫ s = F.obj A ◁ s ≫ ((Bicategory.associator _ _ _).inv ≫ μ F A A ▷ m) ≫ F.map q ▷ m :=
    exists_module_section k C N
  have h₆ : μ F A A ▷ m ≫ δ F A A ▷ m = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Functor.Monoidal.μ_δ]
    exact Bicategory.id_whiskerRight _ m
  exact ⟨m, A, q, e, s, h₁, h₂, by simp [h₃, reassoc_of% h₆], h₄, by simp [h₅]⟩

end TensorCat.Ostrik
