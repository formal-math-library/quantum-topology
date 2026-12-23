/-
A finite module category over a finite tensor category is the category of right modules over an
algebra.
-/
import Canon.Lemmas.Checks.BalancedFunctors.AlgebraModules
import Canon.Lemmas.Ostrik.RightModule
import Canon.Lemmas.TensorCat.Finite.Injectives
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Finite module categories as categories of right modules

Let a rigid linear monoidal category `C` act on `M`, and let `q` be an object of `M` with internal
Homs.  Suppose that `n ↦ Hom(q, n)` is right exact and that every object `n` is the cokernel of its
canonical presentation by objects `b ⊙ₗ q`.  Then `n ↦ Hom(q, n)` is an equivalence from `M` to the
right modules over the algebra `Hom(q, q)`.

* `TensorCat.Ostrik.isEquivalence_toRightModule`: this statement.
* `TensorCat.exists_isEquivalence_rightMod`: a finite module category over a finite tensor category
  is the category of right modules over an algebra.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

universe w v u

namespace TensorCat

namespace Ostrik

section FullyFaithful

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M] [Preadditive M]
  [MonoidalLeftAction C M] {q : M} (ih : ∀ n : M, InternalHom C q n)

/-- When `n` is the cokernel of its canonical presentation, a morphism of modules from `Hom(q, n)`
to `Hom(q, n')` comes from a unique morphism of `M`. -/
theorem existsUnique_ihomMap {n n' : M}
    (hn : Nonempty (IsColimit (CokernelCofork.ofπ (ih n).ev (presentationMap_ev ih n))))
    {f : (ih n).obj ⟶ (ih n').obj} (hf : ract ih n ≫ f = f ▷ (ih q).obj ≫ ract ih n') :
    ∃! g : n ⟶ n', ihomMap ih g = f := by
  obtain ⟨hn⟩ := hn
  have h : presentationMap ih n ≫ f ⊵ₗ q ≫ (ih n').ev = 0 := by
    rw [presentationMap, Preadditive.sub_comp, sub_eq_zero, ← comp_actionHomLeft_assoc, hf,
      comp_actionHomLeft_assoc, ract_ev, whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [action_exchange_assoc]
  have key (g : n ⟶ n') : ihomMap ih g = f ↔ (ih n).ev ≫ g = f ⊵ₗ q ≫ (ih n').ev := by
    rw [← ihomMap_ev]
    exact ⟨fun e => by rw [e], fun e => (ih n').hom_ext_ev e⟩
  refine ⟨hn.desc (CokernelCofork.ofπ _ h), (key _).2 (hn.fac _ WalkingParallelPair.one),
    fun g hg => Cofork.IsColimit.hom_ext hn ?_⟩
  exact ((key g).1 hg).trans (hn.fac (CokernelCofork.ofπ _ h) WalkingParallelPair.one).symm

end FullyFaithful

section Equivalence

variable {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {M : Type (max u v)} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  {q : M} (ih : ∀ n : M, InternalHom C q n)

/-- The functor `n ↦ Hom(q, n)` to the right modules is an equivalence when it is right exact and
every object is the cokernel of its canonical presentation. -/
theorem isEquivalence_toRightModule (hih : IsRightExactLinear k (ihom ih))
    (h : ∀ n, Nonempty (IsColimit (CokernelCofork.ofπ (ih n).ev (presentationMap_ev ih n)))) :
    (toRightModule ih).IsEquivalence := by
  let A := (endMon ih).X
  let F : M ⥤ RightMod A := toRightModule ih
  have : (tensorRight A).IsLeftAdjoint := (tensorRightAdjunction A Aᘁ).isLeftAdjoint
  have hF : IsRightExactLinear k F := Checks.AlgebraModules.isRightExactLinear_of_comp_forget hih
  have := hF.1
  have := hF.2.2
  have hf : F.Full := ⟨fun {n n'} φ =>
    have ⟨g, hg, _⟩ := existsUnique_ihomMap ih (h n) φ.2
    ⟨g, RightMod.hom_ext hg⟩⟩
  have hf' : F.Faithful := ⟨fun {n n' g g'} e =>
    (existsUnique_ihomMap ih (h n) (ract_ihomMap ih g)).unique rfl (congrArg Subtype.val e).symm⟩
  have hs : F.EssSurj := ⟨fun N => by
    obtain ⟨hN⟩ := Checks.AlgebraModules.isColimit_presentation N
    let e (X : C) : X ⊙ₗ RightMod.regular A ≅ F.obj (X ⊙ₗ q) :=
      rightModuleLineator ih (fun X n => isIso_tau ih X Xᘁ n) X q
    let g := F.preimage ((e _).inv ≫ presentationMap RightMod.internalHom N ≫ (e _).hom)
    exact ⟨cokernel g, ⟨(CokernelCofork.mapIsoOfIsColimit hN
      (CokernelCofork.mapIsColimit _ (cokernelIsCokernel g) F)
      (Arrow.isoMk (e _) (e _) (by simp [g]))).symm⟩⟩⟩
  exact { }

end Equivalence

end Ostrik

open Ostrik

/-- **Finite module categories are categories of modules.** A finite linear category with a right
exact bilinear action of a finite tensor category is equivalent, as a module category, to the right
modules over an algebra. -/
theorem exists_isEquivalence_rightMod {k : Type w} [Field k] {B : Type (max u v)} [Category.{v} B]
    [MonoidalCategory B] [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]
    [RigidCategory B] [IsFiniteAbelian k B] {N : Type (max u v)} [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction B N] [IsFiniteAbelian k N]
    (hN : IsRightExactBilinear k (curriedAction B N)) :
    ∃ (A : Mon B) (F : N ⥤ RightMod A.X) (_ : F.LeftLinear B),
      F.IsEquivalence ∧ IsRightExactLinear k F := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  obtain ⟨q, hq, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := N))
    (IsFiniteAbelian.finite_simples (k := k) (C := N))
  have hsep : IsSeparator q := (Preadditive.isSeparator_iff q).2 fun _ _ f h =>
    FiniteModules.eq_zero_of_forall_comp_eq_zero q hdet f h
  have hih := nonempty_internalHom_of_isFiniteAbelian
    (IsLocallyFinite.finite_hom (k := k) (C := N)) hN q
  let ih (n : N) : InternalHom B q n := (hih n).some
  have := actionLinear_of_isRightExactBilinear hN
  have := ihom_additive (k := k) ih
  have := ihom_linear (k := k) ih
  have h : IsRightExactLinear k (ihom ih) :=
    ⟨inferInstance, inferInstance, preservesFiniteColimits_ihom ih⟩
  have := isEquivalence_toRightModule ih h (isColimit_presentation ih hsep)
  have := toRightModule_additive k ih
  exact ⟨endMon ih, toRightModule ih,
    toRightModuleLeftLinear ih fun X n => isIso_tau ih X Xᘁ n, inferInstance,
    inferInstance, toRightModule_linear k ih, inferInstance⟩

end TensorCat
