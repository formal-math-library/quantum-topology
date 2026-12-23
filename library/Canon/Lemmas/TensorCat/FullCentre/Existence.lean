/-
Indecomposable finite semisimple module categories have a Lagrangian full centre.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.TensorCat.CentralAlgebra.Algebra
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.FullCentre.CentralAction
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.IndecomposableGenerator
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.MoritaCentre.Dominant
import Canon.TensorCat.Condensable

/-!
# The full centre of an indecomposable module category is a Lagrangian algebra

Let `C` be a fusion category over an algebraically closed field of characteristic zero and `M` an
indecomposable finite semisimple module category.

* `TensorCat.FullCentre.isFusion_moduleEnd_mop`: the dual category is a fusion category.
* `TensorCat.FullCentre.exists_isCounit_condensable`: `M` has a full centre that is a connected
  étale algebra of the Drinfeld centre, of Frobenius–Perron dimension `FPdim C`, so that its
  square is the dimension of the centre.
* `TensorCat.FullCentre.IsCounit.isCondensable`, `TensorCat.FullCentre.IsCounit.FPdim_sq_eq`:
  so is every full centre of `M` (Davydov, Müger, Nikshych and Ostrik, Lemma 3.5 and
  Proposition 4.8).
-/

universe w v u v₃ u₃ v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open MonoidalOpposite

noncomputable section

namespace TensorCat.FullCentre

open DrinfeldCenter (forget)
open ModFunctor (toCenter)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M] [IsSemisimple M]

omit [MonoidalLinear k C] in
/-- The dual category of an indecomposable finite semisimple module category over a fusion
category in characteristic zero is a fusion category: an endomorphism of the identity module
functor is a scalar at a simple object, and that object generates. -/
theorem isFusion_moduleEnd_mop (hM : IsIndecomposableModuleCategory C M) :
    IsFusion k (ModuleEnd k C M)ᴹᵒᵖ := by
  obtain ⟨m, hm⟩ := exists_simple_of_isIndecomposableModuleCategory k hM
  have hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n := fun n => by
    obtain ⟨X, ⟨r⟩⟩ := isGeneratedBy_of_isIndecomposableModuleCategory k hM m n
    exact ⟨X, r.i, r.r, r.retract⟩
  obtain ⟨R⟩ := Ostrik.nonempty_retractGenerator k m hgen
  have := IsLocallyFinite.hasKernels k M
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
  refine R.isFusion_moduleEnd_mop ⟨fun a b hab => ?_, fun f => ?_⟩
  · have h' : a • 𝟙 (𝟙_ (ModuleEnd k C M)) = b • 𝟙 (𝟙_ (ModuleEnd k C M)) := by
      simpa only [Algebra.algebraMap_eq_smul_one, End.one_def] using hab
    have h : a • 𝟙 m = b • 𝟙 m := congrArg (fun g => (ModuleEnd.natTrans g).app m) h'
    exact smul_left_injective k (id_nonzero m) h
  · let ν := ModuleEnd.natTrans (C := C) (k := k) (M := M) f
    let νm : ∀ n : M, n ⟶ n := fun n => ν.app n
    obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k (νm m)
    refine ⟨a, (Algebra.algebraMap_eq_smul_one a).trans (ModuleEnd.hom_ext fun n => ?_)⟩
    obtain ⟨X, i, r, hir⟩ := hgen n
    have hν : νm (X ⊙ₗ m) = a • 𝟙 (X ⊙ₗ m) := by
      have h : X ⊴ₗ νm m = νm (X ⊙ₗ m) :=
        (Category.id_comp _).symm.trans
          ((ModuleEnd.δₗ_natTrans f X m).trans (Category.comp_id _))
      rw [← h, ← ha, ActionLinear.actionHomRight_smul, actionHomRight_id]
    have hn : i ≫ νm (X ⊙ₗ m) = νm n ≫ i := ν.naturality i
    change a • 𝟙 n = νm n
    rw [← Category.comp_id (νm n), ← hir, ← Category.assoc, ← hn, hν, Linear.comp_smul,
      Category.comp_id, Linear.smul_comp]

variable [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- An indecomposable finite semisimple module category has a full centre that is connected
étale and whose Frobenius–Perron dimension is that of the fusion category. -/
theorem exists_isCounit_condensable (hM : IsIndecomposableModuleCategory C M) :
    ∃ (L : DrinfeldCenter C) (_ : MonObj L)
      (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)),
      IsCounit L e ∧ IsCondensable k L ∧ FPdim L = FPdimCat k C := by
  obtain ⟨m, hm⟩ := exists_simple_of_isIndecomposableModuleCategory k hM
  let E := (ModuleEnd k C M)ᴹᵒᵖ
  have hE : IsFusion k E := isFusion_moduleEnd_mop k C M hM
  have : MonoidalPreadditive E := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C M
  have : MonoidalLinear k E := DoubleCentralizer.monoidalLinear_moduleEnd_mop k C M
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZE : IsFusion k (DrinfeldCenter E) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let F : DrinfeldCenter C ⥤ E := KongZheng.centreAct k C M
  have : F.Additive := ⟨fun {X Y f g} => Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.add_actionHomLeft (k := k) f.f g.f n)⟩
  have : F.Linear k := ⟨fun {X Y} f r => Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.smul_actionHomLeft (k := k) r f.f n)⟩
  have hgen : ∀ d : E, ∃ (X : DrinfeldCenter C) (i : d ⟶ F.obj X) (r : F.obj X ⟶ d),
      i ≫ r = 𝟙 d := fun d => by
    obtain ⟨Z, i, p, hip⟩ := MoritaCentre.exists_retract_centerObj k (M := M)
      (fun h => id_nonzero m (h.eq_of_src _ _)) d.unmop
    exact ⟨Z, i.mop, p.mop, Quiver.Hom.unmop_inj hip⟩
  obtain ⟨A, mA, e, hbij, hmul, hone, hsep⟩ := exists_separableAlgebra_of_surjective k F hgen
  let e' : centerObj k M (toCenter A) ⟶ 𝟙_ (ModuleEnd k C M) := e.unmop
  have hcounit : IsCounit A e' := isCounit_unmop k e hbij hmul hone
  have hdim : ∀ X : DrinfeldCenter C,
      Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ E) := fun X => by
    let l : (X ⟶ A) →ₗ[k] (F.obj X ⟶ 𝟙_ E) :=
      { toFun := fun g => F.map g ≫ e
        map_add' := fun f g => by rw [F.map_add, Preadditive.add_comp]
        map_smul' := fun r f => by rw [F.map_smul, Linear.smul_comp, RingHom.id_apply] }
    exact (LinearEquiv.ofBijective l (hbij X)).finrank_eq
  refine ⟨A, mA, e', hcounit, ⟨hcounit.isCommMonObj, hsep, ?_⟩, ?_⟩
  · rw [hdim, (Linear.homCongr k (Functor.Monoidal.εIso F).symm (Iso.refl (𝟙_ E))).finrank_eq]
    have := IsLocallyFinite.hasKernels k E
    have := fun X Y : E => IsLocallyFinite.finite_hom (k := k) X Y
    have : Simple (𝟙_ E) := IsFusion.simple_unit k E
    exact finrank_endomorphism_simple_eq_one k (𝟙_ E)
  · have hFA : FPdimCat k (DrinfeldCenter C) = FPdimCat k E * FPdim A :=
      FPdimCat_eq_mul_FPdim_of_surjective k F A hdim fun Y _ => by
        obtain ⟨X, i, r, hir⟩ := hgen Y
        exact ⟨X, r, fun h0 => id_nonzero Y (by rw [← hir, h0, comp_zero])⟩
    have hsq : FPdimCat k (DrinfeldCenter C) = FPdimCat k (DrinfeldCenter E) :=
      FPdimCat_eq_of_isTensorEquivalent k
        (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k C M m
          (fun h => id_nonzero m (h.eq_of_src _ _))).isTensorEquivalent
    rw [DrinfeldCenter.FPdimCat_eq_sq k, DrinfeldCenter.FPdimCat_eq_sq k] at hsq
    have hC := one_le_FPdimCat_of_isFusion k C
    have hE1 := one_le_FPdimCat_of_isFusion k E
    have hCE : FPdimCat k C = FPdimCat k E :=
      (sq_eq_sq₀ (by linarith) (by linarith)).1 hsq
    rw [DrinfeldCenter.FPdimCat_eq_sq k, ← hCE, sq] at hFA
    exact (mul_left_cancel₀ (by linarith) hFA).symm

variable {k C M}

omit [∀ X : C, PreservesFiniteColimits (actionLeft M X)] in
/-- An algebra isomorphic to a separable one is separable. -/
theorem isSeparableAlgebra_of_iso {V : Type u'} [Category.{v'} V] [MonoidalCategory V] {A B : V}
    [MonObj A] [MonObj B] (f : A ≅ B) [IsMonHom f.hom] (hA : IsSeparableAlgebra A) :
    IsSeparableAlgebra B := by
  obtain ⟨s, h1, h2, h3⟩ := hA
  have hμ : μ[B] = (f.inv ⊗ₘ f.inv) ≫ μ[A] ≫ f.hom := by
    rw [IsMonHom.mul_hom f.hom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id]
    simp
  refine ⟨f.inv ≫ s ≫ (f.hom ⊗ₘ f.hom), ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← IsMonHom.mul_hom f.hom, reassoc_of% h1, Iso.inv_hom_id]
  · have hs : B ◁ (f.inv ≫ s ≫ (f.hom ⊗ₘ f.hom)) =
        (f.inv ⊗ₘ f.inv) ≫ A ◁ s ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id]
    have hr : ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫ μ[B] ▷ B = μ[A] ▷ A ≫ (f.hom ⊗ₘ f.hom) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        IsMonHom.mul_hom f.hom]
    rw [hs]
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc, hr, reassoc_of% h2, hμ]
    simp
  · have hs : (f.inv ≫ s ≫ (f.hom ⊗ₘ f.hom)) ▷ B =
        (f.inv ⊗ₘ f.inv) ≫ s ▷ A ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id]
    have hr : (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ B ◁ μ[B] = A ◁ μ[A] ≫ (f.hom ⊗ₘ f.hom) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        IsMonHom.mul_hom f.hom]
    rw [hs]
    simp only [Category.assoc]
    rw [associator_naturality_assoc, hr, reassoc_of% h3, hμ]
    simp

/-- **Every full centre of an indecomposable finite semisimple module category is connected
étale.** -/
theorem IsCounit.isCondensable (hM : IsIndecomposableModuleCategory C M) {L : DrinfeldCenter C}
    [MonObj L] {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)} (he : IsCounit L e) :
    IsCondensable k L := by
  obtain ⟨L₀, _, e₀, he₀, hc, -⟩ := exists_isCounit_condensable k C M hM
  obtain ⟨f, _, -⟩ := he₀.exists_iso he
  refine ⟨he.isCommMonObj, isSeparableAlgebra_of_iso f hc.2.1, ?_⟩
  rw [← hc.2.2]
  exact (Linear.homCongr k (Iso.refl (𝟙_ (DrinfeldCenter C))) f).finrank_eq.symm

/-- **The square of the dimension of a full centre is the dimension of the Drinfeld centre.** -/
theorem IsCounit.FPdim_sq_eq (hM : IsIndecomposableModuleCategory C M) {L : DrinfeldCenter C}
    [MonObj L] {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)} (he : IsCounit L e)
    [IsFusion k (DrinfeldCenter C)] : FPdim L ^ 2 = FPdimCat k (DrinfeldCenter C) := by
  obtain ⟨L₀, _, e₀, he₀, -, hd⟩ := exists_isCounit_condensable k C M hM
  obtain ⟨f, -, -⟩ := he₀.exists_iso he
  rw [DrinfeldCenter.FPdimCat_eq_sq k, ← hd, FrobeniusPerron.FPdim_eq_of_iso f]

end TensorCat.FullCentre
