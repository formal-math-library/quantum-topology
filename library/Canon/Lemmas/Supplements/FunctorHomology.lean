/-
The homology of complexes of functors to modules, on elements.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# The homology of complexes of functors to modules

The homology of a short complex of functors with values in modules consists of the classes of the
elements that the second map kills, modulo the values of the first map.  The elements of a product
of functors are families of elements.

## Main definitions and results

* `Supplements.exists_pi_app_eq`, `Supplements.pi_app_ext`: the elements of a product of
  functors.
* `Supplements.HasClass S x y`: the element `y` of the homology is the class of `x`.
* `Supplements.exists_hasClass`, `Supplements.exists_hasClass_of_eq_zero`: every element of the
  homology is a class, and every element that the second map kills has one.
* `Supplements.HasClass.eq_zero_iff`: the class vanishes exactly for the values of the first map.
-/

noncomputable section

universe w v u t

open CategoryTheory Limits

-- the zero morphisms of the additive structure
attribute [local instance 2000] Preadditive.preadditiveHasZeroMorphisms

namespace Supplements

variable {C : Type u} [Category.{v} C] {R : Type t} [Ring R]

section Products

variable {ι : Type w} (F : ι → C ⥤ ModuleCat.{w} R) {A : C}

/-- An element of a product is a family of elements. -/
theorem exists_pi_app_eq (x : ∀ i, (F i).obj A) :
    ∃ z : (∏ᶜ F).obj A, ∀ i, (Pi.π F i).app A z = x i := by
  refine ⟨(piObjIso F A).inv ((ModuleCat.piIsoPi fun i => (F i).obj A).inv x), fun i => ?_⟩
  rw [← ConcreteCategory.comp_apply, piObjIso_inv_comp_π]
  exact ModuleCat.piIsoPi_inv_kernel_ι_apply (fun i => (F i).obj A) i x

variable {F}

theorem pi_app_ext {x y : (∏ᶜ F).obj A} (h : ∀ i, (Pi.π F i).app A x = (Pi.π F i).app A y) :
    x = y := by
  apply (ModuleCat.mono_iff_injective (piObjIso F A).hom).1 inferInstance
  refine Concrete.limit_ext _ _ _ fun ⟨i⟩ => ?_
  have h1 := h i
  rw [← piObjIso_hom_comp_π] at h1
  exact h1

end Products

variable (S : ShortComplex (C ⥤ ModuleCat.{w} R)) {A B : C}

variable {S} in
/-- An exact sequence of functors is exact on elements. -/
theorem app_eq_zero_iff (h : S.Exact) (x : S.X₂.obj A) :
    S.g.app A x = 0 ↔ ∃ y, S.f.app A y = x := by
  refine ⟨(ShortComplex.moduleCat_exact_iff _).1
    (h.map ((evaluation C (ModuleCat R)).obj A)) x, ?_⟩
  rintro ⟨y, rfl⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, S.zero]
  rfl

/-- The element `y` of the homology is the **class** of `x`. -/
def HasClass (x : S.X₂.obj A) (y : S.homology.obj A) : Prop :=
  ∃ z : S.cycles.obj A, S.iCycles.app A z = x ∧ S.homologyπ.app A z = y

variable {S}

theorem exists_hasClass_of_eq_zero {x : S.X₂.obj A} (hx : S.g.app A x = 0) :
    ∃ y, HasClass S x y := by
  have h := (ShortComplex.exact_of_f_is_kernel (.mk S.iCycles S.g S.iCycles_g)
    S.cyclesIsKernel).map ((evaluation C (ModuleCat R)).obj A)
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 h x hx
  exact ⟨_, z, hz, rfl⟩

theorem exists_hasClass (y : S.homology.obj A) : ∃ x, HasClass S x y := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ.app A)).1 inferInstance y
  exact ⟨_, z, rfl, rfl⟩

namespace HasClass

variable {x x' : S.X₂.obj A} {y y' : S.homology.obj A}

theorem g_eq_zero (h : HasClass S x y) : S.g.app A x = 0 := by
  obtain ⟨z, rfl, -⟩ := h
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, S.iCycles_g]
  rfl

theorem add (h : HasClass S x y) (h' : HasClass S x' y') : HasClass S (x + x') (y + y') := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨z', rfl, rfl⟩ := h'
  exact ⟨z + z', map_add _ _ _, map_add _ _ _⟩

theorem smul (h : HasClass S x y) (c : R) : HasClass S (c • x) (c • y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨c • z, map_smul (S.iCycles.app A).hom c z, map_smul (S.homologyπ.app A).hom c z⟩

theorem sub (h : HasClass S x y) (h' : HasClass S x' y') : HasClass S (x - x') (y - y') := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨z', rfl, rfl⟩ := h'
  exact ⟨z - z', map_sub _ _ _, map_sub _ _ _⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → S.X₂.obj A} {y : ι → S.homology.obj A}
    (h : ∀ i ∈ s, HasClass S (x i) (y i)) : HasClass S (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _, map_zero _⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem map (h : HasClass S x y) (f : A ⟶ B) :
    HasClass S (S.X₂.map f x) (S.homology.map f y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨S.cycles.map f z, NatTrans.naturality_apply S.iCycles f z,
    NatTrans.naturality_apply S.homologyπ f z⟩

/-- The class of the image under a map of complexes. -/
theorem homologyMap {S' : ShortComplex (C ⥤ ModuleCat.{w} R)} (h : HasClass S x y) (φ : S ⟶ S') :
    HasClass S' (φ.τ₂.app A x) ((ShortComplex.homologyMap φ).app A y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  refine ⟨(ShortComplex.cyclesMap φ).app A z, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ShortComplex.cyclesMap_i]
    rfl
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ShortComplex.homologyπ_naturality]
    rfl

/-- The class vanishes exactly for the values of the first map. -/
theorem eq_zero_iff (h : HasClass S x y) : y = 0 ↔ ∃ t, S.f.app A t = x := by
  obtain ⟨z, rfl, rfl⟩ := h
  have h := (ShortComplex.exact_of_g_is_cokernel (.mk S.toCycles S.homologyπ
    S.toCycles_comp_homologyπ) S.homologyIsCokernel).map ((evaluation C (ModuleCat R)).obj A)
  rw [ShortComplex.moduleCat_exact_iff] at h
  have hf : ∀ t, S.iCycles.app A (S.toCycles.app A t) = S.f.app A t := fun t => by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, S.toCycles_i]
  refine ⟨fun hz => ?_, fun ⟨t, ht⟩ => ?_⟩
  · obtain ⟨t, rfl⟩ := h z hz
    exact ⟨t, (hf t).symm⟩
  · rw [← hf] at ht
    rw [← (ModuleCat.mono_iff_injective (S.iCycles.app A)).1 inferInstance ht,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, S.toCycles_comp_homologyπ]
    rfl

end HasClass

/-- The homology in degree zero is left exact. -/
theorem homologyMap_zero_injective {K L : CochainComplex (C ⥤ ModuleCat.{w} R) ℕ} (φ : K ⟶ L)
    (h : Function.Injective ((φ.f 0).app A)) :
    Function.Injective ((HomologicalComplex.homologyMap φ 0).app A) := by
  refine (injective_iff_map_eq_zero
    ((HomologicalComplex.homologyMap φ 0).app A).hom).2 fun y hy => ?_
  obtain ⟨x, hx⟩ := exists_hasClass y
  obtain ⟨t, ht⟩ := (hx.homologyMap
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map φ)).eq_zero_iff.1 hy
  refine hx.eq_zero_iff.2 ⟨0, (map_zero _).trans (h ?_)⟩
  refine (map_zero _).trans (Eq.trans ?_ ht)
  have h1 : L.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := L.shape _ _ (Nat.succ_ne_zero _)
  exact (congrArg (fun f => f.app A t) h1).symm

open HomologicalComplex in
/-- The long exact sequence on elements. -/
theorem exists_longExact {K L M : CochainComplex (C ⥤ ModuleCat.{w} R) ℕ} {φ : K ⟶ L} {ψ : L ⟶ M}
    {h0 : φ ≫ ψ = 0} (h : (ShortComplex.mk φ ψ h0).ShortExact) :
    ∃ δ : ∀ i, M.homology i ⟶ K.homology (i + 1),
      (∀ i A x, (homologyMap ψ i).app A x = 0 ↔ ∃ y, (homologyMap φ i).app A y = x) ∧
      (∀ i A x, (δ i).app A x = 0 ↔ ∃ y, (homologyMap ψ i).app A y = x) ∧
      ∀ i A x, (homologyMap φ (i + 1)).app A x = 0 ↔ ∃ y, (δ i).app A y = x :=
  ⟨fun i => h.δ i (i + 1) rfl, fun i _ => app_eq_zero_iff (h.homology_exact₂ i),
    fun i _ => app_eq_zero_iff (h.homology_exact₃ i (i + 1) rfl),
    fun i _ => app_eq_zero_iff (h.homology_exact₁ i (i + 1) rfl)⟩

end Supplements

end
