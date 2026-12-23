import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Coherent
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame

/-!
# Sections of the kernel of a map from a finite free module

A map `φ` from a finite free module to a module `N` on a scheme is given by the sections of `N` to
which it sends the basis.  The sections of its kernel over an open `W` are the relations between
these sections over `W`.

## Main results

* `ShortProofs.AlgebraSheaf.finite_sections_kernel_iff`: they are finitely generated exactly when
  the module of relations is.
* `ShortProofs.AlgebraSheaf.ofSections`: the map with given values on the basis.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits AlgebraicGeometry

noncomputable section

namespace ShortProofs.AlgebraSheaf

open Scheme.Modules

/-- The free module with basis `I` over the structure sheaf of `Y`. -/
def free (Y : Scheme.{u}) (I : Type u) : Y.Modules :=
  SheafOfModules.free (R := Y.ringCatSheaf) I

/-- The structure sheaf of `Y` as a module over itself. -/
def unit (Y : Scheme.{u}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

variable {Y : Scheme.{u}} {N : Y.Modules} {I : Type u}

/-- The inclusion of the `i`-th summand of a free module. -/
def ιFree (i : I) : unit Y ⟶ free Y I :=
  SheafOfModules.ιFree (R := Y.ringCatSheaf) i

variable (φ : free Y I ⟶ N) (W : Y.Opens)

/-- The inclusion of the `i`-th summand of a free module, on the sections over `W`. -/
def ιFreeApp (i : I) : Γ(Y, W) →ₗ[Γ(Y, W)] Γ(free Y I, W) :=
  (ιFree i).appLinearMap W

/-- The section of `N` over `W` to which `φ` sends the `i`-th member of the basis. -/
def basisImage (i : I) : Γ(N, W) :=
  φ.app W (ιFreeApp W i 1)

/-- The map takes a section of the `i`-th summand to that multiple of the image of the basis. -/
theorem app_ιFreeApp (i : I) (a : Γ(Y, W)) :
    φ.app W (ιFreeApp W i a) = a • basisImage φ W i := by
  rw [basisImage, ← Scheme.Modules.Hom.app_smul, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- The family of restrictions of a global section. -/
def globalSection (x : Γ(N, (⊤ : Y.Opens))) : SheafOfModules.sections (R := Y.ringCatSheaf) N :=
  PresheafOfModules.sectionsMk (fun _ => N.val.map (homOfLE le_top).op x)
    fun _ _ f => (congrArg (fun h => h x) (N.val.map_comp (homOfLE le_top).op f)).symm

/-- The map from a free module with given values on the basis. -/
def ofSections (s : I → Γ(N, (⊤ : Y.Opens))) : free Y I ⟶ N :=
  (SheafOfModules.freeHomEquiv (R := Y.ringCatSheaf) N).symm fun i => globalSection (s i)

/-- The map sends the basis to the restrictions of the given sections. -/
theorem basisImage_ofSections (s : I → Γ(N, (⊤ : Y.Opens))) (i : I) :
    basisImage (ofSections s) W i = N.res le_top (s i) :=
  congrArg (fun t : SheafOfModules.sections (R := Y.ringCatSheaf) N => t.val (op W)) (congrFun
    ((SheafOfModules.freeHomEquiv (R := Y.ringCatSheaf) N).apply_symm_apply
      fun i => globalSection (s i)) i)

variable [Fintype I]

/-- The sections of a finite free module are the families of functions. -/
def freeSectionsEquiv : (I → Γ(Y, W)) ≃ₗ[Γ(Y, W)] Γ(free Y I, W) :=
  LinearEquiv.ofBijective (∑ i, ιFreeApp W i ∘ₗ LinearMap.proj i) (by
    have h := ClassicalLanglands.CurveBridge.bijective_sum_app_of_isIso
      (𝟙 (SheafOfModules.free (R := Y.ringCatSheaf) I)) W
    convert! h using 1
    funext a
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    rfl)

/-- The map `φ` on families of functions. -/
theorem app_freeSectionsEquiv (a : I → Γ(Y, W)) :
    φ.appLinearMap W (freeSectionsEquiv W a) =
      Fintype.linearCombination Γ(Y, W) (basisImage φ W) a := by
  have h : freeSectionsEquiv W a = ∑ i, ιFreeApp W i (a i) := LinearMap.sum_apply ..
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => app_ιFreeApp φ W i (a i)

/-- The sections of a kernel are the kernel of the map on sections. -/
theorem finite_kernel_iff {M : Y.Modules} (φ : M ⟶ N) :
    Module.Finite Γ(Y, W) Γ(kernel φ, W) ↔ (LinearMap.ker (φ.appLinearMap W)).FG := by
  let k : Γ(kernel φ, W) →ₗ[Γ(Y, W)] LinearMap.ker (φ.appLinearMap W) :=
    ((kernel.ι φ).appLinearMap W).codRestrict _ fun y => by
      rw [LinearMap.mem_ker, Hom.appLinearMap_apply, Hom.appLinearMap_apply,
        ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition]
      rfl
  have hk : Function.Bijective k := by
    refine ⟨fun y z e => app_injective_of_mono (kernel.ι φ) _ (congrArg Subtype.val e),
      fun z => ?_⟩
    obtain ⟨y, hy⟩ := exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (kernel.condition φ)) (kernelIsKernel φ)) W z.1 z.2
    exact ⟨y, Subtype.ext hy⟩
  rw [← Module.Finite.iff_fg]
  exact Module.Finite.equiv_iff (LinearEquiv.ofBijective k hk)

/-- The sections of the kernel of a map from a finite free module are finitely generated exactly
when the relations between the images of the basis are. -/
theorem finite_sections_kernel_iff : Module.Finite Γ(Y, W) Γ(kernel φ, W) ↔
    (LinearMap.ker (Fintype.linearCombination Γ(Y, W) (basisImage φ W))).FG := by
  have h : Fintype.linearCombination Γ(Y, W) (basisImage φ W) =
      φ.appLinearMap W ∘ₗ (freeSectionsEquiv W).toLinearMap :=
    LinearMap.ext fun a => (app_freeSectionsEquiv φ W a).symm
  rw [finite_kernel_iff, h, LinearMap.ker_comp]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [Submodule.comap_equiv_eq_map_symm]
    exact hk.map _
  · rw [← Submodule.map_comap_eq_of_surjective (freeSectionsEquiv W).surjective
      (LinearMap.ker (φ.appLinearMap W))]
    exact hk.map _

end ShortProofs.AlgebraSheaf
