/-
The representations of a connected reductive group form an abelian category.
-/
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Compact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# The abelian category `Rep(G)`

* `exists_isLimit_kernelFork`: the kernel of a morphism is the kernel of its linear map.
* `exists_abelian`: `Rep(G)` is abelian, with the addition of linear maps.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace QuantumGroup.ClassicalRep

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

instance : (forget (G := G) (k := k)).ReflectsIsomorphisms :=
  ⟨fun f _ => isIso_of_bijective f (ConcreteCategory.bijective_of_isIso (forget.map f))⟩

/-- The kernel of the linear map under a morphism is a kernel. -/
theorem exists_isLimit_kernelFork {X Y : ClassicalRep G k} (f : X ⟶ Y) :
    ∃ s : KernelFork f, Nonempty (IsLimit s) ∧ Nonempty (IsLimit (forget.mapCone s)) := by
  let i := X.restrictι _ (ker_stable f)
  have hi : i ≫ f = 0 := hom_ext (LinearMap.ext fun v => v.2)
  have : Mono i := forget.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 Subtype.val_injective)
  refine ⟨KernelFork.ofι i hi, ⟨KernelFork.IsLimit.ofι' i hi fun {W} g hg => ?_⟩,
    ⟨(KernelFork.isLimitMapConeEquiv _ _).symm (ModuleCat.kernelIsLimit _)⟩⟩
  exact ⟨⟨g.1.codRestrict _ fun v => LinearMap.congr_fun (congrArg Subtype.val hg) v,
    fun a => LinearMap.ext fun v => Subtype.ext (g.2.apply a v)⟩, rfl⟩

variable (G k) in
/-- **`Rep(G)` is an abelian category**, with the addition of linear maps. -/
theorem exists_abelian : ∃ h : Abelian (ClassicalRep G k), h.toPreadditive = preadditive := by
  have := hasColimits G k
  have := preservesColimits_forget G k
  have : HasKernels (ClassicalRep G k) := ⟨fun f => by
    obtain ⟨s, ⟨hs⟩, -⟩ := exists_isLimit_kernelFork f
    exact ⟨⟨s, hs⟩⟩⟩
  have := fun {X Y : ClassicalRep G k} (f : X ⟶ Y) =>
    show PreservesLimit (parallelPair f 0) forget by
      obtain ⟨s, ⟨hs⟩, ⟨hs'⟩⟩ := exists_isLimit_kernelFork f
      exact preservesLimit_of_preserves_limit_cone hs hs'
  have : HasFiniteBiproducts (ClassicalRep G k) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : ∀ {X Y : ClassicalRep G k} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) :=
    fun f => by
      have := IsIso.of_isIso_fac_right (Abelian.PreservesCoimage.hom_coimageImageComparison
        forget f).symm
      exact isIso_of_reflects_iso _ forget
  exact ⟨Abelian.ofCoimageImageComparisonIsIso, rfl⟩

end QuantumGroup.ClassicalRep

end
