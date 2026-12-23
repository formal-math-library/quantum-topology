import Canon.Lemmas.Subfactor.EvenBimodule
import Mathlib.CategoryTheory.Simple
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Simple objects of the category of even bimodules

For a subalgebra `N` of a complex algebra `M` whose tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple
bimodules over `N`, as for a subfactor of finite index, an even bimodule is a simple object of
the category `Subfactor.EvenBimod N` of the even bimodules exactly when it is a simple object of
the category of all bimodules over `N`, that is, a simple bimodule.

## Main statements

* `Subfactor.EvenBimod.mono_hom`: a monomorphism of even bimodules is injective.
* `Subfactor.simple_evenBimod_iff`: an even bimodule is simple in `Subfactor.EvenBimod N` exactly
  when it is simple as a bimodule.
-/

namespace Subfactor

open CategoryTheory CategoryTheory.Limits TensorProduct MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- A morphism of even bimodules is zero exactly when its bimodule map is. -/
theorem EvenBimod.hom_eq_zero_iff {X Y : EvenBimod N} (f : X ⟶ Y) : f.hom = 0 ↔ f = 0 :=
  ⟨fun h => ObjectProperty.hom_ext _ h, fun h => h ▸ rfl⟩

/-- When the tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple bimodules, a monomorphism of the
category of even bimodules is a monomorphism of bimodules: its kernel is a direct summand of an
even bimodule, hence even, and its inclusion is killed by the monomorphism. -/
theorem EvenBimod.mono_hom
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    {X Y : EvenBimod N} (f : X ⟶ Y) [Mono f] : Mono f.hom := by
  have hK : IsEvenBimodule N (kernel f.hom) :=
    IsEvenBimodule.of_mono (kernel.ι f.hom)
      (X.property.isSemisimpleModule_of_tensorPowerSucc hss) X.property
  let K : EvenBimod N := ⟨kernel f.hom, hK⟩
  let k : K ⟶ X := ObjectProperty.homMk (kernel.ι f.hom)
  have hk : k ≫ f = 0 ≫ f := by
    rw [zero_comp]
    exact ObjectProperty.hom_ext _ (kernel.condition f.hom)
  have hk0 : k = 0 := (cancel_mono f).1 hk
  exact Preadditive.mono_of_kernel_zero ((EvenBimod.hom_eq_zero_iff k).2 hk0)

/-- When the tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple bimodules over `N`, as for a subfactor
of finite index, an even bimodule is a simple object of the category of even bimodules exactly
when it is a simple object of the category of all bimodules over `N`. -/
theorem simple_evenBimod_iff
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (X : EvenBimod N) : Simple X ↔ Simple X.obj := by
  constructor
  · intro hX
    have hsemi : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat :=
      X.property.isSemisimpleModule_of_tensorPowerSucc hss
    have hnt : Nontrivial X.obj.toModuleCat := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      have h0 : 𝟙 X.obj.toModuleCat = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
      exact id_nonzero X (ObjectProperty.hom_ext _ h0)
    obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      X.obj.toModuleCat
    have hSnt : Nontrivial S := IsSimpleModule.nontrivial (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S
    let Y₀ : BimodCatB ℂ N := ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S
    let g : Y₀ ⟶ X.obj := ModuleCat.ofHom (Y := X.obj.toModuleCat) S.subtype
    have hg : Mono g :=
      (ModuleCat.mono_iff_injective (X := Y₀.toModuleCat) (Y := X.obj.toModuleCat) g).2
        S.injective_subtype
    let Y : EvenBimod N := ⟨Y₀, IsEvenBimodule.of_mono g hsemi X.property⟩
    let g' : Y ⟶ X := ObjectProperty.homMk g
    have hg' : Mono g' := (IsEvenBimodule N).ι.mono_of_mono_map hg
    have hne : g' ≠ 0 := by
      intro h0
      have hg0 : g = 0 := (EvenBimod.hom_eq_zero_iff g').2 h0
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      refine hx (S.injective_subtype ?_)
      have h1 : S.subtype x = 0 :=
        congrArg (fun φ : Y₀ ⟶ X.obj =>
          (@ModuleCat.Hom.hom (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) _ Y₀.toModuleCat X.obj.toModuleCat φ) x) hg0
      exact h1.trans (map_zero S.subtype).symm
    have hiso : IsIso g' := (Simple.mono_isIso_iff_nonzero g').2 hne
    have hiso' : IsIso g := (ObjectProperty.isIso_hom_iff g').2 hiso
    have hY₀ : Simple Y₀ := (simple_iff_isSimpleModule' Y₀.toModuleCat).2 hS
    exact Simple.of_iso (asIso g).symm
  · intro hX
    refine ⟨fun {Y} f _ => ?_⟩
    have hmono : Mono f.hom := EvenBimod.mono_hom hss f
    exact ((ObjectProperty.isIso_hom_iff f).symm.trans
      (Simple.mono_isIso_iff_nonzero f.hom)).trans (not_congr (EvenBimod.hom_eq_zero_iff f))

end Subfactor
