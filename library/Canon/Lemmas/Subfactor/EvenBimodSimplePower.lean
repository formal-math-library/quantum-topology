import Canon.Lemmas.Subfactor.EvenBimodSimple
import Canon.Lemmas.Subfactor.EvenPartFusion

/-!
# The simple even bimodules are the simple sub-bimodules of the tensor powers

Let `N` be a subalgebra of a complex algebra `M`. A simple even bimodule embeds in a tensor power
`M ⊗_N ⋯ ⊗_N M`. When these tensor powers are semisimple bimodules over `N`, as for a subfactor
of finite index, a simple bimodule that embeds in one of them is conversely a simple object of
the category of even bimodules. So, when that category is a fusion category, finitely many
simple sub-bimodules of the tensor powers are its simple objects up to isomorphism.

## Main statements

* `Subfactor.exists_mono_powerBimod_of_simple`: a simple even bimodule embeds in a tensor power.
* `Subfactor.exists_simple_mono_powerBimod_of_isFusion`: the simple objects of a fusion category
  of even bimodules are the simple sub-bimodules of the tensor powers.
-/

namespace Subfactor

open CategoryTheory TensorProduct MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- A simple even bimodule embeds in one of the tensor powers `M ⊗_N ⋯ ⊗_N M`. -/
theorem exists_mono_powerBimod_of_simple {X : BimodCatB ℂ N} (hX : IsEvenBimodule N X)
    (hs : Simple X) : ∃ (j : ℕ) (f : X ⟶ powerBimod N j), Mono f := by
  obtain ⟨j, S, -, ⟨e⟩⟩ := exists_linearEquiv_submodule_of_simple N hX hs
  let φ : X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N j :=
    S.subtype ∘ₗ e.symm.toLinearMap
  have hφ : Function.Injective φ := S.injective_subtype.comp e.symm.injective
  let f : X ⟶ powerBimod N j := ModuleCat.ofHom (X := X.toModuleCat) φ
  exact ⟨j, f, (ModuleCat.mono_iff_injective (X := X.toModuleCat)
    (Y := (powerBimod N j).toModuleCat) f).2 hφ⟩

/-- **The simple objects of the even part.** When the tensor powers `M ⊗_N ⋯ ⊗_N M` are
semisimple bimodules over `N` and the even bimodules form a fusion category, finitely many
simple bimodules, each embedded in a tensor power, are the simple objects of that category up to
isomorphism: every simple object of the category is isomorphic to one of them, and so is every
simple bimodule that embeds in a tensor power. -/
theorem exists_simple_mono_powerBimod_of_isFusion
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (hF : TensorCat.IsFusion ℂ (EvenBimod N)) :
    ∃ (n : ℕ) (S : Fin n → BimodCatB ℂ N),
      (∀ i, Simple (S i) ∧ ∃ (j : ℕ) (f : S i ⟶ powerBimod N j), Mono f) ∧
      (∀ X : EvenBimod N, Simple X → ∃ i, Nonempty (X.obj ≅ S i)) ∧
      ∀ (Y : BimodCatB ℂ N) (j : ℕ) (f : Y ⟶ powerBimod N j), Simple Y → Mono f →
        ∃ i, Nonempty (Y ≅ S i) := by
  obtain ⟨n, S, hS, hcover⟩ := hF.toIsMultifusion.finite_simples
  refine ⟨n, fun i => (S i).obj, fun i => ?_, fun X hX => ?_, fun Y j f hY hf => ?_⟩
  · have hs : Simple (S i).obj := (simple_evenBimod_iff hss (S i)).1 (hS i)
    exact ⟨hs, exists_mono_powerBimod_of_simple (S i).property hs⟩
  · obtain ⟨i, ⟨e⟩⟩ := hcover X hX
    exact ⟨i, ⟨(IsEvenBimodule N).ι.mapIso e⟩⟩
  · have hYe : IsEvenBimodule N Y :=
      IsEvenBimodule.of_mono f (hss j) (isEvenBimodule_powerBimod N j)
    obtain ⟨i, ⟨e⟩⟩ := hcover ⟨Y, hYe⟩ ((simple_evenBimod_iff hss ⟨Y, hYe⟩).2 hY)
    exact ⟨i, ⟨(IsEvenBimodule N).ι.mapIso e⟩⟩

end Subfactor
