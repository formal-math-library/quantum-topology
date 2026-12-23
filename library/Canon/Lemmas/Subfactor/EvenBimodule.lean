import Canon.Subfactor.EvenPartAlgebra
import Canon.Lemmas.Subfactor.EvenPartPowers
import Canon.Lemmas.Subfactor.EvenPartSemisimple
import Canon.Lemmas.Subfactor.TensorPowerIterate

/-!
# The even bimodules of a subalgebra

For a subalgebra `N` of an algebra `M`, the even bimodules (`Subfactor.IsEvenBimodule N`) are the
bimodules over `N` that the bimodule `M` generates under tensor products, finite direct sums and
direct summands. This file gives their closure properties and describes them as the direct
summands of the finite direct sums of tensor powers of `M` over `N`. When these tensor powers are
semisimple, the even bimodules are semisimple and the simple ones are the simple sub-bimodules of
the tensor powers `M ⊗_N ⋯ ⊗_N M`.

## Main statements

* `Subfactor.IsEvenBimodule.of_retract`, `Subfactor.IsEvenBimodule.of_iso`,
  `Subfactor.IsEvenBimodule.tensor`, `Subfactor.IsEvenBimodule.of_mono`: closure properties.
* `Subfactor.isEvenBimodule_iff_retract`: the even bimodules are the retracts of the finite
  direct sums of tensor powers.
* `Subfactor.IsEvenBimodule.isSemisimpleModule`: they are semisimple when the tensor powers are.
* `Subfactor.isEvenBimodule_of_submodule`: a sub-bimodule of a semisimple tensor power is even.
* `Subfactor.IsEvenBimodule.exists_submodule_of_isSimpleModule`: a simple even bimodule is
  isomorphic to a simple sub-bimodule of a tensor power.
-/

namespace Subfactor

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite

universe w u

section General

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- The unit bimodule `N` is even. -/
theorem isEvenBimodule_unit : IsEvenBimodule N (𝟙_ (BimodCatB k N)) :=
  (IsEvenBimodule N).prop_unit

variable {N}

/-- The tensor product over `N` of two even bimodules is even. -/
theorem IsEvenBimodule.tensor {X Y : BimodCatB k N} (hX : IsEvenBimodule N X)
    (hY : IsEvenBimodule N Y) : IsEvenBimodule N (X ⊗ Y) :=
  (IsEvenBimodule N).prop_tensor hX hY

/-- A direct summand of an even bimodule is even. -/
theorem IsEvenBimodule.of_retract {X Y : BimodCatB k N} (r : Retract X Y)
    (hY : IsEvenBimodule N Y) : IsEvenBimodule N X :=
  fun P h₁ h₂ h₃ h => h₃.of_retract r (hY P h₁ h₂ h₃ h)

/-- A bimodule isomorphic to an even bimodule is even. -/
theorem IsEvenBimodule.of_iso {X Y : BimodCatB k N} (e : X ≅ Y) (hX : IsEvenBimodule N X) :
    IsEvenBimodule N Y :=
  hX.of_retract (Retract.ofIso e.symm)

/-- A sub-bimodule of a semisimple even bimodule is even. -/
theorem IsEvenBimodule.of_mono {X Y : BimodCatB k N} (f : X ⟶ Y) [Mono f]
    (hss : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) Y.toModuleCat) (hY : IsEvenBimodule N Y) :
    IsEvenBimodule N X := by
  have hs : IsSplitMono f := @isSplitMono_of_isSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) _ _ _ hss f ‹Mono f›
  exact hY.of_retract ⟨f, retraction f, IsSplitMono.id f⟩

variable (N)

/-- The class of even bimodules is closed under direct summands. -/
instance isEvenBimodule_isStableUnderRetracts : (IsEvenBimodule N).IsStableUnderRetracts where
  of_retract r hY := IsEvenBimodule.of_retract r hY

/-- The class of even bimodules is closed under finite direct sums. -/
instance isEvenBimodule_isClosedUnderFiniteProducts :
    (IsEvenBimodule N).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩ P h₁ h₂ h₃ h
        have : P.IsClosedUnderLimitsOfShape (Discrete J) := h₂.isClosedUnderLimitsOfShape J
        exact P.prop_of_isLimit p.isLimit (fun j => p.prop_diag_obj j P h₁ h₂ h₃ h) }

/-- Every tensor power of `M` over `N` is even. -/
theorem isEvenBimodule_iterate (a : ℕ) :
    IsEvenBimodule N
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))) := by
  induction a with
  | zero => exact isEvenBimodule_unit N
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact (isEvenBimodule_inclusionBimodule N).tensor ih

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The even bimodules are the direct summands of the finite direct sums of tensor powers of `M`
over `N`: a bimodule is even exactly when it is a retract of a direct sum, over a finite index
type, of tensor powers `M ⊗ (M ⊗ ⋯ (M ⊗ N))`. -/
theorem isEvenBimodule_iff_retract (X : BimodCatB k N) :
    IsEvenBimodule N X ↔ ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ),
      Nonempty (Retract X (⨁ fun i =>
        (fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a i] (𝟙_ (BimodCatB k N)))) := by
  have h₁ := summandOfPowers_isMonoidal (inclusionBimodule N)
  have h₂ := summandOfPowers_isClosedUnderFiniteProducts (inclusionBimodule N)
  have h₃ := summandOfPowers_isStableUnderRetracts (inclusionBimodule N)
  exact ⟨fun hX => hX (SummandOfPowers (inclusionBimodule N)) h₁ h₂ h₃ (summandOfPowers_self _),
    fun hX => summandOfPowers_le (inclusionBimodule N) (IsEvenBimodule N)
      (isEvenBimodule_inclusionBimodule N) X hX⟩

/-- If every tensor power of `M` over `N` is a semisimple bimodule, then the even bimodules are
the bimodules that embed in a finite direct sum of tensor powers of `M` over `N`. -/
theorem isEvenBimodule_iff_exists_mono
    (h : ∀ a : ℕ, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))).toModuleCat)
    (X : BimodCatB k N) :
    IsEvenBimodule N X ↔ ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ)
      (f : X ⟶ ⨁ fun i =>
        (fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a i] (𝟙_ (BimodCatB k N))),
      Mono f := by
  constructor
  · intro hX
    obtain ⟨ι, hι, a, ⟨r⟩⟩ := (isEvenBimodule_iff_retract N X).1 hX
    exact ⟨ι, hι, a, r.i, inferInstance⟩
  · rintro ⟨ι, hι, a, f, hf⟩
    have hss := isSemisimpleModule_biproduct (R := N ⊗[k] Nᵐᵒᵖ)
      (fun j =>
        ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a j] (𝟙_ (BimodCatB k N))).toModuleCat)
      (fun j => h (a j))
    have hs : IsSplitMono f := @isSplitMono_of_isSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) _ _ _ hss f hf
    exact (isEvenBimodule_iff_retract N X).2 ⟨ι, hι, a, ⟨⟨f, retraction f, IsSplitMono.id f⟩⟩⟩

variable {N}

/-- If every tensor power of `M` over `N` is a semisimple bimodule, then every even bimodule is
semisimple. -/
theorem IsEvenBimodule.isSemisimpleModule
    (h : ∀ a : ℕ, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))).toModuleCat)
    {X : BimodCatB k N} (hX : IsEvenBimodule N X) :
    IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) X.toModuleCat := by
  obtain ⟨ι, _, a, f, hf⟩ := (isEvenBimodule_iff_exists_mono N h X).1 hX
  have hss := isSemisimpleModule_biproduct (R := N ⊗[k] Nᵐᵒᵖ)
    (fun j =>
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a j] (𝟙_ (BimodCatB k N))).toModuleCat)
    (fun j => h (a j))
  exact @IsSemisimpleModule.of_injective (N ⊗[k] Nᵐᵒᵖ) _ _ _ _ X.toModuleCat _ _ hss
    (ModuleCat.Hom.hom f) ((ModuleCat.mono_iff_injective (X := X.toModuleCat) f).1 hf)

/-- If every tensor power of `M` over `N` is a semisimple bimodule, then a simple even bimodule
embeds in one of these tensor powers. -/
theorem IsEvenBimodule.exists_mono_iterate
    (h : ∀ a : ℕ, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))).toModuleCat)
    {X : BimodCatB k N} (hX : IsEvenBimodule N X)
    (hs : IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) X.toModuleCat) :
    ∃ (a : ℕ)
      (f : X ⟶ (fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))),
      Mono f := by
  obtain ⟨ι, _, a, f, hf⟩ := (isEvenBimodule_iff_exists_mono N h X).1 hX
  have hnt := IsSimpleModule.nontrivial (N ⊗[k] Nᵐᵒᵖ) X.toModuleCat
  have hinj := (ModuleCat.mono_iff_injective (X := X.toModuleCat) f).1 hf
  have hne : ∃ i, f ≫ biproduct.π _ i ≠ 0 := by
    by_contra hall
    have hf0 : f = 0 := biproduct.hom_ext _ _ (fun i => by
      rw [zero_comp]
      exact not_not.1 fun hi => hall ⟨i, hi⟩)
    obtain ⟨x, hx⟩ := exists_ne (0 : X.toModuleCat)
    exact hx (hinj (by rw [hf0]; rfl))
  obtain ⟨i, hi⟩ := hne
  refine ⟨a i, f ≫ biproduct.π _ i, ?_⟩
  generalize f ≫ biproduct.π _ i = g at hi
  refine (ModuleCat.mono_iff_injective (X := X.toModuleCat) g).2 ?_
  rcases LinearMap.injective_or_eq_zero
    (@ModuleCat.Hom.hom (N ⊗[k] Nᵐᵒᵖ) _ X.toModuleCat ((fun Y : BimodCatB k N =>
      inclusionBimodule N ⊗ Y)^[a i] (𝟙_ (BimodCatB k N))).toModuleCat g) with hk | hk
  · exact hk
  · exact absurd (ModuleCat.hom_ext hk) hi

end General

section Complex

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The tensor powers `M ⊗_N ⋯ ⊗_N M` are even bimodules. -/
theorem isEvenBimodule_powerBimod (j : ℕ) : IsEvenBimodule N (powerBimod N j) := by
  obtain ⟨e⟩ := powerBimod.nonempty_iterate_iso N j
  exact (isEvenBimodule_iterate N (j + 1)).of_iso e

/-- A sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` that is a semisimple bimodule, as it is for
a subfactor of finite index, is an even bimodule. -/
theorem isEvenBimodule_of_submodule {j : ℕ}
    (hss : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)) :
    IsEvenBimodule N (ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S : BimodCatB ℂ N) := by
  let Y : BimodCatB ℂ N := ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S
  let f : Y ⟶ powerBimod N j := ModuleCat.ofHom S.subtype
  have hf : Mono f := (ModuleCat.mono_iff_injective (X := Y.toModuleCat) f).2 S.injective_subtype
  exact IsEvenBimodule.of_mono f hss (isEvenBimodule_powerBimod N j)

variable {N}

/-- If the tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple bimodules over `N`, then every even
bimodule is semisimple. -/
theorem IsEvenBimodule.isSemisimpleModule_of_tensorPowerSucc
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    {X : BimodCatB ℂ N} (hX : IsEvenBimodule N X) :
    IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat :=
  hX.isSemisimpleModule (powerBimod.isSemisimpleModule_iterate N hss)

/-- If the tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple bimodules over `N`, then every simple
even bimodule is isomorphic to a simple sub-bimodule of one of them. -/
theorem IsEvenBimodule.exists_submodule_of_isSimpleModule
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    {X : BimodCatB ℂ N} (hX : IsEvenBimodule N X)
    (hs : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat) :
    ∃ (j : ℕ) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)),
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S ∧
        Nonempty (X.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S) := by
  obtain ⟨a, f, hf⟩ := hX.exists_mono_iterate (powerBimod.isSemisimpleModule_iterate N hss) hs
  obtain ⟨j, g, hg⟩ := powerBimod.exists_mono_iterate N a
  have hinj : Function.Injective (ModuleCat.Hom.hom (f ≫ g)) :=
    (ModuleCat.mono_iff_injective (f ≫ g)).1 (mono_comp' hf hg)
  let φ : X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N j := ModuleCat.Hom.hom (f ≫ g)
  have e : X.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] LinearMap.range φ :=
    LinearEquiv.ofInjective φ hinj
  exact ⟨j, LinearMap.range φ, IsSimpleModule.congr e.symm, ⟨e⟩⟩

end Complex

end Subfactor
