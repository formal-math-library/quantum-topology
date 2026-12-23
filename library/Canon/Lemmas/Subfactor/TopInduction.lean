import Canon.Lemmas.Semisimple.SchurClassModule
import Canon.Lemmas.Subfactor.BimoduleInvertible
import Canon.Lemmas.Subfactor.BimoduleTensorCons
import Canon.Lemmas.Subfactor.DualGraphInvertible
import Canon.Lemmas.Subfactor.EvenBimodule
import Canon.Lemmas.Subfactor.LeftInduction
import Canon.Lemmas.Subfactor.TopBimodule
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Induction of the even bimodules of a subalgebra to bimodules over the algebra

For a subalgebra `N` of a complex algebra `M`, tensoring with `M` on the left sends an
`N`-`N` bimodule `X` to the `M`-`N` bimodule `M ⊗_N X`, and tensoring with `M` on the right
sends an `M`-`N` bimodule `W` to `W ⊗_N M`. The direct summands of the bimodules induced from
the even bimodules of `N` form a class of `M`-`N` bimodules that both operations preserve. When
the tensor powers of `M` over `N` are semisimple `M`-`N` bimodules whose simple sub-bimodules
have scalar endomorphisms, this class is a Schur class, and its members with one-dimensional
endomorphisms are, up to isomorphism, the simple `M`-`N` sub-bimodules of the tensor powers.

## Main definitions

* `Subfactor.inductionTop N`: the functor `X ↦ M ⊗_N X`.
* `Subfactor.tensorInclusionTop N`: the functor `W ↦ W ⊗_N M`.
* `Subfactor.IsInducedBimodule N`: the direct summands of the bimodules induced from the even
  bimodules.

## Main statements

* `Subfactor.tensorInclusionTopInductionIso`: `(M ⊗_N X) ⊗_N M ≅ M ⊗_N (X ⊗_N M)`.
* `Subfactor.finrank_inductionTop_hom`: the morphisms `M ⊗_N X ⟶ M ⊗_N Z` of `M`-`N`
  bimodules correspond to the morphisms `X ⟶ M ⊗_N Z` of `N`-`N` bimodules.
* `Subfactor.isSchurClass_isInducedBimodule`: the induced bimodules form a Schur class.
* `Subfactor.SubBimodule.isInducedBimodule`,
  `Subfactor.IsInducedBimodule.exists_subBimodule_iso`: the simple `M`-`N` sub-bimodules of the
  tensor powers are the induced bimodules with one-dimensional endomorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- Induction from bimodules over `N` to bimodules over `M` and `N`: the functor
`X ↦ M ⊗_N X`. -/
noncomputable def inductionTop :
    BimodCatB ℂ ↥N ⥤ ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) where
  obj X := bimodTensor (topLeftBimod N) X.toModuleCat
  map f := bimodTensor.map (𝟙 (topLeftBimod N)) f
  map_id X := bimodTensor.map_id (topLeftBimod N) X.toModuleCat
  map_comp f g := by
    have h := bimodTensor.map_comp (𝟙 (topLeftBimod N)) f (𝟙 (topLeftBimod N)) g
    rw [Category.comp_id] at h
    exact h.symm

/-- Tensoring a bimodule over `M` and `N` with the bimodule `M` over `N` on the right: the
functor `W ↦ W ⊗_N M`. -/
noncomputable def tensorInclusionTop :
    ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) ⥤
      ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) where
  obj W := bimodTensor W (inclusionBimodule N).toModuleCat
  map f := bimodTensor.map f (𝟙 (inclusionBimodule N).toModuleCat)
  map_id W := bimodTensor.map_id W (inclusionBimodule N).toModuleCat
  map_comp f g := by
    have h := bimodTensor.map_comp f (𝟙 (inclusionBimodule N).toModuleCat) g
      (𝟙 (inclusionBimodule N).toModuleCat)
    rw [Category.comp_id] at h
    exact h.symm

/-- The functor `inductionTop N` is additive. -/
instance inductionTop_additive : (inductionTop N).Additive where
  map_add {_ _ f g} := bimodTensor.map_add_right (𝟙 (topLeftBimod N)) f g

/-- The functor `tensorInclusionTop N` is additive. -/
instance tensorInclusionTop_additive : (tensorInclusionTop N).Additive where
  map_add {_ _ f g} := bimodTensor.map_add_left f g (𝟙 (inclusionBimodule N).toModuleCat)

/-- Induction preserves binary direct sums. -/
theorem nonempty_inductionTop_biprod_iso (X X' : BimodCatB ℂ ↥N) :
    Nonempty ((inductionTop N).obj (X ⊞ X') ≅ (inductionTop N).obj X ⊞ (inductionTop N).obj X') :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (inductionTop N)
  ⟨(inductionTop N).mapBiprod X X'⟩

/-- Tensoring with `M` on the right preserves binary direct sums. -/
theorem nonempty_tensorInclusionTop_biprod_iso
    (W W' : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)) :
    Nonempty ((tensorInclusionTop N).obj (W ⊞ W') ≅
      (tensorInclusionTop N).obj W ⊞ (tensorInclusionTop N).obj W') :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorInclusionTop N)
  ⟨(tensorInclusionTop N).mapBiprod W W'⟩

/-- Tensoring with `M` on the right after induction is induction after tensoring with `M` on
the right: `(M ⊗_N X) ⊗_N M ≅ M ⊗_N (X ⊗_N M)`. -/
noncomputable def tensorInclusionTopInductionIso (X : BimodCatB ℂ ↥N) :
    (tensorInclusionTop N).obj ((inductionTop N).obj X) ≅
      (inductionTop N).obj (X ⊗ inclusionBimodule N) :=
  bimodTensor.assocIso (topLeftBimod N) X.toModuleCat (inclusionBimodule N).toModuleCat

/-- The induced unit bimodule is the tensor power with one factor: `M ⊗_N N ≅ M`. -/
noncomputable def inductionTopUnitIso :
    (inductionTop N).obj (𝟙_ (BimodCatB ℂ ↥N)) ≅ TensorPowerSucc.bimod N ⊤ N 0 :=
  bimodTensor.rightUnitorIso (topLeftBimod N) ≪≫ topLeftBimodIso N

/-- Induction sends the iterated tensor product of `a` copies of the bimodule `M` over `N` to
the tensor power with `a + 1` factors, as a bimodule over `M` and `N`. -/
theorem nonempty_inductionTop_iterate_iso (a : ℕ) :
    Nonempty ((inductionTop N).obj
        ((fun Y : BimodCatB ℂ ↥N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB ℂ ↥N))) ≅
      TensorPowerSucc.bimod N ⊤ N a) := by
  cases a with
  | zero => exact ⟨inductionTopUnitIso N⟩
  | succ a =>
    obtain ⟨e⟩ := powerBimod.nonempty_iterate_iso N a
    exact ⟨(inductionTop N).mapIso e ≪≫ TensorPowerSucc.topConsIso N N a⟩

/-- The bimodules over `M` and `N` that are direct summands of the bimodules `M ⊗_N X` induced
from the even bimodules `X` of `N`. -/
def IsInducedBimodule : ObjectProperty (ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)) :=
  fun W => ∃ X : BimodCatB ℂ ↥N, IsEvenBimodule N X ∧
    Nonempty (Retract W ((inductionTop N).obj X))

variable {N}

/-- The bimodule induced from an even bimodule is an induced bimodule. -/
theorem IsEvenBimodule.isInducedBimodule {X : BimodCatB ℂ ↥N} (hX : IsEvenBimodule N X) :
    IsInducedBimodule N ((inductionTop N).obj X) :=
  ⟨X, hX, ⟨Retract.refl _⟩⟩

namespace IsInducedBimodule

variable {W W' : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)}

/-- A direct summand of an induced bimodule is an induced bimodule. -/
theorem of_retract (r : Retract W W') (h : IsInducedBimodule N W') : IsInducedBimodule N W := by
  obtain ⟨X, hX, ⟨r'⟩⟩ := h
  exact ⟨X, hX, ⟨r.trans r'⟩⟩

/-- The tensor product over `N` of an induced bimodule with `M` is an induced bimodule. -/
theorem tensorInclusionTop (h : IsInducedBimodule N W) :
    IsInducedBimodule N ((tensorInclusionTop N).obj W) := by
  obtain ⟨X, hX, ⟨r⟩⟩ := h
  exact ⟨X ⊗ inclusionBimodule N, hX.tensor (isEvenBimodule_inclusionBimodule N),
    ⟨(r.map (Subfactor.tensorInclusionTop N)).trans
      (Retract.ofIso (tensorInclusionTopInductionIso N X))⟩⟩

/-- The direct sum of two induced bimodules is an induced bimodule. -/
theorem biprod (h : IsInducedBimodule N W) (h' : IsInducedBimodule N W') :
    IsInducedBimodule N (W ⊞ W') := by
  obtain ⟨X, hX, ⟨r⟩⟩ := h
  obtain ⟨X', hX', ⟨r'⟩⟩ := h'
  obtain ⟨e⟩ := nonempty_inductionTop_biprod_iso N X X'
  refine ⟨X ⊞ X', (IsEvenBimodule N).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X X')
    hX hX', ⟨Retract.trans ⟨biprod.map r.i r'.i, biprod.map r.r r'.r, ?_⟩
      (Retract.ofIso e.symm)⟩⟩
  apply biprod.hom_ext <;> simp

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- An induced bimodule is a direct summand of a finite direct sum of tensor powers of `M`
over `N`. -/
theorem exists_retract_biproduct (h : IsInducedBimodule N W) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ),
      Nonempty (Retract W (⨁ fun i => TensorPowerSucc.bimod N ⊤ N (a i))) := by
  obtain ⟨X, hX, ⟨r⟩⟩ := h
  obtain ⟨ι, hι, a, ⟨s⟩⟩ := (isEvenBimodule_iff_retract N X).1 hX
  exact ⟨ι, hι, a, ⟨r.trans ((s.map (inductionTop N)).trans (Retract.ofIso
    ((inductionTop N).mapBiproduct _ ≪≫
      biproduct.mapIso fun i => (nonempty_inductionTop_iterate_iso N (a i)).some)))⟩⟩

end IsInducedBimodule

/-- Each tensor power of `M` over `N` is a Schur module over the enveloping algebra of `P` and
`Q` when the tensor powers are semisimple in the strong form. -/
theorem TensorPowerSucc.IsSchurSemisimple.isSchurModule {P Q : Subalgebra ℂ M}
    (h : TensorPowerSucc.IsSchurSemisimple N P Q) (k : ℕ) :
    Canon.IsSchurModule ℂ (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k) :=
  ⟨(h k).1, (h k).2.1, fun S hS f => by
    obtain ⟨z, hz⟩ := (h k).2.2 S hS f
    exact ⟨z, fun x => by rw [hz, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]⟩⟩

namespace IsInducedBimodule

variable {W : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)}

/-- An induced bimodule is a Schur module when the tensor powers of `M` over `N` are semisimple
bimodules over `M` and `N` in the strong form. -/
theorem isSchurModule (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (h : IsInducedBimodule N W) :
    Canon.IsSchurModule ℂ (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) W := by
  obtain ⟨ι, _, a, ⟨r⟩⟩ := h.exists_retract_biproduct
  have h1 : Canon.IsSchurModule ℂ (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (Π i, TensorPowerSucc.bimod N ⊤ N (a i)) :=
    Canon.IsSchurModule.pi fun i => hTN.isSchurModule (a i)
  have h2 := h1.congr
    (ModuleCat.biproductIsoPi fun i => TensorPowerSucc.bimod N ⊤ N (a i)).toLinearEquiv
  exact h2.of_injective r.i.hom ((ModuleCat.mono_iff_injective r.i).1 inferInstance)

end IsInducedBimodule

/-- The induced bimodules form a Schur class when the tensor powers of `M` over `N` are
semisimple bimodules over `M` and `N` in the strong form. -/
theorem isSchurClass_isInducedBimodule (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N) :
    (IsInducedBimodule N).IsSchurClass ℂ :=
  ModuleCat.isSchurClass_of_isSchurModule _ (fun h h' => h.biprod h') (fun r h => h.of_retract r)
    (fun h => h.isSchurModule hTN)

variable (N)

/-- Restricting the left action of the induced bimodule `M ⊗_N Z` from `M` to `N` gives the
tensor product over `N` of the bimodule `M` with `Z`. -/
noncomputable def restrictInductionTopIso (Z : BimodCatB ℂ ↥N) :
    (restrictBimod (topInclusion N) (AlgHom.id ℂ ↥N)).obj ((inductionTop N).obj Z) ≅
      (inclusionBimodule N ⊗ Z).toModuleCat :=
  (bimodTensor.restrictLeftIso (topInclusion N) ((inductionTop N).obj Z)).symm ≪≫
    (bimodTensor.assocIso (topRightBimod N) (topLeftBimod N) Z.toModuleCat).symm ≪≫
      bimodTensor.mapIso (topRightTensorTopLeftIso N) (Iso.refl Z.toModuleCat)

/-- **Morphisms between induced bimodules.** The morphisms `M ⊗_N X ⟶ M ⊗_N Z` of bimodules
over `M` and `N` correspond to the morphisms `X ⟶ M ⊗_N Z` of bimodules over `N`. -/
theorem finrank_inductionTop_hom (X Z : BimodCatB ℂ ↥N) :
    Module.finrank ℂ ((inductionTop N).obj X ⟶ (inductionTop N).obj Z) =
      Module.finrank ℂ (X ⟶ inclusionBimodule N ⊗ Z) :=
  ((bimodTensor.induceLeftEquiv (topInclusion N) X.toModuleCat ((inductionTop N).obj Z)).trans
    (Linear.homCongr ℂ (Iso.refl X.toModuleCat) (restrictInductionTopIso N Z))).finrank_eq

variable {N}

/-- A sub-bimodule over `M` and `N` of a tensor power is an induced bimodule, when the tensor
powers are semisimple bimodules over `M` and `N`. -/
theorem SubBimodule.isInducedBimodule (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (A : SubBimodule N ⊤ N) : IsInducedBimodule N A.obj := by
  obtain ⟨ι, r, hιr⟩ := A.exists_retract (hTN A.1.natPred).1
  obtain ⟨e⟩ := nonempty_inductionTop_iterate_iso N A.1.natPred
  exact ⟨_, isEvenBimodule_iterate N A.1.natPred,
    ⟨Retract.trans ⟨ι, r, hιr⟩ (Retract.ofIso e.symm)⟩⟩

/-- An induced bimodule whose endomorphisms form a space of dimension one is isomorphic to a
simple sub-bimodule over `M` and `N` of a tensor power. -/
theorem IsInducedBimodule.exists_subBimodule_iso
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    {W : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)} (h : IsInducedBimodule N W)
    (h1 : Module.finrank ℂ (W ⟶ W) = 1) :
    ∃ A : SubBimodule N ⊤ N, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 ∧
      Nonempty (W ≅ A.obj) := by
  have hss := (h.isSchurModule hTN).1
  have hs : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) W := by
    refine Canon.isSimpleModule_of_finrank_end_eq_one (K := ℂ) ?_
    rw [← (ModuleCat.homLinearEquiv (S := ℂ) (M := W) (N := W)).finrank_eq]
    exact h1
  obtain ⟨ι, _, a, ⟨r⟩⟩ := h.exists_retract_biproduct
  have hnt := IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) W
  have hne : ∃ i, r.i ≫ biproduct.π _ i ≠ 0 := by
    by_contra hall
    have hf0 : r.i = 0 := biproduct.hom_ext _ _ fun i => by
      rw [zero_comp]
      exact not_not.1 fun hi => hall ⟨i, hi⟩
    have h0 : 𝟙 W = 0 := by rw [← r.retract, hf0, zero_comp]
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    exact hx (congrArg (fun f : W ⟶ W => f.hom x) h0)
  obtain ⟨i, hi⟩ := hne
  have hinj : Function.Injective (r.i ≫ biproduct.π _ i).hom := by
    rcases LinearMap.injective_or_eq_zero (r.i ≫ biproduct.π _ i).hom with h | h
    · exact h
    · exact absurd (ModuleCat.hom_ext h) hi
  have e := LinearEquiv.ofInjective (r.i ≫ biproduct.π _ i).hom hinj
  exact ⟨⟨(a i).succPNat, LinearMap.range (r.i ≫ biproduct.π _ i).hom⟩,
    IsSimpleModule.congr e.symm, ⟨e.toModuleIso⟩⟩

end Subfactor
