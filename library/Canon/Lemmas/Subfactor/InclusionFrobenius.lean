import Canon.Lemmas.Subfactor.TensorPowerSnocIso

/-!
# Restriction and Frobenius reciprocity for the inclusion of a subalgebra

For a subalgebra `N` of a complex algebra `M`, tensoring over `M` with the bimodule `M` over `M`
and `N` (`Subfactor.topLeftBimod N`) restricts a right action of `M` to `N`, and tensoring over
`N` with the bimodule `M` over `N` and `M` (`Subfactor.topRightBimod N`) induces a right action
of `N` to `M`. This file states Frobenius reciprocity for these two operations in terms of a map
`E : M → N` of bimodules over `N` and a finite dual basis of `M` over `N`, as they exist for a
subfactor of finite index, for bimodules with any algebra on the left.

## Main definitions and statements

* `Subfactor.restrictRightEquiv S`, `Subfactor.restrictRightHomEquiv R T`: the restriction of a
  sub-bimodule of a tensor power, as a sub-bimodule and as an object of the category of
  bimodules.
* `Subfactor.nonempty_coinduceEquiv`, `Subfactor.nonempty_frobeniusEquiv`: Frobenius
  reciprocity for the inclusion of `N` in `M`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

open TensorPowerSucc

variable {N}

section Restrict

variable {P : Subalgebra ℂ M} {l l' : ℕ+}
  (S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N l))

/-- The additive identification of the restriction of a sub-bimodule over `P` and `M` to `P`
and `N` with its restriction as an object of the category of bimodules. -/
noncomputable def restrictRightAddEquiv :
    ↥(restrictRight N P S) ≃+
      ((restrictBimod (AlgHom.id ℂ ↥P) (topInclusion N)).obj
        (ModuleCat.of (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S) : Type u) where
  toFun s := restrictBimod.equiv (AlgHom.id ℂ ↥P) (topInclusion N)
    (ModuleCat.of (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S) (⟨s.1, s.2⟩ : ↥S)
  invFun s :=
    ⟨(((restrictBimod.equiv (AlgHom.id ℂ ↥P) (topInclusion N)
      (ModuleCat.of (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S)).symm s : ↥S) : TensorPower N l),
      ((restrictBimod.equiv (AlgHom.id ℂ ↥P) (topInclusion N)
        (ModuleCat.of (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S)).symm s : ↥S).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The restriction of a sub-bimodule over `P` and `M` to `P` and `N`, as a sub-bimodule, is its
restriction as an object of the category of bimodules. -/
noncomputable def restrictRightEquiv :
    ↥(restrictRight N P S) ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ((restrictBimod (AlgHom.id ℂ ↥P) (topInclusion N)).obj
        (ModuleCat.of (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S) : Type u) :=
  (bimodTensor.isoOfPure (X := ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥(restrictRight N P S))
    (Z := (restrictBimod (AlgHom.id ℂ ↥P) (topInclusion N)).obj
      (ModuleCat.of (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S))
    (restrictRightAddEquiv S) (fun _ _ _ => rfl)).toLinearEquiv

end Restrict

/-- Maps of bimodules out of the restriction of a sub-bimodule `R` over `P` and `M` into a
sub-bimodule `T` over `P` and `N`: the maps of modules over the enveloping algebra are the
morphisms in the category of bimodules. -/
noncomputable def restrictRightHomEquiv {P : Subalgebra ℂ M} (R : SubBimodule N P ⊤)
    (T : SubBimodule N P N) :
    (↥(restrictRight N P R.2) →ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) ≃ₗ[ℂ]
      ((restrictBimod (AlgHom.id ℂ ↥P) (topInclusion N)).obj R.obj ⟶ T.obj) where
  toFun f := ConcreteCategory.ofHom (C := ModuleCat (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ))
    (X := (restrictBimod (AlgHom.id ℂ ↥P) (topInclusion N)).obj R.obj) (Y := T.obj)
    (f ∘ₗ (restrictRightEquiv R.2).symm.toLinearMap)
  invFun g := g.hom ∘ₗ (restrictRightEquiv R.2).toLinearMap
  left_inv f := LinearMap.ext fun x =>
    congrArg f ((restrictRightEquiv R.2).symm_apply_apply x)
  right_inv g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg g.hom ((restrictRightEquiv R.2).apply_symm_apply x))
  map_add' f g := rfl
  map_smul' c f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (algebraMap_smul (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) c (f ((restrictRightEquiv R.2).symm x))).symm

section Frobenius

variable {P : Subalgebra ℂ M} {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

/-- A map `E : M → M` with values in `N`, as a map from the subalgebra `⊤` to `N`. -/
noncomputable def expectTop : ↥(⊤ : Subalgebra ℂ M) →ₗ[ℂ] ↥N :=
  (E ∘ₗ (⊤ : Subalgebra ℂ M).val.toLinearMap).codRestrict (Subalgebra.toSubmodule N)
    fun _ => hEN _

include hEN hEl hEr hb hbs in
/-- **Frobenius reciprocity for the inclusion of `N` in `M`**, for bimodules with any algebra
`P` on the left. Let `E : M → N` be a map of bimodules over `N` and `b`, `bs` a dual basis of `M`
over `N`. For a bimodule `W₁` over `P` and `M` and a bimodule `W₂` over `P` and `N`, the maps of
bimodules over `P` and `N` from the restriction of `W₁` to `W₂` correspond to the maps of
bimodules over `P` and `M` from `W₁` to `W₂ ⊗_N M`. -/
theorem nonempty_coinduceEquiv (W₁ : ModuleCat.{u} (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ))
    (W₂ : ModuleCat.{u} (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)) :
    Nonempty (((restrictBimod (AlgHom.id ℂ ↥P) (topInclusion N)).obj W₁ ⟶ W₂) ≃ₗ[ℂ]
      (W₁ ⟶ bimodTensor W₂ (topRightBimod N))) :=
  ⟨bimodTensor.coinduceEquiv (topInclusion N) (expectTop hEN) (fun i => toTop (b i))
    (fun i => toTop (bs i)) W₁ W₂
    (fun c x => Subtype.ext (hEl c c.2 x))
    (fun x c => Subtype.ext (hEr c c.2 x))
    (fun x => Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hb x))
    (fun x => Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hbs x))⟩

include hEN hEl hEr hb hbs in
/-- **Frobenius reciprocity for the inclusion of `N` in `M`**, second form: the maps of
bimodules over `P` and `N` from `W₁ ⊗_M M` to `W₂` correspond to the maps of bimodules over `P`
and `M` from `W₁` to `W₂ ⊗_N M`. -/
theorem nonempty_frobeniusEquiv (W₁ : ModuleCat.{u} (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ))
    (W₂ : ModuleCat.{u} (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)) :
    Nonempty ((bimodTensor W₁ (topLeftBimod N) ⟶ W₂) ≃ₗ[ℂ]
      (W₁ ⟶ bimodTensor W₂ (topRightBimod N))) := by
  obtain ⟨e⟩ := nonempty_coinduceEquiv hEN hEl hEr b bs hb hbs W₁ W₂
  exact ⟨(Linear.homCongr ℂ (bimodTensor.restrictRightIso W₁ (topInclusion N)) (Iso.refl W₂)).trans
    e⟩

end Frobenius

end Subfactor
