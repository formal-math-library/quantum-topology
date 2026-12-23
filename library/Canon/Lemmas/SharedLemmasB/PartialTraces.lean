import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.Lemmas.ModifiedTrace.VecValues
import Canon.Lemmas.YangBaxter.PartialTrace
import Canon.ModifiedTrace

/-!
# The partial traces agree

Three forms of the partial trace of an endomorphism of a tensor product over its second factor
are compared: `ModifiedTrace.rightPartialTrace θ` in a braided category with an automorphism `θ`
of the identity functor, `DoubleDualIso.partialTracePlus ψ` in a category with duals and
isomorphisms `ψ` of the objects with their double duals, and the contraction of matrices
`YangBaxter.partialTraceRight`.

## Main statements

* `SharedLemmasB.partialTracePlus_eq_rightPartialTrace`: the first two agree when `ψ` turns the
  evaluation of a dual into the twisted evaluation of `θ`.
* `SharedLemmasB.rightPartialTrace_hom_eq_partialTraceRight`: in finite-dimensional vector spaces
  the first is the contraction of matrices.
* `SharedLemmasB.exists_partialTracePlus_eq_smul`: there the second is a multiple of it by one
  nonzero scalar, the one by which `ψ` differs from the canonical isomorphisms.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SharedLemmasB

section Categories

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- **Partial traces of a category.** If the isomorphism `ψ_Y` of `Y` with its double dual turns
the evaluation of the dual into the twisted evaluation of `θ`, then the partial trace for `ψ` over
`Y` is the right partial trace for `θ` with respect to `Y`. -/
theorem partialTracePlus_eq_rightPartialTrace (θ : 𝟭 C ≅ 𝟭 C)
    (ψ : MonoidalCategory.DoubleDualIso C) {X Y : C}
    (h : (ψ.iso Y).hom ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ = ModifiedTrace.twistedEvaluation θ Y)
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    ψ.partialTracePlus f = ModifiedTrace.rightPartialTrace θ Y f := by
  rw [MonoidalCategory.DoubleDualIso.partialTracePlus, ModifiedTrace.rightPartialTrace, ← h]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

end Categories

section VectorSpaces

variable (K : Type u) [Field K]

/-- **Partial traces of vector spaces.** In finite-dimensional vector spaces with the identity as
twist, the right partial trace over the second factor is the contraction of matrices. -/
theorem rightPartialTrace_hom_eq_partialTraceRight {V W : FGModuleCat K} (f : V ⊗ W ⟶ V ⊗ W) :
    (ModifiedTrace.rightPartialTrace (Iso.refl (𝟭 (FGModuleCat K))) W f).hom.hom =
      YangBaxter.partialTraceRight K V W f.hom.hom := by
  have key : ∀ X : Module.End K (TensorProduct K V W),
      (ModifiedTrace.rightPartialTrace (Iso.refl (𝟭 (FGModuleCat K))) W
        (FGModuleCat.ofHom X : V ⊗ W ⟶ V ⊗ W)).hom.hom =
      YangBaxter.partialTraceRight K V W X := by
    intro X
    induction X using YangBaxter.end_tensor_induction with
    | hmap a b =>
      rw [YangBaxter.partialTraceRight_map]
      exact congrArg (fun h : V ⟶ V => h.hom.hom)
        (ModifiedTrace.fgModuleCat_rightPartialTrace_tensorHom K (FGModuleCat.ofHom a)
          (FGModuleCat.ofHom b))
    | hadd X Y hX hY =>
      have h : ModifiedTrace.rightPartialTrace (Iso.refl (𝟭 (FGModuleCat K))) W
          ((FGModuleCat.ofHom X : V ⊗ W ⟶ V ⊗ W) + (FGModuleCat.ofHom Y : V ⊗ W ⟶ V ⊗ W)) =
          ModifiedTrace.rightPartialTrace (Iso.refl _) W (FGModuleCat.ofHom X : V ⊗ W ⟶ V ⊗ W) +
          ModifiedTrace.rightPartialTrace (Iso.refl _) W
            (FGModuleCat.ofHom Y : V ⊗ W ⟶ V ⊗ W) := by
        simp only [ModifiedTrace.rightPartialTrace, MonoidalPreadditive.add_whiskerRight,
          Preadditive.add_comp, Preadditive.comp_add]
      rw [map_add, ← hX, ← hY]
      exact congrArg (fun h : V ⟶ V => h.hom.hom) h
  exact key f.hom.hom

/-- The evaluation of the dual, turned by the canonical isomorphism of a finite-dimensional vector
space with its double dual, sends `v ⊗ φ` to `φ v`, as the twisted evaluation does. -/
theorem doubleDualIso_whiskerRight_comp_evaluation (V : FGModuleCat K) :
    (TensorCat.fgModuleCatDoubleDualIso K V).hom ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ =
      ModifiedTrace.twistedEvaluation (Iso.refl (𝟭 (FGModuleCat K))) V := by
  have h : ModifiedTrace.twistedEvaluation (Iso.refl (𝟭 (FGModuleCat K))) V =
      (β_ V Vᘁ).hom ≫ ε_ V Vᘁ := by
    simp [ModifiedTrace.twistedEvaluation]
  rw [h]
  apply FGModuleCat.hom_ext
  exact TensorProduct.ext' fun v φ => rfl

/-- **Partial traces for a choice of isomorphisms with the double duals.** In finite-dimensional
vector spaces the partial traces for `ψ` are a multiple of the contraction of matrices, by one
nonzero scalar; for the canonical isomorphisms it is `1`. -/
theorem exists_partialTracePlus_eq_smul (ψ : MonoidalCategory.DoubleDualIso (FGModuleCat K)) :
    ∃ c : K, c ≠ 0 ∧ (∀ V, (ψ.iso V).hom = c • (TensorCat.fgModuleCatDoubleDualIso K V).hom) ∧
      ∀ {V W : FGModuleCat K} (f : V ⊗ W ⟶ V ⊗ W), (ψ.partialTracePlus f).hom.hom =
        c • YangBaxter.partialTraceRight K V W f.hom.hom := by
  obtain ⟨c, h⟩ : ∃ c : K, ∀ V,
      (ψ.iso V).hom = c • (TensorCat.fgModuleCatDoubleDualIso K V).hom :=
    ⟨_, TensorCat.fgModuleCat_natural_doubleDualIso_eq_smul K ψ.iso ψ.naturality⟩
  refine ⟨c, fun hc => ?_, h, fun {V W} f => ?_⟩
  · have h0 : (ψ.iso (𝟙_ (FGModuleCat K))).hom = 0 := by
      rw [h, hc]
      exact zero_smul K _
    have h1 := (ψ.iso (𝟙_ (FGModuleCat K))).hom_inv_id
    rw [h0, Limits.zero_comp] at h1
    have h2 := congrArg (fun g : 𝟙_ (FGModuleCat K) ⟶ 𝟙_ (FGModuleCat K) => g.hom.hom (1 : K)) h1
    exact one_ne_zero (α := K) h2.symm
  · rw [← rightPartialTrace_hom_eq_partialTraceRight]
    let ψ₀ : MonoidalCategory.DoubleDualIso (FGModuleCat K) :=
      ⟨TensorCat.fgModuleCatDoubleDualIso K, TensorCat.fgModuleCatDoubleDualIso_naturality K⟩
    rw [← partialTracePlus_eq_rightPartialTrace (Iso.refl (𝟭 (FGModuleCat K))) ψ₀
      (doubleDualIso_whiskerRight_comp_evaluation K W) f]
    have e : ψ.partialTracePlus f = c • ψ₀.partialTracePlus f := by
      rw [MonoidalCategory.DoubleDualIso.partialTracePlus, h]
      simp only [MonoidalCategory.DoubleDualIso.partialTracePlus, ψ₀,
        MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
        Linear.smul_comp]
    exact congrArg (fun h : V ⟶ V => h.hom.hom) e

end VectorSpaces

end SharedLemmasB
