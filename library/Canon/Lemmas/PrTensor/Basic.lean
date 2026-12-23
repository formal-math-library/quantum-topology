/-
Lemmas on the tensor product of vector spaces: cocontinuity in each variable, duals of
finite-dimensional spaces, and two monoidal linear categories that fail to be presentable
or bilinear.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tensor categories in the presentable setting: supporting lemmas

## The tensor product of vector spaces

Over a field `k`, tensoring with a fixed vector space on either side preserves small
colimits; it preserves small limits only when the space is finite-dimensional. A vector
space has a right dual, equivalently a left dual, for the tensor product exactly when it is
finite-dimensional.

## Linear categories without infinite coproducts

In a linear category over a field, an infinite coproduct of copies of a nonzero object `X`
has an infinite-dimensional space of morphisms to `X`. Hence the category of
finite-dimensional vector spaces has neither all small coproducts nor all small filtered
colimits, and is not locally presentable.

## Cartesian monoidal structures

In a preadditive category with a cartesian monoidal structure, the product with a nonzero
object does not send zero morphisms to zero morphisms.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-! ### The tensor product of vector spaces -/

section VectTensor

variable (k : Type u) [Field k]

/-- Tensoring on the left with a vector space preserves small colimits: it is a left
adjoint. -/
theorem preservesColimits_tensorLeft_moduleCat (V : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{u, u} (tensorLeft V) :=
  inferInstance

/-- Tensoring on the right with a vector space preserves small colimits. -/
theorem preservesColimits_tensorRight_moduleCat (V : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{u, u} (tensorRight V) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

/-- A vector space `V` such that tensoring with `V` preserves small limits is
finite-dimensional: the family of all basis vectors, as an element of the product of copies
of `V`, comes from a tensor with a product of lines, hence lies in finitely many lines. -/
theorem finite_of_preservesLimits_tensorLeft (V : ModuleCat.{u} k)
    (h : PreservesLimitsOfSize.{u, u} (tensorLeft V)) : Module.Finite k V := by
  classical
  let b := Module.Free.chooseBasis k V
  let X : ModuleCat.{u} k := ModuleCat.of k k
  let f : Module.Free.ChooseBasisIndex k V → ModuleCat.{u} k := fun _ => X
  have hP := isLimitOfPreserves (tensorLeft V) (productIsProduct f)
  let s : Cone (Discrete.functor f ⋙ tensorLeft V) :=
    { pt := X
      π := Discrete.natTrans (fun i =>
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (V ⊗ X : ModuleCat.{u} k)
          (b i.as ⊗ₜ[k] (1 : k)))) }
  have hL : ∀ i, hP.lift s ≫ (V ◁ Pi.π f i) = s.π.app ⟨i⟩ := fun i => hP.fac s ⟨i⟩
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := k) (M := V)
    (N := (∏ᶜ f : ModuleCat.{u} k)) ((hP.lift s).hom (1 : k))
  have key : ∀ i, b i ∈ Submodule.span k ((S.image Prod.fst : Finset V) : Set V) := by
    intro i
    have h1 := congrArg (fun g => (ρ_ V).hom.hom (g.hom (1 : k))) (hL i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    have e1 : (ρ_ V).hom.hom ((s.π.app ⟨i⟩).hom (1 : k)) = b i := by
      change (ρ_ V).hom.hom ((1 : k) • (b i ⊗ₜ[k] (1 : k))) = b i
      rw [one_smul]
      exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply (b i) (1 : k)).trans (one_smul k _)
    have e2 : ∀ (p : V × (∏ᶜ f : ModuleCat.{u} k)),
        (ρ_ V).hom.hom ((V ◁ Pi.π f i).hom (p.1 ⊗ₜ[k] p.2)) = ((Pi.π f i).hom p.2 : k) • p.1 :=
      fun p => rfl
    rw [hS, e1] at h1
    simp only [map_sum, e2] at h1
    rw [← h1]
    exact Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))))
  have hle : (⊤ : Submodule k V) ≤ Submodule.span k ((S.image Prod.fst : Finset V) : Set V) := by
    rw [← b.span_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact key i)
  exact ⟨⟨S.image Prod.fst, top_unique hle⟩⟩

/-- A finite-dimensional vector space and its linear dual form an exact pairing, with the
coevaluation `1 ↦ ∑ bᵢ ⊗ bᵢ*` and the contraction as evaluation. -/
theorem nonempty_exactPairing_dual (V : ModuleCat.{u} k) [Module.Finite k V] :
    Nonempty (ExactPairing V (ModuleCat.of k (Module.Dual k V))) :=
  ⟨{ coevaluation' := ModuleCat.ofHom (coevaluation k V)
     evaluation' := ModuleCat.ofHom (contractLeft k V)
     coevaluation_evaluation' := by
       ext : 1
       apply contractLeft_assoc_coevaluation k V
     evaluation_coevaluation' := by
       ext : 1
       apply contractLeft_assoc_coevaluation' k V }⟩

/-- A finite-dimensional vector space has a right dual. -/
theorem nonempty_hasRightDual_of_finite (V : ModuleCat.{u} k) [Module.Finite k V] :
    Nonempty (HasRightDual V) := by
  obtain ⟨h⟩ := nonempty_exactPairing_dual k V
  exact ⟨{ rightDual := ModuleCat.of k (Module.Dual k V), exact := h }⟩

/-- A finite-dimensional vector space has a left dual. -/
theorem nonempty_hasLeftDual_of_finite (V : ModuleCat.{u} k) [Module.Finite k V] :
    Nonempty (HasLeftDual V) := by
  obtain ⟨h⟩ := nonempty_hasRightDual_of_finite k V
  exact ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩

/-- A vector space with a right dual is finite-dimensional: by the zig-zag identity every
vector is a combination of the finitely many first components of the coevaluation of `1`. -/
theorem finite_of_hasRightDual (V : ModuleCat.{u} k) [HasRightDual V] : Module.Finite k V := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := k) (M := V) (N := (Vᘁ : ModuleCat.{u} k))
    ((η_ V Vᘁ).hom (1 : k))
  have key : ∀ v : V, v ∈ Submodule.span k ((S.image Prod.fst : Finset V) : Set V) := by
    intro v
    have h := congrArg (fun f => (ρ_ V).hom.hom (f.hom ((1 : k) ⊗ₜ[k] v)))
      (ExactPairing.evaluation_coevaluation V Vᘁ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    have e1 : (η_ V Vᘁ ▷ V).hom ((1 : k) ⊗ₜ[k] v) = (η_ V Vᘁ).hom 1 ⊗ₜ[k] v := rfl
    have e2 : (λ_ V).hom.hom ((1 : k) ⊗ₜ[k] v) = v :=
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : k) v).trans (one_smul k v)
    have e3 : ∀ x, (ρ_ V).hom.hom ((ρ_ V).inv.hom x) = x := fun x => by simp
    have e4 : ∀ (p : V × (Vᘁ : ModuleCat.{u} k)),
        (ρ_ V).hom.hom ((V ◁ ε_ V Vᘁ).hom ((α_ V Vᘁ V).hom.hom ((p.1 ⊗ₜ[k] p.2) ⊗ₜ[k] v))) =
          (ε_ V Vᘁ).hom (p.2 ⊗ₜ[k] v) • p.1 := fun p => rfl
    rw [e1, hS, e2, e3] at h
    simp only [TensorProduct.sum_tmul, map_sum, e4] at h
    rw [← h]
    exact Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))))
  exact ⟨⟨S.image Prod.fst, top_unique (fun v _ => key v)⟩⟩

/-- A vector space with a left dual is finite-dimensional. -/
theorem finite_of_hasLeftDual (V : ModuleCat.{u} k) [HasLeftDual V] : Module.Finite k V := by
  have : HasRightDual V := BraidedCategory.hasRightDualOfHasLeftDual
  exact finite_of_hasRightDual k V

end VectTensor

/-! ### Linear categories without infinite coproducts -/

section NoCoproducts

variable (k : Type u) [Field k]

/-- In a linear category over a field, if the morphisms from a coproduct of copies of a
nonzero object `X` to `X` form a finite-dimensional space, then the family is finite: the
projections to the summands are linearly independent. -/
theorem finite_of_isColimit_cofan_const {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X : C} (hX : 𝟙 X ≠ 0) {ι : Type*} (c : Cofan (fun _ : ι => X)) (hc : IsColimit c)
    [Module.Finite k (c.pt ⟶ X)] : Finite ι := by
  classical
  let π : ι → (c.pt ⟶ X) := fun j => Cofan.IsColimit.desc hc (fun i => if i = j then 𝟙 X else 0)
  have hπ : ∀ i j, c.inj i ≫ π j = if i = j then 𝟙 X else 0 :=
    fun i j => Cofan.IsColimit.fac hc _ i
  have hli : LinearIndependent k π := by
    rw [linearIndependent_iff']
    intro s a hs i hi
    have h := congrArg (fun f => c.inj i ≫ f) hs
    simp only [Preadditive.comp_sum, Linear.comp_smul, hπ, comp_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq, hi, if_true] at h
    by_contra ha
    exact hX (by simpa [ha] using h)
  exact hli.finite

/-- The category of finite-dimensional vector spaces over a field does not have all small
coproducts: an infinite coproduct of copies of the ground field would map to the ground field
through an infinite-dimensional space of morphisms. -/
theorem not_hasCoproducts_fgModuleCat : ¬ HasCoproducts.{u} (FGModuleCat.{u} k) := by
  intro h
  let X : FGModuleCat.{u} k := 𝟙_ (FGModuleCat.{u} k)
  have hX : 𝟙 X ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.hom.hom (1 : k)) h0
    simp at this
  have : Finite (ULift.{u} ℕ) :=
    finite_of_isColimit_cofan_const k hX _ (coproductIsCoproduct (fun _ : ULift.{u} ℕ => X))
  exact not_finite (ULift.{u} ℕ)

/-- The category of finite-dimensional vector spaces over a field is not locally
presentable: it is not cocomplete. -/
theorem not_isLocallyPresentable_fgModuleCat :
    ¬ IsLocallyPresentable.{u} (FGModuleCat.{u} k) := by
  intro h
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (FGModuleCat.{u} k)
  have hcolim : HasColimitsOfSize.{u, u} (FGModuleCat.{u} k) := inferInstance
  exact not_hasCoproducts_fgModuleCat k inferInstance

/-- The category of finite-dimensional vector spaces over a field does not have all small
filtered colimits: together with its finite coproducts they would give all small
coproducts. -/
theorem not_hasFilteredColimits_fgModuleCat :
    ¬ HasFilteredColimitsOfSize.{u, u} (FGModuleCat.{u} k) := by
  intro h
  exact not_hasCoproducts_fgModuleCat k hasCoproducts_of_finite_and_filtered

end NoCoproducts

/-! ### Cartesian monoidal structures -/

section Cartesian

/-- In a preadditive category with a cartesian monoidal structure, if the product with `X`
sends the zero endomorphism of some object to zero, then `X` is a zero object. -/
theorem id_eq_zero_of_cartesian_whiskerLeft_zero {C : Type*} [Category C] [Preadditive C]
    [CartesianMonoidalCategory C] (X Y : C) (h : X ◁ (0 : Y ⟶ Y) = 0) : 𝟙 X = 0 := by
  have h1 : CartesianMonoidalCategory.fst X Y = 0 := by
    rw [← CartesianMonoidalCategory.whiskerLeft_fst X (0 : Y ⟶ Y), h, zero_comp]
  have h2 := CartesianMonoidalCategory.lift_fst (𝟙 X) (0 : X ⟶ Y)
  rw [h1, comp_zero] at h2
  exact h2.symm

end Cartesian

end PrTensorLemmas
