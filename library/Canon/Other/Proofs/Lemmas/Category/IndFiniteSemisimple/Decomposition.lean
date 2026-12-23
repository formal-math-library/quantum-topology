import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Decomposition of compact objects into simple objects

In the ind-completion of a finite semisimple category the identity of a compact object is a finite
sum of composites through simple objects, whose endomorphisms are scalars when the field is
algebraically closed. In that of a fusion category, products of nonzero objects are nonzero.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

namespace Canon

universe w v u

namespace IsIndFiniteSemisimple

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M]

include k in
/-- The identity of a compact object is a finite sum of composites through simple objects. -/
theorem exists_simple_decomposition (X : M) [hX : IsFinitelyPresentable.{v} X] :
    ∃ (ι : Type v) (_ : Fintype ι) (S : ι → M) (_ : ∀ i, Simple (S i))
      (p : ∀ i, X ⟶ S i) (q : ∀ i, S i ⟶ X), ∑ i, p i ≫ q i = 𝟙 X := by
  classical
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := (isFinitelyPresentable_iff_exists_cofan k X).1 hX
  let := Fintype.ofFinite ι
  refine ⟨ι, inferInstance, f, hf, fun i ↦ a.inv ≫ cofanProj hc i, fun i ↦ c.inj i ≫ a.hom, ?_⟩
  have h : ∑ i, cofanProj hc i ≫ c.inj i = 𝟙 c.pt := Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [inj_cofanProj_ne_assoc hc hj.symm, zero_comp]
    · simp
  calc ∑ i, (a.inv ≫ cofanProj hc i) ≫ c.inj i ≫ a.hom
      = a.inv ≫ (∑ i, cofanProj hc i ≫ c.inj i) ≫ a.hom := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 X := by simp [h]

/-- Over an algebraically closed field the endomorphisms of a simple object are scalars. -/
theorem exists_smul_eq [IsAlgClosed k] (S : M) [Simple S] (f : S ⟶ S) :
    ∃ c : k, c • 𝟙 S = f :=
  have := finiteDimensional_hom (k := k) S S ‹_› ‹_›
  endomorphism_simple_eq_smul_id k f

end IsIndFiniteSemisimple

/-- In the ind-completion of a fusion category the product of nonzero objects, the first compact,
is nonzero. -/
theorem IsIndFusionCategory.not_isZero_tensor (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsIndFusionCategory k C] {X Y : C} [IsFinitelyPresentable.{v} X] (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := fun h ↦ hY <| by
  obtain ⟨-, ⟨_⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) X ‹_›
  have := IsIndFusionCategory.simple_unit (k := k) (C := C)
  have hε : ε_ X (Xᘁ : C) ≠ 0 := fun e ↦ hX ((IsZero.iff_id_eq_zero X).2 (by
    apply (cancel_epi (λ_ X).hom).1
    apply (cancel_mono (ρ_ X).inv).1
    rw [Category.comp_id, ← evaluation_coevaluation (X := X) (Y := (Xᘁ : C)), e]
    simp))
  have := epi_of_nonzero_to_simple hε
  have := IsIndFiniteSemisimple.projective k (𝟙_ C)
  let s := Projective.factorThru (𝟙 (𝟙_ C)) (ε_ X (Xᘁ : C))
  have hs : s ≫ ε_ X (Xᘁ : C) = 𝟙 _ := Projective.factorThru_comp _ _
  refine (IsZero.iff_id_eq_zero Y).2 ?_
  rw [← cancel_epi (λ_ Y).hom, ← cancel_mono (λ_ Y).inv, Category.comp_id, Iso.hom_inv_id,
    comp_zero, zero_comp, ← id_whiskerRight, ← hs, comp_whiskerRight,
    ← Category.id_comp (ε_ X (Xᘁ : C) ▷ Y),
    show 𝟙 ((Xᘁ ⊗ X) ⊗ Y) = (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ 𝟙 (X ⊗ Y) ≫ (α_ _ _ _).inv by simp,
    (IsZero.iff_id_eq_zero _).1 h]
  simp

end Canon
