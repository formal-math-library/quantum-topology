import Canon.Lemmas.RepS3.Classification
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Algebra.Category.ModuleCat.Biproducts

universe v u

namespace CategoryTheory.RepS3

open MonoidalCategory Module Limits

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C]

/-- The components `Fin.cons A S k ⟶ A ⊞ ⨁ S`. -/
noncomputable def consDesc {m : ℕ} (A : C) (S : Fin m → C) :
    ∀ k : Fin (m + 1), (Fin.cons A S : Fin (m + 1) → C) k ⟶ A ⊞ ⨁ S :=
  Fin.cases (motive := fun k => (Fin.cons A S : Fin (m + 1) → C) k ⟶ A ⊞ ⨁ S) biprod.inl
    (fun j => biproduct.ι S j ≫ biprod.inr)

/-- The component at `j + 1` is `ι_j ≫ inr`. -/
@[simp] theorem consDesc_succ {m : ℕ} (A : C) (S : Fin m → C) (j : Fin m) :
    consDesc A S j.succ = biproduct.ι S j ≫ biprod.inr := rfl

/-- `A ⊞ ⨁ S ≅ ⨁ (Fin.cons A S)`. -/
noncomputable def biprodConsIso {m : ℕ} (A : C) (S : Fin m → C) :
    A ⊞ ⨁ S ≅ ⨁ (Fin.cons A S : Fin (m + 1) → C) where
  hom := biprod.desc (biproduct.ι (Fin.cons A S : Fin (m + 1) → C) 0)
    (biproduct.desc fun (j : Fin m) => biproduct.ι (Fin.cons A S : Fin (m + 1) → C) j.succ)
  inv := biproduct.desc (consDesc A S)
  hom_inv_id := by
    apply biprod.hom_ext'
    · erw [biprod.inl_desc_assoc, biproduct.ι_desc, Category.comp_id]
      rfl
    · apply biproduct.hom_ext'
      intro j
      erw [biprod.inr_desc_assoc, biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id]
      rfl
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro k
    cases k using Fin.cases
    · erw [biproduct.ι_desc_assoc, Category.comp_id]
      exact biprod.inl_desc _ _
    · erw [biproduct.ι_desc_assoc, Category.comp_id, consDesc_succ, Category.assoc,
        biprod.inr_desc, biproduct.ι_desc]

omit [HasBinaryBiproducts C] in
/-- A biproduct over `Fin 0` is zero. -/
theorem isZero_biproduct_fin_zero (S : Fin 0 → C) : IsZero (⨁ S) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => j.elim0)

end General

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The underlying dimension of a binary biproduct is the sum. -/
theorem finrank_biprod (A B : RepS3) :
    finrank ℂ (A ⊞ B : RepS3) = finrank ℂ A + finrank ℂ B := by
  have := preservesBinaryBiproduct_of_preservesBinaryProduct (X := A) (Y := B)
    (Action.forget (FGModuleCat ℂ) S3 ⋙ forget₂ (FGModuleCat ℂ) (ModuleCat ℂ))
  have e := (Functor.mapBiprod
    (Action.forget (FGModuleCat ℂ) S3 ⋙ forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)) A B ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv
  rw [← Module.finrank_prod]
  exact e.finrank_eq

/-- A zero-dimensional representation is a zero object. -/
theorem isZero_of_finrank_eq_zero (X : RepS3) (h : finrank ℂ X = 0) : IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  exact (IsZero.iff_id_eq_zero X).2 (by ext x; exact Subsingleton.elim _ _)

/-- A representation receiving no nonzero map from `𝟙, sgn, std` is zero. -/
theorem isZero_of_forall_hom_simples_eq_zero (X : RepS3)
    (h : ∀ i (f : simples i ⟶ X), f = 0) : IsZero X :=
  isZero_of_finrank_eq_zero X (finrank_eq_zero_of_orth X fun i =>
    Module.finrank_zero_iff.2 ⟨fun f g => (h i f).trans (h i g).symm⟩)

/-- Every object of `Rep(S₃)` is a finite biproduct of simple objects. -/
theorem exists_iso_biproduct_simple (X : RepS3) :
    ∃ (n : ℕ) (S : Fin n → RepS3), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  induction h : finrank ℂ X using Nat.strong_induction_on generalizing X with
  | _ d ih =>
    by_cases h0 : finrank ℂ X = 0
    · exact ⟨0, Fin.elim0, fun i => i.elim0,
        ⟨(isZero_of_finrank_eq_zero X h0).iso (isZero_biproduct_fin_zero _)⟩⟩
    obtain ⟨i, hi⟩ : ∃ i, finrank ℂ (simples i ⟶ X) ≠ 0 := by
      by_contra hne
      push Not at hne
      exact h0 (finrank_eq_zero_of_orth X hne)
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hi)
    have := simple_simples i
    have : Mono f := mono_of_nonzero_from_simple hf
    have : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) f, by simp⟩
    let e : simples i ⊞ cokernel f ≅ X :=
      (biprod.uniqueUpToIso _ _
        (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel f))).symm
    have hK : finrank ℂ (cokernel f : RepS3) < d := by
      have h1 := (FDRep.isoToLinearEquiv e).finrank_eq
      rw [finrank_biprod, finrank_simples] at h1
      have : 0 < fpdims i := by fin_cases i <;> decide
      omega
    obtain ⟨m, S, hS, ⟨eK⟩⟩ := ih _ hK (cokernel f : RepS3) rfl
    refine ⟨m + 1, Fin.cons (simples i) S, fun k => ?_,
      ⟨e.symm ≪≫ biprod.mapIso (Iso.refl _) eK ≪≫ biprodConsIso _ _⟩⟩
    cases k using Fin.cases
    · simpa using simple_simples i
    · simpa using hS _

attribute [local instance] rigidCategory

/-- `Rep(S₃)` is a fusion category: finite-dimensional Homs, semisimple, three simple objects up
to isomorphism, and `End(𝟙) = ℂ`. -/
theorem isFusionCategory : IsFusionCategory ℂ RepS3 where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple := exists_iso_biproduct_simple
  exists_simple_representatives := ⟨3, simples, exists_iso_simples⟩
  finrank_end_tensorUnit := (finrank_hom_simples 0 0).trans (if_pos rfl)

end CategoryTheory.RepS3
