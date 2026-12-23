/-
Infinitely many Witt classes of square one, separated by signatures.
-/
import Canon.Lemmas.TensorCat.SymplecticLevel.Labelled
import Canon.Lemmas.TensorCat.SymplecticLevel.Nondegenerate
import Canon.Lemmas.TensorCat.SymplecticLevel.WittSign
import Canon.Lemmas.TensorCat.WittGroup.ClassHom
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Witt classes of square one

The even parts of the symplectic categories at rank and level `18 m + 3` with `36 m + 7` prime are
non-degenerate and equivalent to their reverses; the signatures of their dimensions tell them
apart.

* `TensorCat.SymplecticLevel.exists_selfReverse_model`: the category for one `m`;
* `TensorCat.SymplecticLevel.exists_selfReverse_family`: a sequence of them, with separating
  automorphisms;
* `TensorCat.SymplecticLevel.wittGroup_of_mul_self`: their classes have square one.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TubaWenzl

noncomputable section

namespace TensorCat.SymplecticLevel

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj

/-- For a prime `36 m + 7` there is a non-degenerate category equivalent to its reverse with the
dimension `evenPartDim (18 m + 3)`. -/
theorem exists_selfReverse_model {m : ℕ} (hm : (36 * m + 7).Prime) :
    ∃ C : NondegenerateBraidedFusionCat.{0, 0} ℂ,
      IsBraidedEquivalent ℂ C.Obj (RevBraided C.Obj) ∧
        FPdimCat ℂ C.Obj = evenPartDim (18 * m + 3) := by
  have hN : 3 ≤ 18 * m + 3 := by omega
  obtain ⟨A, _, B, 𝒞, X, hX⟩ := exists_model.{0, 0, 1} hN
  have hF := isFusion_of_labelling 𝒞 hX
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  obtain ⟨γ, hγ⟩ := exists_parityGrading ℂ hX (isConnectedBelow_symplecticLabels _ _)
  have hP : IsFusion ℂ (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory ℂ (γ.component 1)
  exact ⟨⟨(γ.component 1).FullSubcategory, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hP, hasTrivialMugerCenter_component_one hm 𝒞 hX γ hγ⟩,
    isBraidedEquivalent_component_one_revBraided hN 𝒞 hX γ hγ, FPdimCat_component_one hX γ hγ⟩

/-- A sequence of non-degenerate categories equivalent to their reverses such that for each
finite set of indices and one of them some automorphism of `ℂ` gives the sign `-1` at the
dimension of this one and `1` at the others. -/
theorem exists_selfReverse_family :
    ∃ C : ℕ → NondegenerateBraidedFusionCat.{0, 0} ℂ,
      (∀ i, IsBraidedEquivalent ℂ (C i).Obj (RevBraided (C i).Obj)) ∧
        ∀ (S : Finset ℕ), ∀ j ∈ S, ∃ τ : ℂ ≃+* ℂ,
          sqrtSign (τ.trans τ) (FPdimCat ℂ (C j).Obj) = -1 ∧
            ∀ i ∈ S, i ≠ j → sqrtSign (τ.trans τ) (FPdimCat ℂ (C i).Obj) = 1 := by
  classical
  have hinf : {m : ℕ | (36 * m + 7).Prime}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    have h7 : IsUnit (7 : ZMod 36) := by decide
    obtain ⟨p, hp, hP, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod h7 (36 * a + 7)
    have h : p % 36 = 7 := by
      have := congrArg ZMod.val hmod
      rw [ZMod.val_natCast] at this
      exact this.trans rfl
    exact ⟨p / 36, by
      show (36 * (p / 36) + 7).Prime
      rwa [show 36 * (p / 36) + 7 = p by omega], by omega⟩
  let f : ℕ ↪ {m : ℕ | (36 * m + 7).Prime} := hinf.natEmbedding _
  choose C hrev hdim using fun i => exists_selfReverse_model (f i).2
  refine ⟨C, hrev, fun S j hj => ?_⟩
  obtain ⟨τ, h₁, h₂⟩ := exists_ringEquiv_sign_separating (S.image fun i => ((f i : ℕ)))
    (fun m hm => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      exact (f i).2) (Finset.mem_image_of_mem _ hj)
  refine ⟨τ, by rw [hdim]; exact h₁, fun i hi hne => ?_⟩
  rw [hdim]
  exact h₂ _ (Finset.mem_image_of_mem _ hi) fun h => hne (f.injective (Subtype.ext h))

/-- The class of a category equivalent to its reverse has square one. -/
theorem wittGroup_of_mul_self {C : NondegenerateBraidedFusionCat.{0, 0} ℂ}
    (h : IsBraidedEquivalent ℂ C.Obj (RevBraided C.Obj)) :
    (WittGroup.mk C : WittGroup.{0, 0} ℂ) ^ 2 = 1 := by
  apply (NondegenerateBraidedFusionCat.wittClassHom_bijective ℂ).1
  rw [map_pow, map_one, NondegenerateBraidedFusionCat.wittClassHom_mk, sq]
  have e : NondegenerateBraidedFusionCat.wittClass C =
      NondegenerateBraidedFusionCat.wittClass C.reverse :=
    NondegenerateBraidedFusionCat.wittClass_eq_of_isBraidedEquivalent h
  rw [NondegenerateBraidedFusionCat.wittClass_reverse] at e
  nth_rw 2 [e]
  exact mul_inv_cancel _

end TensorCat.SymplecticLevel
