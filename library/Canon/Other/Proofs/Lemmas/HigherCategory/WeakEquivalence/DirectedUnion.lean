import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Unions of weakly equivalent Kan subcomplexes

The inclusion of a Kan subcomplex into a Kan subcomplex containing it is a weak equivalence when
every simplex of the larger one lies in a Kan subcomplex between them into which the smaller one
includes by a weak equivalence, as for the union of an increasing sequence.

## Main results

* `Canon.isWeakEquivalence_homOfLe_of_stages`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd)
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- An inclusion of Kan subcomplexes is a weak equivalence when each simplex of the larger one lies
in a stage between them which the smaller one includes into by a weak equivalence. -/
theorem isWeakEquivalence_homOfLe_of_stages {X : SSet.{u}} {A B : X.Subcomplex}
    [SSet.KanComplex (A : SSet.{u})] [SSet.KanComplex (B : SSet.{u})] (h : A ≤ B)
    (H : ∀ (l : ℕ) (t : (B : SSet.{u}) _⦋l⦌), ∃ (C : X.Subcomplex) (hAC : A ≤ C) (_ : C ≤ B),
      t.1 ∈ C.obj (op ⦋l⦌) ∧ SSet.KanComplex (C : SSet.{u}) ∧
        IsWeakEquivalence (Subfunctor.homOfLe hAC)) :
    IsWeakEquivalence (Subfunctor.homOfLe h) := by
  refine isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) rfl fun l σ τ hστ ↦ ?_
  obtain ⟨C, hAC, hCB, htC, hKan, hwe⟩ := H l (SSet.yonedaEquiv τ)
  let τ' : Δ[l] ⟶ (C : SSet.{u}) := SSet.yonedaEquiv.symm ⟨_, htC⟩
  have hτ' : τ' ≫ Subfunctor.homOfLe hCB = τ :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Subtype.ext rfl)))
  have hσ : σ ≫ Subfunctor.homOfLe hAC = ∂Δ[l].ι ≫ τ' := by
    rw [← cancel_mono (Subfunctor.homOfLe hCB), Category.assoc, Category.assoc, hτ', ← hστ]
    rfl
  -- factor the inclusion into the stage as an anodyne map and a trivial fibration
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp (Subfunctor.homOfLe hAC)
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have hp : IsWeakEquivalence d.p := by
    rw [← d.fac] at hwe
    exact (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_anodyne d.hi)).1 hwe
  have := hp.rlp_of_fibration ∂Δ[l].ι (inferInstanceAs (Mono _))
  have sq : CommSq (σ ≫ d.i) ∂Δ[l].ι d.p τ' := ⟨by rw [Category.assoc, d.fac, hσ]⟩
  obtain ⟨r, G, hr, hG₀, hG₁, hG⟩ := exists_deformation_retraction_of_anodyne d.hi
  refine ⟨sq.lift ≫ r, sq.lift ▷ _ ≫ G ≫ d.p ≫ Subfunctor.homOfLe hCB, fst _ _ ≫ σ, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [SSet.ι₀, SSet.ι₁]
  · rw [← Category.assoc ∂Δ[l].ι, sq.fac_left, Category.assoc, hr]
    simp [SSet.ι₁]
  · rw [SSet.ι₀_comp_assoc, reassoc_of% hG₀, ← Category.assoc, sq.fac_right, hτ']
    simp [SSet.ι₁]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% hG₁, ← Category.assoc d.i, d.fac]
    simp only [Category.assoc]
    rfl
  · rw [← comp_whiskerRight_assoc, sq.fac_left, comp_whiskerRight_assoc, reassoc_of% hG,
      ← Category.assoc d.i, d.fac]
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rfl

end Canon
