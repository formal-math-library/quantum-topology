/-
A finite tensor category is indecomposable exactly if it is not zero and the endomorphism ring of
its unit object has no nontrivial central idempotents.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.TensorCat.Column.FiniteSummand
import Canon.Lemmas.TensorCat.EndPairVec
import Canon.FurtherNotions.IndecomposableTensorCat

/-!
# Indecomposable finite tensor categories and central idempotents

An idempotent endomorphism `t` of the unit object is central if it acts in the same way from the
left and from the right on every object. It then splits the category as a product, and every
splitting comes from one.

* `FurtherNotions.isIndecomposableTensorCat_iff`: a finite tensor category is indecomposable exactly if
  it is not zero and the only central idempotents are `0` and `𝟙`.
* `FurtherNotions.isIndecomposableTensorCat_iff_isIndecomposable`: it is then no product of two nonzero
  monoidal categories of any kind.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace FurtherNotions

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- A finite tensor category is indecomposable exactly if it is not zero and `0` and `𝟙` are the
only idempotent endomorphisms of the unit object that act in the same way from both sides. -/
theorem isIndecomposableTensorCat_iff :
    IsIndecomposableTensorCat C ↔ (∃ X : C.carrier, ¬ IsZero X) ∧
      ∀ t : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, t ≫ t = t →
        (∀ X : C.carrier, (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ t ≫ (ρ_ X).hom) →
          t = 0 ∨ t = 𝟙 _ := by
  let := IsLocallyFinite.toAbelian k C.carrier
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun t htt hcent => ?_⟩
    obtain ⟨U, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (𝟙_ C.carrier) t htt
    obtain ⟨U', i', r', hir', hri'⟩ := IsIdempotentComplete.idempotents_split (𝟙_ C.carrier)
      (𝟙 _ - t) (by simp [htt])
    let R : Retract U (𝟙_ C.carrier) := ⟨i, r, hir⟩
    let R' : Retract U' (𝟙_ C.carrier) := ⟨i', r', hir'⟩
    have hc : CentralSummand.IsCentral R := fun X => by
      change (ρ_ X).inv ≫ X ◁ (r ≫ i) ≫ (ρ_ X).hom = (λ_ X).inv ≫ (r ≫ i) ▷ X ≫ (λ_ X).hom
      rw [hri, hcent]
    have hc' : CentralSummand.IsCentral R' := fun X => by
      change (ρ_ X).inv ≫ X ◁ (r' ≫ i') ≫ (ρ_ X).hom =
        (λ_ X).inv ≫ (r' ≫ i') ▷ X ≫ (λ_ X).hom
      have hl : X ◁ (𝟙 _ - t) = X ◁ 𝟙 _ - X ◁ t := (tensorLeft X).map_sub
      have hr : (𝟙 _ - t) ▷ X = 𝟙 _ ▷ X - t ▷ X := (tensorRight X).map_sub
      rw [hri', hl, hr, Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.comp_sub, hcent]
      simp
    have h1 : i ≫ r' = 0 := by
      have h2 : i ≫ r' = i ≫ (r ≫ i) ≫ (r' ≫ i') ≫ r' := by simp [hir', reassoc_of% hir]
      rw [h2, hri, hri', ← Category.assoc t]
      simp [htt]
    have h1' : i' ≫ r = 0 := by
      have h2 : i' ≫ r = i' ≫ (r' ≫ i') ≫ (r ≫ i) ≫ r := by simp [hir, reassoc_of% hir']
      rw [h2, hri, hri', ← Category.assoc (𝟙 _ - t)]
      simp [htt]
    have heq := CentralSummand.isEquivalence_prod hc hc'
      (show r ≫ i + r' ≫ i' = 𝟙 _ by rw [hri, hri', add_sub_cancel]) h1 h1'
    have hzero : ∀ {V : C.carrier} {S : Retract V (𝟙_ C.carrier)},
        (∀ X : (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory, IsZero X) →
          S.r ≫ S.i = 0 := fun {V S} hS => by
      have h := hS ⟨V, componentSubcategory_retract S⟩
      have h2 : IsZero V := (IsZero.iff_id_eq_zero _).2
        (congrArg (fun g => g.hom) ((IsZero.iff_id_eq_zero _).1 h))
      rw [h2.eq_of_tgt S.r 0, zero_comp]
    let F₁ : C.carrier ⥤ (CentralSummand.finTensorCat hc).carrier := CentralSummand.project hc
    let F₂ : C.carrier ⥤ (CentralSummand.finTensorCat hc').carrier := CentralSummand.project hc'
    let : F₁.Monoidal := CentralSummand.projectMonoidal hc
    let : F₂.Monoidal := CentralSummand.projectMonoidal hc'
    have : F₁.Additive := CentralSummand.project_additive hc
    have : F₂.Additive := CentralSummand.project_additive hc'
    have : F₁.Linear k := CentralSummand.project_linear hc k
    have : F₂.Linear k := CentralSummand.project_linear hc' k
    refine (h _ _ F₁ F₂ heq).imp (fun hS => ?_) fun hS => ?_
    · exact hri.symm.trans (hzero hS)
    · exact (sub_eq_zero.1 (hri'.symm.trans (hzero hS))).symm
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun C₁ C₂ F₁ F₂ _ _ _ _ _ _ _ => ?_⟩
    obtain ⟨z, hz⟩ := HasZeroObject.zero (C := C.carrier)
    exact forall_isZero_or_of_central hz h (F₁.prod' F₂)

set_option backward.isDefEq.respectTransparency false in
/-- An indecomposable finite tensor category is no direct sum of two nonzero monoidal categories of
any kind, along any monoidal equivalence. -/
theorem isIndecomposableTensorCat_iff_isIndecomposable :
    IsIndecomposableTensorCat C ↔ MonoidalCategory.IsIndecomposable C.carrier := by
  let := IsLocallyFinite.toAbelian k C.carrier
  constructor
  · intro h
    have h' := (isIndecomposableTensorCat_iff C).1 h
    refine ⟨h.1, fun C₁ C₂ _ _ _ _ ⟨e⟩ => ?_⟩
    obtain ⟨z, hz⟩ := HasZeroObject.zero (C := C.carrier)
    exact forall_isZero_or_of_central hz h'.2 e.toEquivalence.functor
  · intro h
    refine ⟨h.1, fun C₁ C₂ F₁ F₂ _ _ _ _ _ _ _ => h.2 C₁.carrier C₂.carrier ?_⟩
    let : (F₁.prod' F₂).asEquivalence.functor.Monoidal := Functor.Monoidal.prod' F₁ F₂
    let := (F₁.prod' F₂).asEquivalence.inverseMonoidal
    exact ⟨{ toEquivalence := (F₁.prod' F₂).asEquivalence, isMonoidal := inferInstance }⟩

end FurtherNotions
