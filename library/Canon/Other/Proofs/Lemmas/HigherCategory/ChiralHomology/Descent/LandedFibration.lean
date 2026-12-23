import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandedSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpenCocone
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# Discs lying in a smaller open subset over little discs

The identification of the discs lying in a smaller open subset with the discs in it commutes with
forgetting to little discs. So they form a right fibration over little discs as soon as the discs
in the smaller one do.

## Main results

* `Canon.DiscsAndOpens.landedIso_hom_discsOverForget`
* `Canon.DiscsAndOpens.isRightFibration_landedDiscs`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace

namespace Canon.DiscsAndOpens

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U W : Opens M.carrier}

/-- Little discs include injectively among discs and open subsets. -/
theorem inclDiscs_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclDiscs M).app m) := fun σ τ h ↦ by
  obtain ⟨o, f, hid, hcomp⟩ := σ
  obtain ⟨o', f', hid', hcomp'⟩ := τ
  obtain rfl : o = o' := funext fun x ↦ Sum.inl_injective
    (congr_arg (fun s ↦ (ForgetEnrichment.to SSet.{0} (s.obj x)).obj) h)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans
    (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  have hmap : HEq (DiscsAndOpensHom.discs (M := M) ((f x y).app L p))
      (DiscsAndOpensHom.discs (M := M) ((f' x y).app L p)) :=
    (congr_arg_heq (fun s ↦ (s.map x y).app L p) h :)
  exact DiscsAndOpensHom.discs.inj (eq_of_heq hmap)

/-- In the slice over an open subset the discs forget to their little discs. -/
theorem forget_discsToSlice {m : SimplexCategoryᵒᵖ} (σ : (discsOver (M.restrictOpen U)).obj m) :
    (SSet.overVertex.forget (openVertex M U)).app m ((discsToSlice M U).app m σ) =
      (inclDiscs M).app m ((discsOverForget (M.restrictOpen U)).app m σ).1 :=
  (NatTrans.naturality_apply (ofCone M U) (DiscCone.lastFace m.unop).op σ.1).symm.trans
    (ofCone_eq_inclDiscs _ (DiscCone.isSome_vertexObj_lastFace σ.2))

/-- The identification with the discs in the smaller open subset is over little discs. -/
theorem landedIso_hom_discsOverForget (h : W ≤ U) :
    (landedIso h).hom ≫ discsOverForget (M.restrictOpen W) =
      (landedDiscs h).ι ≫ discsOverForget (M.restrictOpen U) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine Subtype.ext (inclDiscs_injective (M := M) m ?_)
  have h₁ : (discsToSlice M W).app m ((landedIso h).hom.app m x) =
      (toOpenSlice h).app m ((landedIncl h).app m x) := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (landedIso_hom_discsToSlice h) m) x
    rw [landedToSlice, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at this
    exact this
  have h₂ : (SSet.overVertex.forget (openVertex M W)).app m
        ((toOpenSlice h).app m ((landedIncl h).app m x)) =
      (SSet.overVertex.forget (openVertex M U)).app m ((discsToSlice M U).app m x.1) := by
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coherentNerve.toPart_comp_forget (openPart h)) m)
      ((landedIncl h).app m x)
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at this
    exact this
  rw [← h₁, forget_discsToSlice, forget_discsToSlice] at h₂
  exact h₂

/-- The discs lying in a smaller open subset form a right fibration over little discs when the
discs in it do. -/
theorem isRightFibration_landedDiscs (h : W ≤ U)
    (hp : SSet.IsRightFibration_o (discsOverForget (M.restrictOpen W))) :
    SSet.IsRightFibration_o ((landedDiscs h).ι ≫ discsOverForget (M.restrictOpen U)) := by
  rw [← landedIso_hom_discsOverForget h]
  have : IsIso (landedIso h).hom := (landedIso h).isIso_hom
  have he : SSet.IsRightFibration_o (landedIso h).hom := fun _ _ _ ↦ inferInstance
  exact he.comp hp

end Canon.DiscsAndOpens
