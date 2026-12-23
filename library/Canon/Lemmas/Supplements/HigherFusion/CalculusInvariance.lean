import Canon.HigherFusion.Ribbon.Calculus
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse

/-!
# Invariance of the graphical calculus

A diagram of Kan complexes on framed pictures that is levelwise weakly equivalent to the graphical
calculus of a triple Segal space is also a graphical calculus of it.

## Main result

* `Supplements.exists_calculus`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace Supplements

variable {C D : Type} [SmallCategory C] [SmallCategory D] {f : C ⥤ D} {G G' : Dᵒᵖ ⥤ SSet.{0}}

/-- Being the homotopy right Kan extension of its restriction passes along levelwise weak
equivalences of diagrams of Kan complexes. -/
theorem isHomotopyRightKanExtension_of_isWeakEquivalence
    (h : IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G))) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) (β : G ⟶ G') (hβ : ∀ d, IsWeakEquivalence (β.app d)) :
    IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G')) := by
  obtain ⟨F', w, hF', hw, h⟩ := h
  refine ⟨f.op ⋙ G', 𝟙 _, fun c => hG' _, fun c => isWeakEquivalence_id _, fun d => ?_⟩
  have h₁ : IsWeakEquivalence
      (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G) := by
    refine (coherentNat.isWeakEquivalence_postcomp _ (𝟙 _ ≫ w) (fun c => ?_) (fun c => hG _)
      hF').of_comp_right (h d)
    rw [Category.id_comp]
    exact hw c
  rw [Category.comp_id, coherentNat.postcomp_id, Category.comp_id]
  refine (coherentNat.isWeakEquivalence_postcomp _ β hβ hG hG').of_comp_left ?_
  rw [coherentNat.postcomp_reindex]
  exact h₁.comp (coherentNat.isWeakEquivalence_postcomp _ _ (fun c => hβ _) (fun c => hG _)
    fun c => hG' _)

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- A diagram of Kan complexes that is levelwise weakly equivalent to the graphical calculus of a
triple simplicial space of Kan complexes is also a graphical calculus of it. -/
theorem exists_calculus (hY : ∀ k, SSet.KanComplex (Y.obj k)) (Γ : FramedPictureKanExtension Y)
    {G : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (hG : ∀ J, SSet.KanComplex (G.obj J)) (β : Γ.G ⟶ G)
    (hβ : ∀ J, IsWeakEquivalence (β.app J)) : ∃ Γ' : FramedPictureKanExtension Y, Γ'.G = G := by
  obtain ⟨v, hv, -⟩ := coherentNat.exists_extension_component
    (Functor.whiskerLeft BoxCell.toFramed.op β) Γ.comparison (fun J => hβ _)
    Γ.isWeakEquivalence_comparison fun J => hY _
  exact ⟨⟨G, hG, v, hv, isHomotopyRightKanExtension_of_isWeakEquivalence Γ.isRightKanExtension
    Γ.kanComplex hG β hβ⟩, rfl⟩

end Supplements
