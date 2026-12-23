import Canon.Lemmas.InfinityCat.LeftClasses.Sequence
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.Preservation
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FirstEdge
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ConjointCells
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Composition with a conjoint

Composition with the conjoint of a morphism `v` of level `0` is restriction along `v`.  So it does
not change the underlying objects of the arrows, and if these detect invertible 2-morphisms and
totalisations, composition with the conjoint detects the former and keeps the latter.

## Main results

* `Supplements.Companion.areNaturallyEquivalent_composeBefore`
* `Supplements.Companion.isConservative_composeBefore`
* `Supplements.Companion.preservesColimitsOfShape_op_composeBefore`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

namespace Companion

variable {v : Φ _⦋0⦌ _⦋1⦌} (K : Companion 0 v)

/-- The morphism to the identity ends at the identity. -/
theorem target_cellTo : (Φ _⦋1⦌).δ 0 K.cellTo = (Φ.σ 0).app _ ((Φ.δ 1).app _ K.arrow) := by
  have h₁ := congrArg ((Φ _⦋1⦌).δ 0) K.square_last
  have h₂ := congrArg ((Φ.δ 2).app _) K.square_target
  exact h₁.symm.trans ((NatTrans.naturality_apply (Φ.δ 2) _ _).symm.trans (h₂.trans
    (congrArg (fun f : Φ _⦋1⦌ ⟶ Φ _⦋1⦌ => f.app _ K.arrow) (Φ.δ_comp_σ_of_gt (i := 1) (j := 0)
      (by decide)))))

/-- A triangle that ends in the conjoint moves to a degenerate one. -/
theorem exists_transformation (hΦ : IsSegalFamily Φ) (a : Φ _⦋0⦌ _⦋0⦌) :
    ∃ H : (trianglesBefore Φ a K.arrow : SSet.{u}) ⊗ Δ[1] ⟶ Φ _⦋2⦌,
      SSet.ι₀ ≫ H = (trianglesBefore Φ a K.arrow).ι ∧
        SSet.ι₁ ≫ H = (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ≫ Φ.σ 1 ∧
          H ≫ Φ.δ 2 = fst _ _ ≫ (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ∧
            H ≫ Φ.δ 0 = snd _ _ ≫ SSet.yonedaEquiv.symm K.cellTo := by
  have := LeftClass.mono_coprod_desc_ends (trianglesBefore Φ a K.arrow : SSet.{u})
  have hT := fibre_lift_ι_snd (f := Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op) (g := Φ.δ 0) a
    K.arrow
  have hs : (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ≫ Φ.δ 0 =
      SSet.const ((Φ.δ 1).app _ K.arrow) := by
    rw [← firstEdgeBefore_ι_assoc, fibre_lift_ι_snd, SSet.comp_const]
  have hf : coprod.desc SSet.ι₀ SSet.ι₁ ≫ fst _ _ ≫ (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 =
      coprod.desc (trianglesBefore Φ a K.arrow).ι
        ((trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ≫ Φ.σ 1) ≫ Φ.δ 2 := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, SSet.ι₀_fst_assoc]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, SSet.ι₁_fst_assoc, Category.assoc,
        Category.assoc]
      exact congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
        (congrArg (Φ.δ 2 ≫ ·) (Φ.δ_comp_σ_succ (i := 1)).symm))
  have hg : coprod.desc SSet.ι₀ SSet.ι₁ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm K.cellTo =
      coprod.desc (trianglesBefore Φ a K.arrow).ι
        ((trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ≫ Φ.σ 1) ≫ Φ.δ 0 := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, ι₀_snd_yonedaEquiv_symm, K.source_cellTo,
        hT]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, ι₁_snd_yonedaEquiv_symm, K.target_cellTo,
        Category.assoc, Category.assoc]
      refine Eq.trans ?_ (congrArg (fun f => (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ≫ f)
        (Φ.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl).symm)
      rw [← Category.assoc (Φ.δ 2), ← Category.assoc, hs, SSet.const_comp]
  have hfg : (fst _ _ ≫ (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2) ≫ Φ.δ 0 =
      (snd (trianglesBefore Φ a K.arrow : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm K.cellTo) ≫
        Φ.δ 1 := by
    rw [Category.assoc, Category.assoc, hs, SSet.comp_const, Category.assoc]
    have h : SSet.yonedaEquiv.symm K.cellTo ≫ Φ.δ 1 =
        SSet.const ((Φ.δ 1).app _ K.arrow) := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, K.source_end_cellTo, K.source_arrow]
      exact congrArg (fun θ => (Φ _⦋0⦌).map (Quiver.Hom.op θ) _) (Subsingleton.elim _ _))
    rw [h, SSet.comp_const]
  obtain ⟨H, hH, h₂, h₀⟩ := hΦ.exists_triangle _ _ _ _ hf hg hfg
  exact ⟨H, (coprod.inl_desc_assoc _ _ _).symm.trans ((congrArg (coprod.inl ≫ ·) hH).trans
    (coprod.inl_desc _ _)), (coprod.inr_desc_assoc _ _ _).symm.trans
      ((congrArg (coprod.inr ≫ ·) hH).trans (coprod.inr_desc _ _)), h₂, h₀⟩

variable {U : SSet.{u}} [SSet.Quasicategory U] (ev : Φ _⦋1⦌ ⟶ U) (hΦ : IsSegalFamily Φ)
  (h : IsCartesianFibration (segalFamilyEnds Φ))
  (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
    IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ)))
  (a : Φ _⦋0⦌ _⦋0⦌)
include hΦ h hev'

/-- Composition with the conjoint does not change the underlying objects of arrows. -/
theorem areNaturallyEquivalent_composeBefore :
    AreNaturallyEquivalent (composeBefore Φ a K.arrow ≫ (arrowsBetween Φ a _).ι ≫ ev)
      (firstEdgeBefore a K.arrow ≫ (arrowsBetween Φ a _).ι ≫ ev) := by
  obtain ⟨H, h₀, h₁, hf, hg⟩ := K.exists_transformation hΦ a
  refine ⟨H ≫ Φ.δ 1 ≫ ev, ?_, ?_, fun t => ?_⟩
  · rw [reassoc_of% h₀]
    rfl
  · rw [reassoc_of% h₁, firstEdgeBefore_ι_assoc]
    exact congrArg (fun f => (trianglesBefore Φ a K.arrow).ι ≫ Φ.δ 2 ≫ f)
      ((reassoc_of% Φ.δ_comp_σ_self (i := 1)) ev)
  · let E := SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ H)
    have hE₀ : (Φ.δ 0).app _ E = K.cellTo := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hg, component_snd_yonedaEquiv_symm]
    have hE₂ : (Φ.δ 2).app _ E = (Φ _⦋1⦌).σ 0 ((Φ.δ 2).app _ t.1) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hf, lift_fst_assoc, SSet.const_comp]
      exact congrArg (fun θ => (Φ _⦋1⦌).map (Quiver.Hom.op θ) _) (Subsingleton.elim _ _)
    have hE₁ : (Φ _⦋2⦌).δ 0 E = (Φ.σ 1).app _ ((Φ.δ 2).app _ t.1) := by
      rw [δ_zero_component]
      exact congrArg (fun f : (trianglesBefore Φ a K.arrow : SSet.{u}) ⟶ Φ _⦋2⦌ => f.app _ t) h₁
    have hE := K.isInvertibleEdge_longEdge hΦ h ev hev' _ E hE₀ hE₂ hE₁
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc] at hE
    exact hE

variable (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev))
include hev

/-- Composition with the conjoint detects invertible 2-morphisms. -/
theorem isConservative_composeBefore : IsConservative (composeBefore Φ a K.arrow) := by
  have := hΦ.quasicategory_arrowsBetween
  have hF := FurtherNotions.isEquivalence_of_rlp (hΦ.rlp_firstEdgeBefore a K.arrow)
  have := hF.1
  intro x y e he
  have h := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (K.areNaturallyEquivalent_composeBefore ev hΦ h hev' a) e).1
      (he.map ((arrowsBetween Φ a _).ι ≫ ev))
  exact (isInvertibleEdge_iff_edge e).2 (hF.isInvertibleEdge_of_app
    ((isInvertibleEdge_iff_edge _).1 (hev _ _ (e.map (firstEdgeBefore a K.arrow)) h)))

/-- Composition with the conjoint keeps totalisations. -/
theorem preservesColimitsOfShape_op_composeBefore {L : SSet.{u}}
    (hl : ∀ a b, HasColimitsOfShape L (SSet.opFunctor.obj (arrowsBetween Φ a b : SSet.{u})))
    (hl' : ∀ a b, PreservesColimitsOfShape L
      (SSet.opFunctor.map ((arrowsBetween Φ a b).ι ≫ ev))) :
    PreservesColimitsOfShape L (SSet.opFunctor.map (composeBefore Φ a K.arrow)) := by
  have := hΦ.quasicategory_arrowsBetween
  have hF := FurtherNotions.isEquivalence_of_rlp (hΦ.rlp_firstEdgeBefore a K.arrow)
  have := hF.1
  have (Z : SSet.{u}) [SSet.Quasicategory Z] : SSet.Quasicategory (SSet.opFunctor.obj Z) :=
    SSet.JoyalHorn.quasicategory_op
  have hV := (K.areNaturallyEquivalent_composeBefore ev hΦ h hev' a).op.symm_of_quasicategory
  rw [Functor.map_comp] at hV
  intro h x hh
  obtain ⟨k, z, hk₀, hk⟩ := hl a ((Φ.δ 0).app _ K.arrow)
    (SSet.ι₀ ≫ h ≫ SSet.opFunctor.map (composeBefore Φ a K.arrow))
  refine isColimitCocone_comp_of_isConservative hV (hev _ _).op hh.1 ?_ hk₀ hk (hl' _ _ k z hk)
  have h' := hl' _ _ _ _ (preservesColimitsOfShape_of_isEquivalence hF.op L h x hh)
  rw [Category.assoc, ← Functor.map_comp] at h'
  exact h'

end Companion

end Supplements

end
