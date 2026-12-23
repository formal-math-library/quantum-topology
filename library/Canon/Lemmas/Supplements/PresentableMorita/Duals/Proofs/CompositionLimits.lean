import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.Preservation
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LevelRealisations

/-!
# Totalisations of composites

In a simplicial infinity-category with the Segal condition let the arrows have underlying objects
that detect invertible 2-morphisms and limits.  Then composition with an arrow keeps limits if the
underlying object of the composite does.

## Main results

* `Supplements.IsSegalFamily.preservesColimitsOfShape_op_composeAfter`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The last edge of a triangle over `f`. -/
def lastAfter (Φ : SimplicialObject SSet.{u}) (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) :
    (trianglesAfter Φ f b : SSet.{u}) ⟶ (arrowsBetween Φ ((Φ.δ 0).app _ f) b : SSet.{u}) :=
  fibreMapOver (Φ.δ 0 ▷ Φ _⦋0⦌) (Φ.δ 0) (by
    rw [comp_lift, lift_whiskerRight]
    refine congrArg₂ lift ((Φ.map_comp _ _).symm.trans (Eq.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)))
      ((Φ.map_comp _ _).symm.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_))
    · ext i : 3
      fin_cases i
      rfl
    · ext i : 3
      fin_cases i
      rfl) (f, b)

/-- Triangles over `f` are given by their last edges. -/
theorem IsSegalFamily.rlp_lastAfter (hΦ : IsSegalFamily Φ) (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (lastAfter Φ f b) := by
  intro A B i hi
  refine ⟨fun {g h} sq => ?_⟩
  have e₂ : Φ.map (SimplexCategory.mkOfLe (n := 2) 0 1 (Fin.zero_le _)).op = Φ.δ (2 : Fin 3) := by
    refine congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_
    ext i : 3
    fin_cases i <;> rfl
  have e₁ : Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op = Φ.δ (0 : Fin 3) ≫ Φ.δ (0 : Fin 2) := by
    refine Eq.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)
    ext i : 3
    fin_cases i
    rfl
  have e₀ : Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = Φ.δ (1 : Fin 2) :=
    congrArg (fun t => Φ.map (Quiver.Hom.op t)) SimplexCategory.δ_one_eq_const.symm
  let k : B ⟶ Φ _⦋1⦌ := h ≫ (arrowsBetween Φ ((Φ.δ 0).app _ f) b).ι
  have hk : k ≫ segalFamilyEnds Φ = SSet.const _ :=
    (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))
  have hk₁ : k ≫ Φ.δ (1 : Fin 2) = SSet.const ((Φ.δ 0).app _ f) := by
    have := congrArg (· ≫ fst _ _) hk
    exact ((congrArg (k ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm).trans
      (this.trans (SSet.const_comp _ _))
  have hk₀ : k ≫ Φ.δ (0 : Fin 2) = SSet.const b := by
    have := congrArg (· ≫ snd _ _) hk
    exact ((congrArg (k ≫ ·) (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm).trans
      (this.trans (SSet.const_comp _ _))
  let j : A ⟶ Φ _⦋2⦌ := g ≫ (trianglesAfter Φ f b).ι
  have hj : j ≫ lift (Φ.δ 2) (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op) = SSet.const _ :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))
  have hj₂ : j ≫ Φ.δ (2 : Fin 3) = SSet.const f := by
    have := congrArg (· ≫ fst _ _) hj
    exact ((congrArg (j ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm).trans
      (this.trans (SSet.const_comp _ _))
  have hjk : j ≫ Φ.δ (0 : Fin 3) = i ≫ k := by
    refine Eq.trans ?_ ((congrArg (· ≫ (arrowsBetween Φ ((Φ.δ 0).app _ f) b).ι) sq.w).trans
      (Category.assoc _ _ _))
    rfl
  have w : (SSet.const f : B ⟶ _) ≫ Φ.δ (0 : Fin 2) = k ≫
      Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    rw [SSet.const_comp, e₀, hk₁]
  have sq' : CommSq j i (pullback.lift _ _ (firstEdge_lastFace Φ 0))
      (pullback.lift (SSet.const f) k w) := ⟨by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (pullback.lift_fst _ _ _))).trans
        (((congrArg (j ≫ ·) e₂).trans hj₂).trans ?_)
      rw [Category.assoc, pullback.lift_fst, SSet.comp_const]
    · refine ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (pullback.lift_snd _ _ _))).trans
        (hjk.trans ?_)
      rw [Category.assoc, pullback.lift_snd]⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hΦ.rlp_lift 0 i hi).sq_hasLift sq'
  have h₂ : l ≫ Φ.δ (2 : Fin 3) = SSet.const f := by
    have := congrArg (· ≫ pullback.fst _ _) hl'
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
    exact (congrArg (l ≫ ·) e₂).symm.trans this
  have h₀ : l ≫ Φ.δ (0 : Fin 3) = k := by
    have := congrArg (· ≫ pullback.snd _ _) hl'
    rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd] at this
  refine ⟨⟨⟨SSet.Subcomplex.lift l (range_le_fibre _ _ _ ?_), ?_, ?_⟩⟩⟩
  · rw [comp_lift, h₂, e₁, reassoc_of% h₀, hk₀]
    rfl
  · rw [← cancel_mono (trianglesAfter Φ f b).ι, Category.assoc, SSet.Subcomplex.lift_ι]
    exact hl
  · rw [← cancel_mono (arrowsBetween Φ ((Φ.δ 0).app _ f) b).ι]
    exact h₀

/-- The composite of `f` with an arrow is the long edge of a triangle. -/
theorem composeAfter_ι (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) :
    composeAfter Φ f b ≫ (arrowsBetween Φ ((Φ.δ 1).app _ f) b).ι =
      (trianglesAfter Φ f b).ι ≫ Φ.δ 1 :=
  rfl

/-- The arrow after `f` is the last edge of a triangle. -/
theorem lastAfter_ι (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) :
    lastAfter Φ f b ≫ (arrowsBetween Φ ((Φ.δ 0).app _ f) b).ι =
      (trianglesAfter Φ f b).ι ≫ Φ.δ 0 :=
  rfl

namespace IsSegalFamily

variable (hΦ : IsSegalFamily Φ) {U K : SSet.{u}} {ev : Φ _⦋1⦌ ⟶ U}
  {f : Φ _⦋1⦌ _⦋0⦌} {b : Φ _⦋0⦌ _⦋0⦌}
include hΦ

/-- **Composition keeps limits** if the underlying objects of the composites do. -/
theorem preservesColimitsOfShape_op_composeAfter [SSet.Quasicategory U]
    (hev : IsConservative ((arrowsBetween Φ ((Φ.δ 1).app _ f) b).ι ≫ ev))
    (hl : HasColimitsOfShape K
      (SSet.opFunctor.obj (arrowsBetween Φ ((Φ.δ 1).app _ f) b : SSet.{u})))
    (hl' : PreservesColimitsOfShape K
      (SSet.opFunctor.map ((arrowsBetween Φ ((Φ.δ 1).app _ f) b).ι ≫ ev)))
    (h : PreservesColimitsOfShape K
      (SSet.opFunctor.map ((trianglesAfter Φ f b).ι ≫ Φ.δ 1 ≫ ev))) :
    PreservesColimitsOfShape K (SSet.opFunctor.map (composeAfter Φ f b)) := by
  have := hΦ.quasicategory_arrowsBetween ((Φ.δ 1).app _ f) b
  have : SSet.Quasicategory (arrowsBetween Φ ((Φ.δ 1).app _ f) b : SSet.{u}).op :=
    SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory U.op := SSet.JoyalHorn.quasicategory_op
  intro h' x hx
  obtain ⟨k, z, hk₀, hk⟩ := hl (SSet.ι₀ ≫ h' ≫ SSet.opFunctor.map (composeAfter Φ f b))
  refine isColimitCocone_comp_of_isConservative (V := SSet.opFunctor.map
    ((trianglesAfter Φ f b).ι ≫ Φ.δ 1 ≫ ev)) ?_ hev.op hx.1 (h _ _ hx) hk₀ hk (hl' _ _ hk)
  rw [← Functor.map_comp]
  exact areNaturallyEquivalent_refl _

/-- The underlying object of the arrow after `f` keeps limits. -/
theorem preservesColimitsOfShape_op_last
    (hl' : PreservesColimitsOfShape K
      (SSet.opFunctor.map ((arrowsBetween Φ ((Φ.δ 0).app _ f) b).ι ≫ ev))) :
    PreservesColimitsOfShape K
      (SSet.opFunctor.map ((trianglesAfter Φ f b).ι ≫ Φ.δ 0 ≫ ev)) := by
  have := hΦ.quasicategory_arrowsBetween ((Φ.δ 0).app _ f) b
  have he := (FurtherNotions.isEquivalence_of_rlp (hΦ.rlp_lastAfter f b)).op
  have := he.1
  have := he.2.1
  intro h x hx
  have := hl' _ _ (preservesColimitsOfShape_of_isEquivalence he K h x hx)
  rwa [Category.assoc, ← Functor.map_comp] at this

end IsSegalFamily

end Supplements

end
