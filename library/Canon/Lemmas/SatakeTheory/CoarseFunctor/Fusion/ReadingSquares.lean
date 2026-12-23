/-
Readings of families over one space are natural in the operators and in the space.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.FamilyReading

/-!
# Readings of families over one space are natural

A functor to the operators and a map of spaces which carries the points of one space to those of the
other relate the readings of a family at the points of the two spaces.

## Main results

* `SatakeTheory.CoarseFunctor.toKept_points`: the points over the parts of a chain.
* `SatakeTheory.CoarseFunctor.familyReading_square`: naturality.
-/

universe w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {O D D' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D'] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {B E W Z Z' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

variable (a) in
/-- The points over the parts of a chain. -/
theorem toKept_points {n : ℕ} (σ : ComposableArrows D n) :
    partPoints.toKept (allPositions (Ψ ⋙ π)) σ ≫ familyReading.points a =
      lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation _ σ ⋙
        KeptOperation.toWhole (allPositions (Ψ ⋙ π)))) (pullback.snd _ _ ≫ snd _ _) ≫ a := by
  have h₁ : partPoints.toKept (allPositions (Ψ ⋙ π)) σ ≫ pullback.fst _ _ =
      pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ Ψ ⋙ π))) (constantOperations Z) ≫
        nerveMap (SubOperation.toKeptOperation _ σ) := pullback.lift_fst _ _ _
  have h₂ : partPoints.toKept (allPositions (Ψ ⋙ π)) σ ≫ pullback.snd _ _ =
      pullback.snd (nerveMap (SubOperation.toOperation (σ ⋙ Ψ ⋙ π))) (constantOperations Z) :=
    pullback.lift_snd _ _ _
  rw [familyReading.points, comp_lift_assoc, reassoc_of% h₁, reassoc_of% h₂]
  rfl

/-- The points over the parts of the image of a chain. -/
theorem span_points (F : D' ⥤ D) {a' : nerve (Operation ((F ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (F ⋙ Ψ) π)) (g : Z ⟶ Z')
    (h : nerveMap (Operation.along F (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a') {n : ℕ}
    (σ : ComposableArrows D' n) :
    partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points a)
        (familyReading.points_operation a hω) (σ ⋙ F) =
      partPoints.map (_ ◁ g) (whiskerLeft_fst _ _) (σ ⋙ (F ⋙ Ψ) ⋙ π) ≫
        partPoints.span (allPositions ((F ⋙ Ψ) ⋙ π)) (familyReading.points a')
          (familyReading.points_operation a' hω') σ := by
  have key (M : partPoints (constantOperations Z) (σ ⋙ (F ⋙ Ψ) ⋙ π) ⟶
      partPoints (constantOperations Z') (σ ⋙ (F ⋙ Ψ) ⋙ π))
      (S : partPoints (constantOperations Z') (σ ⋙ (F ⋙ Ψ) ⋙ π) ⟶ partPoints ω (σ ⋙ F ⋙ Ψ))
      (h₁ : M ≫ pullback.fst _ _ = pullback.fst _ _)
      (h₂ : M ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ ◁ g)
      (h₃ : S ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        nerveMap (SubOperation.span (allPositions ((F ⋙ Ψ) ⋙ π)) σ))
      (h₄ : S ≫ pullback.snd _ _ = lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation
        _ σ ⋙ KeptOperation.toWhole (allPositions ((F ⋙ Ψ) ⋙ π)))) (pullback.snd _ _ ≫ snd _ _) ≫
          a') : partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points a)
        (familyReading.points_operation a hω) (σ ⋙ F) = M ≫ S := by
    refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ F ⋙ Ψ))) (g := ω)
      ((partPoints.span_fst _ _ _ _).trans ?_) ((partPoints.span_snd _ _ _ _).trans ?_)
    · rw [Category.assoc, h₃, reassoc_of% h₁]
      rfl
    · refine (toKept_points a (σ ⋙ F)).trans ?_
      rw [Category.assoc, h₄, comp_lift_assoc, reassoc_of% h₁, reassoc_of% h₂, whiskerLeft_snd]
      have e := congrArg (lift (pullback.fst (nerveMap (SubOperation.toOperation
        (σ ⋙ (F ⋙ Ψ) ⋙ π))) (constantOperations Z) ≫ nerveMap (SubOperation.toKeptOperation _ σ ⋙
          KeptOperation.toWhole (allPositions ((F ⋙ Ψ) ⋙ π)))) (pullback.snd _ _ ≫ snd _ _) ≫ ·) h
      simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.assoc] at e
      exact e
  exact key _ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (partPoints.span_fst _ _ _ _)
    ((partPoints.span_snd _ _ _ _).trans (toKept_points a' σ))

/-- **Readings are natural** in the operators and in the space. -/
theorem familyReading_square (F : D' ⥤ D) {a' : nerve (Operation ((F ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (F ⋙ Ψ) π)) (hβ' : a' ≫ β = snd _ _ ≫ b')
    (g : Z ⟶ Z') (hg : g ≫ b' = b)
    (h : nerveMap (Operation.along F (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a') :
    pullback.lift (pullback.fst (nerveMap (F ⋙ Ψ)) (correspondenceFamily.proj ω β p) ≫ nerveMap F)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition) ≫
          familyReading p a hω hβ =
      familyReading p a' hω' hβ' ≫ constantFamily.pullback b' p g hg := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows D' d.unop.len :=
    (pullback.fst (nerveMap (F ⋙ Ψ)) (correspondenceFamily.proj ω β p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap (F ⋙ Ψ))
    (correspondenceFamily.proj ω β p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ F ⋙ Ψ = τ at hσ
  subst hσ
  let L := pullback.lift (f := nerveMap Ψ) (g := correspondenceFamily.proj ω β p)
    (pullback.fst (nerveMap (F ⋙ Ψ)) (correspondenceFamily.proj ω β p) ≫ nerveMap F)
    (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)
  have L₁ : L ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F := pullback.lift_fst _ _ _
  have L₂ : L ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have h₁ : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d (L.app d y) =
      σ ⋙ F :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y
  have h₂ : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d (L.app d y) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans hx
  refine (correspondenceFamily.span_app (allPositions (Ψ ⋙ π)) p _ _
    (familyReading.points_base a hβ) (L.app d y) (σ ⋙ F) h₁ s h₂).trans (Eq.trans ?_
      (congrArg ((constantFamily.pullback b' p g hg).app d) (correspondenceFamily.span_app
        (allPositions ((F ⋙ Ψ) ⋙ π)) p _ _ _ y σ rfl s hx)).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (congrArg (· ≫ s.1) (span_points hω F hω' g h σ)).trans (Category.assoc _ _ _)

end SatakeTheory.CoarseFunctor

end
