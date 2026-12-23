import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.CommonLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares
import Canon.Lemmas.SatakeTheory.Existence.ReverseFamily

/-!
# Readings of families that do not see the orders of operations

Let a family on correspondences over the factorisation operad have an involution that turns the
orders of operations round.  If the points of a space over the operations between colours with
labels do not see these orders, then the reading of the family at these points does not see the
involution.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pullback_familyReading`: readings of pulled back families.
* `SatakeTheory.MainEquivalence.reverseCommon`: colours with labels, with the orders turned round.
* `SatakeTheory.MainEquivalence.reverse_familyReading`: readings do not see the orders.
-/

universe w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement SatakeTheory.CoarseFunctor
open FactorisationOperad (toFinPtd)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Pullback

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {B E W W' Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {b : Z ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W'}
  (hω : a ≫ ω' = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β' = snd _ _ ≫ b)
  (g : W' ⟶ W) (hg : g ≫ ω = ω') (hgβ : g ≫ β = β')
  (hω' : (a ≫ g) ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π))
  (hβ' : (a ≫ g) ≫ β = snd _ _ ≫ b)

/-- The points over the parts of a chain, for points moved along a map. -/
theorem span_map {n : ℕ} (σ : ComposableArrows D n) :
    partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points a)
        (familyReading.points_operation a hω) σ ≫ partPoints.map g hg (σ ⋙ Ψ) =
      partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points (a ≫ g))
        (familyReading.points_operation (a ≫ g) hω') σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ Ψ))) (g := ω) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((partPoints.span_fst _ _ _ _).trans (partPoints.span_fst _ _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (partPoints.span_snd _ _ _ _)).trans
        (Eq.trans ?_ (partPoints.span_snd _ _ _ _).symm))))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- Readings of pulled back families. -/
theorem pullback_familyReading :
    pullback.lift (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p))
        (pullback.snd _ _ ≫ correspondenceFamily.pullback p g hg hgβ)
        (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·)
          (correspondenceFamily.pullback_proj p g hg hgβ)).symm.trans
            (Category.assoc _ _ _).symm)) ≫ familyReading p a hω hβ =
      familyReading p (a ≫ g) hω' hβ' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows D d.unop.len :=
    (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ)
    (correspondenceFamily.proj ω β p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ Ψ = τ at hσ
  subst hσ
  let L := pullback.lift (f := nerveMap Ψ) (g := correspondenceFamily.proj ω' β' p)
    (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p))
    (pullback.snd _ _ ≫ correspondenceFamily.pullback p g hg hgβ)
    (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·)
      (correspondenceFamily.pullback_proj p g hg hgβ)).symm.trans (Category.assoc _ _ _).symm))
  have L₁ : L ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have L₂ : L ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ correspondenceFamily.pullback p g hg hgβ := pullback.lift_snd _ _ _
  have h₁ : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω' β' p)).app d (L.app d y) =
      σ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y
  have h₂ : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω' β' p)).app d (L.app d y) =
      (⟨σ ⋙ Ψ, partPoints.map g hg (σ ⋙ Ψ) ≫ s.1, s.2.comp_map p g hg hgβ⟩ :
        CorrespondenceSimplex ω' β' p d) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans
      (congrArg ((correspondenceFamily.pullback p g hg hgβ).app d) hx)
  refine (correspondenceFamily.span_app (allPositions (Ψ ⋙ π)) p _ _
    (familyReading.points_base a hβ) (L.app d y) σ h₁ ⟨_, s.2.comp_map p g hg hgβ⟩ h₂).trans
      (Eq.trans ?_ (correspondenceFamily.span_app (allPositions (Ψ ⋙ π)) p _ _
        (familyReading.points_base (a ≫ g) hβ') y σ rfl s hx).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.1) (span_map hω g hg hω' σ))

end Pullback

/-- Colours with labels, with the orders of the operations turned round. -/
@[simps obj]
def reverseCommon (ι : Type) : CommonLabels.{w} ι ⥤ CommonLabels.{w} ι where
  obj x := x
  map f := ⟨reverseOrders.map f.1, f.2⟩
  map_comp f g := Subtype.ext (reverseOrders.map_comp f.1 g.1)

/-- The operations between colours with labels, with their orders turned round. -/
def reverseAlong (ι : Type) : Operation (CommonLabels.forget.{w} ι ⋙ toFinPtd) ⥤
    Operation (CommonLabels.forget.{w} ι ⋙ toFinPtd) :=
  Operation.along (reverseCommon ι) (CommonLabels.forget ι ⋙ toFinPtd)

section Reverse

variable {ι : Type} {B E W Z : SSet.{w}} {ω : W ⟶ nerve FactorisationOperation.{w}} {β : W ⟶ B}
  {b : Z ⟶ B} (p : E ⟶ B ⊗ NFin.{w}) {g : W ⟶ W} (hg : g ≫ ω = ω ≫ nerveMap reverseOperation)
  (hgβ : g ≫ β = β)
  {a : nerve (Operation (CommonLabels.forget.{w} ι ⋙ toFinPtd)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along (CommonLabels.forget ι) toFinPtd))
  (hβ : a ≫ β = snd _ _ ≫ b)
  (h : nerveMap (reverseAlong ι) ▷ Z ≫ a ≫ g = a)

include h in
/-- The points over the parts of a chain that is turned round. -/
theorem span_reversePoints {n : ℕ} (σ : ComposableArrows (CommonLabels.{w} ι) n) :
    partPoints.span (allPositions (CommonLabels.forget ι ⋙ toFinPtd)) (familyReading.points a)
        (familyReading.points_operation a hω) (σ ⋙ reverseCommon ι) ≫
          reversePoints g hg (σ ⋙ CommonLabels.forget ι) =
      partPoints.span (allPositions (CommonLabels.forget ι ⋙ toFinPtd)) (familyReading.points a)
        (familyReading.points_operation a hω) σ := by
  let Ψ := CommonLabels.forget.{w} ι
  let F := reverseCommon.{w} ι
  have key (S : partPoints (constantOperations Z) (σ ⋙ Ψ ⋙ toFinPtd) ⟶
        partPoints (π := toFinPtd) ω ((σ ⋙ Ψ) ⋙ reverseOrders))
      (R : partPoints (π := toFinPtd) ω ((σ ⋙ Ψ) ⋙ reverseOrders) ⟶
        partPoints (π := toFinPtd) ω (σ ⋙ Ψ))
      (S₀ : partPoints (constantOperations Z) (σ ⋙ Ψ ⋙ toFinPtd) ⟶
        partPoints (π := toFinPtd) ω (σ ⋙ Ψ))
      (h₁ : S ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        nerveMap (SubOperation.span (allPositions (Ψ ⋙ toFinPtd)) (σ ⋙ F)))
      (h₂ : S ≫ pullback.snd _ _ = lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation
        _ (σ ⋙ F) ⋙ KeptOperation.toWhole (allPositions (Ψ ⋙ toFinPtd)))) (pullback.snd _ _ ≫
          snd _ _) ≫ a)
      (h₃ : R ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        nerveMap (partImage (G := reverseOrders) (π := toFinPtd) ((σ ⋙ Ψ) ⋙ reverseOrders)))
      (h₄ : R ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g)
      (h₅ : S₀ ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        nerveMap (SubOperation.span (allPositions (Ψ ⋙ toFinPtd)) σ))
      (h₆ : S₀ ≫ pullback.snd _ _ = lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation
        _ σ ⋙ KeptOperation.toWhole (allPositions (Ψ ⋙ toFinPtd)))) (pullback.snd _ _ ≫
          snd _ _) ≫ a) : S ≫ R = S₀ := by
    refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ Ψ))) (g := ω) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (S ≫ ·) h₃).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _) h₁).trans ?_)))
      exact Eq.trans (by rfl) h₅.symm
    · refine (Category.assoc _ _ _).trans ((congrArg (S ≫ ·) h₄).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h₂).trans (Eq.trans ?_ h₆.symm))))
      have e := congrArg (lift (pullback.fst (nerveMap (SubOperation.toOperation
        (σ ⋙ Ψ ⋙ toFinPtd))) (constantOperations Z) ≫ nerveMap (SubOperation.toKeptOperation
          _ σ ⋙ KeptOperation.toWhole (allPositions (Ψ ⋙ toFinPtd)))) (pullback.snd _ _ ≫
            snd _ _) ≫ ·) h
      simp only [lift_whiskerRight_assoc] at e
      exact e
  exact key _ _ _ (partPoints.span_fst _ _ _ _)
    ((partPoints.span_snd _ _ _ _).trans (toKept_points a (σ ⋙ F))) (partPointsImage_fst _ _ _)
    (partPointsImage_snd _ _ _) (partPoints.span_fst _ _ _ _)
    ((partPoints.span_snd _ _ _ _).trans (toKept_points a σ))

include h in
/-- **Readings do not see the orders of operations** if the points do not. -/
theorem reverse_familyReading :
    pullback.lift (pullback.fst (nerveMap (CommonLabels.forget ι))
          (correspondenceFamily.proj ω β p) ≫ nerveMap (reverseCommon ι))
        (pullback.snd _ _ ≫ reverseFamily p g hg hgβ)
        ((Category.assoc _ _ _).trans ((congrArg (· ≫ nerveMap reverseOrders)
          pullback.condition).trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm))) ≫
        familyReading p a hω hβ =
      familyReading p a hω hβ := by
  let Ψ := CommonLabels.forget.{w} ι
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows (CommonLabels.{w} ι) d.unop.len :=
    (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ)
    (correspondenceFamily.proj ω β p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ Ψ = τ at hσ
  subst hσ
  let L := pullback.lift (f := nerveMap Ψ) (g := correspondenceFamily.proj ω β p)
    (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p) ≫ nerveMap (reverseCommon ι))
    (pullback.snd _ _ ≫ reverseFamily p g hg hgβ)
    ((Category.assoc _ _ _).trans ((congrArg (· ≫ nerveMap reverseOrders)
      pullback.condition).trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)))
  have L₁ : L ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (reverseCommon ι) :=
    pullback.lift_fst _ _ _
  have L₂ : L ≫ pullback.snd _ _ = pullback.snd _ _ ≫ reverseFamily p g hg hgβ :=
    pullback.lift_snd _ _ _
  have hs : IsCorrespondenceSection ω β p ((σ ⋙ Ψ) ⋙ reverseOrders)
      (reversePoints g hg (σ ⋙ Ψ) ≫ s.1) :=
    isCorrespondenceSection_image (G := reverseOrders) (π := toFinPtd) (ω' := ω)
      (σ := (σ ⋙ Ψ) ⋙ reverseOrders) p g hg hgβ s.2
  have h₁ : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d (L.app d y) =
      σ ⋙ reverseCommon ι :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y
  have h₂ : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d (L.app d y) =
      (⟨(σ ⋙ Ψ) ⋙ reverseOrders, reversePoints g hg (σ ⋙ Ψ) ≫ s.1, hs⟩ :
        CorrespondenceSimplex ω β p d) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans
      (congrArg ((reverseFamily p g hg hgβ).app d) hx)
  refine (correspondenceFamily.span_app (allPositions (Ψ ⋙ toFinPtd)) p _ _
    (familyReading.points_base a hβ) (L.app d y) (σ ⋙ reverseCommon ι) h₁ ⟨_, hs⟩ h₂).trans
      (Eq.trans ?_ (correspondenceFamily.span_app (allPositions (Ψ ⋙ toFinPtd)) p _ _
        (familyReading.points_base a hβ) y σ rfl s hx).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.1) (span_reversePoints hg hω h σ))

end Reverse

end SatakeTheory.MainEquivalence
