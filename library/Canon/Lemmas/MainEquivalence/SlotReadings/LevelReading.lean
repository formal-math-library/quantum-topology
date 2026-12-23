import Canon.Lemmas.MainEquivalence.SlotReadings.PositionLevels
import Canon.Lemmas.MainEquivalence.SlotReadings.SlotReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares

/-!
# Readings at all positions, and at those that are kept

The sections of a family on correspondences are read at the points of one space.  A functor that
keeps some of the positions gives a second reading, at those positions only.  Both are values of one
map of families, which keeps coCartesian edges.

## Main definitions and results

* `SatakeTheory.MainEquivalence.levelReading`: the map of families at both levels.
* `SatakeTheory.MainEquivalence.isCoCartesianEdge_levelReading`: it keeps coCartesian edges.
* `SatakeTheory.MainEquivalence.atLevel_zero`: at the first level all positions are read.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O D O₂ : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} O₂] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {G : D ⥤ O₂} {π₂ : O₂ ⥤ FinPtd.{w}} (ι : PositionEmbedding G (Ψ ⋙ π) π₂)
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)

/-- The operations at both levels. -/
abbrev levelOperation : KeptOperation ι.atLevels ⥤ Operation (Ψ ⋙ π) :=
  KeptOperation.toWhole ι.atLevels ⋙ Operation.along (CategoryTheory.Prod.snd (Fin 2) D) (Ψ ⋙ π)

/-- The points of the space `Z` over them. -/
def levelPoints : pullback (nerveMap (KeptOperation.toKept ι.atLevels)) (constantOperations Z) ⟶
    W :=
  lift (pullback.fst _ _ ≫ nerveMap (levelOperation ι)) (pullback.snd _ _ ≫ snd _ _) ≫ a

variable (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

include hω in
theorem levelPoints_operation : levelPoints ι a ≫ ω = pullback.fst _ _ ≫
    nerveMap (KeptOperation.toWhole ι.atLevels ⋙
      Operation.along (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) π) := by
  rw [levelPoints, Category.assoc, hω, lift_fst_assoc]
  rfl

include hβ in
theorem levelPoints_base : levelPoints ι a ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
  rw [levelPoints, Category.assoc, hβ, lift_snd_assoc, Category.assoc]

variable (p) in
/-- **Sections at the points of one space, at both levels**: at all positions, or at those that are
kept. -/
def levelReading : pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
    (correspondenceFamily.proj ω β p) ⟶ constantFamily b p :=
  correspondenceFamily.span (Ψ₁ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) (π₁ := π) ι.atLevels p
    (levelPoints ι a) (levelPoints_operation ι a hω) (levelPoints_base ι a hβ)

/-- **The readings at both levels keep coCartesian edges.** -/
theorem isCoCartesianEdge_levelReading [Quasicategory B] (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p)
    {e : (pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
      (correspondenceFamily.proj ω β p)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
      (correspondenceFamily.proj ω β p)) e) :
    IsCoCartesianEdge (constantFamily.proj b p) ((levelReading ι p a hω hβ).app _ e) :=
  isCoCartesianEdge_span _ hW hO (leftFibrations_constantOperations hb)
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp
      hpart _ _ _ he

/-- The points over the parts of a chain. -/
theorem toKept_levelPoints {n : ℕ} (σ : ComposableArrows (Fin 2 × D) n) :
    partPoints.toKept ι.atLevels σ ≫ levelPoints ι a =
      lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation _ σ ⋙ levelOperation ι))
        (pullback.snd _ _ ≫ snd _ _) ≫ a := by
  have h₁ : partPoints.toKept ι.atLevels σ ≫ pullback.fst _ _ =
      pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ ι.levels))) (constantOperations Z) ≫
        nerveMap (SubOperation.toKeptOperation _ σ) := pullback.lift_fst _ _ _
  have h₂ : partPoints.toKept ι.atLevels σ ≫ pullback.snd _ _ =
      pullback.snd (nerveMap (SubOperation.toOperation (σ ⋙ ι.levels))) (constantOperations Z) :=
    pullback.lift_snd _ _ _
  rw [levelPoints, comp_lift_assoc, reassoc_of% h₁, reassoc_of% h₂]
  rfl

variable (Ψ ω β p) in
/-- Objects over the operators at one level. -/
def atLevel (i : Fin 2) : pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) ⟶
    pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)) (correspondenceFamily.proj ω β p) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (Prod.sectR i D)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- At the first level all positions are read. -/
theorem atLevel_zero : atLevel Ψ ω β p 0 ≫ levelReading ι p a hω hβ = familyReading p a hω hβ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows D d.unop.len :=
    (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ)
    (correspondenceFamily.proj ω β p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ Ψ = τ at hσ
  subst hσ
  have L₁ : atLevel Ψ ω β p 0 ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap _ :=
    pullback.lift_fst _ _ _
  have L₂ : atLevel Ψ ω β p 0 ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have h₁ : (pullback.fst (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
      (correspondenceFamily.proj ω β p)).app d ((atLevel Ψ ω β p 0).app d y) =
      σ ⋙ Prod.sectR 0 D :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y
  have h₂ : (pullback.snd (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
      (correspondenceFamily.proj ω β p)).app d ((atLevel Ψ ω β p 0).app d y) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans hx
  refine (correspondenceFamily.span_app (Ψ₁ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) (π₁ := π) _ p
    _ (levelPoints_operation ι a hω) (levelPoints_base ι a hβ) _ (σ ⋙ Prod.sectR 0 D) h₁ s
      h₂).trans (Eq.trans ?_ (correspondenceFamily.span_app (allPositions (Ψ ⋙ π)) p _ _ _ y σ
      rfl s hx).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  refine congrArg (· ≫ s.1) (pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ Ψ)))
    (g := ω) ((partPoints.span_fst _ _ _ _).trans ?_) ((partPoints.span_snd _ _ _ _).trans ?_))
  · exact (partPoints.span_fst (allPositions (Ψ ⋙ π)) (familyReading.points a)
      (familyReading.points_operation a hω) σ).symm
  · exact (toKept_levelPoints ι a _).trans ((toKept_points a σ).symm.trans
      (partPoints.span_snd (allPositions (Ψ ⋙ π)) (familyReading.points a)
        (familyReading.points_operation a hω) σ).symm)

end SatakeTheory.MainEquivalence

end
