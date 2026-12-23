import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanAlong

/-!
# Readings at some of the positions

The sections of a family on correspondences are read at the points of one space, at some of the
positions.  These readings are natural in the operators and in the space.

## Main definitions and results

* `SatakeTheory.MainEquivalence.positionReading`: the map of families.
* `SatakeTheory.MainEquivalence.positionReading_square`: naturality.
-/

universe w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O D D' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D'] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {Φ : D ⥤ FinPtd.{w}} (κ : PositionEmbedding Φ (Ψ ⋙ π) (𝟭 FinPtd.{w}))
  {B E W Z Z' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {b' : Z' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)

/-- The points of a space over the operations with kept output. -/
def keptPoints : pullback (nerveMap (KeptOperation.toKept κ)) (constantOperations Z) ⟶ W :=
  lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole κ)) (pullback.snd _ _ ≫ snd _ _) ≫ a

variable {a} (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

include hω in
theorem keptPoints_operation : keptPoints κ a ≫ ω = pullback.fst _ _ ≫
    nerveMap (KeptOperation.toWhole κ ⋙ Operation.along Ψ π) := by
  rw [keptPoints, Category.assoc, hω, lift_fst_assoc]
  rfl

include hβ in
theorem keptPoints_base : keptPoints κ a ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
  rw [keptPoints, Category.assoc, hβ, lift_snd_assoc, Category.assoc]

variable (p) in
/-- **The sections of a family at the points of one space**, at the kept positions. -/
def positionReading :
    pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) ⟶ constantFamily b p :=
  correspondenceFamily.span κ p (keptPoints κ a) (keptPoints_operation κ hω)
    (keptPoints_base κ hβ)

variable (a) in
/-- The points over the parts of a chain. -/
theorem toKept_keptPoints {n : ℕ} (σ : ComposableArrows D n) :
    partPoints.toKept κ σ ≫ keptPoints κ a =
      lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation κ σ ⋙
        KeptOperation.toWhole κ)) (pullback.snd _ _ ≫ snd _ _) ≫ a := by
  have h₁ : partPoints.toKept κ σ ≫ pullback.fst _ _ =
      pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ Φ))) (constantOperations Z) ≫
        nerveMap (SubOperation.toKeptOperation κ σ) := pullback.lift_fst _ _ _
  have h₂ : partPoints.toKept κ σ ≫ pullback.snd _ _ =
      pullback.snd (nerveMap (SubOperation.toOperation (σ ⋙ Φ))) (constantOperations Z) :=
    pullback.lift_snd _ _ _
  rw [keptPoints, comp_lift_assoc, reassoc_of% h₁, reassoc_of% h₂]
  rfl

variable (F : D' ⥤ D) {a' : nerve (Operation ((F ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
  (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (F ⋙ Ψ) π)) (hβ' : a' ≫ β = snd _ _ ≫ b')
  (g : Z ⟶ Z') (hg : g ≫ b' = b)
  (h : nerveMap (Operation.along F (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a')

include h in
/-- The points over the parts of the image of a chain. -/
theorem span_keptPoints {n : ℕ} (σ : ComposableArrows D' n) :
    partPoints.span κ (keptPoints κ a) (keptPoints_operation κ hω) (σ ⋙ F) =
      partPoints.map (_ ◁ g) (whiskerLeft_fst _ _) (σ ⋙ F ⋙ Φ) ≫
        partPoints.span (Ψ₁ := F ⋙ Ψ) (π₁ := π) (κ.along F) (keptPoints (Ψ := F ⋙ Ψ) (κ.along F) a')
          (keptPoints_operation (Ψ := F ⋙ Ψ) (κ.along F) hω') σ := by
  have key (M : partPoints (constantOperations Z) (σ ⋙ F ⋙ Φ) ⟶
      partPoints (constantOperations Z') (σ ⋙ F ⋙ Φ))
      (S : partPoints (constantOperations Z') (σ ⋙ F ⋙ Φ) ⟶ partPoints ω (σ ⋙ F ⋙ Ψ))
      (h₁ : M ≫ pullback.fst _ _ = pullback.fst _ _)
      (h₂ : M ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ ◁ g)
      (h₃ : S ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        nerveMap (SubOperation.span (Ψ₁ := F ⋙ Ψ) (π₁ := π) (κ.along F) σ))
      (h₄ : S ≫ pullback.snd _ _ = lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation
        (κ.along F) σ ⋙ KeptOperation.toWhole (κ.along F))) (pullback.snd _ _ ≫ snd _ _) ≫ a') :
      partPoints.span κ (keptPoints κ a) (keptPoints_operation κ hω) (σ ⋙ F) = M ≫ S := by
    refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ F ⋙ Ψ))) (g := ω)
      ((partPoints.span_fst _ _ _ _).trans ?_) ((partPoints.span_snd _ _ _ _).trans ?_)
    · rw [Category.assoc, h₃, reassoc_of% h₁]
      rfl
    · refine (toKept_keptPoints κ a (σ ⋙ F)).trans ?_
      rw [Category.assoc, h₄, comp_lift_assoc, reassoc_of% h₁, reassoc_of% h₂, whiskerLeft_snd]
      have e := congrArg (lift (pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ F ⋙ Φ)))
        (constantOperations Z) ≫ nerveMap (SubOperation.toKeptOperation (κ.along F) σ ⋙
          KeptOperation.toWhole (κ.along F))) (pullback.snd _ _ ≫ snd _ _) ≫ ·) h
      simp only [lift_whiskerRight_assoc, Category.assoc] at e
      exact e
  exact key _ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (partPoints.span_fst _ _ _ _)
    ((partPoints.span_snd _ _ _ _).trans (toKept_keptPoints (Ψ := F ⋙ Ψ) (κ.along F) a' σ))

include h in
/-- **Readings at kept positions are natural** in the operators and in the space. -/
theorem positionReading_square :
    pullback.lift (pullback.fst (nerveMap (F ⋙ Ψ)) (correspondenceFamily.proj ω β p) ≫ nerveMap F)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition) ≫
          positionReading κ p hω hβ =
      positionReading (Ψ := F ⋙ Ψ) (κ.along F) p hω' hβ' ≫ constantFamily.pullback b' p g hg := by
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
  refine (correspondenceFamily.span_app κ p _ _ (keptPoints_base κ hβ) (L.app d y) (σ ⋙ F) h₁ s
    h₂).trans (Eq.trans ?_ (congrArg ((constantFamily.pullback b' p g hg).app d)
      (correspondenceFamily.span_app (Ψ₁ := F ⋙ Ψ) (κ.along F) p _ _ _ y σ rfl s hx)).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (congrArg (· ≫ s.1) (span_keptPoints κ hω F hω' g h σ)).trans (Category.assoc _ _ _)

/-- The readings depend only on the kept positions. -/
theorem positionReading_congr {Φ' : D ⥤ FinPtd.{w}}
    (κ' : PositionEmbedding Φ' (Ψ ⋙ π) (𝟭 FinPtd.{w})) (e : Φ = Φ')
    (e' : ∀ X, HEq (κ.toFun X) (κ'.toFun X)) :
    positionReading κ p hω hβ = positionReading κ' p hω hβ := by
  subst e
  obtain ⟨f, _, _⟩ := κ
  obtain ⟨f', _, _⟩ := κ'
  obtain rfl : f = f' := funext fun X => eq_of_heq (e' X)
  rfl

end SatakeTheory.MainEquivalence

end
