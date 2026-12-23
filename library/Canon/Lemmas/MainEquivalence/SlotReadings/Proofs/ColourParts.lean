import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourPoints
import Canon.Lemmas.MainEquivalence.SlotReadings.LevelReading

/-!
# The points over the parts of chains, at colours

A chain of operators of Hecke actions with labels has colours.  The points over its parts that end
at colours are the points over the parts of the chain of colours, after the restriction to the
formal neighbourhoods of the tuples.

## Main definitions and results

* `SatakeTheory.MainEquivalence.levelPart`: the points over the parts of a chain that end at colours.
* `SatakeTheory.MainEquivalence.levelPart_eq`: they are points over the parts of the colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) (n : ℕ)

variable {m : ℕ} (σ : ComposableArrows (CommonSlots.{u + 1} (Fin (n + 1))) m)

/-- The points over the parts of a chain, at the colours. -/
abbrev levelPart :
    partPoints (constantOperations (Prestack.dgPoints (localSystemsWithTuples X W
        (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}))
      ((σ ⋙ Prod.sectR (1 : Fin 2) (CommonSlots.{u + 1} (Fin (n + 1)))) ⋙
        (colourPositions.{u} (Fin (n + 1))).levels) ⟶
    partPoints (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W) (σ ⋙ forget (Fin (n + 1))) :=
  partPoints.span (Ψ₁ := CategoryTheory.Prod.snd (Fin 2) (CommonSlots.{u + 1} (Fin (n + 1))) ⋙
        forget (Fin (n + 1)))
        (π₁ := HeckeActionOperad.toFinPtd) (colourPositions (Fin (n + 1))).atLevels
          (levelPoints _ (points x₀ W (n + 1)))
            (levelPoints_operation _ _ (points_toOperation x₀ W (n + 1)))
              (σ ⋙ Prod.sectR (1 : Fin 2) (CommonSlots.{u + 1} (Fin (n + 1))))

variable (X) in
/-- The points over the colours of a chain among those over the chain. -/
abbrev colourPart :
    partPoints (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W) ((σ ⋙ colours) ⋙ CommonLabels.forget (Fin (n + 1))) ⟶
    partPoints (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W) (σ ⋙ forget (Fin (n + 1))) :=
  partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
            (spectralFamily.colourPoints_toOperation X W) (σ ⋙ forget _)

variable (X) in
/-- The tuples over the colours of a chain. -/
abbrev tuplePart :
    partPoints (constantOperations
        (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}))
      ((σ ⋙ colours) ⋙ CommonLabels.forget (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd) ⟶
    partPoints (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W) ((σ ⋙ colours) ⋙ CommonLabels.forget (Fin (n + 1))) :=
  partPoints.span (Ψ₁ := CommonLabels.forget (Fin (n + 1))) (π₁ := FactorisationOperad.toFinPtd)
    (allPositions (CommonLabels.forget (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd))
            (familyReading.points (commonPoints X W n))
              (familyReading.points_operation _ (commonPoints_toOperation X W n)) (σ ⋙ colours)

variable (X) in
/-- The tuples without their modules. -/
abbrev restrictPart :
    partPoints (constantOperations (Prestack.dgPoints (localSystemsWithTuples X W
        (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}))
      ((σ ⋙ Prod.sectR (1 : Fin 2) (CommonSlots.{u + 1} (Fin (n + 1)))) ⋙
        (colourPositions.{u} (Fin (n + 1))).levels) ⟶
    partPoints (constantOperations (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) :
        SSet.{u + 1}))
      ((σ ⋙ colours) ⋙ CommonLabels.forget (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd) :=
  partPoints.map (nerve (Operation (𝟭 FinPtd)) ◁
      Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n))) (whiskerLeft_fst _ _)
    ((σ ⋙ colours) ⋙ CommonLabels.forget (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd)

variable (X) in
/-- The points over the parts of a chain at the colours, as points at operations whose output is a
colour. -/
abbrev colourChain :
    partPoints (constantOperations (Prestack.dgPoints (localSystemsWithTuples X W
        (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}))
      ((σ ⋙ Prod.sectR (1 : Fin 2) (CommonSlots.{u + 1} (Fin (n + 1)))) ⋙
        (colourPositions.{u} (Fin (n + 1))).levels) ⟶
    nerve (KeptOperation (colourPositions.{u} (Fin (n + 1)))) ⊗
      (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) :=
  lift (pullback.fst _ _ ≫ nerveMap (SubOperation.keep (allPositions (CommonLabels.forget _ ⋙
      FactorisationOperad.toFinPtd)) (σ ⋙ colours) ⋙
        SubOperation.toKeptOperation (colourPositions (Fin (n + 1))) σ))
    (pullback.snd _ _ ≫ snd _ _)

variable (X) in
/-- The points over the colours of a chain, at kept operations. -/
abbrev keptPart :
    partPoints (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W) ((σ ⋙ colours) ⋙ CommonLabels.forget (Fin (n + 1))) ⟶
    pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W) :=
  partPoints.toKept algebraEmbedding (σ ⋙ forget (Fin (n + 1)))

/-- The restrictions of these points. -/
theorem colourChain_points : colourChain X W n σ ≫ slotColourPoints X W n =
    restrictPart X W n σ ≫ tuplePart X W n σ ≫ keptPart X W n σ := by
  have h₁ : restrictPart X W n σ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : tuplePart X W n σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap
    (SubOperation.span (allPositions _) (σ ⋙ colours)) := partPoints.span_fst _ _ _ _
  have h₁' : restrictPart X W n σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫
    nerve (Operation (𝟭 FinPtd)) ◁ Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)) :=
    pullback.lift_snd _ _ _
  have h₂' : tuplePart X W n σ ≫ pullback.snd _ _ =
    partPoints.toKept (allPositions _) (σ ⋙ colours) ≫ familyReading.points (commonPoints X W n) :=
    partPoints.span_snd _ _ _ _
  have h₃ : keptPart X W n σ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation algebraEmbedding (σ ⋙ forget _)) :=
    pullback.lift_fst _ _ _
  have h₃' : keptPart X W n σ ≫ pullback.snd _ _ =
    pullback.snd _ _ := pullback.lift_snd _ _ _
  refine pullback.hom_ext ?_ ?_
  · have key : ∀ {P Q R S A B C D : SSet.{u + 1}} {r : P ⟶ Q} {t : Q ⟶ R} {c : R ⟶ S} {p : P ⟶ A}
        {q : Q ⟶ A} {r' : R ⟶ B} {s' : S ⟶ C} {f : A ⟶ B} {g : B ⟶ C} {a : A ⟶ D} {b : D ⟶ C}
        {l : P ⟶ D}
        (_ : r ≫ q = p) (_ : t ≫ r' = q ≫ f) (_ : c ≫ s' = r' ≫ g) (_ : l = p ≫ a)
        (_ : f ≫ g = a ≫ b), l ≫ b = (r ≫ t ≫ c) ≫ s' := by
      rintro P Q R S A B C D r t c _ q r' s' f g a b _ rfl h h' rfl e
      simp only [Category.assoc, h', reassoc_of% h, e]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact key h₁ h₂ h₃ (lift_fst _ _) rfl
  · have h₄ := toKept_points (commonPoints X W n) (σ ⋙ colours)
    have h₅ : colourChain X W n σ ≫ (nerveMap (KeptOperation.toKept
          (colourPositions.{u} (Fin (n + 1)))) ⊗ₘ
            Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n))) =
        restrictPart X W n σ ≫ lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation _
          (σ ⋙ colours) ⋙ KeptOperation.toWhole (allPositions (CommonLabels.forget (Fin (n + 1)) ⋙
            FactorisationOperad.toFinPtd)))) (pullback.snd _ _ ≫ snd _ _) := by
      have key : ∀ {P Q A D N Z Z' : SSet.{u + 1}} {r : P ⟶ Q} {p : P ⟶ A} {q : Q ⟶ A} {a : A ⟶ D}
          {b : D ⟶ N} {c : A ⟶ N} {z : P ⟶ Z} {g : Z ⟶ Z'} {z' : Q ⟶ Z'} (_ : r ≫ q = p)
          (_ : a ≫ b = c) (_ : z ≫ g = r ≫ z'),
          lift (p ≫ a) z ≫ (b ⊗ₘ g) = r ≫ lift (q ≫ c) z' := by
        rintro P Q A D N Z Z' r _ q a b _ z g z' rfl rfl h
        rw [lift_map, comp_lift, h, Category.assoc, Category.assoc]
      refine key h₁ rfl ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ snd _ _) h₁')).symm)
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_snd _ _))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ commonPoints X W n) h₅)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (restrictPart X W n σ ≫ ·)
      (h₄.symm.trans h₂'.symm)).trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (restrictPart X W n σ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (tuplePart X W n σ ≫ ·) h₃')))).symm

/-- The points over the parts of the colours of a chain. -/
theorem levelPart_eq : levelPart x₀ W n σ =
    restrictPart X W n σ ≫ tuplePart X W n σ ≫ colourPart X W n σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ forget (Fin (n + 1)))))
    (g := pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W) ((partPoints.span_fst _ _ _ _).trans ?_)
        ((partPoints.span_snd _ _ _ _).trans ?_)
  · have key : ∀ {P Q R S A B C : SSet.{u + 1}} {r : P ⟶ Q} {t : Q ⟶ R} {c : R ⟶ S} {p : P ⟶ A}
        {q : Q ⟶ A} {r' : R ⟶ B} {s' : S ⟶ C} {f : A ⟶ B} {g : B ⟶ C} (_ : r ≫ q = p)
        (_ : t ≫ r' = q ≫ f) (_ : c ≫ s' = r' ≫ g), (r ≫ t ≫ c) ≫ s' = p ≫ f ≫ g := by
      rintro P Q R S A B C r t c _ q r' s' f g rfl h h'
      rw [Category.assoc, Category.assoc, h', reassoc_of% h, Category.assoc]
    have h₁ : restrictPart X W n σ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have h₂ : tuplePart X W n σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap
      (SubOperation.span (allPositions _) (σ ⋙ colours)) := partPoints.span_fst _ _ _ _
    have h₃ : colourPart X W n σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap
      (SubOperation.keep algebraEmbedding (σ ⋙ forget _)) := partPoints.keep_fst _ _ _ _
    exact (key h₁ h₂ h₃).symm
  · refine (toKept_levelPoints _ (points x₀ W (n + 1)) _).trans ?_
    have h₀ : lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation _
          (σ ⋙ Prod.sectR (1 : Fin 2) (CommonSlots.{u + 1} (Fin (n + 1)))) ⋙
            levelOperation (Ψ := forget (Fin (n + 1))) (π := HeckeActionOperad.toFinPtd)
              (colourPositions.{u} (Fin (n + 1))))) (pullback.snd _ _ ≫ snd _ _) =
        colourChain X W n σ ≫
          nerveMap (KeptOperation.toWhole (colourPositions.{u} (Fin (n + 1)))) ▷ _ :=
      (lift_whiskerRight _ _ _).symm
    refine (congrArg (· ≫ points x₀ W (n + 1)) h₀).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (colourChain X W n σ ≫ ·) (points_colour x₀ W n)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spectralFamily.colourPoints X W)
      (colourChain_points W n σ)).trans ?_)
    have h₁ : colourPart X W n σ ≫ pullback.snd _ _ =
      keptPart X W n σ ≫ spectralFamily.colourPoints X W := partPoints.keep_snd _ _ _ _
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (restrictPart X W n σ ≫ ·) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (tuplePart X W n σ ≫ ·) h₁.symm).trans
      (Category.assoc _ _ _).symm)

end SatakeTheory.MainEquivalence

end
