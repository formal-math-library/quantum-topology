import Canon.Lemmas.MainEquivalence.SlotReadings.PositionReading
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SlotColours

/-!
# Readings at both levels are natural in the labels

The sheaves on the spectral spaces of an operator of Hecke actions with labels are read on local
systems with points, at all positions or at the colours alone.  Both readings, with the map between
them, are natural in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.relabelLevels`: objects at both levels, at other labels.
* `SatakeTheory.MainEquivalence.levelReading_eq_positionReading`: both levels in one reading.
* `SatakeTheory.MainEquivalence.bothReadings`: the readings at both levels.
* `SatakeTheory.MainEquivalence.relabelLevels_bothReadings`: naturality in the labels.
-/

universe w u

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement LanglandsSpectral AlgebraicGeometry SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {O D O₂ : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} O₂] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {G : D ⥤ O₂} {π₂ : O₂ ⥤ FinPtd.{w}} (ι : PositionEmbedding G (Ψ ⋙ π) π₂)
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

/-- The points over the operations at both levels. -/
abbrev bothPoints (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W) :
    nerve (Operation ((CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) ⋙ π)) ⊗ Z ⟶ W :=
  nerveMap (Operation.along (CategoryTheory.Prod.snd (Fin 2) D) (Ψ ⋙ π)) ▷ Z ≫ a

include hω in
theorem bothPoints_operation : bothPoints a ≫ ω =
    fst _ _ ≫ nerveMap (Operation.along (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) π) := by
  rw [Category.assoc, hω, whiskerRight_fst_assoc]
  rfl

include hβ in
theorem bothPoints_base : bothPoints a ≫ β = snd _ _ ≫ b := by
  rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  rfl

/-- The readings at both levels are one reading at kept positions. -/
theorem levelReading_eq_positionReading : levelReading ι p a hω hβ =
    positionReading (Ψ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) ι.atLevels p
      (bothPoints_operation a hω) (bothPoints_base a hβ) := by
  have h : levelPoints ι a =
      keptPoints (Ψ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) ι.atLevels (bothPoints a) := by
    refine Eq.trans ?_ (lift_whiskerRight_assoc _ _ _ _).symm
    rfl
  unfold levelReading positionReading
  congr 1

end

open CommonSlots

section

variable {m n : ℕ} (φ : Fin m → Fin n)

/-- The functor of a map of labels, at both levels. -/
abbrev relabelBoth : Fin 2 × CommonSlots.{w} (Fin m) ⥤ Fin 2 × CommonSlots.{w} (Fin n) :=
  (𝟭 (Fin 2)).prod (relabel φ)

/-- The positions at both levels do not depend on the labels. -/
theorem relabelBoth_levels : relabelBoth φ ⋙ (colourPositions.{u} (Fin n)).levels =
    (colourPositions.{u} (Fin m)).levels := by
  refine Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨g, f⟩
    match i, j, g with
    | 0, 0, g => rfl
    | 0, 1, g => rfl
    | 1, 1, g => rfl

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- Objects over operators with labels at both levels, at other labels. -/
abbrev relabelLevels : pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) _ ⋙
      forget.{u + 1} (Fin m))) (spectralFamily.proj X W) ⟶
    pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) _ ⋙ forget.{u + 1} (Fin n)))
      (spectralFamily.proj X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (relabelBoth φ)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- The points over the operations at both levels are natural in the labels. -/
theorem relabel_bothPoints :
    nerveMap (Operation.along (relabelBoth φ) ((CategoryTheory.Prod.snd (Fin 2) _ ⋙
      forget.{u + 1} (Fin n)) ⋙ HeckeActionOperad.toFinPtd)) ▷ _ ≫ bothPoints (points x₀ W n) =
    _ ◁ relabelSystems X W φ ≫ bothPoints (points x₀ W m) := by
  have h := congrArg (nerveMap (Operation.along (CategoryTheory.Prod.snd (Fin 2) _)
    (forget.{u + 1} (Fin m) ⋙ HeckeActionOperad.toFinPtd)) ▷ _ ≫ ·) (relabel_points x₀ W φ)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ points x₀ W m)
      (MonoidalCategory.whisker_exchange _ _).symm).trans (Category.assoc _ _ _))

end

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- Sheaves on spectral spaces, read on local systems with points, at all positions or at the
colours alone. -/
def bothReadings (n : ℕ) : pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) _ ⋙
      forget.{u + 1} (Fin n))) (spectralFamily.proj X W) ⟶
    constantFamily (systemAlgebras X W n) (moduleFamilyProj k) :=
  levelReading (colourPositions (Fin n)) (moduleFamilyProj k) (points x₀ W n)
    (points_toOperation x₀ W n) (points_algebra x₀ W n)

variable {m n : ℕ}

/-- **The readings at both levels are natural in the labels.** -/
theorem relabelLevels_bothReadings (φ : Fin m → Fin n) :
    relabelLevels φ W ≫ bothReadings x₀ W n = bothReadings x₀ W m ≫
      constantFamily.pullback (systemAlgebras X W m) (moduleFamilyProj k)
        (relabelSystems X W φ) (Prestack.dgPointsMap_algebra _) := by
  have key (l : ℕ) : bothReadings x₀ W l = _ := levelReading_eq_positionReading
    (p := moduleFamilyProj k) (colourPositions (Fin l)) (points x₀ W l)
    (points_toOperation x₀ W l) (points_algebra x₀ W l)
  rw [key, key]
  have h : bothPoints (points x₀ W m) ≫ _ = fst _ _ ≫ nerveMap (Operation.along (relabelBoth φ ⋙
      CategoryTheory.Prod.snd (Fin 2) _ ⋙ forget.{u + 1} (Fin n)) HeckeActionOperad.toFinPtd) :=
    bothPoints_operation _ (points_toOperation x₀ W m)
  have sq := positionReading_square (p := moduleFamilyProj k)
    (Ψ := CategoryTheory.Prod.snd (Fin 2) _ ⋙ forget.{u + 1} (Fin n))
    (colourPositions (Fin n)).atLevels (bothPoints_operation _ (points_toOperation x₀ W n))
    (bothPoints_base _ (points_algebra x₀ W n)) (relabelBoth φ) h
    (bothPoints_base _ (points_algebra x₀ W m)) (relabelSystems X W φ)
    (Prestack.dgPointsMap_algebra _) (relabel_bothPoints φ x₀ W)
  have h' : ∀ x, HEq (((colourPositions.{u} (Fin n)).atLevels.along (relabelBoth φ)).toFun x)
      ((colourPositions.{u} (Fin m)).atLevels.toFun x) := by
    rintro ⟨i, x⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  let κ : PositionEmbedding (relabelBoth φ ⋙ (colourPositions.{u} (Fin n)).levels)
    ((CategoryTheory.Prod.snd (Fin 2) _ ⋙ forget.{u + 1} (Fin m)) ⋙ HeckeActionOperad.toFinPtd)
      (𝟭 FinPtd) := (colourPositions (Fin n)).atLevels.along (relabelBoth φ)
  have e := positionReading_congr (p := moduleFamilyProj k) κ
    (bothPoints_operation _ (points_toOperation x₀ W m))
    (bothPoints_base _ (points_algebra x₀ W m))
    (colourPositions (Fin m)).atLevels (relabelBoth_levels φ) h'
  exact sq.trans (congrArg (· ≫ _) e)

end

end SatakeTheory.MainEquivalence

end
