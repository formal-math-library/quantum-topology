import Canon.Lemmas.LanglandsTheory.Family.RestrictedValues
import Canon.Lemmas.MainEquivalence.Families.UniversalReadings

/-!
# The readings of objects in one position

The values of an object of a family, read at points, are the values of the object at these points.
So the reading of an object whose chain has one position is the tuple that consists of one section,
its value.

## Main results

* `SatakeTheory.MainEquivalence.constantValues_reading`: the values of a reading.
* `SatakeTheory.MainEquivalence.ofSections_eq_familyReading`,
  `SatakeTheory.MainEquivalence.ofSections_eq_familyReading_end`: the reading of an object in one
  position, and of the end of an arrow to such an object.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Single

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- An object in one position is the single section that has its value. -/
theorem ofSections_eq_of_value {σ : ComposableArrows FinPtd.{w} 0} (hσ : σ.obj 0 = FinPtd.of 1)
    {s : partPoints (constantOperations Z) σ ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
    (c : Fin (σ.obj 0).card)
    {m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hm : m.1 = (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm ⟨0, 0, 0, le_rfl, le_rfl, c⟩)) :
    (constantFamily.ofSections b p).app (op ⦋0⦌) m = ⟨σ, s, hs⟩ := by
  obtain rfl : σ = constChain (FinPtd.of.{w} 1) 0 := ComposableArrows.ext₀ hσ
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg (Sigma.mk _) (Subtype.ext (sectionsToSimplex_eq_of_value hs m hm))

end Single

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

/-- The operation of a part. -/
abbrev partOperation {n : ℕ} (σ : ComposableArrows D n)
    (x : SubOperation (𝟭 FinPtd.{w}) (σ ⋙ Ψ ⋙ π)) : Operation (Ψ ⋙ π) :=
  (SubOperation.toKeptOperation (allPositions (Ψ ⋙ π)) σ ⋙ KeptOperation.toWhole _).obj x

/-- **The values of a reading** are those of the family, read at points. -/
theorem constantValues_reading {n : ℕ} {σ : ComposableArrows D n} {s : partPoints ω (σ ⋙ Ψ) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ Ψ) s)
    (x : SubOperation (𝟭 FinPtd.{w}) (σ ⋙ Ψ ⋙ π)) :
    (constantValues (hs.comp_span (allPositions (Ψ ⋙ π)) p (familyReading.points a)
      (familyReading.points_operation a hω) (familyReading.points_base a hβ))).app (op ⦋0⦌)
        (nerveEquiv.symm x) =
      (sectionsPullback p (readingPoint a hω (partOperation σ x))
        (readingPoint_base a hω hβ _)).app _ (SSet.yonedaEquiv
          (partValue ((SubOperation.span (allPositions (Ψ ⋙ π)) σ).obj x) hs)) := by
  have hα := familyReading.points_operation a hω
  have hΦβ : partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points a) hα σ ≫
      pullback.snd _ _ ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (familyReading.points_base a hβ)).trans
      (pullback.lift_snd_assoc _ _ _ _)
  have hs₁ := hs.comp_span (allPositions (Ψ ⋙ π)) p (familyReading.points a) hα
    (familyReading.points_base a hβ)
  refine (sectionsPullback_partValue hs₁ x).symm.trans ?_
  have h := partValue_partChange (partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points a)
    hα σ) (SubOperation.span (allPositions (Ψ ⋙ π)) σ) (partPoints.span_fst _ _ _ σ) hΦβ
      (SubOperation.keep_toFinPtd (allPositions (Ψ ⋙ π)) σ) hs₁ hs rfl x
  refine (congrArg ((sectionsPullback p _ _).app _) h.symm).trans ?_
  have key : ∀ {f g : Z ⟶ operationPoints ω ((Operation.along Ψ π).obj (partOperation σ x))}
      (hf : f ≫ operationPoints.base ω β _ = b) (hg : g ≫ operationPoints.base ω β _ = b), f = g →
        sectionsPullback p f hf = sectionsPullback p g hg := by
    rintro _ _ _ _ rfl
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((sectionsPullback_comp p _ _ _
    (constantPartPoint_base (b := b) x)).trans (key _ (readingPoint_base a hω hβ _)
      (constantPointsAt_span a hω x))) (op ⦋0⦌)) _

/-- **The reading of an object in one position** is the single section with its value. -/
theorem ofSections_eq_familyReading
    {y : (pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p)) _⦋0⦌} {τ : ComposableArrows D 0}
    (hy : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ y = τ)
    {s : partPoints ω (τ ⋙ Ψ) ⟶ E} (hs : IsCorrespondenceSection ω β p (τ ⋙ Ψ) s)
    (hy' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ y = ⟨τ ⋙ Ψ, s, hs⟩)
    (hτ : π.obj (Ψ.obj (τ.obj 0)) = FinPtd.of 1) (c : Fin (π.obj (Ψ.obj (τ.obj 0))).card)
    {m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hm : m.1 = (sectionsPullback p (readingPoint a hω ⟨τ.obj 0, τ.obj 0, τ.map (𝟙 0), c⟩)
      (readingPoint_base a hω hβ _)).app _
        (SSet.yonedaEquiv (partValue (σ := τ ⋙ Ψ) ⟨0, 0, 0, le_rfl, le_rfl, c⟩ hs))) :
    (constantFamily.ofSections b p).app (op ⦋0⦌) m = (familyReading p a hω hβ).app _ y := by
  have h₁ := correspondenceFamily.span_app (allPositions (Ψ ⋙ π)) p (familyReading.points a)
    (familyReading.points_operation a hω) (familyReading.points_base a hβ) y τ hy ⟨s, hs⟩ hy'
  have h₂ := constantValues_reading a hω hβ hs ⟨0, 0, 0, le_rfl, le_rfl, c⟩
  have h₄ := ofSections_eq_of_value (σ := τ ⋙ Ψ ⋙ π) hτ (hs.comp_span (allPositions (Ψ ⋙ π)) p
    (familyReading.points a) (familyReading.points_operation a hω)
      (familyReading.points_base a hβ)) c (hm.trans h₂.symm)
  exact h₄.trans h₁.symm

/-- The reading of the end of an arrow with one position. -/
theorem ofSections_eq_familyReading_end
    {x y : (pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) : SSet.{w}) _⦋0⦌} (e : Edge x y)
    {σ : ComposableArrows D 1}
    (he : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ e.edge = σ)
    {s : partPoints ω (σ ⋙ Ψ) ⟶ E} (hs : IsCorrespondenceSection ω β p (σ ⋙ Ψ) s)
    (he' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ e.edge =
      ⟨σ ⋙ Ψ, s, hs⟩) (hσ : π.obj (Ψ.obj (σ.obj 1)) = FinPtd.of 1)
    (c : Fin (π.obj (Ψ.obj (σ.obj 1))).card)
    {m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hm : m.1 = (sectionsPullback p (readingPoint a hω (outputOperation π σ 1 c))
      (readingPoint_base a hω hβ _)).app _
        (SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) c) hs))) :
    (constantFamily.ofSections b p).app (op ⦋0⦌) m = (familyReading p a hω hβ).app _ y := by
  let δ : Fin 1 →o Fin 2 := (SimplexCategory.δ (n := 0) 0).toOrderHom
  have h₁ : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ y =
      (σ.whiskerLeft δ.monotone.functor : ComposableArrows D 0) := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he]
    rfl
  have h₂ : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ y =
      ⟨ComposableArrows.whiskerLeft (σ ⋙ Ψ) δ.monotone.functor, _, hs.restrict _ _ _ δ⟩ := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he']
    rfl
  refine ofSections_eq_familyReading a hω hβ h₁ (hs.restrict _ _ _ δ) h₂ hσ c (hm.trans ?_)
  have h₃ := partValue_restrict δ hs ⟨0, 0, 0, le_rfl, le_rfl, c⟩
  exact congrArg (fun z => (sectionsPullback p (readingPoint a hω (outputOperation π σ 1 c))
    (readingPoint_base a hω hβ _)).app _ (SSet.yonedaEquiv z)) h₃.symm

end SatakeTheory.MainEquivalence

end
