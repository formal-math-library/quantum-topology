import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ChangedValues
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Maps of families over a span keep edges with universal values

An edge of a family on correspondences goes under the map of families over a span of operators to
an edge with universal values as soon as it has them and, for each output, either the maps of points
over the operation and over the output are equivalences of sections or the points of both families
move to the output along equivalences.

## Main definitions and results

* `SatakeTheory.keptPoints`: the map of points over an operation with kept output.
* `SatakeTheory.isUniversalEdge_span`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁}
  {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
  (hω : α ≫ ω₁ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
  (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂)

/-- The map of points over an operation with kept output. -/
def keptPoints (κ : KeptOperation ι) :
    operationPoints ω₂ ((KeptOperation.toKept ι).obj κ) ⟶
      operationPoints ω₁ ((KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁).obj κ) :=
  pullback.lift (pullback.fst _ _)
    (pullback.lift (SSet.const (nerveEquiv.symm κ)) (pullback.snd _ _) (by
      refine Eq.trans ?_ pullback.condition
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.comp_const _ _).symm)
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)) ≫ α) (by
    rw [Category.assoc, hω, pullback.lift_fst_assoc]
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

include hβ in
/-- It keeps the base. -/
theorem keptPoints_base (κ : KeptOperation ι) :
    keptPoints ι α hω κ ≫ operationPoints.base ω₁ β₁ _ = operationPoints.base ω₂ β₂ _ := by
  refine (pullback.lift_snd_assoc _ _ _ β₁).trans ?_
  rw [Category.assoc, hβ, pullback.lift_snd_assoc]

/-- It is the change of a part. -/
theorem partChange_span {n : ℕ} (σ : ComposableArrows O n) (z : SubOperation π₂ (σ ⋙ Ψ₂)) :
    partChange (partPoints.span ι α hω σ) (SubOperation.span ι σ) (partPoints.span_fst ι α hω σ) z =
      keptPoints ι α hω ((SubOperation.toKeptOperation ι σ).obj z) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  refine (congrArg (toPoints ω₂ (σ ⋙ Ψ₂) z ≫ ·) (partPoints.span_snd ι α hω σ)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)))
  · refine (Category.assoc _ _ _).trans ((congrArg (toPoints ω₂ (σ ⋙ Ψ₂) z ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ nerveMap (SubOperation.toKeptOperation ι σ)) (pullback.lift_fst _ _ _)).trans ?_)))
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · exact (Category.assoc _ _ _).trans ((congrArg (toPoints ω₂ (σ ⋙ Ψ₂) z ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((toPoints_snd z).trans (pullback.lift_snd _ _ _).symm))

variable [Quasicategory B]

/-- **Maps of families over a span keep edges with universal values** when for each output the
points of both families over the operation and over the output have equivalent sections or the
points of both families move to the output along equivalences of sections. -/
theorem isUniversalEdge_span (hq : IsCoCartesianFamily p) (hW₁ : leftFibrations (lift ω₁ β₁))
    (hW₂ : leftFibrations (lift ω₂ β₂))
    {e : (pullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)) _⦋1⦌}
    (he : IsUniversalEdge ω₁ β₁ p
      ((pullback.snd (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app _ e))
    {σ : ComposableArrows O 1}
    (hσ : (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app _ e = σ)
    (h : ∀ c : Fin (π₂.obj ((σ ⋙ Ψ₂).obj 1)).card,
      (∀ z : SubOperation π₂ (σ ⋙ Ψ₂), z = startPart c ∨ z = endPart c →
        (sectionsFunctor p (keptPoints ι α hω ((SubOperation.toKeptOperation ι σ).obj z))
          (keptPoints_base ι α hω hβ _)).IsEquivalence) ∨
      (∃ T : PartTransport ω₂ β₂ (pushHom c), (T.pullFunctor p).IsEquivalence) ∧
        ∃ T : PartTransport ω₁ β₁ ((SubOperation.span ι σ).map (pushHom c)),
          (T.pullFunctor p).IsEquivalence) :
    IsUniversalEdge ω₂ β₂ p ((correspondenceFamily.span ι p α hω hβ).app _ e) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨⟨τ, s, hs⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ₁)
    (correspondenceFamily.proj ω₁ β₁ p)).app _ e = x := ⟨_, rfl⟩
  have hτ := CorrespondenceSimplex.fst_comp p e
  rw [hσ, hx] at hτ
  change σ ⋙ Ψ₁ = τ at hτ
  subst hτ
  rw [hx] at he
  rw [correspondenceFamily.span_app ι p α hω hβ e σ hσ ⟨s, hs⟩ hx]
  intro c
  have hu : IsUniversalValue hs ((SubOperation.span ι σ).map (pushHom c)) (𝟙 _) :=
    he (ι.toFun _ c)
  have hb : partPoints.span ι α hω σ ≫ pullback.snd _ _ ≫ β₁ = pullback.snd _ _ ≫ β₂ := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) hβ).trans (pullback.lift_snd_assoc _ _ _ _)
  obtain h | ⟨⟨T, hT⟩, T', hT'⟩ := h c
  · have key : ∀ z : SubOperation π₂ (σ ⋙ Ψ₂), z = startPart c ∨ z = endPart c →
        (sectionsFunctor p (partChange (partPoints.span ι α hω σ) (SubOperation.span ι σ)
          (partPoints.span_fst ι α hω σ) z) (partChange_base _ _ _ hb z)).IsEquivalence :=
      fun z hz => (congrArg CategoryTheory.Functor.IsEquivalence (sectionsFunctor_congr p
        (partChange_span ι α hω σ z) _ (keptPoints_base ι α hω hβ _))).mpr (h z hz)
    have := key _ (Or.inl rfl)
    have := key _ (Or.inr rfl)
    refine isUniversalValue_of_isEquivalence_partChange (partPoints.span ι α hω σ)
      (SubOperation.span ι σ) (partPoints.span_fst ι α hω σ) hb (SubOperation.keep_toFinPtd ι σ)
      (hs.comp_span ι p α hω hβ) hs rfl hq hW₂ hW₁ (𝟙 _) ?_
    rw [Category.comp_id]
    have hid : ∀ {b : FinPtd.{w}} (e : (SubOperation.toFinPtd (σ ⋙ Ψ₁)).obj _ = b),
        IsUniversalValue hs ((SubOperation.span ι σ).map (pushHom c)) (eqToHom e) := by
      rintro _ rfl
      exact hu
    exact hid _
  · exact isUniversalValue_of_isEquivalence_pullFunctor (partPoints.span ι α hω σ)
      (SubOperation.span ι σ) (partPoints.span_fst ι α hω σ) hb (SubOperation.keep_toFinPtd ι σ)
      (hs.comp_span ι p α hω hβ) hs rfl hq hW₁ T T' (𝟙 _) hu

end SatakeTheory
