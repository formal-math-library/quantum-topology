import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.CorrespondenceHomotopy
import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Maps of families over a span along homotopic maps of spaces

Maps of spaces that are joined by a homotopy over the operations and over the base give naturally
equivalent maps of families over a span of operators.

## Main results

* `SatakeTheory.span_pullback`: the map of families over a span followed by a pullback.
* `SatakeTheory.areNaturallyEquivalentOver_span`: homotopic maps of spaces.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁}
  {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ W₃ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {ω₃ : W₃ ⟶ nerve (Operation π₂)} {β₃ : W₃ ⟶ B} (p : E ⟶ B ⊗ NFin.{w})

/-- A map of spaces over the operations with kept output. -/
def keptMap (g : W₃ ⟶ W₂) (hg : g ≫ ω₂ = ω₃) :
    pullback (nerveMap (KeptOperation.toKept ι)) ω₃ ⟶
      pullback (nerveMap (KeptOperation.toKept ι)) ω₂ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])

/-- **The map of families over a span followed by a pullback** is that of the composite map of
spaces. -/
theorem span_pullback (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
    (hω : α ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂) (g : W₃ ⟶ W₂) (gω : g ≫ ω₂ = ω₃) (gβ : g ≫ β₂ = β₃)
    {α' : pullback (nerveMap (KeptOperation.toKept ι)) ω₃ ⟶ W₁} (h : keptMap ι g gω ≫ α = α')
    (hω' : α' ≫ ω₁ =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ' : α' ≫ β₁ = pullback.snd _ _ ≫ β₃) :
    correspondenceFamily.span ι p α hω hβ ≫ correspondenceFamily.pullback p g gω gβ =
      correspondenceFamily.span ι p α' hω' hβ' := by
  have key : ∀ {n : ℕ} (σ : ComposableArrows O n), partPoints.map g gω (σ ⋙ Ψ₂) ≫
      partPoints.span ι α hω σ = partPoints.span ι α' hω' σ := fun σ => by
    have e₁ : partPoints.map g gω (σ ⋙ Ψ₂) ≫ pullback.fst _ ω₂ = pullback.fst _ ω₃ :=
      pullback.lift_fst _ _ _
    have e₂ : partPoints.map g gω (σ ⋙ Ψ₂) ≫ pullback.snd _ ω₂ = pullback.snd _ ω₃ ≫ g :=
      pullback.lift_snd _ _ _
    have e₃ : partPoints.map g gω (σ ⋙ Ψ₂) ≫ partPoints.toKept ι σ =
        partPoints.toKept ι σ ≫ keptMap ι g gω := by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, keptMap, partPoints.toKept, pullback.lift_fst]
        rw [reassoc_of% e₁]
      · simp only [Category.assoc, keptMap, partPoints.toKept, pullback.lift_snd]
        rw [e₂, pullback.lift_snd_assoc]
    refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ Ψ₁))) (g := ω₁) ?_ ?_
    · rw [Category.assoc]
      refine (congrArg (_ ≫ ·) (partPoints.span_fst ι α hω σ)).trans ?_
      rw [← Category.assoc, e₁]
      exact (partPoints.span_fst ι α' hω' σ).symm
    · rw [Category.assoc]
      refine (congrArg (_ ≫ ·) (partPoints.span_snd ι α hω σ)).trans ?_
      rw [← Category.assoc, e₃, Category.assoc, h]
      exact (partPoints.span_snd ι α' hω' σ).symm
  have hx : ∀ {d : SimplexCategoryᵒᵖ} (σ : ComposableArrows O d.unop.len)
      (x : CorrespondenceSimplex ω₁ β₁ p d) (e : σ ⋙ Ψ₁ = x.1),
      (⟨σ ⋙ Ψ₂, partPoints.map g gω (σ ⋙ Ψ₂) ≫ (CorrespondenceSimplex.span ι p α hω hβ σ x e).2.1,
        (CorrespondenceSimplex.span ι p α hω hβ σ x e).2.2.comp_map p g gω gβ⟩ :
          CorrespondenceSimplex ω₃ β₃ p d) = CorrespondenceSimplex.span ι p α' hω' hβ' σ x e :=
    fun σ _ _ => congrArg (Sigma.mk _) (Subtype.ext
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (key σ))))
  exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y =>
    hx _ _ (CorrespondenceSimplex.fst_comp p y))

/-- **Maps of spaces joined by a homotopy** over the operations and over the base give equivalent
maps of families over a span. -/
theorem areNaturallyEquivalentOver_span [Quasicategory B]
    [SSet.InnerFibration (correspondenceFamily.proj ω₂ β₂ p)] (hW : leftFibrations (lift ω₁ β₁))
    (h : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⊗ Δ[1] ⟶ W₁)
    (hω : h ≫ ω₁ = fst _ _ ≫ pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ : h ≫ β₁ = fst _ _ ≫ pullback.snd _ _ ≫ β₂)
    {a b : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁} (ha : ι₀ ≫ h = a)
    (hb : ι₁ ≫ h = b)
    (aω : a ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (aβ : a ≫ β₁ = pullback.snd _ _ ≫ β₂)
    (bω : b ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (bβ : b ≫ β₁ = pullback.snd _ _ ≫ β₂) :
    AreNaturallyEquivalentOver (correspondenceFamily.proj ω₂ β₂ p)
      (correspondenceFamily.span ι p a aω aβ) (correspondenceFamily.span ι p b bω bβ) := by
  have := quasicategory_tensorObj (nerve (Operation π₁)) B
  obtain ⟨J, C, j₀, j₁, ε, hε, hC, C₀, C₁⟩ := LanglandsTheory.exists_cylinder hW h
    (lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
      (pullback.snd _ _ ≫ β₂)) (by rw [comp_lift, comp_lift, hω, hβ])
  have hCω : C ≫ ω₁ = fst _ _ ≫ pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁) := by simpa using hC =≫ fst _ _
  have hCβ : C ≫ β₁ = fst _ _ ≫ pullback.snd _ _ ≫ β₂ := by simpa using hC =≫ snd _ _
  let ω₃ : W₂ ⊗ J ⟶ nerve (Operation π₂) := fst _ _ ≫ ω₂
  let M := pullback (nerveMap (KeptOperation.toKept ι)) ω₃
  let m : M ⟶ pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⊗ J :=
    lift (keptMap ι (fst _ _) rfl) (pullback.snd _ _ ≫ snd _ _)
  have hj : ∀ {Z : SSet.{w}} (f : W₂ ⟶ Z) (j : J _⦋0⦌),
      lift (𝟙 W₂) (SSet.const j) ≫ fst _ _ ≫ f = f := fun f j => by
    rw [lift_fst_assoc, Category.id_comp]
  have key : ∀ (j : J _⦋0⦌) (c : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
      (_ : lift (𝟙 _) (SSet.const j) ≫ C = c),
      keptMap ι (ω₂ := ω₃) (lift (𝟙 W₂) (SSet.const j)) (hj _ j) ≫ m ≫ C = c := by
    rintro j _ rfl
    rw [← Category.assoc]
    refine congrArg (· ≫ C) (CartesianMonoidalCategory.hom_ext _ _ (pullback.hom_ext ?_ ?_) ?_)
    · simp only [m, keptMap, Category.assoc, lift_fst_assoc, pullback.lift_fst, Category.id_comp]
    · simp only [m, keptMap, Category.assoc, lift_fst, pullback.lift_snd, Category.id_comp,
        pullback.lift_snd_assoc, Category.comp_id]
    · simp only [m, keptMap, Category.assoc, lift_snd, pullback.lift_snd_assoc, SSet.comp_const]
  have hmω : (m ≫ C) ≫ ω₁ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁) := by
    rw [Category.assoc, hCω, lift_fst_assoc, keptMap, pullback.lift_fst_assoc]
  have hmβ : (m ≫ C) ≫ β₁ = pullback.snd _ _ ≫ fst _ _ ≫ β₂ := by
    rw [Category.assoc, hCβ, lift_fst_assoc, keptMap, pullback.lift_snd_assoc, Category.assoc]
  have e := areNaturallyEquivalentOver_pullback p (ω := ω₃) (β := fst _ _ ≫ β₂) (ω' := ω₂)
    (β' := β₂) (𝟙 _) (Category.id_comp _) (Category.id_comp _) ε hε (Category.comp_id _)
    (Category.comp_id _) (hj _ _) (hj _ _) (hj _ _) (hj _ _)
  have e' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (correspondenceFamily.span ι p (m ≫ C) hmω hmβ) e
  rw [span_pullback ι p _ _ _ _ _ _ (key j₀ a (C₀.trans ha)) aω aβ,
    span_pullback ι p _ _ _ _ _ _ (key j₁ b (C₁.trans hb)) bω bβ] at e'
  exact e'

end SatakeTheory

end
