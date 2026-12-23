import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Maps of families over a span keep coCartesian edges

Where the spaces over the operations depend only on the output, an edge of a family on
correspondences with a given start is coCartesian if its section sends every edge to a coCartesian
one, and pulling sections back keeps this.

## Main results

* `SatakeTheory.isCoCartesianEdge_span`: the map of families over a span keeps coCartesian edges.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁}
  {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ : SSet.{w}} [Quasicategory B]
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}}

/-- **The map of families over a span keeps coCartesian edges** when the spaces depend only on the
output. -/
theorem isCoCartesianEdge_span (hW₁ : leftFibrations (lift ω₁ β₁)) (hO₁ : LiftsAlongOutputs ω₁ β₁)
    (hW₂ : leftFibrations (lift ω₂ β₂)) (hO₂ : LiftsAlongOutputs ω₂ β₂)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
    (hω : α ≫ ω₁ =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂)
    {e : (pullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω₂ β₂ p)
      ((correspondenceFamily.span ι p α hω hβ).app _ e) := by
  have := quasicategory_tensor_NFin B
  have sq := (IsPullback.of_hasPullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).flip
  let σ : ComposableArrows O 1 :=
    (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app _ e
  have hσ := CorrespondenceSimplex.fst_comp p e
  obtain ⟨⟨τ, s, hs⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ₁)
    (correspondenceFamily.proj ω₁ β₁ p)).app _ e = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ Ψ₁ = τ at hσ
  subst hσ
  have hfib := isCoCartesianFibration_proj_of_liftsAlongOutputs hW₁ hO₁ hp hpart
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW₁ hO₁ hp hpart (σ ⋙ Ψ₁)
    (hs.restrict ω₁ β₁ p (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
  let w₁ : (correspondenceFamily ω₁ β₁ p) _⦋1⦌ := ⟨σ ⋙ Ψ₁, F, hFp, fun x _ => hFM x⟩
  obtain ⟨w, hw₁, hwσ⟩ := exists_app_of_isPullback sq w₁ σ rfl
  refine isCoCartesianEdge_app_of_same_source (b := nerveMap Ψ₂)
    (correspondenceFamily.span_proj ι p α hω hβ) (hfib.of_isPullback sq)
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW₂ hO₂ hp hpart) he (w := w) ?_ ?_ hwσ ?_
  · refine IsCoCartesianEdge.of_isPullback sq (hw₁.symm ▸ ?_)
    exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW₁ hp hpart)
      (extendsFromEdge_of_coCartesian hW₁ hO₁ hp hpart (e := w₁) hFM)
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hx, hw₁]
      exact congrArg (Sigma.mk _) (Subtype.ext hF₀.symm)
    · rw [δ_naturality_apply, δ_naturality_apply, hwσ]
  · rw [correspondenceFamily.span_app ι p α hω hβ w σ hwσ ⟨F, hFp, fun x _ => hFM x⟩ hw₁]
    exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW₂ hp hpart)
      (extendsFromEdge_of_coCartesian hW₂ hO₂ hp hpart
        fun x => hFM ((partPoints.span ι α hω σ).app _ x))

end SatakeTheory
