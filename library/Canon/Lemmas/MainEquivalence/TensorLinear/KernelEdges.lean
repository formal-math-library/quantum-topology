import Canon.Lemmas.MainEquivalence.TensorLinear.KernelTensor
import Canon.Lemmas.MainEquivalence.TensorLinear.SwappedTensor
import Canon.Lemmas.SatakeTheory.Existence.TensorEdges

/-!
# Tensor products with a kernel keep universal edges

In a family on correspondences whose pushes to the outputs satisfy the projection formula, tensoring
with a kernel all of whose edges are coCartesian keeps the edges with universal values.

## Main results

* `SatakeTheory.isUniversalEdge_tensorSection`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}} [Quasicategory B]
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} (hq : IsCoCartesianFamily p)
  (τ : PointwiseTensor p) {s : universalPoints ω ⟶ E} (hs : s ≫ p = universalPoints.base ω β)
  (hc : ∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e))

/-- **Tensoring with a kernel keeps universal edges** where the pushes to the outputs satisfy the
projection formula. -/
theorem isUniversalEdge_tensorSection (hW : leftFibrations (lift ω β))
    {e : (correspondenceFamily ω β p) _⦋1⦌}
    (hP : ∀ c : Fin (π.obj (e.1.obj 1)).card,
      ∃ h : PartTransport ω β (pushHom c), have := quasicategory_tensor_NFin B
        Hecke.KeepsProjection hq h.target h.target_base)
    (he : IsUniversalEdge ω β p e) :
    IsUniversalEdge ω β p ((tensorSection ω β τ hq.1 (sectionOfParts ω β s hs fun e _ => hc e)
      (sectionOfParts_proj ω β s hs fun e _ => hc e)).app _ e) := by
  obtain ⟨τ', hτ⟩ := PointwiseTensor.exists_swap hq.1 τ
  obtain ⟨f, hf₀, hf₁⟩ := exists_kernelPair hs e
  obtain ⟨h, hw⟩ := exists_tensorSection_app_eq τ hq.1
    (sectionOfParts_proj ω β s hs fun e _ => hc e) e rfl hf₀ hf₁
  let r : Limits.pullback p p ⟶ Limits.pullback p p :=
    pullback.lift (pullback.snd p p) (pullback.fst p p) pullback.condition.symm
  have h₀ : (f ≫ r) ≫ pullback.fst p p = universalPoints.ofParts ω e.1 ≫ s := by
    rw [Category.assoc, pullback.lift_fst, hf₁]
  have h₁ : (f ≫ r) ≫ pullback.snd p p = e.2.1 := by
    rw [Category.assoc, pullback.lift_snd, hf₀]
  have h₂ : (f ≫ r) ≫ τ'.map = f ≫ τ.map := by
    rw [hτ, Category.assoc, ← Category.assoc r]
    refine congrArg (fun g => f ≫ g ≫ τ.map) (pullback.hom_ext ?_ ?_ : r ≫ r = 𝟙 _) |>.trans ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
    · rw [Category.id_comp]
  refine (congrArg (IsUniversalEdge ω β p) hw).mpr fun c => ?_
  refine isUniversalValue_congr h₂ (hs := (congrArg (IsCorrespondenceSection ω β p e.1) h₂).mpr h)
    (isUniversalValue_tensor hq τ' ((congrArg (IsCorrespondenceSection ω β p e.1) h₀).mpr
      (isCorrespondenceSection_ofParts ω β s hs (fun e _ => hc e) e.1))
      ((congrArg (IsCorrespondenceSection ω β p e.1) h₁).mpr e.2.2) _ hW (toFinPtd_endPart c) (hP c)
      (fun a => ?_) (isUniversalValue_congr h₁.symm (he c)))
  rw [h₀]
  exact hc _

end SatakeTheory
