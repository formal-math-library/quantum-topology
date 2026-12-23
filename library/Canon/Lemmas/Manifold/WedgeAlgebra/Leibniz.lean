/-
The Leibniz rule and naturality of the wedge product of forms on a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeCurried
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Manifold.WedgeAlgebra.AlternatizeWedge

/-!
# The wedge product of forms on a manifold with boundary

For forms with values in a commutative normed real algebra, on a manifold which may have boundary
or corners:

* `Manifold.WedgeAlgebra.isSmoothForm_wedgeForms`: the product of smooth forms is smooth;
* `Manifold.WedgeAlgebra.extDeriv_wedgeForms_apply`: the Leibniz rule;
* `Manifold.WedgeAlgebra.pullback_wedgeForms`: naturality;
* `Manifold.WedgeAlgebra.wedgeForms_fst_snd`: on a product, the values of a product of pulled
  back forms.
-/

open Equiv Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Manifold.WedgeAlgebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {p q n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The wedge product read in a chart. -/
theorem formInChartB_wedgeForms (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] A)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] A) (x₀ : M) (z : E) :
    formInChartB I x₀ (wedgeForms α β) z =
      wedgeAt (formInChartB I x₀ α z) (formInChartB I x₀ β z) :=
  (wedgeAt_compContinuousLinearMap (E := E) (F := E) _ _ _).symm

section Bilinear

variable {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] {w : F → G → K} {f : E → F} {g : E → G}
  {s : Set E}

/-- A continuous bilinear map of smooth maps is smooth. -/
private theorem contDiffOn_bilinear (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => w (f x) (g x)) s := by
  obtain ⟨B, hB⟩ := hw
  exact ((B.contDiff.comp_contDiffOn hf).clm_apply hg).congr fun x _ => (hB _ _).symm

/-- The derivative of a continuous bilinear map of differentiable maps. -/
private theorem exists_hasFDerivWithinAt_bilinear
    (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b) {x : E} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G}
    (hf : HasFDerivWithinAt f f' s x) (hg : HasFDerivWithinAt g g' s x) :
    ∃ L₁ L₂ : E →L[ℝ] K, HasFDerivWithinAt (fun y => w (f y) (g y)) (L₁ + L₂) s x ∧
      (∀ v, L₁ v = w (f x) (g' v)) ∧ ∀ v, L₂ v = w (f' v) (g x) := by
  obtain ⟨B, hB⟩ := hw
  exact ⟨_, _, (B.hasFDerivWithinAt_of_bilinear hf hg).congr (fun y _ => (hB _ _).symm)
    (hB _ _).symm, fun v => by simp [hB], fun v => by simp [hB]⟩

end Bilinear

/-- The wedge product of smooth forms is smooth. -/
theorem isSmoothForm_wedgeForms {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] A}
    {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] A} (hα : IsSmoothForm I α)
    (hβ : IsSmoothForm I β) : IsSmoothForm I (wedgeForms α β) := fun x₀ =>
  (contDiffOn_bilinear exists_continuousBilinear_wedgeAt (hα x₀) (hβ x₀)).congr fun z _ =>
    formInChartB_wedgeForms α β x₀ z

/-- **The Leibniz rule** `d (α ∧ β) = dα ∧ β + (-1) ^ p • α ∧ dβ`. -/
theorem extDeriv_wedgeForms_apply {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] A}
    {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] A} (hα : IsSmoothForm I α)
    (hβ : IsSmoothForm I β) (x : M) (v : Fin (p + q + 1) → TangentSpace I x) :
    extDeriv I (wedgeForms α β) x v =
      wedgeForms (extDeriv I α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℝ) ^ p • wedgeForms α (extDeriv I β) x v := by
  set z := extChartAt I x x
  set a := formInChartB I x α
  set b := formInChartB I x β
  have hfun : formInChartB I x (wedgeForms α β) = fun y => wedgeAt (a y) (b y) :=
    funext fun y => formInChartB_wedgeForms α β x y
  have hda : DifferentiableWithinAt ℝ a (range I) z := hα.differentiableWithinAt x
  have hdb : DifferentiableWithinAt ℝ b (range I) z := hβ.differentiableWithinAt x
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := exists_hasFDerivWithinAt_bilinear exists_continuousBilinear_wedgeAt
    hda.hasFDerivWithinAt hdb.hasFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (range I) z := I.uniqueDiffOn _ (mem_range_self _)
  have ea : a z = α x := formInChart_extChartAt_self α x
  have eb : b z = β x := formInChart_extChartAt_self β x
  have key : ∀ w : Fin (p + q + 1) → E,
      extDerivWithin (fun y => wedgeAt (a y) (b y)) (range I) z w =
        wedgeAt (extDerivWithin a (range I) z) (b z)
            (w ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
          (-1 : ℝ) ^ p • wedgeAt (a z) (extDerivWithin b (range I) z) w := by
    intro w
    rw [extDerivWithin, hL.fderivWithin hu, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.add_apply, add_comm]
    exact congrArg₂ (· + ·) (alternatizeUncurryFin_wedgeAt_left h₂ w)
      (alternatizeUncurryFin_wedgeAt_right h₁ w)
  rw [← hfun, ea, eb] at key
  exact key v

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pull-back of a wedge product is the wedge product of the pull-backs. -/
theorem pullback_wedgeForms (f : M → N) (α : (y : N) → TangentSpace J y [⋀^Fin p]→L[ℝ] A)
    (β : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] A) :
    pullback I J f (wedgeForms α β) = wedgeForms (pullback I J f α) (pullback I J f β) :=
  funext fun x => (wedgeAt_compContinuousLinearMap (E := E') (F := E)
    (show E' [⋀^Fin p]→L[ℝ] A from α (f x)) (show E' [⋀^Fin q]→L[ℝ] A from β (f x))
    (show E →L[ℝ] E' from mfderiv I J f x)).symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- On a product, the product of forms pulled back from the factors takes on vectors of the
first factor followed by vectors of the second the product of their values. -/
theorem wedgeForms_fst_snd (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] A)
    (β : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] A) (x : M) (y : N)
    (v : Fin p → TangentSpace I x) (w : Fin q → TangentSpace J y) :
    wedgeForms (pullback (I.prod J) I Prod.fst α) (pullback (I.prod J) J Prod.snd β) (x, y)
        (Fin.append (fun i => ((v i, 0) : E × E')) fun j => ((0, w j) : E × E')) =
      α x v * β y w := by
  have hf : mfderiv (I.prod J) I (Prod.fst : M × N → M) (x, y) =
      ContinuousLinearMap.fst ℝ E E' := mfderiv_fst
  have hs : mfderiv (I.prod J) J (Prod.snd : M × N → N) (x, y) =
      ContinuousLinearMap.snd ℝ E E' := mfderiv_snd
  refine Eq.trans (congrArg₂ (fun (a : (E × E') [⋀^Fin p]→L[ℝ] A)
    (b : (E × E') [⋀^Fin q]→L[ℝ] A) => wedgeAt a b _) ?_ ?_)
    (wedgeAt_fst_snd (show E [⋀^Fin p]→L[ℝ] A from α x) (show E' [⋀^Fin q]→L[ℝ] A from β y) v w)
  · ext u
    exact (pullback_apply _ α (x, y) u).trans (by rw [hf]; rfl)
  · ext u
    exact (pullback_apply _ β (x, y) u).trans (by rw [hs]; rfl)

end Manifold.WedgeAlgebra
