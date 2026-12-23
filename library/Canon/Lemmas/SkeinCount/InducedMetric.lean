/-
The metric which a symplectic form and an almost complex structure induce on a submanifold.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.KahlerKoszul
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Induced metrics

A symplectic form `ω` and a compatible almost complex structure `J` of `X` give every immersed
manifold the metric `ω(di v, J di w)`.

## Main definitions

* `SymplecticForm.inducedForm`: this bilinear form on the tangent spaces.
* `SymplecticForm.IsTamed.inducedMetric`: the metric.
-/

open Bundle Set Module Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (σ : SymplecticForm 𝓘(ℝ, E) X)
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)

/-- The bilinear form `ω(di v, J di w)` on the tangent spaces of `M`. -/
def inducedForm (m : M) : F →L[ℝ] F →L[ℝ] ℝ :=
  let α : E [⋀^Fin 2]→L[ℝ] ℝ := σ.toFun (i m)
  let D : F →L[ℝ] E := mfderiv I 𝓘(ℝ, E) i m
  let J' : E →L[ℝ] E := J (i m)
  (ConifoldTransition.pullbackBilinear (.id ℝ E) α).bilinearComp D (J'.comp D)

/-- The induced form on two vectors. -/
theorem inducedForm_apply (m : M) (v w : F) : σ.inducedForm (I := I) J i m v w =
    σ.toFun (i m) ![mfderiv I 𝓘(ℝ, E) i m v, J (i m) (mfderiv I 𝓘(ℝ, E) i m w)] :=
  ConifoldTransition.pullbackBilinear_apply (.id ℝ E) _ _ _

variable {J i} [IsManifold I ∞ M]

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The induced form is smooth. -/
theorem contMDiff_inducedForm (hJ : IsAlmostComplexStructure J) (hi : ContMDiff I 𝓘(ℝ, E) ∞ i) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞ fun m : M =>
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun m : M => TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ) m
        (σ.inducedForm (I := I) J i m :) := by
  intro m₀
  rw [contMDiffAt_section]
  set e' := trivializationAt F (TangentSpace I (M := M)) m₀ with he'
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := X)) (i m₀) with he
  let A : M → (F →L[ℝ] E) := inTangentCoordinates I 𝓘(ℝ, E) id i (mfderiv I 𝓘(ℝ, E) i) m₀
  have hA : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E) ∞ A m₀ := (hi m₀).mfderiv_const le_rfl
  let G : X → (E →L[ℝ] E) := fun x => (trivializationAt (E →L[ℝ] E)
    (fun p : X => TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p) (i m₀) ⟨x, J x⟩).2
  have hG : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ G (i m₀) :=
    (contMDiffAt_section (i m₀)).1 (hJ.contMDiff _)
  let Q : X → (E →L[ℝ] E →L[ℝ] ℝ) := fun x => ConifoldTransition.pullbackBilinear (.id ℝ E)
    (Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun (i m₀) (extChartAt 𝓘(ℝ, E) (i m₀) x))
  have hQ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ Q (i m₀) :=
    (ConifoldTransition.pullbackBilinear (.id ℝ E)).contMDiff.contMDiffAt.comp (i m₀)
      (σ.contMDiffAt_localTwoForm_extChartAt (i m₀))
  have hF : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      (fun m => (((Q (i m)).comp (A m)).flip.comp ((G (i m)).comp (A m))).flip) m₀ := by
    have h1 : ContDiff ℝ ∞ (fun B : F →L[ℝ] E →L[ℝ] ℝ => B.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ F E ℝ)
      exact LinearIsometryEquiv.contDiff _
    have h2 : ContDiff ℝ ∞ (fun B : F →L[ℝ] F →L[ℝ] ℝ => B.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ F F ℝ)
      exact LinearIsometryEquiv.contDiff _
    exact h2.contMDiff.contMDiffAt.comp m₀ ((h1.contMDiff.contMDiffAt.comp m₀
      ((hQ.comp m₀ (hi m₀)).clm_comp hA)).clm_comp ((hG.comp m₀ (hi m₀)).clm_comp hA))
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H m₀).open_source.mem_nhds (mem_chart_source H m₀),
    (hi m₀).continuousAt.preimage_mem_nhds
      ((chartAt E (i m₀)).open_source.mem_nhds (mem_chart_source E (i m₀)))] with m hm hm'
  have hb : i m ∈ e.baseSet := hm'
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have key : ∀ z : F, e.symmL ℝ (i m) (A m z) = mfderiv I 𝓘(ℝ, E) i m (e'.symmL ℝ m z) := fun z =>
    e.symmL_continuousLinearMapAt hb _
  have hA' (z : F) : A m z = (e ⟨i m, mfderiv I 𝓘(ℝ, E) i m (e'.symmL ℝ m z)⟩).2 :=
    congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hb) _
  simp [G, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hm, ← he, ← he']
  rw [if_pos hb]
  refine (σ.inducedForm_apply J i m _ _).trans ((σ.apply_eq_localTwoForm (i m₀) hm' _ _).trans ?_)
  refine Eq.trans ?_ (ConifoldTransition.pullbackBilinear_apply _ _ _ _).symm
  exact congrArg₂ (fun a b : E => Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun (i m₀)
    (extChartAt 𝓘(ℝ, E) (i m₀) (i m)) ![a, b]) (hA' v).symm
    (congrArg (fun z : E => (e ⟨i m, J (i m) z⟩).2) (key w).symm)

/-- **The induced metric** of an immersion, for a compatible almost complex structure. -/
def IsTamed.inducedMetric [FiniteDimensional ℝ F] {σ : SymplecticForm 𝓘(ℝ, E) X} (hJ : σ.IsTamed J)
    (hσ : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) (hi : ContMDiff I 𝓘(ℝ, E) ∞ i)
    (hi' : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, E) i m)) :
    ContMDiffRiemannianMetric I ∞ F fun m : M => TangentSpace I m where
  inner := σ.inducedForm J i
  symm m v w := by
    have h1 (f : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : f ![a, -b] = f ![b, a] := by
      have h := (map_neg (ConifoldTransition.pullbackBilinear (.id ℝ E) f a) b).trans
        (ConifoldTransition.pullbackBilinear_antisymm (.id ℝ E) f a b).symm
      simpa [ConifoldTransition.pullbackBilinear_apply] using h
    have h2 (a b : E) : (σ.toFun (i m) : E [⋀^Fin 2]→L[ℝ] ℝ) ![a, J (i m) b] =
        (σ.toFun (i m) : E [⋀^Fin 2]→L[ℝ] ℝ) ![b, J (i m) a] :=
      ((hσ (i m) a (J (i m) b)).symm.trans (congrArg (fun z : E =>
        (σ.toFun (i m) : E [⋀^Fin 2]→L[ℝ] ℝ) ![(J (i m) a : E), z])
          (DFunLike.congr_fun (hJ.comp_self (i m)) b))).trans (h1 _ _ _)
    exact (σ.inducedForm_apply (F := F) J i m v w).trans
      ((h2 _ _).trans (σ.inducedForm_apply (F := F) J i m w v).symm)
  pos m v hv := (hJ (i m) _ fun h => hv (hi' m (h.trans (map_zero _).symm))).trans_eq
    (σ.inducedForm_apply (F := F) J i m v v).symm
  isVonNBounded m := isVonNBounded_setOf_posDef_lt_one (F := F) (σ.inducedForm J i m) fun v hv =>
    (hJ (i m) _ fun h => hv (hi' m (h.trans (map_zero _).symm))).trans_eq
      (σ.inducedForm_apply J i m v v).symm
  contMDiff := σ.contMDiff_inducedForm hJ.toIsAlmostComplexStructure hi

end SymplecticForm
