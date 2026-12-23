/-
Exact fields that change in time come to rest at both ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Moving fields come to rest

A path of exact fields tends to fields at both ends, exponentially and with all derivatives: the
field is the curl of its one-form, and this is true for the one-form.

## Main result

* `SeibergWitten.HeegaardPlug.IsMovingField.isSteady`: moving fields come to rest.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The field in terms of the derivatives of its one-form along a frame. -/
private theorem field_eq {E : ExactField o} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hE : E.frame = e) (x : M)
    (k : Fin 3) : E.field x k =
      frameDeriv e (k + 1) (fun y => formField e E.form y (k + 2)) x -
        frameDeriv e (k + 2) (fun y => formField e E.form y (k + 1)) x -
          ∑ l, structureFunction he (k + 1) (k + 2) l x • formField e E.form x l := by
  subst hE
  rw [← curlField_eq_of_extDeriv_apply E.extDeriv_apply, ← frameCurl_formField he E.isSmoothForm]
  rfl

/-- The fields converge if their one-forms do, with all derivatives. -/
private theorem tendsto_field {F : ℝ → ExactField o} {E : ExactField o}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hF : ∀ t, (F t).frame = e)
    (hE : E.frame = e) (h : HasEnd e (fun x => imQ (formField e E.form x))
      fun t x => imQ (formField e (F t).form x)) (x : M) :
    Tendsto (fun t => (F t).field x) atTop (𝓝 (E.field x)) := by
  let L (k : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k ∘L imVecCLM
  have hs (E : ExactField o) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (formField e E.form x) :=
    imQCLM.contMDiff.comp (contMDiff_formField he E.isSmoothForm)
  have h1 := h.tendsSmoothly he (fun t => hs (F t)) (hs E)
  have h2 (E : ExactField o) (k : Fin 3) (x : M) :
      formField e E.form x k = L k (imQ (formField e E.form x)) :=
    (congrFun (imVec_imQ _) k).symm
  have h3 (w : List (Fin 3)) (k : Fin 3) : Tendsto (fun t => L k (iteratedFrameDeriv e w
      (fun x => imQ (formField e (F t).form x)) x)) atTop
        (𝓝 (L k (iteratedFrameDeriv e w (fun x => imQ (formField e E.form x)) x))) :=
    ((L k).continuous.tendsto _).comp (Metric.tendsto_nhds.2 fun ε hε =>
      (h1 w ε hε).mono fun t ht => (dist_eq_norm _ _).trans_lt (ht x))
  have h4 (E : ExactField o) (i k : Fin 3) : frameDeriv e i (fun y => formField e E.form y k) x =
      L k (iteratedFrameDeriv e [i] (fun x => imQ (formField e E.form x)) x) := by
    simp only [h2 E k]
    exact frameDeriv_clm_apply e i (L k) ((hs E).mdifferentiableAt (by simp))
  refine tendsto_pi_nhds.2 fun k => ?_
  simp only [field_eq he (hF _), field_eq he hE, h4]
  refine ((h3 [_] _).sub (h3 [_] _)).sub (tendsto_finsetSum _ fun l _ => .const_smul ?_ _)
  simp only [h2 _ l]
  exact h3 [] l

/-- **Moving fields come to rest** at both ends, with all derivatives. -/
theorem IsMovingField.isSteady [T2Space M] [CompactSpace M] {F : ℝ → ExactField o} {A : Set M}
    {G G' : ExactField o} (h : IsMovingField F A G G') : IsSteady G.frame (fun t => (F t).field) ∧
      ∀ x, Tendsto (fun t => (F t).field x) atBot (𝓝 (G.field x)) ∧
        Tendsto (fun t => (F t).field x) atTop (𝓝 (G'.field x)) := by
  have he := G.isFrame
  refine ⟨?_, fun x => ⟨?_, tendsto_field he h.frame_eq h.frame_end_eq h.hasEnd x⟩⟩
  · have hs (E : ExactField o) := imQCLM.contMDiff.comp (contMDiff_formField he E.isSmoothForm)
    let σ (t : ℝ) (x : M) : ℍ[ℝ] := imQ (formField G.frame (F t).form x)
    have h0 : HasBoundedDerivs G.frame σ := hasBoundedDerivs_of_hasEnd he
      (imQCLM.contMDiff.comp h.contMDiff_form) (hs G) (hs G') h.hasEnd_neg h.hasEnd
    have h1 : IsSteady G.frame σ := h0.isSteady he h.hasEnd_neg h.hasEnd
    have h2 (k : Fin 3) : IsSteady G.frame fun t x => formField G.frame (F t).form x k := by
      have h3 := h1.clm he
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k ∘L imVecCLM)
      exact (congrArg (IsSteady G.frame) (funext₂ fun t x => congrFun (imVec_imQ _) k)).mp h3
    have h3 (i k : Fin 3) : IsSteady G.frame fun t x =>
        frameDeriv G.frame i (fun y => formField G.frame (F t).form y k) x := by
      simpa only [pathDeriv_unit_succ] using (h2 k).pathDeriv he i.succ
    have h4 (k : Fin 3) : IsSteady G.frame fun t x => (F t).field x k := by
      simp only [field_eq he (h.frame_eq _)]
      exact ((h3 _ _).sub he (h3 _ _)).sub he (.sum he _ fun l =>
        .smul he (.const he (contMDiff_structureFunction he _ _ l)) (h2 l))
    have h5 := IsSteady.sum he Finset.univ fun k =>
      (h4 k).clm he (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) k)
    exact (congrArg (IsSteady G.frame) (funext₂ fun t x => Finset.univ_sum_single _)).mp h5
  · have h1 := (tendsto_field he (fun t => h.frame_eq (-t)) rfl h.hasEnd_neg x).comp
      tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, neg_neg] using h1

end SeibergWitten.HeegaardPlug
