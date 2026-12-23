/-
The stopped fields of rigid surfaces are motions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm

/-!
# The stopped fields of rigid surfaces

The field along the surface of a rigid disc, stopped at a late time and read backwards, moves in the
handles alone, and its velocity is a curl which vanishes at early and late times.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_isMotion`
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.deriv_perturbation`
-/

open Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
  (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
  {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hfN : ∀ k x, f k x = -N.frame k x)
include R hfN

omit [T2Space M] [CompactSpace M] in
/-- Minus the frame of the aligned field is minus the frame of the field at the end of a surface. -/
theorem AlignedField.RigidSurface.eq_neg_frame (k : Fin 3) (x : M) :
    f k x = -G₁.frame k x := by
  rw [hfN, ← R.isMovingField.frame_eq 0, R.isGuided.frame_eq]

/-- The fields of a rigid surface move in the set of the handles. -/
theorem AlignedField.RigidSurface.exists_isMotion (hA : IsClosed A) (hB : H.radius 0 < B) :
    ∃ κ', ∀ r, F.IsMotion A f κ' fun t =>
      stoppedField R.field G₁ G₂ (Real.log r ^ 2) (-t) := by
  have hfr : G₁.frame = N.frame := (R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0)
  obtain ⟨κ', h⟩ := R.isMovingField.exists_isMotion (F₀ := F) (R.eq_neg_frame hfN) hA fun x hx => by
    refine ⟨?_, fun k => (congrFun₂ hfr k x).trans (N.frame_eq x hx k)⟩
    rw [← R.isMovingField.form_eq 0 x hx, R.isGuided.form_eq 0 x fun j p hp ht hpx => hx (hpx ▸
      N.line_mem j p (R.isGuided.mem_lineDomain j p hp.1 hp.2.le) hp.1.1), N.form_eq]
    rintro j ⟨p, hp, rfl⟩
    exact hx (N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))
  exact ⟨κ', fun r => h _ (sq_nonneg _)⟩

omit [T2Space M] [CompactSpace M] in
/-- The perturbation of a rigid surface changes by the curl of the velocity of the one-forms, which
vanishes at late and early times. -/
theorem AlignedField.RigidSurface.deriv_perturbation
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (r : ℝ) :
    let ξ t := r • stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) (-t)
    IsSmoothFunctionFamily (fun t y => deriv (fun t => ξ t y) t) ∧
      (∀ t, Real.log r ^ 2 + 1 < |t| → (fun y => deriv (fun t => ξ t y) t) = 0) ∧
      ∀ t y k, deriv (fun s => R.perturbation r (-s) y k) t =
        frameCurl hf (fun i y => deriv (fun t => ξ t y) t i) k y := by
  intro ξ
  have h0 := R.isMovingField.isSmoothFunctionFamily_stoppedForm (R.eq_neg_frame hfN)
    (Real.log r ^ 2)
  have h1 : IsSmoothFunctionFamily ξ := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
    (h0.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  refine ⟨h1.deriv, fun t ht => ?_, fun t y k => ?_⟩
  · funext y
    have h2 := deriv_stoppedForm_of_lt f R.field G₁ G₂ (sq_nonneg (Real.log r)) (t := -t)
      (by rwa [abs_neg]) y
    have h3 : deriv (fun t => ξ t y) t = -(r • deriv (fun t =>
        stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) t y) (-t)) := by
      rw [← smul_neg, ← deriv_comp_neg]
      exact deriv_const_smul_field r _
    rw [h3, h2, smul_zero, neg_zero]
    rfl
  · have h2 (s : ℝ) : R.perturbation r (-s) y k = frameCurl hf (fun i y => ξ s y i) k y := by
      have h3 := LargeField.frameCurl_fun_sum_smul (he := hf) {()} (fun _ => r) (a := fun _ =>
        stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) (-s)) (fun _ _ =>
          (h0.comp (contMDiff_const (c := -s) |>.prodMk contMDiff_id)).mdifferentiableAt
            (x := y) (by simp)) k
      simp only [Finset.sum_singleton] at h3
      refine Eq.trans ?_ h3.symm
      exact congrArg (r * ·) (congrFun₂ (R.isMovingField.exactForm_stoppedForm hf
        (R.eq_neg_frame hfN) (Real.log r ^ 2) (-s)) y k).symm
    simp only [h2]
    exact (deriv_frameCurl h1 k t y).trans (congrArg (fun f => frameCurl hf f k y)
      (funext₂ fun i y => (hasDerivAt_pi.1 (h1.differentiableAt y t).hasDerivAt i).deriv))

end SeibergWitten.HeegaardPlug
