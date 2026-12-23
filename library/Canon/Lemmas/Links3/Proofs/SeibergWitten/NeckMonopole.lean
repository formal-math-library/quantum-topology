import Canon.Lemmas.Manifold.AlgebraConnection.Alternatization
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.NeckEquations
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch
import Canon.Published3.Manifold.StretchedFrame
import Canon.Published3.SeibergWitten.LocalMonopole

/-!
# Monopoles on a neck and the stretched frame

In the proof a monopole on the flat neck `|x₂| < ℓ` is a smooth solution of the Seiberg–Witten
equations written out in coordinates, with periodic squares of the two parts of the spinor.
Officially a monopole on an open set solves the equations of a frame. The official stretched frame
is that of the proof for one profile of the neck.

## Main results

* `Published3.Links.NeckMonopole.isNeckMonopole_iff`: the monopoles.
* `Published3.Links.NeckMonopole.stretchedFrame_eq`: the frames.
-/

open Set Manifold SeibergWitten.Cylinder
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace Published3.Links.NeckMonopole

/-- The two-form `r dx₁ ∧ dx₂` of flat three-space. -/
def neckForm (r : ℝ) (x : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ :=
  r • ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      fun i => (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ))

/-- The components of the two-form in the coordinate frame. -/
theorem neckForm_stdFrame (r : ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    neckForm r x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * coordVec 0 k := by
  have h : ∀ i, stdFrame i x = (Pi.single i 1 : Fin 3 → ℝ) := fun i => one_smul ℝ _
  refine congrArg (r * ·) ((AlgebraValuedConnection.alternatization_apply_pair _ _ _).trans ?_)
  rw [h, h]
  fin_cases k <;> simp

/-- **Agreement.** The monopoles on the neck `|x₂| < ℓ` are the smooth configurations with periodic
squares of the two parts of the spinor that are official monopoles there, for the coordinate frame
and the perturbation `i r dx₁ ∧ dx₂`. -/
theorem isNeckMonopole_iff {r ℓ : ℝ} {Lat : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
    {a : (Fin 3 → ℝ) → Fin 3 → ℝ} :
    IsNeckMonopole r ℓ Lat ψ a ↔ ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ a ∧
      (∀ l ∈ Lat, l 2 = 0 → ∀ y,
        alphaSq (ψ (y + l)) = alphaSq (ψ y) ∧ betaSq (ψ (y + l)) = betaSq (ψ y)) ∧
      Published3.SeibergWitten.IsMonopoleOn isLocalFrameOn_stdFrame (stdFrame 0) (neckForm r)
        {x | |x 2| < ℓ} fun x => (ψ x, a x) := by
  have hd : ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ a → ∀ x : Fin 3 → ℝ,
      (fun i => frameDeriv stdFrame i (fun x => (ψ x, a x)) x) =
        fun i => (axisDeriv i ψ x, axisDeriv i a x) := fun hψ ha x => funext fun i => by
    rw [frameDeriv_stdFrame_apply, ((hψ.differentiable (by simp) x).hasFDerivAt.prodMk
      (ha.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  constructor
  · intro h
    refine ⟨h.smooth_spinor, h.smooth_form, h.periodic,
      (h.smooth_spinor.prodMk h.smooth_form).contMDiff.contMDiffOn, fun x hx => ?_⟩
    rw [hd h.smooth_spinor h.smooth_form]
    refine (seibergWittenAt_flat_eq_zero_iff x (neckForm_stdFrame r x) _ _ _ _).2
      ⟨h.dirac x hx _ fun k => rfl, ?_⟩
    obtain ⟨h0, h1, h2⟩ := h.curvature x hx
    refine ⟨?_, h1, h2⟩
    unfold alphaSq betaSq at h0
    linarith
  · rintro ⟨hψ, ha, hp, -, h⟩
    refine .of_seibergWittenAt (fun x _ => neckForm_stdFrame r x) hψ ha (fun x hx => ?_) hp
    have h1 := h x hx
    rw [hd hψ ha] at h1
    exact h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Agreement.** The official stretched frame is that of the proof for the profile `√f_s`, for the
last field of the frame. -/
theorem stretchedFrame_eq (U : Set M) (τ : M → ℝ) (s : ℝ≥0∞)
    (e : Fin 3 → (x : M) → TangentSpace I x) :
    Published3.Manifold.stretchedFrame e 2 U τ s =
      stretchFrame U τ (fun t => √(Published3.Manifold.neckFactor s t)) e := by
  funext i x
  rcases eq_or_ne i 2 with rfl | hi
  · by_cases hx : x ∈ U <;>
      simp [stretchFrame, stretchFactor, neckScale, Published3.Manifold.stretchedFrame, hx]
  · simp [stretchFrame, stretchFactor, Published3.Manifold.stretchedFrame, hi]

end Published3.Links.NeckMonopole
