/-
Maps into traceless matrices that are equivariant for a cocycle.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Divergence

/-!
# Equivariant maps and the invariance of their energy

A map of hyperbolic space into traceless matrices that is equivariant for a cocycle has an
invariant energy density, and the pairing of its flux with the gradient of an invariant function
is invariant as well.

## Main results

* `SpineCalculus.InfinitesimalRigidity.IsEquivariant.energyPair_smul`
* `SpineCalculus.InfinitesimalRigidity.IsEquivariant.fluxPair_smul`
-/

noncomputable section

open Matrix Filter Topology
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The adjoint action of a class of matrices. -/
def adjointAct (q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (adjointPSL q : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v

/-- The adjoint action of the class of a matrix is conjugation by it. -/
theorem adjointAct_coe (g : SL(2, ℂ)) (v : Fin 3 → ℂ) :
    adjointAct (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v = adVec g v :=
  rfl

/-- The adjoint action is additive. -/
theorem adjointAct_add (q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (v w : Fin 3 → ℂ) :
    adjointAct q (v + w) = adjointAct q v + adjointAct q w :=
  Matrix.mulVec_add _ _ _

/-- The adjoint action is an action. -/
theorem adjointAct_mul (q r : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (v : Fin 3 → ℂ) :
    adjointAct (q * r) v = adjointAct q (adjointAct r v) := by
  simp [adjointAct, Matrix.mulVec_mulVec]

/-- The adjoint action as a continuous linear map. -/
def adjointActL (q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  LinearMap.toContinuousLinearMap
    (((adjointPSL q : Matrix (Fin 3) (Fin 3) ℂ).mulVecLin).restrictScalars ℝ)

/-- The linear map of the adjoint action. -/
@[simp] theorem adjointActL_apply (q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (v : Fin 3 → ℂ) : adjointActL q v = adjointAct q v :=
  rfl

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- A homomorphism to the classes of matrices lifts a group of isometries when the isometry of
each value is the element. -/
def IsLift (L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ γ, pslIsometry (L γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)

/-- Every element is the transformation of a matrix through which it acts on the coefficients. -/
theorem IsLift.exists_matrix (hL : IsLift L) (γ : Γ) :
    ∃ g : SL(2, ℂ), moebius g = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∧
      ∀ v, adjointAct (L γ) v = adVec g v := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (L γ)
  refine ⟨g, ?_, fun v => by rw [← hg]; rfl⟩
  rw [← hL γ, ← hg]
  rfl

/-- A map of the coordinate half-space into traceless matrices of class two that is equivariant
for the cocycle `c`. -/
structure IsEquivariant (L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (c : Γ → Fin 3 → ℂ) (f : ℂ × ℝ → Fin 3 → ℂ) : Prop where
  /-- The map is of class two on the half-space. -/
  contDiffOn : ContDiffOn ℝ 2 f {y | 0 < y.2}
  /-- The map is equivariant. -/
  map_smul : ∀ (γ : Γ) (p : UpperHalfSpace),
    f (coords (γ • p)) = adjointAct (L γ) (f (coords p)) + c γ

namespace IsEquivariant

variable {c d : Γ → Fin 3 → ℂ} {f g : ℂ × ℝ → Fin 3 → ℂ}

/-- An equivariant map is of class two at each point of the half-space. -/
theorem contDiffAt (hf : IsEquivariant L c f) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ContDiffAt ℝ 2 f y :=
  hf.contDiffOn.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hy)

/-- An equivariant map is differentiable at each point of the half-space. -/
theorem differentiableAt (hf : IsEquivariant L c f) {y : ℂ × ℝ} (hy : 0 < y.2) :
    DifferentiableAt ℝ f y :=
  (hf.contDiffAt hy).differentiableAt two_ne_zero

/-- Adding maps adds the cocycles. -/
theorem add_smul (hf : IsEquivariant L c f) (hg : IsEquivariant L d g) (r : ℝ) :
    IsEquivariant L (c + r • d) (f + r • g) where
  contDiffOn := hf.contDiffOn.add (hg.contDiffOn.const_smul r)
  map_smul γ p := by
    simp only [Pi.add_apply, Pi.smul_apply, hf.map_smul, hg.map_smul]
    simp only [smul_add, ← adjointActL_apply, map_add, ContinuousLinearMap.map_smul_of_tower]
    abel

/-- The differential of an equivariant map is covariant. -/
theorem fderiv_covariant (hf : IsEquivariant L c f) (γ : Γ) (p : UpperHalfSpace) (v : ℂ × ℝ) :
    fderiv ℝ f (coords (γ • p))
        (fderiv ℝ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (coords p) v) =
      adjointAct (L γ) (fderiv ℝ f (coords p) v) := by
  have hev : (fun y => f (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) =ᶠ[𝓝 (coords p)]
      fun y => adjointActL (L γ) (f y) + c γ := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 0 < (coords p).2 from p.t_pos)] with y hy
    rw [coordinateMap, dif_pos hy, adjointActL_apply]
    exact hf.map_smul γ (UpperHalfSpace.mk y.1 y.2 hy)
  have hc : DifferentiableAt ℝ f
      (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p)) := by
    rw [coordinateMap_coords]
    exact hf.differentiableAt (γ • p).t_pos
  have h1 := hc.hasFDerivAt.comp (coords p)
    (differentiableAt_coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p).hasFDerivAt
  have h2 : HasFDerivAt (fun y => adjointActL (L γ) (f y) + c γ)
      ((adjointActL (L γ)).comp (fderiv ℝ f (coords p))) (coords p) :=
    ((adjointActL (L γ)).hasFDerivAt.comp (coords p)
      (hf.differentiableAt (y := coords p) p.t_pos).hasFDerivAt).add_const _
  have := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) v
  rw [show γ • p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p from rfl]
  simpa [coordinateMap_coords] using this

end IsEquivariant

/-- The pointwise inner product of the differentials of two maps. -/
def energyPair (f g : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) : ℝ :=
  ∑ i, frobInner (frameField f y i) (frameField g y i)

/-- The pairing of the flux of a one-form with a covector, in the orthonormal frame. -/
def fluxDot (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) (B : ℂ × ℝ →L[ℝ] ℝ) : ℝ :=
  ∑ i, formFlux y A (tangentBasis i) * B (y.2 • tangentBasis i)

/-- The pairing of the flux of a map with the gradient of a function. -/
def fluxPair (f : ℂ × ℝ → Fin 3 → ℂ) (φ : ℂ × ℝ → ℝ) (y : ℂ × ℝ) : ℝ :=
  fluxDot y (fderiv ℝ f y) (fderiv ℝ φ y)

/-- The flux is linear in the direction. -/
theorem exists_linearMap_formFlux (y : ℂ × ℝ) (A : ℂ × ℝ →L[ℝ] Fin 3 → ℂ) :
    ∃ Φ : ℂ × ℝ →ₗ[ℝ] ℝ, ∀ v, Φ v = formFlux y A v := by
  refine ⟨(frobInnerL.flip (symTrace (frameTriple y A))).comp (frameFormL y A) -
    (1 / 2 : ℝ) • ∑ j, ((frobInnerL.flip (frameTriple y A j)).comp
      (symActL.flip (frameTriple y A j))), fun v => ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, smul_eq_mul]
  rfl

/-- The pairing of flux and covector is invariant. -/
theorem fluxDot_eq_of_covariant {g : SL(2, ℂ)} {p : UpperHalfSpace}
    {A A' : ℂ × ℝ →L[ℝ] Fin 3 → ℂ} {B B' : ℂ × ℝ →L[ℝ] ℝ}
    (hA : ∀ v, A' (fderiv ℝ (coordinateMap (moebius g)) (coords p) v) = adVec g (A v))
    (hB : ∀ v, B' (fderiv ℝ (coordinateMap (moebius g)) (coords p) v) = B v) :
    fluxDot (coords (moebius g p)) A' B' = fluxDot (coords p) A B := by
  obtain ⟨k, hk, hD, -⟩ := exists_frameForm_covariant hA
  obtain ⟨R, hRk, hR⟩ := tangentRot_linear hk
  obtain ⟨Φ', hΦ'⟩ := exists_linearMap_formFlux (coords (moebius g p)) A'
  have hsum := sum_bilin_comp_eq R hR
    ((LinearMap.mul ℝ ℝ).compl₁₂ Φ' ((moebius g p).t • B'.toLinearMap))
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, smul_eq_mul, hΦ', hRk] at hsum
  simp only [fluxDot, coords_snd, map_smul, smul_eq_mul]
  refine hsum.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have h1 := hB (p.t • tangentBasis i)
  have h2 := formFlux_eq_of_covariant hA (p.t • tangentBasis i)
  rw [hD, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  rw [hD, inv_smul_smul₀ (moebius g p).t_pos.ne', inv_smul_smul₀ p.t_pos.ne'] at h2
  rw [h2, h1]

/-- The pairing of two differentials is the polarisation of the squared norm. -/
theorem energyPair_eq_formDensity (u v : ℂ × ℝ → Fin 3 → ℂ) (y : ℂ × ℝ) :
    energyPair u v y = (formDensity y (fderiv ℝ u y + fderiv ℝ v y) -
      formDensity y (fderiv ℝ u y - fderiv ℝ v y)) / 4 := by
  have ha : ∀ A B : ℂ × ℝ →L[ℝ] Fin 3 → ℂ, ∀ i,
      frameTriple y (A + B) i = frameTriple y A i + frameTriple y B i ∧
        frameTriple y (A - B) i = frameTriple y A i - frameTriple y B i := by
    intro A B i
    constructor <;> ext l <;> fin_cases l <;>
      simp [frameTriple, frameForm, frameAd] <;> ring
  simp only [energyPair, formDensity, frameField, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ha _ _ i).1, (ha _ _ i).2]
  simp only [frobInner, Pi.add_apply, Pi.sub_apply, map_add, map_sub, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The pairing of covariant differentials is invariant. -/
theorem energyPair_eq_of_covariant {g : SL(2, ℂ)} {p : UpperHalfSpace}
    {u v u' v' : ℂ × ℝ → Fin 3 → ℂ}
    (hu : ∀ w, fderiv ℝ u' (coords (moebius g p))
      (fderiv ℝ (coordinateMap (moebius g)) (coords p) w) = adVec g (fderiv ℝ u (coords p) w))
    (hv : ∀ w, fderiv ℝ v' (coords (moebius g p))
      (fderiv ℝ (coordinateMap (moebius g)) (coords p) w) = adVec g (fderiv ℝ v (coords p) w)) :
    energyPair u' v' (coords (moebius g p)) = energyPair u v (coords p) := by
  rw [energyPair_eq_formDensity, energyPair_eq_formDensity,
    formDensity_eq_of_covariant (A := fderiv ℝ u (coords p) + fderiv ℝ v (coords p))
      fun w => by simp [hu, hv, adVec, Matrix.mulVec_add],
    formDensity_eq_of_covariant (A := fderiv ℝ u (coords p) - fderiv ℝ v (coords p))
      fun w => by simp [hu, hv, adVec, Matrix.mulVec_sub]]

namespace IsEquivariant

variable {c d : Γ → Fin 3 → ℂ} {f g : ℂ × ℝ → Fin 3 → ℂ}

/-- The inner product of the differentials of two equivariant maps is invariant. -/
theorem energyPair_smul (hL : IsLift L) (hf : IsEquivariant L c f) (hg : IsEquivariant L d g)
    (γ : Γ) (p : UpperHalfSpace) :
    energyPair f g (coords (γ • p)) = energyPair f g (coords p) := by
  obtain ⟨m, hm, hAd⟩ := hL.exists_matrix γ
  have hsmul : γ • p = moebius m p := by rw [hm]; rfl
  have e1 := fun v => hf.fderiv_covariant γ p v
  have e2 := fun v => hg.fderiv_covariant γ p v
  simp only [hsmul, ← hm, hAd] at e1 e2
  rw [hsmul]
  exact energyPair_eq_of_covariant e1 e2

/-- The pairing of the flux of an equivariant map with the gradient of an invariant function is
invariant. -/
theorem fluxPair_smul (hL : IsLift L) (hf : IsEquivariant L c f) (γ : Γ) (p : UpperHalfSpace)
    {φ φ' : ℂ × ℝ → ℝ} (hφ' : DifferentiableAt ℝ φ' (coords (γ • p)))
    (hφ : ∀ q : UpperHalfSpace, φ' (coords (γ • q)) = φ (coords q)) :
    fluxPair f φ' (coords (γ • p)) = fluxPair f φ (coords p) := by
  obtain ⟨m, hm, hAd⟩ := hL.exists_matrix γ
  have hsmul : ∀ q, γ • q = moebius m q := fun q => by rw [hm]; rfl
  have e1 := fun v => hf.fderiv_covariant γ p v
  simp only [hsmul, ← hm, hAd] at e1
  rw [hsmul] at hφ'
  have hev : φ' ∘ coordinateMap (moebius m) =ᶠ[𝓝 (coords p)] φ := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 0 < (coords p).2 from p.t_pos)] with y hy
    have := hφ (UpperHalfSpace.mk y.1 y.2 hy)
    rw [hsmul] at this
    rw [Function.comp_apply, coordinateMap, dif_pos hy]
    exact this
  have e2 : ∀ v, fderiv ℝ φ' (coords (moebius m p))
      (fderiv ℝ (coordinateMap (moebius m)) (coords p) v) = fderiv ℝ φ (coords p) v := by
    intro v
    have hφ'' : DifferentiableAt ℝ φ' (coordinateMap (moebius m) (coords p)) := by
      rwa [coordinateMap_coords]
    rw [← hev.fderiv_eq, fderiv_comp (coords p) hφ'' (differentiableAt_coordinateMap _ p),
      coordinateMap_coords]
    rfl
  rw [hsmul]
  exact fluxDot_eq_of_covariant e1 e2

end IsEquivariant

end SpineCalculus.InfinitesimalRigidity

end
