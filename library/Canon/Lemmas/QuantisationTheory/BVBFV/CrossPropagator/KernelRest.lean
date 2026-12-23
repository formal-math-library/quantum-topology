/-
Smooth rests of the kernels at a corner.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CornerModel
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# Smooth rests of kernels at the seam

A form on pairs which is smooth up to the seam and vanishes at two seam points on vectors along it
is, at a point and a seam point, a kernel which in polar coordinates vanishes on the face and at
radius zero on common motions.  So a corner model less such forms is a corner model with the same
forms at radius zero.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.legKernel`: the kernel of a form on pairs.
* `QuantisationTheory.BVBFV.CrossPropagator.polarRest`: it in polar coordinates.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_isPolarKernel_polarRest`
* `QuantisationTheory.BVBFV.CrossPropagator.IsCornerModel.sub_legKernel`

This file contains lemmas and auxiliary definitions only.
-/

open Metric Set Function
open scoped Topology ContDiff NNReal
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- **A form on pairs at a point and a seam point**, as a kernel of seam point and difference. -/
def legKernel (F : Coord (n + 1) × Coord (n + 1) →
      (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ) (p : SeamPair n) :
    SeamPair n [⋀^Fin n]→L[ℝ] ℝ :=
  (F (seamEnds p).swap).compContinuousLinearMap
    (((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)).comp seamEnds)

/-- The point and the seam point with polar coordinates `q`. -/
def polarEnds (q : PolarVector n) : Coord (n + 1) × Coord (n + 1) :=
  (seamInclusion q.2.1 + q.1 • q.2.2, seamInclusion q.2.1)

/-- The kernel in polar coordinates. -/
def polarRest (F : Coord (n + 1) × Coord (n + 1) →
      (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ) (q : PolarVector n) :
    PolarVector n [⋀^Fin n]→L[ℝ] ℝ :=
  (F (polarEnds q)).compContinuousLinearMap (fderiv ℝ polarEnds q)

theorem contDiff_polarEnds : ContDiff ℝ ∞ (polarEnds (n := n)) := by
  unfold polarEnds
  fun_prop

theorem fderiv_polarEnds (q v : PolarVector n) : fderiv ℝ polarEnds q v =
    (seamInclusion v.2.1 + (v.1 • q.2.2 + q.1 • v.2.2), seamInclusion v.2.1) := by
  let pz : PolarVector n →L[ℝ] Coord (n + 1) := seamInclusion.comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1))).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × Coord (n + 1))))
  let pθ : PolarVector n →L[ℝ] Coord (n + 1) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1))).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × Coord (n + 1)))
  have h : HasFDerivAt (polarEnds (n := n)) _ q :=
    (pz.hasFDerivAt.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul pθ.hasFDerivAt)).prodMk
      pz.hasFDerivAt
  rw [h.fderiv]
  refine Prod.ext ?_ rfl
  show seamInclusion v.2.1 + (q.1 • v.2.2 + v.1 • q.2.2) = _
  rw [add_comm (q.1 • v.2.2)]

variable {F : Coord (n + 1) × Coord (n + 1) → (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} {T : Set (Coord (n + 1))}
  (hF : ContDiffOn ℝ ∞ F (T ×ˢ T))
  (hT : closedBall (seamInclusion z₀) (2 * ε) ∩ {y | 0 ≤ y 0} ⊆ T)
  (hvan : ∀ a ∈ T, ∀ b ∈ T, a 0 = 0 → b 0 = 0 →
    ∀ v : Fin n → Coord (n + 1) × Coord (n + 1), (∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) →
      F (a, b) v = 0)
include hF hT hvan

/-- **It is a polar kernel** with the law of the kernel, zero at radius zero on common motions. -/
theorem exists_isPolarKernel_polarRest (hε : 0 < ε) :
    ∃ L, IsPolarKernel (polarRest F) ε z₀ L ∧ HasPolarLaw (legKernel F) (polarRest F) ε z₀ ∧
      ∀ b ∈ closedBall z₀ ε, ∀ θ, ∀ ξ : Fin n → SeamPair n,
        polarRest F (0, (b, θ)) (fun i => (0, ξ i)) = 0 := by
  set C : Set (PolarVector n) :=
    Icc 0 ε ×ˢ (closedBall z₀ ε ×ˢ (closedBall 0 1 ∩ {θ | 0 ≤ θ 0}))
  have hseam : ∀ b ∈ closedBall z₀ ε, seamInclusion b ∈ T := fun b hb => hT ⟨by
    rw [mem_closedBall, dist_eq_norm, ← map_sub, norm_seamInclusion, ← dist_eq_norm]
    linarith [mem_closedBall.1 hb], (seamInclusion_zero b).ge⟩
  have hmaps : MapsTo polarEnds C (T ×ˢ T) := by
    rintro ⟨ρ, b, θ⟩ ⟨⟨hρ0, hρ1⟩, hb, hθ, hθ0⟩
    replace hθ : ‖θ‖ ≤ 1 := mem_closedBall_zero_iff.1 hθ
    refine ⟨hT ⟨?_, ?_⟩, hseam b hb⟩
    · rw [mem_closedBall, dist_eq_norm]
      refine (le_of_eq (by simp [polarEnds, add_sub_right_comm, ← map_sub])).trans
        ((norm_add_le (seamInclusion (b - z₀)) (ρ • θ)).trans ?_)
      rw [norm_seamInclusion, norm_smul, Real.norm_of_nonneg hρ0, ← dist_eq_norm]
      have h1 : ρ * ‖θ‖ ≤ ρ := mul_le_of_le_one_right hρ0 hθ
      have h2 := mem_closedBall.1 hb
      show dist b z₀ + ρ * ‖θ‖ ≤ 2 * ε
      linarith [show ρ ≤ ε from hρ1]
    · show 0 ≤ (seamInclusion b + ρ • θ) 0
      simp only [PiLp.add_apply, seamInclusion_zero, PiLp.smul_apply, smul_eq_mul, zero_add]
      exact mul_nonneg hρ0 hθ0
  have hhalf : Convex ℝ {θ : Coord (n + 1) | 0 ≤ θ 0} :=
    convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap.isLinear 0
  have hCv : Convex ℝ C := (convex_Icc _ _).prod
    ((convex_closedBall _ _).prod ((convex_closedBall _ _).inter hhalf))
  have hCc : IsCompact C := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)))
  have hs : ContDiffOn ℝ ∞ (polarRest F) C :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp contDiff_polarEnds.contDiffOn hmaps).prodMk
        (contDiff_polarEnds.fderiv_right (by simp)).contDiffOn)
  obtain ⟨K, hK⟩ := hs.exists_lipschitzOnWith (by simp) hCv hCc
  obtain ⟨B, hB⟩ := hCc.exists_bound_of_continuousOn hs.continuousOn
  have hsub : polarDomain ε z₀ ⊆ C := fun p hp =>
    ⟨hp.1, hp.2.1, mem_closedBall_zero_iff.2 hp.2.2.1.le, hp.2.2.2⟩
  have hzero : ∀ b ∈ closedBall z₀ ε, ∀ (θ : Coord (n + 1)) (ξ : Fin n → SeamPair n),
      polarRest F (0, (b, θ)) (fun i => (0, ξ i)) = 0 := fun b hb θ ξ => by
    show F (polarEnds (0, (b, θ))) (fun i => fderiv ℝ polarEnds (0, (b, θ)) (0, ξ i)) = 0
    simp only [fderiv_polarEnds, polarEnds, zero_smul, add_zero]
    exact hvan _ (hseam b hb) _ (hseam b hb) (seamInclusion_zero b) (seamInclusion_zero b) _
      fun i => ⟨seamInclusion_zero _, seamInclusion_zero _⟩
  refine ⟨max B K, ⟨le_max_of_le_right K.2, fun p hp => (hB p (hsub hp)).trans (le_max_left _ _),
    fun p hp q hq => (hK.norm_sub_le (hsub hp) (hsub hq)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), fun p hp hp0 u hu => ?_,
    fun b hb θ _ _ w => ?_⟩, fun p _ _ _ u => ?_, hzero⟩
  · show F (polarEnds p) (fun i => fderiv ℝ polarEnds p (u i)) = 0
    obtain ⟨h1, h2⟩ := hmaps (hsub hp)
    refine hvan _ h1 _ h2 (by simp [polarEnds, hp0]) (seamInclusion_zero _) _ fun i => ?_
    rw [fderiv_polarEnds]
    exact ⟨by simp [hp0, hu i], seamInclusion_zero _⟩
  · rw [hzero b hb θ fun i => (0, w i)]
    exact hzero b hb _ fun i => (0, mirror (w i))
  · show F (seamEnds _).swap _ = F (polarEnds p) fun i => fderiv ℝ polarEnds p (u i)
    refine congrArg₂ (fun x y => F x y) rfl (funext fun i => ?_)
    rw [fderiv_polarEnds]
    rfl

omit hF hT hvan in
/-- Differences of polar kernels are polar kernels. -/
theorem IsPolarKernel.sub {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {L L' : ℝ}
    (h : IsPolarKernel Φ ε z₀ L) (h' : IsPolarKernel Ψ ε z₀ L') :
    IsPolarKernel (Φ - Ψ) ε z₀ (L + L') where
  nonneg := add_nonneg h.nonneg h'.nonneg
  bound p hp := (norm_sub_le _ _).trans (add_le_add (h.bound p hp) (h'.bound p hp))
  lipschitz p hp q hq := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.lipschitz p hp q hq) (h'.lipschitz p hp q hq))
  face p hp hp0 u hu := by
    rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h.face p hp hp0 u hu,
      h'.face p hp hp0 u hu, sub_zero]
  even b hb θ hθ hθ0 w := by
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h.even b hb θ hθ hθ0 w,
      h'.even b hb θ hθ hθ0 w]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {χ : EuclideanSpace ℝ (Fin n) → ℝ} {k k' : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ}
  {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ}
  {Fl Fl' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) →
    (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] X}
  {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- **A corner model less smooth rests** is a corner model with the same forms at radius zero. -/
theorem IsCornerModel.sub_legKernel (hM : IsCornerModel χ k k' Φ Ψ Fl Fl' π Γ ε z₀)
    {F' : Coord (n + 1) × Coord (n + 1) → (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}
    (hF' : ContDiffOn ℝ ∞ F' (T ×ˢ T))
    (hvan' : ∀ a ∈ T, ∀ b ∈ T, a 0 = 0 → b 0 = 0 →
      ∀ v : Fin n → Coord (n + 1) × Coord (n + 1), (∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) →
        F' (a, b) v = 0) :
    IsCornerModel χ (k - legKernel F) (k' - legKernel F') (Φ - polarRest F) (Ψ - polarRest F')
      Fl Fl' π Γ ε z₀ := by
  obtain ⟨L, hL, hlaw, h0⟩ := exists_isPolarKernel_polarRest hF hT hvan hM.pos
  obtain ⟨L', hL', hlaw', h0'⟩ := exists_isPolarKernel_polarRest hF' hT hvan' hM.pos
  obtain ⟨M, hΦ⟩ := hM.polar
  obtain ⟨M', hΨ⟩ := hM.polar'
  have h4 : closedBall z₀ (ε / 4) ⊆ closedBall z₀ ε :=
    closedBall_subset_closedBall (by linarith [hM.pos])
  exact
    { pos := hM.pos
      polar := ⟨_, hΦ.sub hL⟩
      polar' := ⟨_, hΨ.sub hL'⟩
      law := fun p hp h1 h2 u => by
        simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hM.law p hp h1 h2 u,
          hlaw p hp h1 h2 u]
      law' := fun p hp h1 h2 u => by
        simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hM.law' p hp h1 h2 u,
          hlaw' p hp h1 h2 u]
      face := hM.face
      face' := hM.face'
      flat := fun b hb θ hθ hθ0 ξ => by
        rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hM.flat b hb θ hθ hθ0 ξ,
          h0 b (h4 hb) θ ξ, sub_zero]
      flat' := fun b hb θ hθ hθ0 ξ => by
        rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hM.flat' b hb θ hθ hθ0 ξ,
          h0' b (h4 hb) θ ξ, sub_zero]
      horizontal_shear := hM.horizontal_shear
      shear_eq := hM.shear_eq
      lipschitz := hM.lipschitz
      support := hM.support }

end QuantisationTheory.BVBFV.CrossPropagator

end
