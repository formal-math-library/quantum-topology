/-
Fields whose lines are wound about the axis of a handle.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WindingVectors

/-!
# Wound fields

A diffeomorphism that winds one handle about its axis carries a field with turned handles to such a
field. The one-form is carried only up to a differential, so that it changes little.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasBentNecks.exists_hasTurnedHandles`: **wound fields
  have turned handles.**
* `SeibergWitten.HeegaardPlug.AlignedField.exists_turnedPath`: the field of the plug, wound more and
  more.
-/

open Complex Filter Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The field that belongs to a two-form in the flat metric. -/
private def formVector (η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 =>
    η ![EuclideanSpace.single (k + 1) (1 : ℝ), EuclideanSpace.single (k + 2) (1 : ℝ)]

private theorem sum_smul_eq_formVector (η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)
    (f : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ∑ k, η ![f (k + 1), f (k + 2)] • f k = (Matrix.of fun i j => f i j).det • formVector η := by
  have h1 (k : Fin 3) : η ![f (k + 1), f (k + 2)] =
      (formVector η).ofLp ⬝ᵥ ((f (k + 1)).ofLp ⨯₃ (f (k + 2)).ofLp) := twoForm_apply η _ _
  generalize formVector η = u at h1 ⊢
  ext j
  simp only [h1, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.det_fin_three, Matrix.of_apply, cross_apply, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceAdd,
    zero_add]
  fin_cases j <;> simp <;> ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

section Wound

variable {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {f : M → ℝ}
  {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A one-form that is carried by a diffeomorphism, except for the differential of `f`. -/
private def woundForm (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (f : M → ℝ)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓡 3) (𝓡 3) Φ.symm (η - differential (𝓡 3) f) + differential (𝓡 3) f

private theorem isSmoothForm_woundForm (hη : IsSmoothForm (𝓡 3) η)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) : IsSmoothForm (𝓡 3) (woundForm Φ f η) :=
  ((hη.sub (isSmoothForm_differential hf)).pullback Φ.symm.contMDiff).add
    (isSmoothForm_differential hf)

private theorem woundForm_apply (x : M) (u : TangentSpace (𝓡 3) x) :
    woundForm Φ f η (Φ x) (fun _ => mfderiv (𝓡 3) (𝓡 3) Φ x u) =
      η x (fun _ => u) - differential (𝓡 3) f x (fun _ => u) +
        differential (𝓡 3) f (Φ x) fun _ => mfderiv (𝓡 3) (𝓡 3) Φ x u := by
  have h1 := congrArg (fun θ => θ x fun _ => u)
    (pullback_symm_pullback Φ.symm (η - differential (𝓡 3) f))
  exact congrArg (· + _) h1

private theorem extDeriv_woundForm (hη : IsSmoothForm (𝓡 3) η) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (x : M) (u : Fin 2 → TangentSpace (𝓡 3) x) :
    extDeriv (𝓡 3) (woundForm Φ f η) (Φ x) (fun i => mfderiv (𝓡 3) (𝓡 3) Φ x (u i)) =
      extDeriv (𝓡 3) η x u := by
  have hd : extDeriv (𝓡 3) (differential (𝓡 3) f) = 0 :=
    extDeriv_extDeriv (isSmoothForm_functionForm hf)
  have hf' := isSmoothForm_differential hf
  have h0 := extDeriv_add (hη.sub hf') hf'
  rw [sub_add_cancel, hd, add_zero] at h0
  have h1 : extDeriv (𝓡 3) (woundForm Φ f η) =
      pullback (𝓡 3) (𝓡 3) Φ.symm (extDeriv (𝓡 3) η) := by
    rw [woundForm, extDeriv_add ((hη.sub hf').pullback Φ.symm.contMDiff) hf', hd, add_zero,
      extDeriv_pullback_diffeomorph, h0]
  rw [h1]
  exact congrArg (fun θ => θ x u) (pullback_symm_pullback Φ.symm (extDeriv (𝓡 3) η))

/-- Where the diffeomorphism rests the one-form does not change. -/
private theorem woundForm_eq {x : M} (h : ∀ᶠ y in 𝓝 x, Φ y = y) : woundForm Φ f η x = η x := by
  have h1 : mfderiv (𝓡 3) (𝓡 3) Φ x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (Filter.EventuallyEq.mfderiv_eq (show Φ =ᶠ[𝓝 x] id from h)).trans mfderiv_id
  ext v
  have h2 : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  have h3 := woundForm_apply (Φ := Φ) (f := f) (η := η) x (v 0)
  have h4 (θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
      θ (Φ x) (fun _ => mfderiv (𝓡 3) (𝓡 3) Φ x (v 0)) = θ x fun _ => v 0 :=
    congrArg₂ (fun (x : M) (u : EuclideanSpace ℝ (Fin 3)) => θ x fun _ => u) h.self_of_nhds
      (DFunLike.congr_fun h1 (v 0))
  rw [h4, h4, sub_add_cancel] at h3
  rw [h2]
  exact h3

end Wound

namespace AlignedField

/-- The direction of a field in the coordinates of a handle. -/
private theorem exists_vector_eq_formVector (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {G : ExactField o} (hG : G.frame = N.frame) (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) :
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
    let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) G.form (N.handle j p)
    ∃ k : ℝ, 0 < k ∧ G.vector (G.field (N.handle j p)) (N.handle j p) =
      k • D (formVector (η.compContinuousLinearMap D)) := by
  intro D η
  let f (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := μ⁻¹ • H.frame k p
  have h1 (k : Fin 3) : D (f k) = N.frame k (N.handle j p) := by
    refine (map_smul D μ⁻¹ (H.frame k p)).trans ?_
    exact (congrArg (μ⁻¹ • ·) ((N.isScaled j).mfderiv_frame p hp k)).trans (inv_smul_smul₀ hμ.ne' _)
  refine ⟨(Matrix.of fun i j => f i j).det, ?_, ?_⟩
  · have h2 : (Matrix.of fun i j => f i j) =
        μ⁻¹ • Matrix.of fun i j => (show EuclideanSpace ℝ (Fin 3) from H.frame i p) j := rfl
    rw [h2, Matrix.det_smul]
    exact mul_pos (by positivity) (H.isPositiveFrame.det_pos p)
  · rw [← map_smul, ← sum_smul_eq_formVector, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, h1, G.field_apply, hG]
    refine congrArg (· • (show EuclideanSpace ℝ (Fin 3) from N.frame k (N.handle j p))) ?_
    change η _ = η _
    congr 1
    funext i
    fin_cases i
    · exact (h1 _).symm
    · exact (h1 _).symm

/-- A function on a handle, extended to the manifold. -/
private theorem exists_function [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (j : Fin g ⊕ Fin g) {C₀ : ℝ} (h0 : 0 ≤ C₀) (hC : C₀ < B) {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (ball 0 B)) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ C₀ → ∀ y : EuclideanSpace ℝ (Fin 3),
        differential (𝓡 3) f (N.handle j p)
          (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) = fderiv ℝ ψ p y := by
  have hs : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨(2 * C₀ + B) / 3, (C₀ + 2 * B) / 3, by linarith, by linarith⟩
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      ((N.handle j).target.indicator ((fun p => χ p * ψ p) ∘ (N.handle j).symm)) := by
    refine (N.isScaled j).isSmoothChart.contMDiff_indicator (hs ▸ χ.contDiff.contDiffOn.mul hψ)
      (isCompact_closedBall 0 ((C₀ + 2 * B) / 3)) (hs ▸ closedBall_subset_ball (by linarith))
      fun p _ hp => ?_
    rw [χ.zero_of_le_dist (not_le.1 hp).le, zero_mul]
  refine ⟨_, hf, fun p hp y => ?_⟩
  have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.trans_lt hC)
  have h1 : (N.handle j).target.indicator ((fun p => χ p * ψ p) ∘ (N.handle j).symm) ∘
      N.handle j =ᶠ[𝓝 p] ψ := by
    filter_upwards [isOpen_ball.mem_nhds hpB, χ.eventuallyEq_one_of_mem_ball (x := p)
      (mem_ball_zero_iff.2 (by change ‖p‖ < (2 * C₀ + B) / 3; linarith))] with q hq hq1
    have h2 := hs.ge hq
    rw [Function.comp_apply, indicator_of_mem ((N.handle j).map_source h2), Function.comp_apply,
      (N.handle j).left_inv h2, hq1, Pi.one_apply, one_mul]
  have h2 := (hf.mdifferentiable (by simp) (N.handle j p)).hasMFDerivAt.comp p
    ((N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt (hs.ge hpB)).hasMFDerivAt
  refine (congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; rfl)).trans
    ((differential_apply (hf.mdifferentiable (by simp) _) _).trans ?_)
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A y)
    (h2.mfderiv.symm.trans h1.mfderiv_eq)

section

variable {l C₀ : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
  {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The differential of a diffeomorphism in the coordinates of a handle. -/
private theorem mfderiv_handle (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g}
    (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) (hp' : Ψ p ∈ ball 0 B) (y : EuclideanSpace ℝ (Fin 3)) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Φ (N.handle j p)
      (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y)) =
        mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ p) (fderiv ℝ Ψ p y) := by
  have hs : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have h1 {p} (hp : p ∈ ball 0 B) :=
    ((N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt (hs.ge hp)).hasMFDerivAt
  have h2 := (Φ.mdifferentiable (by simp) (N.handle j p)).hasMFDerivAt.comp p (h1 hp)
  have h3 := (h1 hp').comp p (Ψ.mdifferentiable (by simp) p).hasMFDerivAt
  have h4 : Φ ∘ N.handle j =ᶠ[𝓝 p] N.handle j ∘ Ψ := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq using hΦ q hq
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A y)
    (h2.mfderiv.symm.trans (h4.mfderiv_eq.trans h3.mfderiv))

/-- The direction of a field that is carried by a diffeomorphism. -/
private theorem exists_vector_wound (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {G G' : ExactField o} (hG : G.frame = N.frame) (hG' : G'.frame = N.frame) {j : Fin g ⊕ Fin g}
    (hΨ : ∀ p, C₀ ≤ ‖p‖ → Ψ p = p) (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p))
    (hd : ∀ x, ∀ u : Fin 2 → TangentSpace (𝓡 3) x,
      extDeriv (𝓡 3) G'.form (Φ x) (fun i => mfderiv (𝓡 3) (𝓡 3) Φ x (u i)) =
        extDeriv (𝓡 3) G.form x u)
    {p y : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hp' : Ψ p ∈ ball 0 B) {k : ℝ}
    (hk : 0 < k) (h : G.vector (G.field (N.handle j p)) (N.handle j p) =
      (zeroSign j * k) • mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) :
    ∃ k' : ℝ, 0 < k' ∧ G'.vector (G'.field (N.handle j (Ψ p))) (N.handle j (Ψ p)) =
      (zeroSign j * k') • mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ p) (fderiv ℝ Ψ p y) := by
  obtain ⟨c, hc, h1⟩ := N.exists_vector_eq_formVector hμ hG j hp
  obtain ⟨c', hc', h2⟩ := N.exists_vector_eq_formVector hμ hG' j hp'
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
  let D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ p)
  let E := fderiv ℝ Ψ p
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) G.form (N.handle j p)
  let η' : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) G'.form (N.handle j (Ψ p))
  have hη : η.compContinuousLinearMap D =
      (η'.compContinuousLinearMap D').compContinuousLinearMap E := by
    ext u
    refine (hd (N.handle j p) fun i => D (u i)).symm.trans ?_
    exact congrArg₂ (fun (x : M) (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
      extDeriv (𝓡 3) G'.form x u) (hΦ p hp) (funext fun i => N.mfderiv_handle hΦ hp hp' (u i))
  have hδ := det_fderiv_pos_of_eq hΨ p
  set s := (Matrix.of fun i j : Fin 3 => fderiv ℝ Ψ p (EuclideanSpace.single i 1) j).det
  have h3 : E (formVector (η.compContinuousLinearMap D)) =
      s • formVector (η'.compContinuousLinearMap D') := by
    refine Eq.trans ?_ (sum_smul_eq_formVector _ fun k => E (EuclideanSpace.single k 1))
    rw [← sum_smul_single (formVector _), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    refine congrArg (· • E (EuclideanSpace.single k 1)) ?_
    change (η.compContinuousLinearMap D) _ = _
    rw [hη]
    change (η'.compContinuousLinearMap D') _ = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have h4 : c • formVector (η.compContinuousLinearMap D) = (zeroSign j * k) • y := by
    have h4 : Function.Injective D := by
      have h5 := (N.isScaled j).isSmoothChart.mdifferentiable.mfderiv_injective
        ((N.isScaled j).source_eq.ge hp)
      exact h5
    refine h4 ?_
    rw [map_smul, map_smul]
    exact h1.symm.trans h
  refine ⟨c' * s⁻¹ * c⁻¹ * k, by positivity, h2.trans ?_⟩
  change c' • D' (formVector (η'.compContinuousLinearMap D')) = _ • D' (E y)
  have h5 : formVector (η'.compContinuousLinearMap D') = (s⁻¹ * c⁻¹ * (zeroSign j * k)) • E y := by
    rw [← inv_smul_smul₀ hδ.ne' (formVector (η'.compContinuousLinearMap D')), ← h3,
      ← inv_smul_smul₀ hc.ne' (formVector (η.compContinuousLinearMap D)), h4]
    simp only [map_smul, smul_smul]
    congr 1
    ring
  rw [h5, map_smul, smul_smul]
  congr 1
  ring

private theorem abs_zeroSign (j : Fin g ⊕ Fin g) : |zeroSign j| = 1 := by
  cases j <;> simp [zeroSign]

/-- The bound for the one-form of a linear zero. -/
private theorem abs_mul_sub_le {p y : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ C₀) :
    |-(p 2 * (p 0 * y 1 - p 1 * y 0)) / 2| ≤ C₀ ^ 2 * ‖y‖ := by
  have h1 (k : Fin 3) : |p k| ≤ C₀ := (PiLp.norm_apply_le p k).trans hp
  have h2 (k : Fin 3) : |y k| ≤ ‖y‖ := PiLp.norm_apply_le y k
  have h0 : 0 ≤ C₀ := (norm_nonneg p).trans hp
  have h3 : |p 0 * y 1 - p 1 * y 0| ≤ C₀ * ‖y‖ + C₀ * ‖y‖ := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (h1 0) (h2 1) (abs_nonneg _) h0
    · exact mul_le_mul (h1 1) (h2 0) (abs_nonneg _) h0
  rw [abs_div, abs_neg, abs_mul, abs_two]
  linarith [mul_le_mul (h1 2) h3 (abs_nonneg _) h0]

/-- A field with turned handles, wound in one of the handles. -/
private theorem HasTurnedHandles.wound [T2Space M] {N : AlignedField F A H P ν ε δ μ B}
    {t C C₁ K : ℝ} {G G' : ExactField o} (hG₁ : N.HasTurnedHandles l C₁ t G)
    (hG : N.HasTurnedHandles l C t G) (hμ : 0 < μ) (hl : 0 < l) (h0 : 0 ≤ C₀) (hC₀ : C₀ ≤ C₁)
    (hK0 : 0 ≤ K) (hC : C₁ + (2 * C₁ + C₀ ^ 2) * K + C₀ ^ 2 ≤ C) (hB : C < B)
    {j : Fin g ⊕ Fin g} (hΨ : IsWinding (H.radius 1) l Ψ) (hΨ₀ : ∀ p, C₀ ≤ ‖p‖ → Ψ p = p)
    (hΨK : ∀ p y, ‖p‖ ≤ C₀ → ‖fderiv ℝ Ψ p y‖ ≤ K * ‖y‖ ∧ ‖y‖ ≤ K * ‖fderiv ℝ Ψ p y‖)
    (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p))
    (hΦ' : ∀ x ∉ (N.handle j).target, Φ x = x) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hfN : ∀ p ∈ H.shell l C₀, ∀ y : EuclideanSpace ℝ (Fin 3),
      let x := N.handle j p
      let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
      N.form x (fun _ => y') = differential (𝓡 3) f x (fun _ => y') +
        zeroSign j * μ ^ 2 * (-(p 2 * (p 0 * y 1 - p 1 * y 0)) / 2))
    (hG' : G'.frame = N.frame) (hG'f : G'.form = woundForm Φ f G.form)
    (hcore : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ C₀ → √(p 0 ^ 2 + p 1 ^ 2) < H.radius 1 →
      |p 2| < 2 * l → G'.form (N.handle j p) = G.form (N.handle j p)) :
    N.HasTurnedHandles l C t G' := by
  have hC₁0 := h0.trans hC₀
  have hC₀2 := sq_nonneg C₀
  have hC₁K := mul_nonneg hC₁0 hK0
  have hC₀K := mul_nonneg hC₀2 hK0
  have hC₁ : C₁ ≤ C := by linarith
  have hCB : C₀ < B := hC₀.trans_lt (hC₁.trans_lt hB)
  have hs : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  let Q := N.handle j '' closedBall 0 C₀
  have hQ : IsOpen Qᶜ := (N.isClosed_handle_image (isCompact_closedBall 0 C₀)
    (closedBall_subset_ball hCB) j).isOpen_compl
  have hΦQ (x : M) (hx : x ∈ Qᶜ) : Φ x = x := by
    by_cases h : x ∈ (N.handle j).target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ball 0 B, N.handle j p = x :=
        ⟨_, hs.le ((N.handle j).map_target h), (N.handle j).right_inv h⟩
      rw [hΦ p hp, hΨ₀ p (not_lt.1 fun h1 => hx ⟨p, mem_closedBall_zero_iff.2 h1.le, rfl⟩)]
    · exact hΦ' x h
  have hGQ (x : M) (hx : x ∈ Qᶜ) : G'.form x = G.form x := by
    rw [hG'f]
    exact woundForm_eq (eventually_of_mem (hQ.mem_nhds hx) hΦQ)
  have hnorm {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖Ψ p‖ ≤ C₀) : ‖p‖ ≤ C₀ := by
    by_contra! h
    exact (hp.trans_lt h).ne (congrArg _ (hΨ₀ p h.le))
  -- the points of the handle
  have hcases (i : Fin g ⊕ Fin g) (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ H.shell l C) :
      N.handle i q ∈ Qᶜ ∨ i = j ∧ q ∈ H.shell l C₀ ∧ ∃ p ∈ H.shell l C₀, Ψ p = q := by
    by_cases h : N.handle i q ∈ Qᶜ
    · exact .inl h
    obtain ⟨q', hq', h1⟩ := not_not.1 h
    obtain ⟨rfl, rfl⟩ := N.eq_of_handle_eq_handle (closedBall_subset_ball hCB hq')
      (mem_ball_zero_iff.2 (hq.1.trans_lt hB)) h1
    rw [mem_closedBall_zero_iff] at hq'
    obtain ⟨p, rfl⟩ : ∃ p, Ψ p = q' := Ψ.surjective q'
    refine .inr ⟨rfl, ⟨hq', hq.2⟩, p, ⟨hnorm hq', ?_⟩, rfl⟩
    rw [← hΨ.sq_add_sq]
    refine hq.2.imp_right fun h2 => ?_
    rwa [← hΨ.apply_two p (.inr (not_lt.1 fun h3 => ?_))]
    linarith [hΨ.abs_apply_two_lt p h3]
  refine ⟨hG', fun x hx => ?_, fun i q hq => ?_, fun i q hq y => ?_⟩
  · refine Eq.trans ?_ (hG.form_eq x hx)
    by_cases h : x ∈ Qᶜ
    · exact hGQ x h
    obtain ⟨p, hp, rfl⟩ := not_not.1 h
    rw [mem_closedBall_zero_iff] at hp
    have h1 : ¬(H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|) := fun h1 =>
      hx j ⟨p, ⟨hp.trans (hC₀.trans hC₁), h1⟩, rfl⟩
    rw [not_or, not_le, not_le] at h1
    exact hcore p hp h1.1 h1.2
  · obtain h | ⟨rfl, -, p, hp, rfl⟩ := hcases i q hq
    · obtain ⟨y, hy, k, hk, h1⟩ := hG.exists_vector_eq i q hq
      obtain ⟨k', hk', h2⟩ := ExactField.exists_vector_eq_smul_vector (F := G) (N := G')
        (extDeriv_congr_of_eventuallyEq (eventually_of_mem (hQ.mem_nhds h) hGQ))
      refine ⟨y, hy, k' * k, by positivity, ?_⟩
      rw [h2, h1, smul_smul]
      congr 1
      ring
    · obtain ⟨y, hy, k, hk, h1⟩ := hG₁.exists_vector_eq i p ⟨hp.1.trans hC₀, hp.2⟩
      obtain ⟨k', hk', h2⟩ := N.exists_vector_wound hμ hG.frame_eq hG' hΨ₀ hΦ
        (fun x u => hG'f ▸ extDeriv_woundForm G.isSmoothForm hf x u)
        (mem_ball_zero_iff.2 (hp.1.trans_lt hCB)) (mem_ball_zero_iff.2 (hq.1.trans_lt hB)) hk h1
      refine ⟨_, hΨ.isOutward hl hy hC₁ ((hΨK p y hp.1).1.trans ?_), k', hk', h2⟩
      linarith [mul_le_mul_of_nonneg_left hy.norm_le hK0]
  · obtain h | ⟨rfl, hq₀, p, hp, rfl⟩ := hcases i q hq
    · intro x y'
      rw [show G'.form x = G.form x from hGQ x h]
      exact hG.abs_form_sub_le i q hq y
    · obtain ⟨z, rfl⟩ : ∃ z, fderiv ℝ Ψ p z = y := by
        have h1 := (Ψ.mfderivToContinuousLinearEquiv (by simp) p).surjective y
        rw [← mfderiv_eq_fderiv]
        exact h1
      have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hCB)
      have hqB : Ψ p ∈ ball 0 B := mem_ball_zero_iff.2 (hq.1.trans_lt hB)
      intro x y'
      have h1 := hG₁.abs_form_sub_le i p ⟨hp.1.trans hC₀, hp.2⟩ z
      have h2 := hfN p hp z
      have h3 := hfN (Ψ p) hq₀ (fderiv ℝ Ψ p z)
      have h4 := woundForm_apply (Φ := Φ) (f := f) (η := G.form) (N.handle i p)
        (mfderiv (𝓡 3) (𝓡 3) (N.handle i) p z)
      have h5 (θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
          θ (Φ (N.handle i p)) (fun _ => mfderiv (𝓡 3) (𝓡 3) Φ (N.handle i p)
            (mfderiv (𝓡 3) (𝓡 3) (N.handle i) p z)) = θ x fun _ => y' :=
        congrArg₂ (fun (x : M) (u : EuclideanSpace ℝ (Fin 3)) => θ x fun _ => u) (hΦ p hpB)
          (N.mfderiv_handle hΦ hpB hqB z)
      rw [h5, h5, ← hG'f] at h4
      have h6 := abs_mul_sub_le (y := z) hp.1
      have h7 := abs_mul_sub_le (y := fderiv ℝ Ψ p z) hq₀.1
      set α := -(p 2 * (p 0 * z 1 - p 1 * z 0)) / 2
      set β := -(Ψ p 2 * (Ψ p 0 * fderiv ℝ Ψ p z 1 - Ψ p 1 * fderiv ℝ Ψ p z 0)) / 2
      have h8 : |zeroSign i * μ ^ 2 * α - zeroSign i * μ ^ 2 * β| ≤
          μ ^ 2 * (C₀ ^ 2 * ‖z‖ + C₀ ^ 2 * ‖fderiv ℝ Ψ p z‖) := by
        rw [← mul_sub, abs_mul, abs_mul, abs_zeroSign, one_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h6 h7)) (by positivity)
      have h9 := (hΨK p z hp.1).2
      have h10 {a b c e v y : ℝ} (h1 : |a - b| ≤ C₁ * μ ^ 2 * ‖z‖)
          (h2 : b = c + zeroSign i * μ ^ 2 * α) (h3 : v = e + zeroSign i * μ ^ 2 * β)
          (h4 : y = a - c + e) : |y - v| ≤ C * μ ^ 2 * ‖fderiv ℝ Ψ p z‖ := by
        have h5 : y - v = (a - b) + (zeroSign i * μ ^ 2 * α - zeroSign i * μ ^ 2 * β) := by
          rw [h4, h3, h2]
          ring
        have h11 : (C₁ + C₀ ^ 2) * K + C₀ ^ 2 ≤ C := by linarith
        rw [h5]
        refine (abs_add_le _ _).trans ((add_le_add h1 h8).trans ?_)
        calc C₁ * μ ^ 2 * ‖z‖ + μ ^ 2 * (C₀ ^ 2 * ‖z‖ + C₀ ^ 2 * ‖fderiv ℝ Ψ p z‖)
            = μ ^ 2 * ((C₁ + C₀ ^ 2) * ‖z‖ + C₀ ^ 2 * ‖fderiv ℝ Ψ p z‖) := by ring
          _ ≤ μ ^ 2 * ((C₁ + C₀ ^ 2) * (K * ‖fderiv ℝ Ψ p z‖) + C₀ ^ 2 * ‖fderiv ℝ Ψ p z‖) := by
              gcongr
          _ = ((C₁ + C₀ ^ 2) * K + C₀ ^ 2) * (μ ^ 2 * ‖fderiv ℝ Ψ p z‖) := by ring
          _ ≤ C * (μ ^ 2 * ‖fderiv ℝ Ψ p z‖) := mul_le_mul_of_nonneg_right h11 (by positivity)
          _ = _ := by ring
      exact h10 h1 h2 h3 h4

end

/-- **Wound fields have turned handles**, if the winding rests near the axis. The constant is the
same for all windings of a family. -/
theorem HasBentNecks.exists_hasTurnedHandles [T2Space M] (H : Handle w d) (hw : 0 < w) {l C₀ : ℝ}
    (hl : H.core < l) (hl' : w / (π * H.core ^ 2) < l)
    {Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΨ : IsCompactlySupportedIsotopy (𝓡 3) Ψ) (hΨl : ∀ s, IsWinding (H.radius 1) l (Ψ s))
    (hΨC : ∀ s p, C₀ ≤ ‖p‖ → Ψ s p = p) : ∃ C,
    ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      (N : AlignedField F A H P ν ε δ μ B) (G : ExactField o), 0 < μ → C < B → N.HasBentNecks G →
      N.HasTurnedHandles l C 1 G ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius 1 → |p 2| ≤ 2 * l → Ψ s p = p) →
        ∀ (j : Fin g ⊕ Fin g) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
        (∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ s p)) →
        (∀ x ∉ (N.handle j).target, Φ x = x) →
        ∃ G' : ExactField o, N.HasTurnedHandles l C 1 G' ∧ ∀ x, ∀ u : Fin 2 → TangentSpace (𝓡 3) x,
          extDeriv (𝓡 3) G'.form (Φ x) (fun i => mfderiv (𝓡 3) (𝓡 3) Φ x (u i)) =
            extDeriv (𝓡 3) G.form x u := by
  have hl0 : 0 < l := H.core_pos.trans hl
  obtain ⟨C₁, hC₁⟩ := AlignedField.exists_hasTurnedHandles (o := o) (ι := ι) (a := a) (b := b)
    (c := c) (T := T) (L := L) H hw hl hl'
  obtain ⟨K, hK0, hK⟩ := exists_forall_norm_fderiv_le hΨ.1 |C₀|
  have hΨ₀ (s) (p) (hp : |C₀| ≤ ‖p‖) : Ψ s p = p := hΨC s p ((le_abs_self C₀).trans hp)
  obtain ⟨C₂, h0, h1⟩ := exists_ge_ge |C₀| C₁
  have h2 : C₂ ≤ C₂ + (2 * C₂ + |C₀| ^ 2) * K + |C₀| ^ 2 := by
    have h2 := (abs_nonneg C₀).trans h0
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C₂ + (2 * C₂ + |C₀| ^ 2) * K + |C₀| ^ 2,
    fun {thin F A P ν ε δ μ B} N G hμ hB hG => ?_⟩
  have h5 := hC₁ _ (h1.trans h2) N G hμ hB hG
  refine ⟨h5, fun s hs hΨ' j Φ hΦ hΦ' => ?_⟩
  obtain ⟨ψ, hψ, hψ'⟩ := (N.isScaled j).exists_potential
  obtain ⟨f, hf, hf'⟩ := N.exists_function j (abs_nonneg C₀) (by linarith) hψ
  obtain ⟨G', hG', hG'f⟩ := exists_exactField N.isPositiveFrame
    (isSmoothForm_woundForm (Φ := Φ) G.isSmoothForm hf)
  refine ⟨G', (hC₁ C₂ h1 N G hμ (by linarith) hG).wound h5 hμ hl0 (abs_nonneg C₀) h0 hK0 le_rfl
    hB (hΨl s) (hΨ₀ s) (hK s hs) hΦ hΦ' hf (fun p hp y => ?_) hG' hG'f
    (fun p hp hp1 hp2 => ?_), fun x u => hG'f ▸ extDeriv_woundForm G.isSmoothForm hf x u⟩
  · have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt (by linarith))
    intro x y'
    rw [← H.form_apply p (H.core_lt_norm_of_mem_shell hl hp).le, hf' p hp.1]
    exact hψ' p hpB y
  · have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.trans_lt (by linarith))
    rw [hG'f]
    refine woundForm_eq ?_
    rw [← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq.ge hpB), eventually_map]
    filter_upwards [isOpen_ball.mem_nhds hpB, eventually_sqrt_lt_and_abs_lt hp1 hp2] with q hq hq'
    rw [hΦ q hq, hΨ' q hq'.1.le hq'.2.le]

/-- The field of the plug, in the frame of an aligned field, has turned handles. -/
private theorem exists_hasTurnedHandles_of_isFlat (H : Handle w d) {l : ℝ} (hl : H.core < l) :
    ∃ C₁, H.core ≤ C₁ ∧ ∀ C ≥ C₁, ∀ {thin thin' : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin' T L}
      {F : PlugField o ι a b c thin T L} {A : Set M} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
      (G : ExactField o), F.form = F₀.form → N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) →
      0 < μ → C < B → G.frame = N.frame → G.form = F.form → N.HasTurnedHandles l C 0 G := by
  have hl0 : 0 < l := H.core_pos.trans hl
  have hR := H.radius_pos zero_le_one
  have h1 : 0 < 2 / H.radius 1 ^ 2 := by positivity
  have h2 : 0 < 1 / (2 * l) ^ 2 := by positivity
  have h0 := H.core_pos
  refine ⟨H.core + 2 / H.radius 1 ^ 2 + 1 / (2 * l) ^ 2, by linarith,
    fun C hC thin thin' F₀ F A P ν ε δ μ B N G hF hN hμ hB hG hGF => ?_⟩
  refine ⟨hG, fun x hx => by simp [hGF], fun j p hp => ?_, fun j p hp y => ?_⟩
  all_goals have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hB)
  · refine ⟨_, H.isOutward_linear hl0 ((div_le_iff₀ (by positivity)).1 (by linarith))
      ((div_le_iff₀ (by positivity)).1 (by linarith)) hp, ?_⟩
    obtain ⟨k, hk, h3⟩ := ExactField.exists_vector_eq_smul_vector (F := F₀.toExactField) (N := G)
      (x := N.handle j p) (by rw [hGF, hF])
    have h4 := hN.vector_field F₀.isFlatZero F₀.scale_pos j hpB
    have h5 := F₀.scale_pos
    refine ⟨k / F₀.scale, by positivity, ?_⟩
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
    refine h3.trans ((congrArg (k • ·) h4).trans ?_)
    change k • (zeroSign j / (2 * F₀.scale)) • D !₂[p 0, p 1, -2 * p 2] =
      (zeroSign j * (k / F₀.scale)) • D ((2⁻¹ : ℝ) • !₂[p 0, p 1, -2 * p 2])
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  · intro x y'
    have h3 : N.form x = F.form x := N.form_eq _ (N.notMem_image (by linarith) hpB fun h =>
      (H.core_lt_norm_of_mem_shell hl hp).not_ge (mem_closedBall_zero_iff.1 h))
    rw [hGF, h3, sub_self, abs_zero]
    have h4 := (norm_nonneg p).trans hp.1
    positivity

/-- **The field of the plug, wound more and more**, has turned handles. -/
theorem exists_turnedPath [T2Space M] (H : Handle w d) {l C₀ : ℝ} (hl : H.core < l)
    {Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΨ : IsCompactlySupportedIsotopy (𝓡 3) Ψ) (hΨl : ∀ s, IsWinding (H.radius 1) l (Ψ s))
    {α : ℝ → ℝ} (hΨr : ∀ s p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius 1 → |p 2| ≤ 2 * l → Ψ s p =
      !₂[Real.cos (2 * π * α s) * p 0 - Real.sin (2 * π * α s) * p 1,
        Real.sin (2 * π * α s) * p 0 + Real.cos (2 * π * α s) * p 1, p 2])
    (hΨC : ∀ s p, C₀ ≤ ‖p‖ → Ψ s p = p) : ∃ C,
    ∀ {thin thin' : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin' T L}
      {F : PlugField o ι a b c thin T L} {A : Set M} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B),
      F.form = F₀.form → N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) → 0 < μ → C < B →
      ∀ (j : Fin g ⊕ Fin g) (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), IsCompactlySupportedIsotopy (𝓡 3) Φ →
        (∀ s, ∀ p ∈ ball 0 B, Φ s (N.handle j p) = N.handle j (Ψ s p)) →
        (∀ s, ∀ x ∉ (N.handle j).target, Φ s x = x) →
        ∃ G : ℝ → ExactField o, (G 0).form = F.form ∧
          (IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => N.frame k x) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, N.HasTurnedHandles l C 0 (G s)) ∧
          ∀ s x, ∀ u : Fin 2 → TangentSpace (𝓡 3) x,
            extDeriv (𝓡 3) (G s).form (Φ s x) (fun i => mfderiv (𝓡 3) (𝓡 3) (Φ s) x (u i)) =
              extDeriv (𝓡 3) F.form x u := by
  have hl0 : 0 < l := H.core_pos.trans hl
  obtain ⟨C₁, hC₁c, hC₁⟩ := exists_hasTurnedHandles_of_isFlat (o := o) (ι := ι) (a := a) (b := b)
    (c := c) (T := T) (L := L) H hl
  obtain ⟨K, hK0, hK⟩ := exists_forall_norm_fderiv_le hΨ.1 |C₀|
  have hΨ₀ (s) (p) (hp : |C₀| ≤ ‖p‖) : Ψ s p = p := hΨC s p ((le_abs_self C₀).trans hp)
  obtain ⟨C₂, h0, h1⟩ := exists_ge_ge |C₀| C₁
  have h2 : C₂ ≤ C₂ + (2 * C₂ + |C₀| ^ 2) * K + |C₀| ^ 2 := by
    have h2 := (abs_nonneg C₀).trans h0
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C₂ + (2 * C₂ + |C₀| ^ 2) * K + |C₀| ^ 2,
    fun {thin thin' F₀ F A P ν ε δ μ B} N hF hN hμ hB j Φ hΦs hΦ hΦ' => ?_⟩
  have hCB : |C₀| < B := by linarith
  -- the one-form of the plug in the handle
  obtain ⟨r, β, hr, hrμ, h5⟩ := hN j
  obtain ⟨ψ, hψ, hψ'⟩ := (F₀.isFlatZero j).exists_potential_of_eq hr h5
  obtain ⟨f, hf, hf'⟩ := N.exists_function j (abs_nonneg C₀) hCB hψ
  have hFf (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ |C₀|) (y : EuclideanSpace ℝ (Fin 3)) :
      let x := N.handle j p
      let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
      F.form x (fun _ => y') = differential (𝓡 3) f x (fun _ => y') +
        zeroSign j * μ ^ 2 * (-(p 2 * (p 0 * y 1 - p 1 * y 0)) / 2) := by
    intro x y'
    rw [hf' p hp, hF, hψ' p (mem_ball_zero_iff.2 (hp.trans_lt hCB)) y, hrμ]
    ring
  obtain ⟨E, hE, hEf⟩ := exists_exactField N.isPositiveFrame F.isSmoothForm
  choose G hG hGf using fun s => exists_exactField N.isPositiveFrame
    (isSmoothForm_woundForm (Φ := Φ s) F.isSmoothForm hf)
  refine ⟨G, ?_, ?_, fun s hs => ?_, fun s x u => hGf s ▸ extDeriv_woundForm F.isSmoothForm hf x u⟩
  · rw [hGf]
    funext x
    refine woundForm_eq (.of_forall fun y => ?_)
    rw [hΦs.2.1]
    rfl
  · have h6 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := fun p =>
      contMDiffAt_symm_family hΦs.1 BoundarylessManifold.isInteriorPoint
    have h7 := isSmoothForm_differential hf
    refine contMDiff_pi_space.2 fun k => ?_
    have h8 := contMDiffOn_univ.1 (N.isFrame.contMDiffOn k)
    refine ((contMDiff_pullback_family (F.isSmoothForm.sub h7) (θ := fun s => (Φ s).symm) h6 h8).add
      ((h7.contMDiff_apply_vectorField h8).comp contMDiff_snd)).congr fun p => ?_
    change (G p.1).form p.2 (fun _ => N.frame k p.2) = _
    rw [hGf]
    refine congrArg (_ + ·) (congrArg (differential (𝓡 3) f p.2) (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    rfl
  · have h6 := hC₁ _ (h1.trans h2) N E hF hN hμ hB hE hEf
    refine (hC₁ C₂ h1 N E hF hN hμ (by linarith) hE hEf).wound h6 hμ hl0 (abs_nonneg C₀)
      h0 hK0 le_rfl hB (hΨl s) (hΨ₀ s) (hK s hs) (hΦ s) (hΦ' s) hf (fun p hp y => ?_)
      (hG s) ((hGf s).trans (by rw [hEf])) fun q hq hq1 hq2 => ?_
    · have h7 : N.form (N.handle j p) = F.form (N.handle j p) :=
        N.form_eq _ (N.notMem_image (by linarith) (mem_ball_zero_iff.2 (hp.1.trans_lt hCB))
          fun h => (H.core_lt_norm_of_mem_shell hl hp).not_ge (mem_closedBall_zero_iff.1 h))
      intro x y'
      rw [show N.form x = F.form x from h7]
      exact hFf p hp.1 y
    · obtain ⟨p, rfl⟩ : ∃ p, Ψ s p = q := (Ψ s).surjective q
      have hp : ‖p‖ ≤ |C₀| := by
        by_contra! h
        exact (hq.trans_lt h).ne (congrArg _ (hΨ₀ s p h.le))
      rw [(hΨl s).sq_add_sq] at hq1
      rw [(hΨl s).apply_two p (.inl hq1.le)] at hq2
      have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.trans_lt hCB)
      have hqB : Ψ s p ∈ ball 0 B := mem_ball_zero_iff.2 (hq.trans_lt hCB)
      have h7 (y : EuclideanSpace ℝ (Fin 3)) :
          (G s).form (N.handle j (Ψ s p)) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ s p)
            (fderiv ℝ (Ψ s) p y)) = E.form (N.handle j (Ψ s p)) fun _ =>
              mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ s p) (fderiv ℝ (Ψ s) p y) := by
        have h7 := woundForm_apply (Φ := Φ s) (f := f) (η := F.form) (N.handle j p)
          (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y)
        have h8 (θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
            θ (Φ s (N.handle j p)) (fun _ => mfderiv (𝓡 3) (𝓡 3) (Φ s) (N.handle j p)
              (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y)) = θ (N.handle j (Ψ s p)) fun _ =>
                mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ s p) (fderiv ℝ (Ψ s) p y) :=
          congrArg₂ (fun (x : M) (u : EuclideanSpace ℝ (Fin 3)) => θ x fun _ => u) (hΦ s p hpB)
            (N.mfderiv_handle (hΦ s) hpB hqB y)
        have h9 := hFf p hp y
        have h10 := hFf (Ψ s p) hq (fderiv ℝ (Ψ s) p y)
        rw [mul_sub_fderiv_eq_of_rotation (hΨr s) hq1 hq2] at h10
        rw [h8, h8, ← hGf] at h7
        rw [h7, hEf]
        linear_combination h9 - h10
      ext v
      obtain ⟨y, hy⟩ : ∃ y,
          mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ s p) (fderiv ℝ (Ψ s) p y) = v 0 := by
        obtain ⟨y, hy⟩ := (N.isScaled j).isSmoothChart.mdifferentiable.mfderiv_surjective
          ((N.isScaled j).source_eq.ge hqB) (v 0)
        obtain ⟨z, hz⟩ := ((Ψ s).mfderivToContinuousLinearEquiv (by simp) p).surjective y
        refine ⟨z, ?_⟩
        rw [← mfderiv_eq_fderiv]
        exact (congrArg _ hz).trans hy
      have h8 : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
      rw [h8, ← hy]
      exact h7 y

end AlignedField

end SeibergWitten.HeegaardPlug
