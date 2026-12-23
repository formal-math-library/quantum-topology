/-
Isometries of spaces of smooth vectors, carried to completions, bases and end operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGap
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Transport along isometries

An isometry of two inner product spaces extends to their completions and carries a Hilbert basis
of eigenvectors and an end operator of the first to the second.  So a question about the fields of
one frame can be read in the fields of another.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.completionCongr U`: the extension to the completions.
* `FarTopology.InstantonClosed.Cylinder.mapBasis U b`: the image of a Hilbert basis.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isWeak_congr`: the transported equation.
* `FarTopology.InstantonClosed.Cylinder.IsEndOperator.exists_congr`: the transported end.
* `FarTopology.InstantonClosed.Cylinder.IsEndGap.congr`: the transported gap.
-/

open Set Filter Topology UniformSpace
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S']

/-- The extension of an isometry to the completions. -/
def completionCongr (U : S ≃ₗᵢ[ℝ] S') : Completion S ≃ₗᵢ[ℝ] Completion S' where
  toFun := (U.toContinuousLinearEquiv : S →L[ℝ] S').completion
  invFun := (U.symm.toContinuousLinearEquiv : S' →L[ℝ] S).completion
  map_add' := map_add _
  map_smul' c x := map_smul _ c x
  left_inv x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih x => simp
  right_inv x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih x => simp
  norm_map' x := by
    show ‖(U.toContinuousLinearEquiv : S →L[ℝ] S').completion x‖ = ‖x‖
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x => simp

/-- The extension on the vectors of the space. -/
@[simp]
theorem completionCongr_coe (U : S ≃ₗᵢ[ℝ] S') (x : S) :
    completionCongr U (x : Completion S) = (U x : Completion S') :=
  ContinuousLinearMap.completion_apply_coe _ x

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- The image of a Hilbert basis under an isometry. -/
def mapBasis {ι : Type*} (U : H ≃ₗᵢ[ℝ] H') (b : HilbertBasis ι ℝ H) : HilbertBasis ι ℝ H' :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

/-- The vectors of the image. -/
@[simp]
theorem mapBasis_apply {ι : Type*} (U : H ≃ₗᵢ[ℝ] H') (b : HilbertBasis ι ℝ H) (k : ι) :
    mapBasis U b k = U (b k) := by
  classical
  rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]
  rfl

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  {i A : V →ₗ[ℝ] H} {i' A' : V' →ₗ[ℝ] H'} {B₀ : H →L[ℝ] H} {B₀' : H' →L[ℝ] H'}
  {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- The equation read through an isometry. -/
theorem isWeak_congr (U : H ≃ₗᵢ[ℝ] H') {J : V' → V} (hJ : Function.Surjective J)
    (hi : ∀ φ, i' φ = U (i (J φ))) (hA : ∀ φ, A' φ = U (A (J φ)))
    (hB : ∀ x, B₀' (U x) = U (B₀ x)) (f v : ℝ → H) :
    IsWeak i' A' (fun _ => B₀') (fun t => U (f t)) (fun t => U (v t)) ↔
      IsWeak i A (fun _ => B₀) f v := by
  constructor
  · intro h φ t
    obtain ⟨ψ, rfl⟩ := hJ φ
    simpa [hi, hA, hB, U.inner_map_map] using h ψ t
  · intro h φ t
    simpa [hi, hA, hB, U.inner_map_map] using h (J φ) t

/-- **An end read through an isometry.** -/
theorem IsEndOperator.exists_congr (hG : IsEndOperator i A B₀ G) (U : H ≃ₗᵢ[ℝ] H')
    (J : V' → V) (hJ : Function.Surjective J) (hi : ∀ φ, i' φ = U (i (J φ)))
    (hA : ∀ φ, A' φ = U (A (J φ))) (hB : ∀ x, B₀' (U x) = U (B₀ x)) :
    ∃ G', IsEndOperator i' A' B₀' G' := by
  set u : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H') :=
    (U.toContinuousLinearEquiv : H →L[ℝ] H').compLeftContinuousBounded ℝ with hu
  set w : (ℝ →ᵇ H') →L[ℝ] (ℝ →ᵇ H) :=
    (U.symm.toContinuousLinearEquiv : H' →L[ℝ] H).compLeftContinuousBounded ℝ with hw
  have hua : ∀ f t, u f t = U (f t) := fun f t => rfl
  have hwa : ∀ f t, w f t = U.symm (f t) := fun f t => rfl
  have hiff := isWeak_congr U hJ hi hA hB
  refine ⟨u ∘L G ∘L w, fun f => ?_, fun v hv => ?_, fun δ hδ => ?_⟩
  · convert (hiff (w f) (G (w f))).2 (hG.isWeak (w f)) using 1
    · funext t
      simp [hwa]
    · funext t
      simp [hua]
  · have h : w v = 0 := hG.eq_zero _ ((hiff _ _).1 (by
      convert hv using 1
      · funext t
        simp
      · funext t
        simp [hwa]))
    ext t
    simpa [hwa] using congrArg (fun g : ℝ →ᵇ H => U (g t)) h
  · obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ := hG.exists_low δ hδ
    have hun : ∀ g, ‖u g‖ = ‖g‖ := fun g => le_antisymm
      ((BoundedContinuousFunction.norm_le (norm_nonneg g)).2 fun t => by
        rw [hua, U.norm_map]; exact g.norm_coe_le_norm t)
      ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => by
        rw [← U.norm_map, ← hua]; exact (u g).norm_coe_le_norm t)
    have hwn : ∀ g, ‖w g‖ = ‖g‖ := fun g => by
      rw [← hun (w g)]
      congr 1
      ext t
      simp [hua, hwa]
    refine ⟨W.map (U.toLinearEquiv : H →ₗ[ℝ] H'), L, u ∘L G₀ ∘L w, inferInstance,
      fun f t => ⟨_, hmem (w f) t, rfl⟩, ?_, fun f s t => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun f => ?_
      have h : (u ∘L G ∘L w - u ∘L G₀ ∘L w) f = u ((G - G₀) (w f)) := by simp
      rw [h, hun, ← hwn f]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
    · simp only [ContinuousLinearMap.comp_apply, hua, ← map_sub, U.norm_map, ← hwn f]
      exact hlip (w f) s t

/-- **A gap read through an isometry.** -/
theorem IsEndGap.congr {μ : ℝ} (h : IsEndGap i A B₀ μ) (U : H ≃ₗᵢ[ℝ] H') (J : V' → V)
    (hJ : Function.Surjective J) (hi : ∀ φ, i' φ = U (i (J φ))) (hA : ∀ φ, A' φ = U (A (J φ)))
    (hB : ∀ x, B₀' (U x) = U (B₀ x)) : IsEndGap i' A' B₀' μ := by
  have hBc : ∀ (τ : ℝ) (x : H), (B₀' + τ • ContinuousLinearMap.id ℝ H') (U x) =
      U ((B₀ + τ • ContinuousLinearMap.id ℝ H) x) := fun τ x => by simp [hB]
  refine ⟨h.pos, fun τ hτ => ?_, fun τ σ hτ hσ g k v w hv hw hgk t => ?_⟩
  · obtain ⟨G, hG⟩ := h.exists_end τ hτ
    exact hG.exists_congr U J hJ hi hA (hBc τ)
  · set S := (U.symm.toContinuousLinearEquiv : H' →L[ℝ] H).compLeftContinuousBounded ℝ
    have key : ∀ (ρ : ℝ) (f x : ℝ →ᵇ H'),
        IsWeak i' A' (fun _ => B₀' + ρ • ContinuousLinearMap.id ℝ H') f x →
        IsWeak i A (fun _ => B₀ + ρ • ContinuousLinearMap.id ℝ H) (S f) (S x) := fun ρ f x hx =>
      (isWeak_congr U hJ hi hA (hBc ρ) _ _).1 (by
        convert hx using 1 <;> · funext s; simp [S])
    have h' := congrArg U (h.eq_exp_smul τ σ hτ hσ (S g) (S k) (S v) (S w) (key τ g v hv)
      (key σ k w hw) (fun s => by simp [S, hgk]) t)
    simpa [S] using h'

end FarTopology.InstantonClosed.Cylinder
