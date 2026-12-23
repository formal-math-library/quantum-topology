/-
A moving equation and the reversed one have opposite indices.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompressed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingAdditivity

/-!
# Reversal of a moving equation

Where a path of symmetric operators plus a multiple of the inclusion has no kernel, its index is
the sum over the two ends, and so is that of the path run backwards.  At each end the way to the
multiple and back has the index of the constant equation, which is zero.  So the two indices
cancel; if neither equation has a bounded solution, both are onto and have index zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.pathIndex_add_reverse`: the indices cancel.
* `FarTopology.InstantonClosed.Cylinder.pathIndex_eq_zero_of_kernels`: index zero.
* `FarTopology.InstantonClosed.Cylinder.pathRightHandSides_eq_top_of_kernels`: onto.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H}

/-- An equation with a Green operator has index zero. -/
theorem pathIndex_eq_zero_of_isPathOperator {A : ℝ → S →ₗ[ℝ] H} {B₀ : ℝ →ᵇ (H →L[ℝ] H)}
    {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hG : IsPathOperator i A B₀ G) : pathIndex i A B₀ = 0 := by
  rw [pathIndex_eq_index_equationMap hG]
  have h : equationMap G (B₀ - B₀) = ContinuousLinearMap.id ℝ _ := by
    ext f t
    simp [equationMap]
  rw [h]
  exact LinearMap.index_id

variable [CompleteSpace H] {A : ℝ → S →ₗ[ℝ] H}
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
    (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
  {θ : ℝ → ℝ} {lo hi a c : ℝ} (hθ : Continuous θ) (hθm : ∀ t, t ≤ -a → θ t = lo)
  (hθp : ∀ t, a ≤ t → θ t = hi)
  (hker : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ, A (lo + (hi - lo) * σ) φ + c • i φ = 0 → i φ = 0)
  {B B' : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hp : IsEndOperator i (A hi) Bp Gp) (hm : IsEndOperator i (A lo) Bm Gm)
  (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
  (hBp' : Tendsto B' atTop (𝓝 Bm)) (hBm' : Tendsto B' atBot (𝓝 Bp))

include hsymm hrel heig in
/-- The way from an end to the multiple and the way back cancel. -/
theorem index_stepPath_add (x : ℝ)
    {U : H →L[ℝ] H} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hU : IsEndOperator i (A x) U G)
    (hx' : ∀ φ, A x φ + c • i φ = 0 → i φ = 0) :
    index i (A x) (stepPath U (c • ContinuousLinearMap.id ℝ H)) +
      index i (A x) (stepPath (c • ContinuousLinearMap.id ℝ H) U) = 0 := by
  have h := pathIndex_eq_add hsymm hrel heig (θ := fun _ => x) (lo := x) (hi := x) (a := 0)
    continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ _ φ hφ => hx' φ (by simpa using hφ)) (B := BoundedContinuousFunction.const ℝ U) hU hU
    tendsto_const_nhds tendsto_const_nhds (tendsto_stepPath U (c • ContinuousLinearMap.id ℝ H)).1
    (tendsto_stepPath _ _).2 (tendsto_stepPath _ U).1 (tendsto_stepPath _ _).2
  rw [← h]
  exact pathIndex_eq_zero_of_isPathOperator (B₀ := BoundedContinuousFunction.const ℝ U)
    hU.isPathOperator

include hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm' in
/-- **The indices of an equation and of the reversed one cancel.** -/
theorem pathIndex_add_reverse :
    pathIndex i (fun t => A (θ t)) B + pathIndex i (fun t => A (θ (-t))) B' = 0 := by
  set C : H →L[ℝ] H := c • ContinuousLinearMap.id ℝ H
  have h0 : ∀ φ, A lo φ + C.toLinearMap (i φ) = 0 → i φ = 0 := fun φ hφ =>
    hker 0 ⟨le_rfl, zero_le_one⟩ φ (by simpa [C] using hφ)
  have h1 : ∀ φ, A hi φ + C.toLinearMap (i φ) = 0 → i φ = 0 := fun φ hφ =>
    hker 1 ⟨zero_le_one, le_rfl⟩ φ (by simpa [C] using hφ)
  rw [pathIndex_eq_add hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm
      (tendsto_stepPath Bm C).1 (tendsto_stepPath _ _).2 (tendsto_stepPath C Bp).1
      (tendsto_stepPath _ _).2,
    pathIndex_eq_add hsymm hrel heig (θ := fun t => θ (-t)) (a := a) (c := c)
      (hθ.comp continuous_neg) (fun t ht => hθp _ (by linarith)) (fun t ht => hθm _ (by linarith))
      (fun σ hσ φ hφ => hker (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ φ (by
        rwa [show lo + (hi - lo) * (1 - σ) = hi + (lo - hi) * σ by ring]))
      hm hp hBp' hBm' (tendsto_stepPath Bp C).1 (tendsto_stepPath _ _).2
      (tendsto_stepPath C Bm).1 (tendsto_stepPath _ _).2]
  have hl := index_stepPath_add hsymm hrel heig (c := c) lo hm
    (fun φ hφ => h0 φ (by simpa [C] using hφ))
  have hr := index_stepPath_add hsymm hrel heig (c := c) hi hp
    (fun φ hφ => h1 φ (by simpa [C] using hφ))
  linarith

include hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm' in
/-- **Index zero**, if neither equation has a bounded solution. -/
theorem pathIndex_eq_zero_of_kernels
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (θ t)) B 0 v → v = 0)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (θ (-t))) B' 0 v → v = 0) :
    pathIndex i (fun t => A (θ t)) B = 0 := by
  have hle : ∀ {T : ℝ → S →ₗ[ℝ] H} {D : ℝ →ᵇ (H →L[ℝ] H)},
      (∀ v : ℝ →ᵇ H, IsWeakPath i T D 0 v → v = 0) → pathIndex i T D ≤ 0 := fun {T D} h => by
    have hbot : pathSolutions i T D = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => h v hv
    rw [pathIndex, hbot, finrank_bot]
    simp
  have h := pathIndex_add_reverse hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm'
  linarith [hle hv, hle hv']

include hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm' in
/-- **Onto**, if neither equation has a bounded solution. -/
theorem pathRightHandSides_eq_top_of_kernels
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (θ t)) B 0 v → v = 0)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (θ (-t))) B' 0 v → v = 0) :
    pathRightHandSides i (fun t => A (θ t)) B = ⊤ := by
  have hF := isFredholm_graphMap_comp hsymm hrel heig hp hm hBp hBm hθ hθm hθp
  have : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (θ t)) B) := by
    have := hF.finite_coker
    exact Module.Finite.equiv (Submodule.quotEquivOfEq _ _ range_graphMap)
  have h := pathIndex_eq_zero_of_kernels hsymm hrel heig hθ hθm hθp hker hp hm hBp hBm hBp' hBm'
    hv hv'
  have hbot : pathSolutions i (fun t => A (θ t)) B = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv'' => hv v hv''
  rw [pathIndex, hbot, finrank_bot] at h
  have h0 : finrank ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i (fun t => A (θ t)) B) = 0 := by omega
  exact Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h0)

end FarTopology.InstantonClosed.Cylinder
