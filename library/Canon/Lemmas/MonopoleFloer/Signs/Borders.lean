/-
Borders of the operator along a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.Surjectivity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveBorder
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Borders of the operator along a trajectory

Unknowns that complete the image of the operator along a trajectory and a basis of its kernel give a
border that is positive on the basis.  The operator is onto where the linearised flow equation is.

## Main results

* `MonopoleFloer.exists_isFraming_of_mem_span`: borders.
* `MonopoleFloer.exists_pathOperator_eq_of_linearisedFlow`,
  `MonopoleFloer.IsRegularWithin.exists_pathOperator_eq`: right-hand sides with compact support.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.MonopoleKnot
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **Borders of a trajectory.**  Let the right-hand sides `ψ` complete the image of the operator
along a trajectory, and let `w` be a basis of its kernel.  Then it has a border with the unknowns
`ψ` which is positive on `w`. -/
theorem exists_isFraming_of_mem_span {n m : ℕ} {ψ : Fin m → ExtendedPath Y}
    (hψ : ∀ j, ψ j ∈ weightedPaths Y)
    (hon : ∀ f ∈ weightedPaths Y, (∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) →
      ∃ w ∈ weightedPaths Y, ∃ p : Fin m → ℝ,
        pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = f)
    (h0 : ∀ w ∈ weightedPaths Y, ∀ p : Fin m → ℝ,
      pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = 0 → p = 0)
    {w : Fin n → ExtendedPath Y} (hw : ∀ j, w j ∈ weightedPaths Y ∧
      pathOperator he u q γ (fun _ => 0) (w j) = 0) (hi : LinearIndependent ℝ w)
    (hker : ∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 →
      v ∈ Submodule.span ℝ (range w)) :
    ∃ Q : ExtendedPath Y → Fin n → ℝ, Border.IsFraming ⟨m, n, ψ, Q, 0⟩
      (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧
        IsPositiveOn ⟨m, n, ψ, Q, 0⟩ w := by
  have hD := isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁
  let W (j : Fin n) : slowPaths Y 0 := ⟨w j, (hw j).1⟩
  have hW : LinearIndependent ℝ W := .of_comp (slowPaths Y 0).subtype hi
  have hmap : Submodule.span ℝ (range w) =
      (Submodule.span ℝ (range W)).map (slowPaths Y 0).subtype := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  obtain ⟨q', h1, h2⟩ := exists_isFraming_of_unknowns (U := slowPaths Y 0) (Q₀ := evalForms Y) hD hψ
    (fun f hf => exists_pathOperator_add_sum_eq hu hu0 hq hγ hc hc' h₀ h₁ hf hon) h0
      (fun l hl => have h := isLinearMap_of_mem_evalForms hl
        ⟨fun u v => h.map_add u v, fun c u => h.map_smul c u⟩) smul_mem_evalForms
          (fun _ _ h => eq_zero_of_evalForms h) hW fun v => ⟨fun hv => by
            obtain ⟨v', h1, h2⟩ := hmap ▸ hker v v.2 hv
            rwa [← Subtype.ext h2], fun hv => (Submodule.span_le (p := LinearMap.ker hD.mk')).2
              (range_subset_iff.2 fun j => (hw j).2) hv⟩
  exact ⟨fun u i => q' i u, h1, h2⟩

/-- Right-hand sides with compact support, from solutions of the linearised equation. -/
theorem exists_pathOperator_eq_of_linearisedFlow {f : ExtendedPath Y} (hf : f ∈ weightedPaths Y)
    {R : ℝ} (hR : ∀ t, R ≤ |t| → f t = 0) {χ : ℝ → ℝ} (hχ : ∀ t, R ≤ |t| → χ t = 0)
    {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v) (hvf : linearisedFlow he u q γ v =
      fun t => toTangent e (γ t) (f t).2 + (0, χ t, 0)) :
    ∃ w ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) w =
      fun t => f t + (0, (0, fun y => χ t • (γ t).spinor y)) := by
  obtain ⟨w, hw, -, -, -, -, h⟩ := exists_pathOperator_eq_of_isDecaying hu hu0 hq hγ hc hc' h₀ h₁ hv
    (R := R) (fun t ht => by
      rw [hvf]
      beta_reduce
      rw [hR t ht, hχ t ht]
      exact (congrArg (· + _) (toTangent_zero _)).trans (add_zero _)) (g := fun t => (f t).1) hf.1
        fun t ht => by rw [hR t ht]; rfl
  refine ⟨w, hw, h.trans (funext fun t => ?_)⟩
  rw [hvf]
  refine Prod.ext (add_zero _).symm (Prod.ext rfl (funext fun y => ?_))
  simp only [toTangent, Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.zero_apply]
  module

/-- **The operator along a regular trajectory is onto.** -/
theorem IsRegularWithin.exists_pathOperator_eq (h : IsRegularWithin he u q univ γ)
    {f : ExtendedPath Y} (hf : f ∈ weightedPaths Y) (hR : ∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) :
    ∃ w ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) w = f := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨v, -, hv, hvf⟩ := h (fun t => toTangent e (γ t) (f t).2) (mem_univ _)
    (isTangentAlong_of_isSmoothFamily he hγ.1 hγ.2.1 hf.2.1) ⟨R, fun t ht => by
      rw [hR t ht]
      exact toTangent_zero _⟩
  obtain ⟨w, hw, hwf⟩ := exists_pathOperator_eq_of_linearisedFlow hu hu0 hq hγ hc hc' h₀ h₁ hf hR
    (χ := 0) (fun _ _ => rfl) hv (hvf.trans (funext fun t => (add_zero _).symm))
  exact ⟨w, hw, hwf.trans (funext fun t => Prod.ext (add_zero _) (Prod.ext (add_zero _)
    (funext fun y => by simp)))⟩

end MonopoleFloer
