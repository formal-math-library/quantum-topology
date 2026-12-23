import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide

/-!
# Chains of stages

A chain of stages in an open set `O` of a 3-manifold is what cutting a compact side again and again
leaves: connected compact sides, each inside the one before, with edges that are π₁-injective in `O`
and without spheres, and on each side a map to the circle which turns along no loop that is
null-homotopic in `O`, has a real lift on the next side and none on its own edge.

## Main definitions

* `Canon.Chartwise.IsStageChain`

## Main results

* `Canon.Chartwise.IsStageChain.subset`: all stages lie in `O`, decreasing.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The functions `h 0, …, h n` are the stages of a chain in `O`, with the maps `g j` to the
circle: the stages are connected compact sides, each in the interior of the one before; a loop of
an edge that bounds a disc in `O` bounds one in the edge, no component of an edge is a sphere,
`g j` has a lift along the rim of each disc in `O` with rim in the stage `j`, a lift on the stage
`j + 1` and none on the edge of the stage `j`. -/
structure IsStageChain (O : Set N)
    (h : ℕ → N → ℝ) (g : ℕ → N → Circle) (n : ℕ) :
    Prop where
  isCompactSide : ∀ j ≤ n, IsCompactSide (h j)
  isConnected : ∀ j ≤ n, IsConnected {x | 0 ≤ h j x}
  zero_subset : {x | 0 ≤ h 0 x} ⊆ O
  nested : ∀ j < n, {x | 0 ≤ h (j + 1) x} ⊆ {x | 0 < h j x}
  exists_disc_in_edge : ∀ j ≤ n, ∀ f : ℂ → N,
    ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) O →
    MapsTo f (sphere 0 1) {x | h j x = 0} →
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1) {x | h j x = 0} ∧ (sphere 0 1).EqOn f' f
  not_sphere : ∀ j ≤ n, ∀ x, h j x = 0 →
    IsEmpty (connectedComponentIn {y | h j y = 0} x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  continuousOn : ∀ j < n, ContinuousOn (g j) {x | 0 ≤ h j x}
  exists_lift_rim : ∀ j < n, ∀ f : ℂ → N,
    ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) O →
    MapsTo f (sphere 0 1) {x | 0 ≤ h j x} →
    ∃ θ : ℂ → ℝ, ContinuousOn θ (sphere 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, Circle.exp (θ z) = g j (f z)
  exists_lift_succ : ∀ j < n, ∃ θ : N → ℝ,
    ContinuousOn θ {x | 0 ≤ h (j + 1) x} ∧ ∀ x, 0 ≤ h (j + 1) x → Circle.exp (θ x) = g j x
  not_exists_lift_edge : ∀ j < n, ¬ ∃ θ : N → ℝ,
    ContinuousOn θ {x | h j x = 0} ∧ ∀ x, h j x = 0 → Circle.exp (θ x) = g j x

namespace IsStageChain

variable {O : Set N} {h : ℕ → N → ℝ}
  {g : ℕ → N → Circle} {n : ℕ}

/-- The stages decrease. -/
theorem subset_of_le (hc : IsStageChain O h g n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    {x | 0 ≤ h j x} ⊆ {x | 0 ≤ h i x} := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    intro x hx
    exact ih (by omega) (show 0 < h j x from hc.nested j (by omega) hx).le

/-- All stages lie in `O`. -/
theorem subset (hc : IsStageChain O h g n) {j : ℕ} (hj : j ≤ n) : {x | 0 ≤ h j x} ⊆ O :=
  (hc.subset_of_le (Nat.zero_le j) hj).trans hc.zero_subset

/-- The edges of different stages are disjoint. -/
theorem disjoint_edge (hc : IsStageChain O h g n) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    Disjoint {x | h i x = 0} {x | h j x = 0} :=
  disjoint_left.2 fun x hxi hxj => absurd (show h i x = 0 from hxi)
    (show 0 < h i x from hc.nested i (by omega)
      (hc.subset_of_le (Nat.succ_le_of_lt hij) hj (show 0 ≤ h j x from (Eq.ge hxj)))).ne'

/-- A shorter chain. -/
theorem mono (hc : IsStageChain O h g n) {m : ℕ} (hm : m ≤ n) : IsStageChain O h g m where
  isCompactSide j hj := hc.isCompactSide j (hj.trans hm)
  isConnected j hj := hc.isConnected j (hj.trans hm)
  zero_subset := hc.zero_subset
  nested j hj := hc.nested j (hj.trans_le hm)
  exists_disc_in_edge j hj := hc.exists_disc_in_edge j (hj.trans hm)
  not_sphere j hj := hc.not_sphere j (hj.trans hm)
  continuousOn j hj := hc.continuousOn j (hj.trans_le hm)
  exists_lift_rim j hj := hc.exists_lift_rim j (hj.trans_le hm)
  exists_lift_succ j hj := hc.exists_lift_succ j (hj.trans_le hm)
  not_exists_lift_edge j hj := hc.not_exists_lift_edge j (hj.trans_le hm)

/-- A diffeomorphism of the manifold that carries `O` onto itself carries a chain to a chain. -/
theorem comp (hc : IsStageChain O h g n) {Φ : N ≃ N}
    (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ) (hΦ' : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ.symm)
    (hO : ∀ x, Φ x ∈ O ↔ x ∈ O) :
    IsStageChain O (fun j => h j ∘ Φ) (fun j => g j ∘ Φ) n := by
  let e : N ≃ₜ N :=
    ⟨Φ, hΦ.continuous, hΦ'.continuous⟩
  have hpre : ∀ s : Set N, Φ.symm '' s = Φ ⁻¹' s := fun s => by
    rw [Equiv.image_eq_preimage_symm, Equiv.symm_symm]
  have hcs : ∀ {f : ℂ → N}, ContinuousOn f (closedBall 0 1) →
      ContinuousOn (Φ ∘ f) (closedBall 0 1) := fun hf => hΦ.continuous.comp_continuousOn hf
  refine ⟨fun j hj => ⟨(hc.isCompactSide j hj).contMDiff.comp hΦ, fun x hx h0 => ?_, ?_⟩,
    fun j hj => ?_, fun x hx => (hO x).1 (hc.zero_subset hx), fun j hj x hx => hc.nested j hj hx,
    fun j hj f hf hfO hfz => ?_, fun j hj x hx => ?_,
    fun j hj => (hc.continuousOn j hj).comp hΦ.continuous.continuousOn fun x hx => hx,
    fun j hj f hf hfO hfz => hc.exists_lift_rim j hj (Φ ∘ f) (hcs hf)
      (fun z hz => (hO _).2 (hfO hz)) fun z hz => hfz hz,
    fun j hj => ?_, fun j hj h' => hc.not_exists_lift_edge j hj ?_⟩
  · -- the derivative of `h j ∘ Φ` vanishes only where that of `h j` does
    refine (hc.isCompactSide j hj).regular (Φ x) hx ?_
    have h1 : h j = (h j ∘ Φ) ∘ Φ.symm := funext fun y => by simp
    have h2 := (((hc.isCompactSide j hj).contMDiff.comp hΦ).mdifferentiableAt
      (x := Φ.symm (Φ x)) (by simp)).hasMFDerivAt.comp (Φ x)
      (hΦ'.mdifferentiableAt (x := Φ x) (by simp)).hasMFDerivAt
    rw [← h1] at h2
    rw [h2.mfderiv, Φ.symm_apply_apply, h0]
    exact ContinuousLinearMap.zero_comp _
  · exact e.isCompact_preimage.2 (hc.isCompactSide j hj).isCompact
  · rw [show {x | 0 ≤ (h j ∘ Φ) x} = Φ.symm '' {x | 0 ≤ h j x} from (hpre {x | 0 ≤ h j x}).symm]
    exact (hc.isConnected j hj).image _ hΦ'.continuous.continuousOn
  · obtain ⟨f', hf', hf'z, heq⟩ := hc.exists_disc_in_edge j hj (Φ ∘ f) (hcs hf)
      (fun z hz => (hO _).2 (hfO hz)) fun z hz => hfz hz
    exact ⟨Φ.symm ∘ f', hΦ'.continuous.comp_continuousOn hf',
      fun z hz => by simpa using hf'z hz, fun z hz => by simp [heq hz]⟩
  · refine ⟨fun q => (hc.not_sphere j hj (Φ x) hx).false ?_⟩
    refine ((Homeomorph.setCongr ?_).trans (e.image _).symm).trans q
    rw [e.image_connectedComponentIn (show x ∈ {y | (h j ∘ Φ) y = 0} from hx)]
    exact congrArg (connectedComponentIn · (Φ x)) (e.image_preimage {y | h j y = 0}).symm
  · obtain ⟨θ, hθ, hθg⟩ := hc.exists_lift_succ j hj
    exact ⟨θ ∘ Φ, hθ.comp hΦ.continuous.continuousOn fun x hx => hx, fun x hx => hθg (Φ x) hx⟩
  · obtain ⟨θ, hθ, hθg⟩ := h'
    refine ⟨θ ∘ Φ.symm, hθ.comp hΦ'.continuous.continuousOn fun x hx => ?_, fun x hx => ?_⟩
    · simpa using hx
    · simpa using hθg (Φ.symm x) (by simpa using hx)

end IsStageChain

end Canon.Chartwise
