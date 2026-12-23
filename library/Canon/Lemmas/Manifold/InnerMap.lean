/-
A map that is a local diffeomorphism at an interior point, seen in the interior.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OrientedInterior
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Local diffeomorphisms in the interior of a manifold

A map to a manifold with boundary that is a local diffeomorphism at a point and sends it to the
interior is near this point a map to the interior. A local diffeomorphism between manifolds with
boundary maps the interior to the interior.

## Main results

* `Manifold.exists_lift_innerVal`, `Manifold.exists_innerMap`
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Manifold

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  [IsManifold (𝓡∂ n) ∞ X] {o : Orientation (𝓡∂ n) X}

/-- A map to a manifold with boundary that is a local diffeomorphism at a point and sends it to the
interior, as a map to the interior. -/
theorem exists_lift_innerVal {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold J 1 P] {oP : Orientation J P} {f : P → X} {p : P}
    (hf : IsLocalDiffeomorphAt J (𝓡∂ n) ∞ f p) (hp : f p ∈ (𝓡∂ n).interior X)
    (ho : oP.PreservesAt o f p) :
    ∃ φ : P → InnerManifold n X, innerVal ∘ φ =ᶠ[𝓝 p] f ∧ IsLocalDiffeomorphAt J (𝓡 n) ∞ φ p ∧
      oP.PreservesAt (innerOrientation o) φ p := by
  have h1 := range_innerVal.ge hp
  have : Nonempty (InnerManifold n X) := ⟨h1.choose⟩
  have h2 : innerVal ∘ Function.invFun (innerVal (n := n) (X := X)) ∘ f =ᶠ[𝓝 p] f :=
    (hf.contMDiffAt.continuousAt.eventually
      (isOpenEmbedding_innerVal.isOpen_range.mem_nhds h1)).mono fun _ => Function.invFun_eq
  have h3 := isLocalDiffeomorph_innerVal (Function.invFun (innerVal (n := n) (X := X)) (f p))
  have h4 := isLocalDiffeomorphAt_of_comp_left (n := ∞) (f := Function.invFun innerVal ∘ f)
    isOpenEmbedding_innerVal.injective h3 (isLocalDiffeomorphAt_congr_of_eventuallyEq hf h2.symm)
  exact ⟨_, h2, h4, .of_comp_left (preserves_innerVal o _) (ho.congr_of_eventuallyEq h2.symm)
    (h3.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp))⟩

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace n) X']
  [IsManifold (𝓡∂ n) ∞ X'] {o' : Orientation (𝓡∂ n) X'} {Φ : X → X'}

/-- A local diffeomorphism at an interior point, as a map between the interiors. -/
theorem exists_innerMap {x : InnerManifold n X}
    (hΦ : IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ Φ (innerVal x))
    (ho : o.PreservesAt o' Φ (innerVal x)) :
    ∃ φ : InnerManifold n X → InnerManifold n X', innerVal ∘ φ =ᶠ[𝓝 x] Φ ∘ innerVal ∧
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ x ∧
        (innerOrientation o).PreservesAt (innerOrientation o') φ x :=
  have h0 := isLocalDiffeomorph_innerVal x
  exists_lift_innerVal (h0.comp _ _ hΦ)
    ((hΦ.isInteriorPoint_iff (by simp)).1 (range_innerVal.le ⟨x, rfl⟩))
    (ho.comp (preserves_innerVal o x) (hΦ.mdifferentiableAt (by simp))
      (h0.mdifferentiableAt (by simp)))

end Manifold
