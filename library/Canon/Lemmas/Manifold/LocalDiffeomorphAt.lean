import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphisms at a point: germs and cancellation

Two facts about Mathlib's `IsLocalDiffeomorphAt` that are used to patch maps defined piecewise on
a manifold glued from several pieces:

* `Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq`: being a local diffeomorphism at `x`
  depends only on the germ of the map at `x`;
* `Manifold.isLocalDiffeomorphAt_of_comp_right`: if `j` and `ψ ∘ j` are local diffeomorphisms at
  `w`, then `ψ` is a local diffeomorphism at `j w`.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H₁ : Type*} [TopologicalSpace H₁]
  {H₂ : Type*} [TopologicalSpace H₂]
  {H₃ : Type*} [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E H₁} {J : ModelWithCorners 𝕜 F H₂} {K : ModelWithCorners 𝕜 F' H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P] {n : WithTop ℕ∞}

/-- A map that agrees near `x` with a local diffeomorphism at `x` is itself a local
diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_congr_of_eventuallyEq {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (h : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J n g x := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp h
  let e := Φ.toOpenPartialHomeomorph.restrOpen U hUo
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono ?_
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono ?_ }, ?_, ?_⟩
  · intro y hy
    exact hy.1
  · intro y hy
    exact hy.1
  · exact ⟨hx, hxU⟩
  · intro y hy
    have h1 : f y = g y := hU y hy.2
    rw [← h1]
    exact hΦ hy.1

/-- Right cancellation: if `j` is a local diffeomorphism at `w` and `ψ ∘ j` is a local
diffeomorphism at `w`, then `ψ` is a local diffeomorphism at `j w`.  No continuity of `ψ` is
assumed. -/
theorem isLocalDiffeomorphAt_of_comp_right {j : M → N} {ψ : N → P} {w : M}
    (hj : IsLocalDiffeomorphAt I J n j w) (hψj : IsLocalDiffeomorphAt I K n (ψ ∘ j) w) :
    IsLocalDiffeomorphAt J K n ψ (j w) := by
  have h1 : IsLocalDiffeomorphAt J I n hj.localInverse (j w) :=
    hj.localInverse_isLocalDiffeomorphAt
  have h2 : hj.localInverse (j w) = w := hj.localInverse_left_inv hj.localInverse_mem_target
  have h3 : IsLocalDiffeomorphAt J K n ((ψ ∘ j) ∘ hj.localInverse) (j w) :=
    IsLocalDiffeomorphAt.comp K P h1 (g := ψ ∘ j) (by rw [h2]; exact hψj)
  apply isLocalDiffeomorphAt_congr_of_eventuallyEq h3
  have h4 := hj.localInverse_eventuallyEq_right
  filter_upwards [h4] with y hy
  simp only [Function.comp_apply, id] at hy ⊢
  rw [hy]

/-- A map `ψ` that satisfies `ψ (j u) = j' u` for all `u` near `w`, where `j` and `j'` are local
diffeomorphisms at `w`, is a local diffeomorphism at `j w`. -/
theorem isLocalDiffeomorphAt_of_eventually_comp_eq {j : M → N} {j' : M → P} {ψ : N → P} {w : M}
    (hj : IsLocalDiffeomorphAt I J n j w) (hj' : IsLocalDiffeomorphAt I K n j' w)
    (h : ∀ᶠ u in 𝓝 w, ψ (j u) = j' u) : IsLocalDiffeomorphAt J K n ψ (j w) := by
  apply isLocalDiffeomorphAt_of_comp_right hj
  apply isLocalDiffeomorphAt_congr_of_eventuallyEq hj'
  filter_upwards [h] with u hu
  exact hu.symm

end Manifold
