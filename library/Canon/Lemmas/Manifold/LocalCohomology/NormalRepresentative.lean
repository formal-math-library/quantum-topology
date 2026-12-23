/-
Representatives of relative classes which vanish near the part of the boundary.
-/
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryNeighbourhood

/-!
# Representatives vanishing near the boundary

A closed form of a compact manifold which vanishes on the vectors tangent to a part `R` of the
boundary is exact near `R`, so it differs by the differential of such a form from one which
vanishes in a neighbourhood of `R`: every relative class has a representative of that kind.

## Main results

* `Manifold.LocalCohomology.exists_extDeriv_eventually_eq`: the primitive near `R`, cut off.
* `Manifold.LocalCohomology.eventually_eq_zero_of_closed_zero`: the case of degree zero.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {R : Set M}
  (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRb hRo in
/-- A closed form of degree zero which vanishes on `R` vanishes near it. -/
theorem eventually_eq_zero_of_closed_zero
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin 0]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ 0) :
    ∀ x ∈ R, ∀ᶠ y in 𝓝 x, η y = 0 := by
  obtain ⟨V, hV, hRV, -, hle⟩ :=
    isAcyclicNear_tangentialZero hRc hRb hRo 0 univ isOpen_univ (subset_univ R)
  exact fun x hx => eventually_of_mem (hV.mem_nhds (hRV hx)) fun y hy => hle hη y hy

include hRc in
open Classical in
/-- A form which near `R` is the differential of a form vanishing tangentially on `R` is there the
differential of one on the whole manifold. -/
theorem exists_extDeriv_eventually_eq_of_mem {W : Set M} (hW : IsOpen W) (hRW : R ⊆ W) {q : ℕ}
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : η ∈ coboundariesOn (I := 𝓡∂ n) (tangentialZero R) W (q + 1)) :
    ∃ ν : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ n) ν ∧
      (∀ x, ν x ∈ tangentialZero R q x) ∧
      ∀ x ∈ R, ∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡∂ n) ν y = η y := by
  obtain ⟨α, hα, hαd⟩ := hη
  have : LocallyCompactSpace (EuclideanHalfSpace n) := (𝓡∂ n).locallyCompactSpace
  have := Manifold.metrizableSpace (𝓡∂ n) M
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡∂ n)
    hW.isClosed_compl hRc (disjoint_left.2 fun x hx hx' => hx (hRW hx'))
  set ν : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ W then f x • α x else 0
  have hν : ν ∈ smoothFormsOn (tangentialZero R) univ q :=
    indicator_fun_smul_mem hW f.contMDiff hα fun x _ => by
      by_cases hx : x ∈ W
      · exact Or.inr hx
      · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 hx)
  refine ⟨ν, isSmoothForm_of_forall_contDiffWithinAt fun x => (hν x trivial).1,
    fun x => (hν x trivial).2, fun x hx => ?_⟩
  have hN : W ∩ interior {z | f z = 1} ∈ 𝓝 x := (hW.inter isOpen_interior).mem_nhds
    ⟨hRW hx, subset_interior_iff_mem_nhdsSet.2 hf1 hx⟩
  filter_upwards [eventually_mem_nhds_iff.2 hN] with y hy
  have hνα : ∀ᶠ z in 𝓝 y, ν z = α z := by
    filter_upwards [hy] with z hz
    have h1 : f z = 1 := interior_subset (s := {w | f w = 1}) hz.2
    show (if z ∈ W then f z • α z else 0) = α z
    rw [if_pos hz.1, h1, one_smul]
  rw [extDeriv_congr_of_eventuallyEq hνα, hαd y (mem_of_mem_nhds hy).1]

include hRc hRb hRo in
/-- A closed form of positive degree which vanishes tangentially on `R` is near `R` the
differential of a smooth form of the same kind. -/
theorem exists_extDeriv_eventually_eq {q : ℕ}
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ (q + 1)) :
    ∃ ν : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ n) ν ∧
      (∀ x, ν x ∈ tangentialZero R q x) ∧
      ∀ x ∈ R, ∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡∂ n) ν y = η y := by
  obtain ⟨W, hW, hRW, -, hle⟩ :=
    isAcyclicNear_tangentialZero hRc hRb hRo (q + 1) univ isOpen_univ (subset_univ R)
  exact exists_extDeriv_eventually_eq_of_mem hRc hW hRW (hle hη)

end Manifold.LocalCohomology
