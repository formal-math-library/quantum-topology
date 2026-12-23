import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CayleyBlend
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Circle maps with part of the fibre over one erased

A smooth map with values on the circle on a closed set is changed away from a closed part so as
to avoid one: near a second closed set, disjoint from the first, it becomes a constant other than
one, and in between it is blended on the line.

## Main results

* `Canon.exists_circleMap_eq_one_iff`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A smooth map to the plane that is on the circle on the part of `S` outside `P`, and is one
there only in `A`, gives one that is on the circle on `S`, is one exactly where the old one is in
`A`, and agrees with the old one near `A`. -/
theorem exists_circleMap_eq_one_iff {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {S A P : Set N}
    (hS : IsClosed S) (hA : IsClosed A) (hP : IsClosed P) (hd : Disjoint A P)
    (hnorm : ∀ x ∈ S, x ∉ P → ‖φ x‖ = 1) (hone : ∀ x ∈ S, x ∉ P → φ x = 1 → x ∈ A) :
    ∃ ψ : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ ∧ ∀ x ∈ S,
      ‖ψ x‖ = 1 ∧ (ψ x = 1 ↔ φ x = 1 ∧ x ∈ A) ∧ (x ∈ A → ψ =ᶠ[𝓝 x] φ) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨χ, hχ0, hχ1, -⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3) hA hP hd
  have hc1 : cayleyChart 1 ≠ 1 := fun h => one_ne_zero (cayleyChart_eq_one_iff.1 h)
  let F : N → ℂ := fun x =>
    if χ x = 1 then cayleyChart 1 else if χ x = 0 then φ x else cayleyBlend (χ x) 1 (φ x)
  have hFP : ∀ x ∈ P, F =ᶠ[𝓝 x] fun _ => cayleyChart 1 := fun x hx =>
    (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => if_pos hy
  have hFA : ∀ x ∈ A, F =ᶠ[𝓝 x] φ := fun x hx =>
    (hχ0.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by
      simp only [F, hy, zero_ne_one, if_false, if_true]
  have hmid : ∀ x ∈ S, x ∉ P → x ∉ A → φ x ≠ 1 ∧ ‖φ x‖ = 1 ∧
      F =ᶠ[𝓝 x] fun y => cayleyBlend (χ y) 1 (φ y) := fun x hx hxP hxA => by
    have hne : φ x ≠ 1 := fun h => hxA (hone x hx hxP h)
    refine ⟨hne, hnorm x hx hxP, ?_⟩
    filter_upwards [hφ.continuous.continuousAt.eventually_ne hne] with y hy
    simp only [F]
    split_ifs with h1 h0
    · rw [h1, cayleyBlend_one one_ne_zero]
    · rw [h0, cayleyBlend_zero hy]
    · rfl
  have hsmooth : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F y := fun x hx => by
    by_cases hxP : x ∈ P
    · exact (hFP x hxP).eventuallyEq_nhds.mono fun y hy =>
        contMDiffAt_const.congr_of_eventuallyEq hy
    by_cases hxA : x ∈ A
    · exact (hFA x hxA).eventuallyEq_nhds.mono fun y hy =>
        hφ.contMDiffAt.congr_of_eventuallyEq hy
    obtain ⟨hne, hn, hev⟩ := hmid x hx hxP hxA
    have hu : ∀ᶠ y in 𝓝 x,
        (1 - (χ y : ℂ)) * cayleyLine (φ y) + χ y / (1 : ℝ) ≠ Complex.I := by
      refine ContinuousAt.eventually_ne ?_ (norm_cayleyBlend (a := χ x) (t := 1) hn).2
      have hl : ContinuousAt (fun y => cayleyLine (φ y)) x :=
        (continuousAt_const.mul (hφ.continuous.continuousAt.add continuousAt_const)).div
          (hφ.continuous.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)
      have ha : ContinuousAt (fun y => (χ y : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp χ.contMDiff.continuous.continuousAt
      exact ((continuousAt_const.sub ha).mul hl).add (ha.div_const _)
    filter_upwards [hev.eventuallyEq_nhds, hu,
      hφ.continuous.continuousAt.eventually_ne hne] with y hy hyu hy1
    exact (ContMDiffAt.comp y (g := fun q : ℝ × ℝ × ℂ => cayleyBlend q.1 q.2.1 q.2.2)
      (f := fun z => (χ z, (1 : ℝ), φ z))
      (contDiffAt_cayleyBlend hy1 one_ne_zero hyu).contMDiffAt
      (χ.contMDiff.contMDiffAt.prodMk_space (contMDiffAt_const.prodMk_space
        hφ.contMDiffAt))).congr_of_eventuallyEq hy
  obtain ⟨μ, hμ0, hμ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isOpen_interior (s := {x | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x})).isClosed_compl hS
    (disjoint_left.2 fun x hx hxS => hx (mem_interior_iff_mem_nhds.2 (hsmooth x hxS)))
  let ψ : N → ℂ := fun x => μ x • F x
  refine ⟨ψ, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ interior {x | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x}
    · exact μ.contMDiff.contMDiffAt.smul
        (interior_subset (s := {x | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x}) hx)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hμ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [ψ, hy]
  have hψF : ψ =ᶠ[𝓝 x] F :=
    (hμ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [ψ, hy]
  rw [hψF.eq_of_nhds]
  by_cases hxP : x ∈ P
  · rw [(hFP x hxP).eq_of_nhds]
    exact ⟨norm_cayleyChart 1,
      iff_of_false hc1 fun h => disjoint_left.1 hd h.2 hxP,
      fun h => absurd hxP (disjoint_left.1 hd h)⟩
  by_cases hxA : x ∈ A
  · rw [(hFA x hxA).eq_of_nhds]
    exact ⟨hnorm x hx hxP, ⟨fun h => ⟨h, hxA⟩, And.left⟩, fun _ => hψF.trans (hFA x hxA)⟩
  obtain ⟨-, hn, hev⟩ := hmid x hx hxP hxA
  rw [hev.eq_of_nhds]
  exact ⟨(norm_cayleyBlend hn).1.1, iff_of_false (norm_cayleyBlend hn).1.2 fun h => hxA h.2,
    fun h => absurd h hxA⟩

end Canon
