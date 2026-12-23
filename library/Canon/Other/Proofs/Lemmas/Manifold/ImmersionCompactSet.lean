import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Immersions near a compact set

A smooth manifold maps smoothly into a Euclidean space, injectively on a given compact set and with
injective differential there: finitely many bump functions of a covering are equal to one near the
points of the set, and the map records them and the charts that they cut off.

## Main results

* `Canon.exists_immersion_injOn`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth manifold has a smooth map into a Euclidean space that is injective on a given compact
set and has injective differential at its points. -/
theorem exists_immersion_injOn {S : Set M} (hS : IsCompact S) :
    ∃ (n : ℕ) (φ : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ ∧ InjOn φ S ∧
        ∀ x ∈ S, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ x) := by
  obtain ⟨κ, f, -⟩ := SmoothBumpCovering.exists_isSubordinate I hS.isClosed
    (U := fun _ : M => univ) fun _ _ => univ_mem
  let J := {i | (support (f i) ∩ S).Nonempty}
  have := (f.locallyFinite.finite_nonempty_inter_compact hS).fintype (s := J)
  have hone : ∀ x ∈ S, ∃ j : J, (f j : M → ℝ) =ᶠ[𝓝 x] 1 := fun x hx =>
    ⟨⟨f.ind x hx, x, by simp [f.apply_ind x hx], hx⟩, f.eventuallyEq_one x hx⟩
  let G : M → (J → E × ℝ) := fun x j => (f j x • extChartAt I (f.c j) x, f j x)
  have hG : ContMDiff I 𝓘(ℝ, J → E × ℝ) ∞ G := contMDiff_pi_space.2 fun j =>
    ((f j).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f j).contMDiff
  have hinj : InjOn G S := fun x hx y _ he => by
    obtain ⟨j, hj⟩ := hone x hx
    have hx1 : f j x = 1 := hj.eq_of_nhds
    obtain ⟨h₁, h₂⟩ : f j x • extChartAt I (f.c j) x = f j y • extChartAt I (f.c j) y ∧
        f j x = f j y := Prod.ext_iff.1 (congrFun he j)
    rw [hx1] at h₂
    rw [← h₂, hx1, one_smul, one_smul] at h₁
    exact (extChartAt I (f.c j)).injOn (f.mem_extChartAt_source_of_eq_one hx1)
      (f.mem_extChartAt_source_of_eq_one h₂.symm) h₁
  have hd : ∀ x ∈ S, Injective (mfderiv I 𝓘(ℝ, J → E × ℝ) G x) := fun x hx => by
    obtain ⟨j, hj⟩ := hone x hx
    have hsrc : x ∈ (chartAt H (f.c j)).source :=
      f.mem_chartAt_source_of_eq_one hj.eq_of_nhds
    let L : (J → E × ℝ) →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.proj j)
    have heq : L ∘ G =ᶠ[𝓝 x] extChartAt I (f.c j) := hj.mono fun y hy => by
      show f j y • extChartAt I (f.c j) y = _
      rw [hy, Pi.one_apply, one_smul]
    have h1 := L.hasMFDerivAt.comp x (hG.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h2 := (mdifferentiableAt_extChartAt hsrc).hasMFDerivAt.congr_of_eventuallyEq heq
    intro v w hvw
    refine (isInvertible_mfderiv_extChartAt (I := I)
      (f.mem_extChartAt_source_of_eq_one hj.eq_of_nhds)).injective ?_
    rw [← hasMFDerivAt_unique h1 h2]
    exact congrArg L hvw
  let e : (J → E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (J → E × ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨_, e ∘ G, e.contDiff.contMDiff.comp hG, e.injective.comp_injOn hinj, fun x hx => ?_⟩
  rw [mfderiv_comp x e.differentiableAt.mdifferentiableAt (hG.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, e.fderiv]
  exact e.injective.comp (hd x hx)

end Canon

end
