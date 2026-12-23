/-
Transverse sections over paths: generic members of linear families.
-/
import Canon.Lemmas.MonopoleFloer.PathSections.CountableCharts
import Canon.Lemmas.MonopoleFloer.PathSections.Variations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.RegularZeros

/-!
# Generic sections over paths

Let countably many smooth families of trajectories meet all moduli spaces, up to gauge.  A section
over paths which has regular zeros on all of them is transverse to zero on the moduli spaces.  So in
a linear family of sections whose parameters change the values at each trajectory at will the
generic members are transverse.

## Main result

* `MonopoleFloer.exists_isTransverseFunction`: transverse members of a family of sections.
-/

open scoped Manifold ContDiff
open Set Manifold Function FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q)

include hu hu0 hq ha

/-- **Generic members of an affine family of sections over paths** are transverse to zero on the
moduli spaces through all trajectories at which the parameters give all values. -/
theorem exists_isTransverseFunction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {S : (ℝ → BlownUp Y) → ℂ} {L : (ℝ → BlownUp Y) → P →L[ℝ] ℂ}
    {U : Set (ℝ → BlownUp Y)} {p : Y} (hL : ∀ κ, IsPathSection he u U p fun γ => S γ + L γ κ)
    (hU : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ U) {ε : ℝ}
    (hε : 0 < ε) : ∃ κ, ‖κ‖ < ε ∧ ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
      Surjective (L γ) → IsTransverseFunction he u q (fun γ => S γ + L γ κ) γ := by
  obtain ⟨A, hA, hAγ⟩ := exists_countable_isTrajectoryChart hu hu0 hq ha
  let B := {F ∈ A | ∃ a b T, IsTrajectoryChart he u q a b T F.2}
  have : Countable B := (hA.mono (sep_subset _ _)).to_subtype
  choose a b T hT using fun F : B => F.2.2
  have hLF (F : B) (κ) := (hL κ).contDiff (hT F).isSmoothPathFamily fun s =>
    hU _ _ _ ((hT F).isTrajectory s)
  have hS (F : B) : ContDiff ℝ ∞ fun s => S (F.1.2 s) := by simpa using hLF F 0
  choose G hG hGd hGκ using fun F : B => exists_isGδ_surjective_fderiv (hS F)
    (T := fun s => L (F.1.2 s)) fun κ => by simpa using (hLF F κ).sub (hS F)
  obtain ⟨κ, hκ, hκ'⟩ := (dense_iInter_of_Gδ hG hGd).exists_dist_lt 0 hε
  refine ⟨κ, by simpa using hκ', fun a' b' γ hγ hLγ => ?_⟩
  obtain ⟨F, hFA, T', hFT, s, g, hg, rfl⟩ := hAγ a' b' γ hγ
  have hs := hFT.isTrajectory s
  have hLs : Surjective (L (F.2 s)) := fun z => (hLγ (g p * z)).imp fun κ h => by
    have h1 := (hL κ).apply_gauge hs.1 hg
    have h2 := (hL 0).apply_gauge hs.1 hg
    simp only [map_zero, add_zero] at h2
    exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 p]) : g p ≠ 0)
      (by linear_combination h - h1 + h2)
  refine (hL κ).isTransverseFunction_gauge hu hu0 hq hs hg fun h0 => ?_
  have h1 := hGκ ⟨F, hFA, a', b', T', hFT⟩ κ (mem_iInter.1 hκ _) s hLs h0
  have key {B : Set (ℝ → Tangent Y)} (hB : ∀ v, familyVelocity F.2 s v ∈ B) :
      IsTransverseFunctionAt he u q (fun γ => S γ + L γ κ) B (F.2 s) := fun z => by
    obtain ⟨v, hv⟩ := h1 z
    exact ⟨_, hB v, (hFT.familyVelocity_mem s v).2.1, (hFT.familyVelocity_mem s v).2.2,
      ((hL κ).fderiv_apply hFT.isSmoothPathFamily (hU _ _ _ hs) v).symm.trans hv⟩
  refine ⟨key fun _ => mem_univ _, fun hr => key fun v => ?_⟩
  obtain ⟨-, h⟩ | ⟨rfl, -⟩ := hFT.radius s
  · exact absurd (hr 0) (h 0).ne'
  · exact (hFT.familyVelocity_mem s v).1

end MonopoleFloer
