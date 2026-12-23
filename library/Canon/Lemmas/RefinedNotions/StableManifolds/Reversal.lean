/-
Stable and unstable manifolds of critical points on the reversed manifold.
-/
import Canon.Lemmas.MonopoleFloer.Reversal.Trajectory
import Canon.Lemmas.RefinedNotions.StableManifolds.Basic

/-!
# Stable and unstable manifolds on the reversed manifold

On the reversed manifold the half-trajectories run backwards.  So the tangent spaces of the stable
manifolds are those of the unstable manifolds there.

## Main results

* `RefinedNotions.isHalfTrajectory_reverse`: the half-trajectories.
* `RefinedNotions.mem_halfTangentSpace_of_mirror`: the tangent spaces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace RefinedNotions

/-- The derivative of a path of variations with the opposite one-forms. -/
theorem tangentTimeDeriv_mirror {Y : Type*} (v : ℝ → Tangent Y) (t : ℝ) :
    tangentTimeDeriv (fun s => mirror (v s)) t = mirror (tangentTimeDeriv v t) :=
  Prod.ext (funext fun _ => funext fun _ => deriv.fun_neg ..) rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A smooth family of points after a change of the parameters. -/
theorem isSmoothPointFamily_comp {k l : ℕ} {F : (Fin k → ℝ) → BlownUp Y}
    (hF : IsSmoothPointFamily F) {φ : (Fin l → ℝ) → Fin k → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothPointFamily fun x => F (φ x) := by
  have h : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 3)) (𝓘(ℝ, Fin k → ℝ).prod (𝓡 3)) ∞
      fun p : (Fin l → ℝ) × Y => (φ p.1, p.2) :=
    (hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨⟨hF.1.1.comp h, hF.1.2.comp h⟩, hF.2.comp hφ⟩

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {a : CriticalClass he u q} {I I' : Set ℝ} {l l' : Filter ℝ}

/-- **Half-trajectories on the reversed manifold** run backwards. -/
theorem isHalfTrajectory_reverse (hI : ∀ t, t ∈ I ↔ -t ∈ I') (hl : l.map Neg.neg = l')
    {γ : ℝ → BlownUp Y} : IsHalfTrajectory he.neg (-u) (reverse q) I l (mirrorClass he u q a)
      (mirrorPath γ) ↔ IsHalfTrajectory he u q I' l' a γ := by
  refine and_congr ?_ (exists_tendsToPoint_reverse hl)
  have h1 : IsSmoothTangentPath (coordinates (mirrorPath γ)) ↔
      IsSmoothTangentPath (coordinates γ) := isSmoothTangentPath_reverse (v := coordinates γ)
  have h2 : (∀ t, IsConfiguration (-e) (mirrorPath γ t)) ↔ ∀ t, IsConfiguration e (γ t) :=
    (Equiv.neg ℝ).forall_congr fun t => isConfiguration_mirror he _
  have h3 : (∀ t, t ∈ I → tangentTimeDeriv (coordinates (mirrorPath γ)) t =
      -blownGradient he.neg (-u) (reverse q) (mirrorPath γ t)) ↔
        ∀ t, t ∈ I' → tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t) := by
    refine (Equiv.neg ℝ).forall_congr fun t => imp_congr (hI t) ?_
    rw [coordinates_mirrorPath, tangentTimeDeriv_reverse, mirrorPath, blownGradient_mirror he,
      neg_inj, ← mirror_neg, mirror_involutive.injective.eq_iff]
    rfl
  exact ⟨fun h => ⟨h1.1 h.1, h2.1 h.2, h3.1 h.3⟩, fun h => ⟨h1.2 h.1, h2.2 h.2, h3.2 h.3⟩⟩

/-- **The tangent spaces** of stable and unstable manifolds on the reversed manifold. -/
theorem mem_halfTangentSpace_of_mirror (hI : ∀ t, t ∈ I ↔ -t ∈ I') (hl : l.map Neg.neg = l')
    {c : BlownUp Y} {h : Tangent Y} (hh : mirror h ∈ halfTangentSpace he.neg (-u) (reverse q) I l
      (mirrorClass he u q a) c.mirror) : h ∈ halfTangentSpace he u q I' l' a c := by
  let L : Tangent Y →ₗ[ℝ] Tangent Y := (-LinearMap.id).prodMap LinearMap.id
  have hL (v : Tangent Y) : L v = mirror v := rfl
  have key : halfTangentSpace he.neg (-u) (reverse q) I l (mirrorClass he u q a) c.mirror ≤
      (halfTangentSpace he u q I' l' a c).comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Γ, hΓ, hΓs, hΓ0, ⟨c₀, w, hc₀, hw, hΓw⟩, rfl⟩
    refine Submodule.subset_span ⟨fun s => mirrorPath (Γ s), ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (-x 1) :=
        isSmoothPointFamily_comp hΓ (φ := fun x => ![x 0, -x 1]) (contDiff_pi.2 fun i => by
          fin_cases i
          exacts [contDiff_apply ℝ ℝ 0, (contDiff_apply ℝ ℝ 1).neg])
      exact ⟨⟨h1.1.1.neg, h1.1.2⟩, h1.2⟩
    · filter_upwards [hΓs] with s hs
      refine (isHalfTrajectory_reverse hI hl).1 ?_
      rwa [mirrorPath_involutive]
    · change (Γ 0 (-0)).mirror = c
      rw [neg_zero, hΓ0, BlownUp.mirror_mirror]
    · have h1 := (exists_tendsToTangent_reverse (he := he) (u := u) hl (γ := mirrorPath (Γ 0))
        (v := reverseVariation fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0)).1
          ⟨c₀, w, by rwa [mirrorPath_involutive], hw, by rwa [reverseVariation_involutive]⟩
      obtain ⟨c₁, w₁, h2, h3, h4⟩ := h1
      refine ⟨c₁, w₁, h2, h3, ?_⟩
      convert h4 using 2 with t
      exact tangentTimeDeriv_mirror (coordinates fun s => Γ s (-t)) 0
    · rw [hL, ← tangentTimeDeriv_mirror]
      refine congrArg (tangentTimeDeriv · 0) (funext fun s => ?_)
      change _ = coordinates (fun s => (Γ s (-0)).mirror) s
      rw [neg_zero]
      rfl
  have h1 := key hh
  rwa [Submodule.mem_comap, hL, mirror_mirror] at h1

end RefinedNotions
