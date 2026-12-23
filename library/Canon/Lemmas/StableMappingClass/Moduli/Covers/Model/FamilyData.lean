/-
The total space of a holomorphic family of model curves without nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Model curves over a ball, with their cores

For small parameters that depend holomorphically on a point of the ball and smooth all nodes, the
total space contains the product of the ball with the core, holomorphically in both variables.
So a point of the core may be moved with the parameters.

## Main results

* `CoverDiscs.contMDiffOn_coreSection`: the core is holomorphic in both variables.
* `CoverDiscs.exists_familyData`: the total space with fibres, projection and core.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  {w : (Fin d → ℂ) → Param F.crit C.nodes n}

/-- Over the ball, the point of the core is a holomorphic function of base point and point. -/
theorem contMDiffOn_coreSection (hw : F.IsSmoothingFamily w) :
    ContMDiffOn (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω
      (fun a : (Fin d → ℂ) × F.core => F.coreSection hw a.2 a.1) (ball 0 1 ×ˢ univ) := by
  classical
  intro a ha
  let r : (Fin d → ℂ) × F.core → unitBall d × F.core := fun x =>
    (if h : x.1 ∈ unitBall d then ⟨x.1, h⟩ else ⟨0, mem_ball_self one_pos⟩, x.2)
  have hev : ∀ᶠ x : (Fin d → ℂ) × F.core in 𝓝 a, x.1 ∈ unitBall d :=
    continuousAt_fst.eventually ((unitBall d).2.mem_nhds ha.1)
  have hr : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω r a := by
    refine ContMDiffAt.prodMk ?_ contMDiffAt_snd
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact congrArg Subtype.val (dif_pos hx)
  refine (((F.contMDiff_toTotal hw).1 _).comp a
    (((F.isLocalDiffeomorph_family hw).1 (r a)).contMDiffAt.comp a hr))
      |>.congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  filter_upwards [hev] with x hx
  exact (dif_pos hx).trans (congrArg (fun b => F.toTotal hw ((F.family hw).inl (b, x.2)))
    (dif_pos hx).symm)

/-- **Model curves without nodes over a ball**, with the core moving holomorphically. -/
theorem exists_familyData (hd : DifferentiableOn ℂ w (ball 0 1))
    (ht : ∀ b ∈ ball (0 : Fin d → ℂ) 1, ∀ k, ((w b).2.1 k).2 ≠ 0)
    (hw : ∀ b : ball (0 : Fin d → ℂ) 1, ‖w b‖ < 1 / 8) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E)
      (_ : ChartedSpace (Fin (d + 1) → ℂ) E) (_ : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E)
      (π : E → Fin d → ℂ) (i : ∀ b : ball (0 : Fin d → ℂ) 1, F.Carrier (w b) (hw b) → E)
      (φ : (Fin d → ℂ) → F.core → E),
      MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π ∧
      (∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)) ∧
      (∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ ball 0 1 → IsCompact (π ⁻¹' K)) ∧
      (∀ b : ball (0 : Fin d → ℂ) 1,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) ∧ Injective (i b) ∧
        (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) x)) ∧
        range (i b) = π ⁻¹' {(b : Fin d → ℂ)} ∧
        ∀ x, i b (F.ofCore (w b) (hw b) x) = φ b x) ∧
      MDifferentiableOn (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
        (fun a : (Fin d → ℂ) × F.core => φ a.1 a.2) (ball 0 1 ×ˢ univ) := by
  have hs : F.IsSmoothingFamily w :=
    ⟨analyticOnNhd_of_differentiableOn isOpen_ball hd, fun b hb => hw ⟨b, hb⟩, ht⟩
  have := F.t2Space_family hs
  exact ⟨F.TotalSpace hs, inferInstance, inferInstance, inferInstance, F.isManifold_totalSpace hs,
    F.totalProj hs, fun b => F.totalIncl hs b, fun b x => F.coreSection hs x b,
    (F.contMDiff_totalProj hs).mdifferentiable (by simp), F.surjective_mfderiv_totalProj hs,
    fun K hK hKb => F.isCompact_totalProj_preimage hs hK hKb,
    fun b => ⟨(F.contMDiff_totalIncl hs b).mdifferentiable (by simp),
      F.injective_totalIncl hs b, F.injective_mfderiv_totalIncl hs b, F.range_totalIncl hs b,
      fun x => (F.coreSection_eq hs x b).symm⟩,
    (F.contMDiffOn_coreSection hs).mdifferentiableOn (by simp)⟩

end CoverDiscs

end StableMappingClass.Moduli
