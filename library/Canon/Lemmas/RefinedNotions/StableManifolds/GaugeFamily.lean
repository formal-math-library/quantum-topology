/-
Infinitesimal gauge transformations are tangent to the stable and unstable manifolds.
-/
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.RefinedNotions.StableManifolds.Basic

/-!
# Stable manifolds and gauge transformations

The gauge group takes half-trajectories to half-trajectories.  So the infinitesimal gauge
transformations at a point of a stable or unstable manifold are tangent to it.

## Main result

* `RefinedNotions.gaugeDirection_mem_halfTangentSpace`: infinitesimal gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Infinitesimal gauge transformations** are tangent to the stable and unstable manifolds. -/
theorem gaugeDirection_mem_halfTangentSpace
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {I : Set ℝ} {l : Filter ℝ} {a : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsHalfTrajectory he u q I l a γ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    gaugeDirection (e := e) he u (γ 0) f ∈ halfTangentSpace he u q I l a (γ 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨hγ, c, hc, hl⟩ := hγ
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hs (t : ℝ) := (hγ.isConfiguration t).1
  have hΓ (s t : ℝ) : (γ t).gauge e.isFrame u (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) =
      ⟨(orbitPath e.isFrame u ((γ t).form, (γ t).spinor) f s).1, (γ t).radius,
        (orbitPath e.isFrame u ((γ t).form, (γ t).spinor) f s).2⟩ := by
    rw [← gaugeField_exp hf]
    rfl
  have hd (t : ℝ) : tangentTimeDeriv (coordinates fun s => (γ t).gauge e.isFrame u
      fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) 0 =
        gaugeDirection (e := e.toFun) e.isFrame u (γ t) f := by
    have h := timeDeriv_orbitPath (he := e.isFrame) (u := u) (f := f) ((γ t).form, (γ t).spinor)
    rw [timeDeriv_one] at h
    simp only [hΓ]
    refine Prod.ext (funext fun y => funext fun k => ?_)
      (Prod.ext (deriv_const _ _) (congrArg Prod.snd h :))
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (frameDeriv e.toFun k f y)).const_mul 2
    exact (h1.const_sub ((γ t).form y k)).deriv.trans (by simp [gaugeDirection])
  have h0 (t : ℝ) : (γ t).gauge e.isFrame u (fun y => Complex.exp (((0 : ℝ) * f y : ℝ) *
      Complex.I)) = γ t := by
    rw [hΓ]
    exact BlownUp.ext (by simp [orbitPath]) rfl (by simp [orbitPath])
  refine Submodule.subset_span ⟨fun s t => (γ t).gauge e.isFrame u
    fun y => Complex.exp ((s * f y : ℝ) * Complex.I), ?_, .of_forall fun s =>
      ⟨hγ.gauge hu hu0 (fun _ => hq) (exp_mem_gaugeGroup hf s), _, hc.gauge hu hu0 hq
        (exp_mem_gaugeGroup hf s), hl.gauge hn (exp_mem_gaugeGroup hf s) hs hc.1.1.1⟩, h0 0,
      ⟨c, _, by simpa only [h0] using hl, ⟨f, hf, rfl⟩, ?_⟩, (hd 0).symm⟩
  · have h1 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (Fin 2 → ℝ) × Y => (p.1 1, p.2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (Fin 2 → ℝ) × Y => p.1 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contMDiff.comp contMDiff_fst
    have h3 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (Fin 2 → ℝ) × Y => p.1 0 * f p.2 := h2.mul (hf.comp contMDiff_snd)
    have h4 := hγ.isSmoothTangentPath.1.2.comp h1
    simp only [hΓ]
    refine ⟨⟨contMDiff_pi_space.2 fun k => ?_, ((Real.contDiff_cos.contMDiff.comp h3).smul h4).add
      ((Real.contDiff_sin.contMDiff.comp h3).smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        h4 ?_))⟩, hγ.isSmoothTangentPath.2.comp (contDiff_apply ℝ ℝ 1)⟩
    · exact ((contMDiff_pi_space.1 hγ.isSmoothTangentPath.1.1 k).comp h1).sub
        (contMDiff_const.mul (h2.mul ((contMDiff_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) hf).comp contMDiff_snd)))
    · exact ((contMDiff_spinorSMul hn (g := fun _ => Complex.I) contMDiff_const (ψ := fun _ => 1)
        contMDiff_const).congr fun y => (one_mul _).symm).comp contMDiff_snd
  · have h1 := tendsToField_orbitDirection hn (z := fun t => ((γ t).form, (γ t).spinor)) hs hc.1.1.1
      ⟨hl.1, hl.2.2⟩ (F := fun _ => f) (fun _ => hf) hf fun w ε hε => .of_forall fun t x => by
        simpa using hε
    simp only [hd]
    exact ⟨h1.1, tendsto_const_nhds, h1.2⟩

end RefinedNotions
