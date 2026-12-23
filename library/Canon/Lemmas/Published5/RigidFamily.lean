/-
Constant maps of the disk, the inclusion, and a family for which only the constant maps are
holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Instances.Irrational

/-!
# A rigid family

The structure `0` on a dense set of vertical lines forces the derivative of a holomorphic map in the
direction `i` to vanish, and the structure `1` on another one its derivative in the direction `1`.
Constant maps are holomorphic for every family, and the inclusion of the disk in the plane is so for
the multiplication by `i`.
-/

noncomputable section

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Published5

/-- A constant map is holomorphic for every family. -/
theorem isHolomorphic_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (J : ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) (x : X) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension (ContinuousMap.const _ x)) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I (diskExtension (ContinuousMap.const _ x)) z Complex.I =
          J z (diskExtension (ContinuousMap.const _ x) z)
            (mfderiv 𝓘(ℝ, ℂ) I (diskExtension (ContinuousMap.const _ x)) z (1 : ℂ)) := by
  have h : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) x) = fun _ => x :=
    funext fun z => by unfold diskExtension; split_ifs <;> rfl
  rw [h]
  refine ⟨contMDiffOn_const, fun z _ => ?_⟩
  rw [mfderiv_const]
  exact (map_zero _).symm

/-- The multiplication by `i` on the tangent spaces of the plane. -/
def rotation (x : ℂ) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

/-- The inclusion of the disk is holomorphic for it. -/
theorem isHolomorphic_incl :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension ModelDisk.incl) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension ModelDisk.incl) z Complex.I =
          rotation (diskExtension ModelDisk.incl z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension ModelDisk.incl) z (1 : ℂ)) := by
  have h : EqOn (diskExtension ModelDisk.incl) id (ball 0 1) := fun z hz =>
    StripDisc.diskExtension_apply (ball_subset_closedBall hz)
  refine ⟨contMDiffOn_id.congr h, fun z hz => ?_⟩
  rw [mfderiv_eq_fderiv, (h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq, fderiv_id]
  exact (mul_one Complex.I).symm

/-- The structure `0` on the vertical lines through the rational points and `1` on the others. -/
def rigidFamily (z x : ℂ) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  open Classical in if z.re ∈ range ((↑) : ℚ → ℝ) then 0 else ContinuousLinearMap.id ℝ _

/-- For this family a holomorphic map is constant. -/
theorem eq_of_isHolomorphic_rigidFamily {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension u) (ball 0 1))
    (h : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z Complex.I =
      rigidFamily z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z (1 : ℂ)))
    (z z' : closedBall (0 : ℂ) 1) : u z = u z' := by
  simp only [mfderiv_eq_fderiv, contMDiffOn_iff_contDiffOn] at hs h
  have hD : ∀ v : ℂ, ContinuousOn (fun z => fderiv ℝ (diskExtension u) z v) (ball 0 1) := fun v =>
    (hs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply continuousOn_const
  have hd : ∀ {S : Set ℝ}, Dense S → ball (0 : ℂ) 1 ⊆ closure (ball 0 1 ∩ Complex.re ⁻¹' S) :=
    fun hS => (hS.preimage Complex.isOpenMap_re).open_subset_closure_inter isOpen_ball
  have h1 : EqOn (fun z => fderiv ℝ (diskExtension u) z Complex.I) 0 (ball 0 1) :=
    EqOn.of_subset_closure (s := ball 0 1 ∩ Complex.re ⁻¹' range ((↑) : ℚ → ℝ)) (fun z hz => by
      have e : rigidFamily z (diskExtension u z) = 0 := if_pos hz.2
      have := h z hz.1
      rwa [e] at this) (hD _) continuousOn_const inter_subset_left (hd Rat.denseRange_cast)
  have h2 : EqOn (fun z => fderiv ℝ (diskExtension u) z 1) 0 (ball 0 1) :=
    EqOn.of_subset_closure (s := ball 0 1 ∩ Complex.re ⁻¹' {x | Irrational x}) (fun z hz => by
      have e : rigidFamily z (diskExtension u z) = ContinuousLinearMap.id ℝ _ := if_neg hz.2
      have := h z hz.1
      rw [e] at this
      exact this.symm.trans (h1 hz.1)) (hD _) continuousOn_const inter_subset_left
      (hd dense_irrational)
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (diskExtension u) z = 0 := fun z hz =>
    ContinuousLinearMap.ext fun v => by
      have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
      rw [e, map_add, map_smul, map_smul, show fderiv ℝ (diskExtension u) z 1 = 0 from h2 hz,
        show fderiv ℝ (diskExtension u) z Complex.I = 0 from h1 hz, smul_zero, smul_zero, add_zero]
      rfl
  have h4 : EqOn (diskExtension u) (fun _ => diskExtension u 0) (closedBall 0 1) := by
    have hc := StripDisc.continuousOn_diskExtension (u := u)
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
    refine EqOn.of_subset_closure (fun z hz => ?_) hc continuousOn_const subset_closure subset_rfl
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (hs.differentiableOn (by simp)) h3 hz (mem_ball_self one_pos)
  rw [← StripDisc.diskExtension_apply z.2, ← StripDisc.diskExtension_apply z'.2, h4 z.2, h4 z'.2]

end Published5

end
