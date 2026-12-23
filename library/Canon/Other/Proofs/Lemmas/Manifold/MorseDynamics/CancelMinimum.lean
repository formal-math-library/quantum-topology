import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchTube

/-!
# Cancelling a minimum against a saddle of index one

When the two branches of a saddle of index one come from two minima, the one with the larger value
and the saddle are removed by changing the function near the arc through them. Near every other
critical point the function is unchanged.

## Main results

* `IsGradientLike.exists_cancel_minimum`: the cancellation.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {p p' q x x' : M}

/-- A minimum `p` and a saddle `q` of index one, with branches from `p` and from a minimum `p'` of
lower value, can be removed without changing the function near the other critical points. -/
theorem IsGradientLike.exists_cancel_minimum (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 (n + 1)) f) (hF : IsFlowOf φ X) (hp : IsLinearZero X p 0)
    (hp' : IsLinearZero X p' 0) (hq : IsLinearZero X q 1)
    (hxp : Tendsto (fun t => φ t x) atBot (𝓝 p)) (hxq : Tendsto (fun t => φ t x) atTop (𝓝 q))
    (hx'p : Tendsto (fun t => φ t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => φ t x') atTop (𝓝 q)) (hval : f p' < f p) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 (n + 1)) g ∧
      (∀ z, IsCriticalPoint (𝓡 (n + 1)) g z ↔
        IsCriticalPoint (𝓡 (n + 1)) f z ∧ z ≠ p ∧ z ≠ q) ∧
      ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z → g =ᶠ[𝓝 z] f := by
  classical
  obtain ⟨e, a, d, he, ha, had, hd, hseg, hep, heq, hlow, hlt, hfield⟩ :=
    exists_branchTube hF h.1 hf.1.continuous hp hq (fun e => zero_ne_one ((e ▸ hp).unique hq))
      (fun e => zero_ne_one ((e ▸ hp').unique hq)) hxp hxq hx'p hx'q hval
  set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := f ∘ e.symm
  have hFs : ContDiffOn ℝ ∞ F e.target :=
    contMDiffOn_iff_contDiffOn.1
      (hf.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  -- the zeros of the field in the tube
  have hends : ∀ y ∈ e.target, IsCriticalPoint (𝓡 (n + 1)) f (e.symm y) →
      y = EuclideanSpace.single 0 (-1) ∨ y = 0 := fun y hy hc => by
    have hv := hfield y hy
    rw [h.field_eq_zero hc] at hv
    have h0 : tubeField y = 0 := by
      have := differential_mfderiv_symm he hy (tubeField y)
      rwa [hv, map_zero, eq_comm] at this
    have hw : perp y = 0 := by simpa [tubeField, perp_add] using congrArg perp h0
    have hs : tubeSpeed (y 0) = 0 := by
      simpa [tubeField, hw] using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w 0) h0
    have hy0 : y = EuclideanSpace.single 0 (y 0) := by
      conv_lhs => rw [← smul_single_add_perp y, hw, add_zero, smul_single_one]
    rcases lt_trichotomy (y 0) 0 with h1 | h1 | h1
    · left
      rcases lt_trichotomy (y 0) (-1) with h2 | h2 | h2
      · exact absurd hs (tubeSpeed_neg_of_lt h2).ne
      · rwa [h2] at hy0
      · exact absurd hs (tubeSpeed_pos_of_mem ⟨h2, h1⟩).ne'
    · right
      rw [hy0, h1]
      ext l
      simp
    · exact absurd hs (tubeSpeed_neg_of_mem ⟨h1, hlt y hy⟩).ne
  have hpos : ∀ y ∈ e.target, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 →
      0 < fderiv ℝ F y (tubeField y) := fun y hy h1 h2 => by
    have hnc : ¬IsCriticalPoint (𝓡 (n + 1)) f (e.symm y) := fun hc =>
      (hends y hy hc).elim h1 h2
    have key : fderiv ℝ F y (tubeField y) =
        differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e.symm y) (X (e.symm y)) := by
      rw [← hfield y hy, ← mfderiv_eq_fderiv]
      simp only [F, differential]
      rw [mfderiv_comp y (hf.1.mdifferentiable (by simp) _)
        ((mdifferentiable_chart he).mdifferentiableAt_symm hy)]
      rfl
    exact key.symm ▸ h.2.1 _ hnc
  have hpe : EuclideanSpace.single 0 (-1) ∈ e.target := hseg _ ⟨by norm_num, by linarith⟩
  have hqe : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target := by
    have h0 := hseg 0 ⟨by norm_num, by linarith⟩
    rwa [show (EuclideanSpace.single 0 0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 by ext l; simp]
      at h0
  obtain ⟨g₀, K, hK, hKV, -, -, hg₀, hg₀F, hg₀d⟩ :=
    exists_forall_fderiv_ne_zero e.open_target hFs hpos ha had hd hseg
      (by simpa [F, hep] using hlow)
  set g : M → ℝ := fun z => if z ∈ e.source then g₀ (e z) else f z
  set C : Set M := e.symm '' K
  have hC : IsClosed C := (hK.image_of_continuousOn (e.continuousOn_symm.mono hKV)).isClosed
  have hgout : ∀ z ∉ C, g z = f z := fun z hz => by
    by_cases hze : z ∈ e.source
    · simp only [g, if_pos hze]
      rw [hg₀F fun hK' => hz ⟨e z, hK', e.left_inv hze⟩]
      simp [F, e.left_inv hze]
    · exact if_neg hze
  have hCs : C ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hKV hy)
  have hgeq : ∀ z, z ∉ e.source → g =ᶠ[𝓝 z] f := fun z hz =>
    eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds fun hzC => hz (hCs hzC)) hgout
  have hgs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ g := fun z => by
    by_cases hze : z ∈ e.source
    · refine (((hg₀.contDiffAt (e.open_target.mem_nhds (e.map_source hze))).contMDiffAt).comp z
        (contMDiffAt_of_mem_maximalAtlas he hze)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hze] with w hw
      exact if_pos hw
    · exact hf.1.contMDiffAt.congr_of_eventuallyEq (hgeq z hze)
  have hgc : ∀ z ∈ e.source, ¬IsCriticalPoint (𝓡 (n + 1)) g z := fun z hz hc => by
    refine hg₀d (e z) (e.map_source hz) (ContinuousLinearMap.ext fun w => ?_)
    have hd' := differential_apply_of_eq_comp he (f := g) (g := g₀) hz
      ((hg₀.contDiffAt (e.open_target.mem_nhds (e.map_source hz))).differentiableAt (by simp))
      (fun w hw => if_pos hw)
      (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (e z) w)
    rw [differential, hc.2] at hd'
    have hw := differential_mfderiv_symm he (e.map_source hz) w
    rw [e.left_inv hz] at hw
    rw [hw] at hd'
    exact hd'.symm
  have hiff : ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z ↔
      IsCriticalPoint (𝓡 (n + 1)) f z ∧ z ≠ p ∧ z ≠ q := fun z => by
    by_cases hz : z ∈ e.source
    · refine iff_of_false (hgc z hz) fun ⟨hcr, h1, h2⟩ => ?_
      rw [← e.left_inv hz] at hcr h1 h2
      rcases hends _ (e.map_source hz) hcr with h3 | h3 <;> rw [h3] at h1 h2
      exacts [h1 hep, h2 heq]
    · rw [isCriticalPoint_iff_of_eventuallyEq (hgeq z hz)]
      refine (and_iff_left ⟨?_, ?_⟩).symm <;> rintro rfl
      exacts [hz (hep ▸ e.map_target hpe), hz (heq ▸ e.map_target hqe)]
  have hnot : ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z → z ∉ e.source := fun z hc hz => hgc z hz hc
  exact ⟨g, ⟨hgs, fun z hc =>
    (hf.2 z ((hiff z).1 hc).1).congr_of_eventuallyEq (hgeq z (hnot z hc))⟩, hiff,
    fun z hc => hgeq z (hnot z hc)⟩

end Canon
