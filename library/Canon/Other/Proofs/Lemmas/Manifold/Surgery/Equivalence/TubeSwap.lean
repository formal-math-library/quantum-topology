import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSystem
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeExchange
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The exchange of circle factors in a system of tubes

On the punctured tubes of a system in an oriented three-manifold the exchange of the two circle
factors is an involution, smooth, and reverses the orientation.

## Main results

* `Canon.IsTubeSystem.bijective_differential_swapTubes`
* `Canon.IsTubeSystem.preservesOrientationAt_swapTubes`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover tubeSwap tubeSwapLift onSolidTorus onSolidTorus_tubeCover surjective_tubeCover)

variable {M : Type*} {n : ℕ} {τ : Fin n → ℝ × ℂ → M}

/-- The tubes without their cores. -/
def puncturedPart (τ : Fin n → ℝ × ℂ → M) : Set M := ⋃ i, τ i '' {p | p.2 ≠ 0}

open Classical in
/-- The exchange of the circle factors in the tubes; outside them nothing moves. -/
def swapTubes (τ : Fin n → ℝ × ℂ → M) (x : M) : M :=
  if hx : ∃ q : Fin n × (ℝ × ℂ), τ q.1 q.2 = x then
    onSolidTorus (τ hx.choose.1) (tubeSwap (tubeCover hx.choose.2))
  else x

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

namespace IsTubeSystem

/-- The exchange in the coordinates of a tube. -/
theorem swapTubes_apply (h : IsTubeSystem τ) (i : Fin n) (p : ℝ × ℂ) :
    swapTubes τ (τ i p) = onSolidTorus (τ i) (tubeSwap (tubeCover p)) := by
  have hx : ∃ q : Fin n × (ℝ × ℂ), τ q.1 q.2 = τ i p := ⟨(i, p), rfl⟩
  obtain ⟨hi, hz, k, hk⟩ := h.eq_imp _ _ _ _ hx.choose_spec
  rw [swapTubes, dif_pos hx, hi]
  congr 2
  refine Prod.ext ?_ hz
  change Circle.exp (2 * Real.pi * hx.choose.2.1) = Circle.exp (2 * Real.pi * p.1)
  exact Circle.exp_eq_exp.2 ⟨-k, by rw [hk]; push_cast; ring⟩

/-- The exchange read through the lifted exchange at a given direction. -/
theorem swapTubes_eq_lift (h : IsTubeSystem τ) (i : Fin n) (u : ℝ) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    swapTubes τ (τ i p) = τ i (tubeSwapLift u p) := by
  rw [h.swapTubes_apply, ← Link.tubeCover_tubeSwapLift u hp,
    onSolidTorus_tubeCover (h.periodic i)]

/-- The exchange in polar coordinates. -/
theorem swapTubes_polar (h : IsTubeSystem τ) (i : Fin n) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    swapTubes τ (τ i (t, r * unitPoint u)) = τ i (u, r * unitPoint t) := by
  rw [h.swapTubes_apply, ← onSolidTorus_tubeCover (h.periodic i) (u, (r : ℂ) * unitPoint t)]
  refine congrArg _ (Prod.ext ?_ ?_)
  · change Circle.exp ((r : ℂ) * unitPoint u).arg = Circle.exp (2 * Real.pi * u)
    rw [Complex.arg_real_mul _ hr, unitPoint, Circle.exp_arg]
  · change (‖(r : ℂ) * unitPoint u‖ : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) = _
    rw [norm_mul, Complex.norm_real, unitPoint, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
    rfl

/-- The exchange keeps the distance to the core. -/
theorem exists_swapTubes_eq (h : IsTubeSystem τ) (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ∃ q : ℝ × ℂ, q.2 ≠ 0 ∧ ‖q.2‖ = ‖p.2‖ ∧ swapTubes τ (τ i p) = τ i q := by
  refine ⟨(p.2.arg / (2 * Real.pi), (‖p.2‖ : ℂ) * unitPoint p.1), ?_, ?_, ?_⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)) (Circle.coe_ne_zero _)
  · rw [unitPoint, norm_mul, Circle.norm_coe, Complex.norm_real, norm_norm, mul_one]
  · have e : p = (p.1, (‖p.2‖ : ℂ) * unitPoint (p.2.arg / (2 * Real.pi))) := by
      rw [unitPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
    conv_lhs => rw [e]
    exact h.swapTubes_polar i _ _ (norm_pos_iff.2 hp)

/-- The punctured tubes are open. -/
theorem isOpen_puncturedPart (h : IsTubeSystem τ) : IsOpen (puncturedPart τ) :=
  isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap _
    (isOpen_ne_fun continuous_snd continuous_const)

/-- The punctured tubes miss the cores. -/
theorem puncturedPart_subset (h : IsTubeSystem τ) : puncturedPart τ ⊆ (tubeCores τ)ᶜ := by
  intro x hx hm
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  exact hp (h.mem_tubeCores_iff.1 hm)

/-- The exchange preserves the punctured tubes. -/
theorem swapTubes_mem (h : IsTubeSystem τ) {x : M} (hx : x ∈ puncturedPart τ) :
    swapTubes τ x ∈ puncturedPart τ := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨q, hq, -, e⟩ := h.exists_swapTubes_eq i hp
  exact mem_iUnion.2 ⟨i, q, hq, e.symm⟩

/-- The exchange is an involution of the punctured tubes. -/
theorem swapTubes_swapTubes (h : IsTubeSystem τ) {x : M} (hx : x ∈ puncturedPart τ) :
    swapTubes τ (swapTubes τ x) = x := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨q, hq⟩ := surjective_tubeCover (tubeSwap (tubeCover p))
  have e : swapTubes τ (τ i p) = τ i q := by
    rw [h.swapTubes_apply, ← hq, onSolidTorus_tubeCover (h.periodic i)]
  rw [e, h.swapTubes_apply, hq, Link.tubeSwap_tubeSwap (show (tubeCover p).2 ≠ 0 from hp),
    onSolidTorus_tubeCover (h.periodic i)]

/-- The exchange is smooth on the punctured tubes. -/
theorem contMDiffAt_swapTubes (h : IsTubeSystem τ) {x : M} (hx : x ∈ puncturedPart τ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (swapTubes τ) x := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  have hp0 : p.2 ≠ 0 := hp
  set u := p.2.arg / (2 * Real.pi)
  have hmem : p.2 * starRingEnd ℂ (unitPoint u) ∈ Complex.slitPlane := by
    have e : p.2 * starRingEnd ℂ (unitPoint u) = (‖p.2‖ : ℂ) := by
      conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I p.2]
      rw [unitPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp, ← Complex.exp_conj,
        mul_assoc, ← Complex.exp_add]
      simp
    rw [e, Complex.mem_slitPlane_iff]
    exact .inl (by simpa using norm_pos_iff.2 hp0)
  refine (h.isLocalDiffeomorph i p).contMDiffAt_comp_iff_o.1 ?_
  refine (((h.isLocalDiffeomorph i _).contMDiffAt).comp p
    (Link.contDiffAt_tubeSwapLift hmem).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp] with q
    (hq : q.2 ≠ 0) using h.swapTubes_eq_lift i u hq

/-- The exchange has bijective differentials on the punctured tubes. -/
theorem bijective_differential_swapTubes (h : IsTubeSystem τ) {x : M}
    (hx : x ∈ puncturedPart τ) :
    Bijective (differential (𝓡 3) (𝓡 3) (swapTubes τ) x) := by
  refine bijective_differential (n := ∞) ?_ (by simp)
  exact ⟨{ toFun := swapTubes τ
           invFun := swapTubes τ
           source := puncturedPart τ
           target := puncturedPart τ
           map_source' := fun _ hy => h.swapTubes_mem hy
           map_target' := fun _ hy => h.swapTubes_mem hy
           left_inv' := fun _ hy => h.swapTubes_swapTubes hy
           right_inv' := fun _ hy => h.swapTubes_swapTubes hy
           open_source := h.isOpen_puncturedPart
           open_target := h.isOpen_puncturedPart
           contMDiffOn_toFun := fun _ hy => (h.contMDiffAt_swapTubes hy).contMDiffWithinAt
           contMDiffOn_invFun := fun _ hy => (h.contMDiffAt_swapTubes hy).contMDiffWithinAt },
    hx, fun _ _ => rfl⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- The exchange reverses orientations on the punctured tubes. -/
theorem preservesOrientationAt_swapTubes (h : IsTubeSystem τ) (o : ManifoldOrientation (𝓡 3) M)
    {x : M} (hx : x ∈ puncturedPart τ) : PreservesOrientationAt (-o) o (swapTubes τ) x := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  set s := τ i '' {q | q.2 ≠ 0}
  have hsub : s ⊆ puncturedPart τ := fun y hy => mem_iUnion.2 ⟨i, hy⟩
  have hs : IsPreconnected s := by
    refine IsPreconnected.image ?_ _ (h.isLocalDiffeomorph i).contMDiff.continuous.continuousOn
    rw [show {q : ℝ × ℂ | q.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ) by ext; simp]
    exact isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2
  refine PreservesOrientationAt.of_isPreconnected (x := τ i (0, 1)) hs
    (fun y hy => (h.contMDiffAt_swapTubes (hsub hy)).of_le (by simp))
    (fun y hy => h.bijective_differential_swapTubes (hsub hy)) ⟨_, by simp, rfl⟩ ?_
    (mem_image_of_mem _ hp)
  set o₀ : ManifoldOrientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) := ManifoldOrientation.ofVectorSpace
    (Link.solidTorusBasis.reindex (finCongr (by simp [Complex.finrank_real_complex]))).orientation
  obtain ⟨D, hD, hdet⟩ := Link.exists_hasFDerivAt_tubeSwapLift_zero
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (tubeSwapLift 0) (0, 1) :=
    hD.differentiableAt.mdifferentiableAt
  have hfix : tubeSwapLift 0 (0, 1) = (0, 1) := by simp [tubeSwapLift, unitPoint]
  have hrev : PreservesOrientationAt o₀ (-o₀) (tubeSwapLift 0) (0, 1) := by
    have hdiff : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (tubeSwapLift 0) (0, 1) = D :=
      mfderiv_eq_fderiv.trans hD.fderiv
    have hb : Bijective (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (tubeSwapLift 0) (0, 1)) := by
      rw [hdiff]
      exact (LinearMap.equivOfDetNeZero D.toLinearMap hdet.ne).bijective
    refine (preservesOrientationAt_or_neg hb).resolve_left fun hpos => ?_
    unfold PreservesOrientationAt at hpos
    rw [hdiff, hfix] at hpos
    exact hdet.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 hpos)
  have hTd := h.isLocalDiffeomorph i (0, 1)
  have hexd : MDifferentiableAt (𝓡 3) (𝓡 3) (swapTubes τ) (τ i (0, 1)) :=
    (h.contMDiffAt_swapTubes (hsub ⟨_, by simp, rfl⟩)).mdifferentiableAt (by simp)
  have heq : swapTubes τ ∘ τ i =ᶠ[𝓝 ((0, 1) : ℝ × ℂ)] τ i ∘ tubeSwapLift 0 := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (show ((0, 1) : ℝ × ℂ).2 ≠ 0 by simp)] with q (hq : q.2 ≠ 0) using h.swapTubes_eq_lift i 0 hq
  have key : ∀ o₁ : ManifoldOrientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      PreservesOrientationAt o₁ (-o₁) (tubeSwapLift 0) (0, 1) →
      PreservesOrientationAt o₁ (-o) (τ i) (0, 1) →
      PreservesOrientationAt (-o) o (swapTubes τ) (τ i (0, 1)) := fun o₁ hg hT0 => by
    have hT1 : PreservesOrientationAt (-o₁) o (τ i) (tubeSwapLift 0 (0, 1)) := by
      rw [hfix]
      exact preservesOrientationAt_neg_left_iff.2 hT0
    exact hT0.of_comp_right
      ((hT1.comp hg (by rw [hfix]; exact hTd.mdifferentiableAt (by simp)) hmd).congr heq)
      hexd (hTd.mdifferentiableAt (by simp))
  rcases preservesOrientationAt_or_neg (o := o₀) (o' := -o)
    (bijective_differential hTd (by simp)) with h' | h'
  · exact key o₀ hrev h'
  · exact key (-o₀) (preservesOrientationAt_neg_neg_iff.2 hrev)
      (preservesOrientationAt_neg_left_iff.2 h')

end IsTubeSystem

end Canon
