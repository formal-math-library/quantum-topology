/-
Embedded smooth intervals in a surface.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.SphereLagrangian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Small embedded intervals in a surface

Around every point of a surface a straight segment of a chart is a smoothly embedded interval,
parametrised by `[-1, 1]`; a bump in the middle gives a second interval which makes a detour.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace WRT.SurfaceArc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A regular injective curve in the target of a chart gives an embedded interval. -/
theorem arc_of_chartCurve (x : F) {l : ℝ → EuclideanSpace ℝ (Fin 2)} (hls : ContDiff ℝ ∞ l)
    (hl : ∀ t ∈ Icc (-1 : ℝ) 1, l t ∈ (extChartAt (𝓡 2) x).target)
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, deriv l t ≠ 0) (hi : InjOn l (Icc (-1) 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ ((extChartAt (𝓡 2) x).symm ∘ l) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((extChartAt (𝓡 2) x).symm ∘ l) (Icc (-1) 1) t ≠ 0) ∧
      InjOn ((extChartAt (𝓡 2) x).symm ∘ l) (Icc (-1) 1) := by
  set e := extChartAt (𝓡 2) x
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (e.symm ∘ l) (Icc (-1) 1) :=
    (contMDiffOn_extChartAt_symm x).comp hls.contMDiff.contMDiffOn hl
  refine ⟨hγ, fun t ht h0 => hd t ht ?_, fun s hs t ht h => hi hs ht ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    have hsrc : (e.symm ∘ l) t ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source := by
      rw [← extChartAt_source (𝓡 2)]
      exact e.map_target (hl t ht)
    have he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e ((e.symm ∘ l) t) :=
      mdifferentiableAt_extChartAt hsrc
    have hcomp := mfderiv_comp_mfderivWithin t he
      ((hγ t ht).mdifferentiableWithinAt (by simp)) hu
    rw [h0, ContinuousLinearMap.comp_zero] at hcomp
    have hEq : EqOn (e ∘ (e.symm ∘ l)) l (Icc (-1) 1) := fun s hs => e.right_inv (hl s hs)
    rw [mfderivWithin_congr hEq (hEq ht), mfderivWithin_eq_fderivWithin,
      (hls.differentiable (by simp) t).fderivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)] at hcomp
    exact (fderiv_apply_one_eq_deriv (f := l) (x := t)).symm.trans
      (DFunLike.congr_fun hcomp (1 : ℝ))
  · have h' := congrArg e h
    simp only [Function.comp_apply] at h'
    rwa [e.right_inv (hl s hs), e.right_inv (hl t ht)] at h'

/-- Through every point of a surface there are two embedded intervals which agree outside the
middle, the middle of the first lying off the second. -/
theorem exists_detour_arc (x : F) :
    ∃ γ γ' : ℝ → F, γ' 0 = x ∧
      (ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0) ∧
        InjOn γ (Icc (-1) 1)) ∧
      (ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ' (Icc (-1) 1) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ' (Icc (-1) 1) t ≠ 0) ∧
        InjOn γ' (Icc (-1) 1)) ∧
      (∀ t, 1 / 4 ≤ |t| → γ t = γ' t) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, γ t ≠ γ' 0 := by
  set e := extChartAt (𝓡 2) x
  have hnhds : e.target ∈ nhds (e x) :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r / 4) with hvdef
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (r / 4) with hwdef
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 5, by norm_num, by norm_num⟩
  let l : (ℝ → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) := fun g t => e x + t • v + g t • w
  have hl : ∀ g : ℝ → ℝ, (∀ t, |g t| ≤ 1) → ∀ t ∈ Icc (-1 : ℝ) 1, l g t ∈ e.target :=
    fun g hg t ht => hball <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show l g t - e x = t • v + g t • w by simp only [l]; abel]
      refine (norm_add_le _ _).trans_lt ?_
      simp only [norm_smul, hvdef, hwdef, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (show 0 < r / 4 by linarith)]
      have : |t| ≤ 1 := abs_le.2 ht
      nlinarith [hg t]
  have h0 : ∀ g t, (l g t - e x) 0 = t * (r / 4) ∧ (l g t - e x) 1 = g t * (r / 4) := fun g t => by
    simp [l, hvdef, hwdef]
  have hi : ∀ g, InjOn (l g) (Icc (-1) 1) := fun g s _ t _ h => by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => (z - e x) 0) h
    simp only [(h0 g _).1] at h1
    exact mul_right_cancel₀ (by linarith) h1
  have hd : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ∀ t ∈ Icc (-1 : ℝ) 1, deriv (l g) t ≠ 0 := by
    intro g hg t _ hz
    have hD : HasDerivAt (l g) ((1 : ℝ) • v + deriv g t • w) t :=
      (((hasDerivAt_id t).smul_const v).const_add (e x)).add
        (((hg.differentiable (by simp)) t).hasDerivAt.smul_const w)
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (hD.deriv.symm.trans hz)
    simp [hvdef, hwdef, hr.ne'] at h1
  have hls : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (l g) := fun g hg =>
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add (hg.smul contDiff_const)
  have hb : ∀ t, |β t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [β.nonneg (x := t)], β.le_one⟩
  refine ⟨e.symm ∘ l β, e.symm ∘ l 0, by simp [l, e],
    arc_of_chartCurve x (hls _ β.contDiff) (hl _ hb) (hd _ β.contDiff) (hi _),
    arc_of_chartCurve x (hls _ contDiff_const) (hl _ fun t => by simp) (hd _ contDiff_const) (hi _),
    fun t ht => ?_, fun t ht h => ?_⟩
  · have h : β t = 0 := β.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      exact le_trans (by norm_num [β]) ht)
    simp [l, h]
  · have h' := congrArg e h
    simp only [Function.comp_apply] at h'
    rw [e.right_inv (hl _ hb t ht),
      e.right_inv (hl _ (fun t => by simp) 0 ⟨by norm_num, zero_le_one⟩)] at h'
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => (z - e x) 0) h'
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => (z - e x) 1) h'
    simp only [(h0 _ _).1, (h0 _ _).2, Pi.zero_apply, zero_mul, mul_eq_zero] at h1 h2
    obtain rfl : t = 0 := h1.resolve_right (by linarith)
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)] at h2
    exact h2.elim one_ne_zero fun h => by linarith

/-- Through every point of a surface there is an embedded smooth interval. -/
theorem exists_arc (x : F) :
    ∃ γ : ℝ → F, γ 0 = x ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0) ∧
      InjOn γ (Icc (-1) 1) :=
  let ⟨_, γ', h0, _, ⟨h1, h2, h3⟩, _, _⟩ := exists_detour_arc x
  ⟨γ', h0, h1, h2, h3⟩

open BordismB in
/-- On two spheres an involution, their exchange, carries an interval off itself. -/
theorem exists_involution_arc :
    ∃ (S : ExtendedSurface) (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (γ : ℝ → S.surface.carrier), (∀ x, f (f x) = x) ∧
      (ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (f ∘ γ) (Icc (-1) 1)) ∧
      ((∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (f ∘ γ) (Icc (-1) 1) t ≠ 0) ∧
      InjOn γ (Icc (-1) 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ t ≠ f (γ s) := by
  let S₀ : ExtendedSurface := ⟨ClosedOrientedManifold.sphere 2, ⊥,
    ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩
  let S := S₀.sum S₀
  let f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    ClosedOrientedManifold.sumComm S₀.surface S₀.surface
  obtain ⟨x⟩ : Nonempty S₀.surface.carrier := ClosedOrientedManifold.nonempty_sphere_carrier 2
  obtain ⟨γ, hγ0, hs, hd, hi⟩ := exists_arc (F := S.surface.carrier) (Sum.inl x)
  have hside : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ range Sum.inl :=
    fun t ht => ((isPreconnected_Icc.image γ hs.continuousOn).subset_isClopen
      ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨γ 0, ⟨0, ⟨by norm_num, zero_le_one⟩, rfl⟩, ⟨x, hγ0.symm⟩⟩) ⟨t, ht, rfl⟩
  refine ⟨S, f, γ, fun x => by rcases x with x | x <;> rfl,
    ⟨hs, f.contMDiff.comp_contMDiffOn hs⟩, ⟨hd, fun t ht h => hd t ht ?_⟩, hi, ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    have hc := mfderiv_comp_mfderivWithin t (f.mdifferentiable (by simp) (γ t))
      ((hs t ht).mdifferentiableWithinAt (by simp)) hu
    rw [h] at hc
    refine ContinuousLinearMap.ext fun v => ?_
    exact ((f.mfderivToContinuousLinearEquiv (by simp) (γ t)).map_eq_zero_iff).1
      (DFunLike.congr_fun hc v).symm
  · intro t ht s hs' h
    obtain ⟨a, ha⟩ := hside t ht
    obtain ⟨b, hb⟩ := hside s hs'
    rw [← ha, ← hb] at h
    exact Sum.inl_ne_inr (h.trans (rfl : f (Sum.inl b) = Sum.inr b))

end WRT.SurfaceArc
