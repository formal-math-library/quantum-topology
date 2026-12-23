/-
Speeds in a frame and the shift of a closed 3-manifold along a frame.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Manifold.Divergence.WeakDerivative

/-!
# Speeds in a frame and the shift along a frame

`frameSpeed e Φ t v` is the vector of the coefficients in the frame of the differential of `Φ` at
`t` on `v`.  On a closed manifold there is a smooth map `E (x, u)` with `E (x, 0) = x` whose
differential in `u` at `u = 0` carries the unit vectors to the fields of the frame.

## Main results

* `FarTopology.InstantonClosed.frameSpeed_comp`: the chain rule.
* `FarTopology.InstantonClosed.exists_frameShift`: the shift.
-/

open scoped Manifold ContDiff Topology
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The coefficients in the frame of the differential of `Φ` at `t` on the vector `v`. -/
def frameSpeed (Φ : P → M) (t v : P) : Fin 3 → ℝ :=
  fun a => e.isFrame.coeff a (Φ t) (mfderiv 𝓘(ℝ, P) (𝓡 3) Φ t v)

/-- The chain rule for speeds. -/
theorem frameSpeed_comp {Φ : P → M} {f : Q → P} {t : Q}
    (hΦ : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) Φ (f t)) (hf : DifferentiableAt ℝ f t) (v : Q) :
    frameSpeed e (Φ ∘ f) t v = frameSpeed e Φ (f t) (fderiv ℝ f t v) := by
  funext a
  simp only [frameSpeed, mfderiv_comp t hΦ hf.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The chain rule for speeds along a curve. -/
theorem frameSpeed_comp_curve {Φ : P → M} {f : ℝ → P} {f' : P} {τ : ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) Φ (f τ)) (hf : HasDerivAt f f' τ) :
    frameSpeed e (Φ ∘ f) τ 1 = frameSpeed e Φ (f τ) f' := by
  rw [frameSpeed_comp e hΦ hf.differentiableAt 1, hf.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- Speeds are linear in the vector. -/
theorem frameSpeed_add (Φ : P → M) (t v w : P) :
    frameSpeed e Φ t (v + w) = frameSpeed e Φ t v + frameSpeed e Φ t w := by
  funext a
  exact (congrArg (e.isFrame.coeff a (Φ t)) ((mfderiv 𝓘(ℝ, P) (𝓡 3) Φ t).map_add v w)).trans
    (map_add (e.isFrame.coeff a (Φ t)) _ _)

/-- Speeds commute with scaling of the vector. -/
theorem frameSpeed_smul (Φ : P → M) (t : P) (c : ℝ) (v : P) :
    frameSpeed e Φ t (c • v) = c • frameSpeed e Φ t v := by
  funext a
  exact (congrArg (e.isFrame.coeff a (Φ t)) ((mfderiv 𝓘(ℝ, P) (𝓡 3) Φ t).map_smul c v)).trans
    (map_smul (e.isFrame.coeff a (Φ t)) _ _)

/-- The differential is injective where the speeds are. -/
theorem injective_mfderiv_of_frameSpeed {Φ : P → M} {t : P}
    (h : ∀ v, frameSpeed e Φ t v = 0 → v = 0) :
    Function.Injective (mfderiv 𝓘(ℝ, P) (𝓡 3) Φ t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => h v (funext fun a => ?_)
  simp only [frameSpeed, Pi.zero_apply, hv]
  exact map_zero _

/-- The speeds of a smooth map are smooth. -/
theorem contDiff_frameSpeed [FiniteDimensional ℝ P] {Φ : P → M}
    (hΦ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ Φ) (v : P) : ContDiff ℝ ∞ fun t => frameSpeed e Φ t v :=
  contDiff_pi.2 fun a => Manifold.contDiff_coeff_mfderiv e.isFrame hΦ a v

/-- Speeds depend continuously on the point and the vector. -/
theorem continuous_frameSpeed [FiniteDimensional ℝ P] {Φ : P → M}
    (hΦ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ Φ) :
    Continuous fun z : P × P => frameSpeed e Φ z.1 z.2 := by
  let B := Module.finBasis ℝ P
  have h : (fun z : P × P => frameSpeed e Φ z.1 z.2) = fun z =>
      ∑ i, B.equivFun z.2 i • frameSpeed e Φ z.1 (B i) := funext fun z => by
    let L : P →ₗ[ℝ] Fin 3 → ℝ :=
      { toFun := frameSpeed e Φ z.1
        map_add' := frameSpeed_add e Φ z.1
        map_smul' := frameSpeed_smul e Φ z.1 }
    conv_lhs => rw [show frameSpeed e Φ z.1 z.2 = L (∑ i, B.equivFun z.2 i • B i) by
      rw [B.sum_equivFun]; rfl]
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun i _ => ?_
  have hB : Continuous fun z : P × P => B.equivFun z.2 i :=
    (continuous_apply i).comp
      ((B.equivFun.toLinearMap.continuous_of_finiteDimensional).comp continuous_snd)
  exact hB.smul ((contDiff_frameSpeed e hΦ (B i)).continuous.comp continuous_fst)

/-- The vector with the coefficients `v` in the frame has these speeds. -/
theorem coeff_sum_frame (x : M) (v : Fin 3 → ℝ) (a : Fin 3) :
    e.isFrame.coeff a x (∑ b, v b • e.toFun b x) = v a := by
  have hrepr : ∀ b, (e.isFrame.toBasisAt (mem_univ x)).repr (e.toFun b x) = Finsupp.single b 1 :=
    fun b => (congrArg _ (e.isFrame.toBasisAt_coe (mem_univ x) b).symm).trans
      ((e.isFrame.toBasisAt (mem_univ x)).repr_self b)
  rw [map_sum, Finset.sum_eq_single a]
  · rw [map_smul, e.isFrame.coeff_apply_of_mem (mem_univ x), hrepr]
    simp
  · intro b _ hb
    rw [map_smul, e.isFrame.coeff_apply_of_mem (mem_univ x), hrepr]
    simp [hb]
  · simp

variable [CompactSpace M] [T2Space M]

/-- **The shift along a frame.**  There is a smooth `E` with `E (x, 0) = x` whose differential in
the second variable at `0` has the speeds of the vector. -/
theorem exists_frameShift : ∃ E : M × (Fin 3 → ℝ) → M,
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓡 3) ∞ E ∧ (∀ x, E (x, 0) = x) ∧
      ∀ x v, frameSpeed e (fun u => E (x, u)) 0 v = v := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun p => p.1, contMDiff_fst, fun _ => rfl, fun x => isEmptyElim x⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction (n := 3) (M := M)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range hι.continuous).exists_cthickening_subset_open hU
    (range_subset_iff.2 hmem)
  -- the differential of the embedding on the frame
  set J : Fin 3 → M → EuclideanSpace ℝ (Fin N) := fun a => Manifold.frameDeriv e.toFun a ι with hJ
  have hJs : ∀ a, ContMDiff (𝓡 3) (𝓡 N) ∞ (J a) := fun a =>
    Manifold.contMDiff_frameDeriv
      (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a) hι
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ a x, ‖J a x‖ ≤ B := by
    have hc : ∀ a, ∃ C, ∀ x, ‖J a x‖ ≤ C := fun a => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hJs a).continuous.continuousOn
      exact ⟨C, fun x => hC x (mem_univ x)⟩
    choose C hC using hc
    exact ⟨1 + ∑ a, |C a|, by positivity, fun a x => (hC a x).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun b => |C b|) (fun b _ => abs_nonneg _)
        (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)))⟩
  set ρ := δ / (3 * B) with hρ
  have hρ0 : 0 < ρ := by positivity
  let bump : ContDiffBump (0 : Fin 3 → ℝ) := ⟨ρ / 2, ρ, half_pos hρ0, half_lt_self hρ0⟩
  set χ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u => bump u • u with hχ
  have hχs : ContDiff ℝ ∞ χ := bump.contDiff.smul contDiff_id
  have hχb : ∀ u, ‖χ u‖ ≤ ρ := fun u => by
    by_cases hu : ‖u‖ ≤ ρ
    · simpa [hχ, norm_smul, abs_of_nonneg bump.nonneg] using
        (mul_le_mul bump.le_one hu (norm_nonneg _) zero_le_one)
    · rw [hχ]
      simp [bump.zero_of_le_dist (x := u) (by simpa using (not_le.1 hu).le), hρ0.le]
  set Φ : M × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin N) := fun p => ι p.1 + ∑ a, χ p.2 a • J a p.1
  have hΦU : ∀ p, Φ p ∈ U := fun p => hδU (Metric.mem_cthickening_of_dist_le (Φ p) (ι p.1) δ _
    (mem_range_self p.1) (by
      rw [dist_eq_norm, add_sub_cancel_left]
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun a _ => ?_)
        (le_of_eq (show ∑ _a : Fin 3, ρ * B = δ by simp [hρ]; field_simp)))
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm (χ p.2) a).trans (hχb _)) (hB a p.1) (norm_nonneg _)
        hρ0.le))
  have hΦ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓡 N) ∞ Φ :=
    (hι.comp contMDiff_fst).add (contMDiff_finsetSum fun a _ =>
      (((contDiff_pi.1 hχs) a).contMDiff.comp contMDiff_snd).smul ((hJs a).comp contMDiff_fst))
  refine ⟨fun p => r (Φ p), fun p => ((hr (Φ p) (hΦU p)).contMDiffAt
    (hU.mem_nhds (hΦU p))).comp p (hΦ p), fun x => by simp [Φ, hχ, hinv], fun x v => ?_⟩
  set z := ι x
  have hlin : HasFDerivAt (fun u => Φ (x, u))
      (∑ a, (ContinuousLinearMap.proj a : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (J a x)) 0 := by
    have hid : χ =ᶠ[𝓝 0] fun u => u := by
      filter_upwards [bump.eventuallyEq_one] with u hu
      simp [hχ, show bump u = 1 from hu]
    have h : ∀ a, HasFDerivAt (fun u => χ u a • J a x)
        ((ContinuousLinearMap.proj a : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (J a x)) 0 := fun a => by
      refine ((ContinuousLinearMap.proj a : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
        (J a x)).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hid] with u hu
      change χ u a • J a x = u a • J a x
      rw [hu]
    exact (HasFDerivAt.fun_sum fun a _ => h a).const_add (ι x)
  have hz : Φ (x, 0) = z := by simp [Φ, hχ, z]
  have hrd : MDifferentiableAt (𝓡 N) (𝓡 3) r z :=
    ((hr z (hmem x)).contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
  have hri : (mfderiv (𝓡 N) (𝓡 3) r z).comp (mfderiv (𝓡 3) (𝓡 N) ι x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) := by
    rw [← mfderiv_comp x hrd ((hι x).mdifferentiableAt (by simp)),
      show r ∘ ι = id from funext hinv, mfderiv_id]
  funext a
  have key : mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (fun u => r (Φ (x, u))) 0 v =
      mfderiv (𝓡 N) (𝓡 3) r z (mfderiv (𝓡 3) (𝓡 N) ι x (∑ b, v b • e.toFun b x)) := by
    have hJv : (∑ b, (ContinuousLinearMap.proj b : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (J b x)) v =
        mfderiv (𝓡 3) (𝓡 N) ι x (∑ b, v b • e.toFun b x) := by
      rw [_root_.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact ((mfderiv (𝓡 3) (𝓡 N) ι x).map_smul (v b) (e.toFun b x)).symm
    have h := mfderiv_comp (I' := 𝓡 N) (I'' := 𝓡 3) (0 : Fin 3 → ℝ) (g := r)
      (f := fun u => Φ (x, u)) (by simpa only [hz] using hrd)
      hlin.differentiableAt.mdifferentiableAt
    rw [show (fun u => r (Φ (x, u))) = r ∘ fun u => Φ (x, u) from rfl, h, mfderiv_eq_fderiv,
      hlin.fderiv, hz]
    exact congrArg (fun w => mfderiv (𝓡 N) (𝓡 3) r z w) hJv
  have hcongr : ∀ {p q : M} (_ : p = q) (w : EuclideanSpace ℝ (Fin 3)),
      e.isFrame.coeff a p w = e.isFrame.coeff a q w := by
    intro p q h w
    subst h
    rfl
  show e.isFrame.coeff a _ _ = v a
  rw [key]
  refine (hcongr (show r (Φ (x, 0)) = x by rw [hz]; exact hinv x) _).trans ?_
  exact (congrArg (e.isFrame.coeff a x)
    (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x =>
      L (∑ b, v b • e.toFun b x)) hri)).trans (coeff_sum_frame e x v a)

end FarTopology.InstantonClosed
