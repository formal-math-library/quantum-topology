import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphGerm
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopImage
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SlabExtension
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Filling in a circle in a smooth open disc

A smooth parametrised open disc with a smooth circle in it is reparametrised so that the round
circle goes to the given one by the given map, and thickened along the gradient of a defining
function; a germ along the round circle that fixes it, keeps the horizontal plane and keeps sides
extends to a diffeomorphism of space keeping the plane.

## Main results

* `Canon.Smoothing.exists_circle_parametrisation`
* `Canon.Smoothing.exists_thickening`
* `Canon.Smoothing.exists_plane_germ_extension`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate Real

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of the plane sends the disc inside a circle to points outside every connected
unbounded set that misses the image of the circle. -/
theorem apply_notMem_of_norm_le {A : ℂ ≃ₜ ℂ} {Q : Set ℂ} {r : ℝ} (hQ : IsPreconnected Q)
    (hQb : ¬ Bornology.IsBounded Q) (hd : ∀ z : ℂ, ‖z‖ = r → A z ∉ Q) {z : ℂ} (hz : ‖z‖ ≤ r) :
    A z ∉ Q := by
  intro hzQ
  rcases hz.lt_or_eq with hlt | heq
  · refine hQb (((isCompact_closedBall (0 : ℂ) r).image A.continuous).isBounded.subset ?_)
    have hpre : IsPreconnected (A.symm '' Q) := hQ.image _ A.symm.continuous.continuousOn
    rcases hpre.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (by
        rintro _ ⟨w, hw, rfl⟩
        rcases lt_trichotomy ‖A.symm w‖ r with h | h | h
        · exact .inl (mem_ball_zero_iff.2 h)
        · exact absurd hw (by simpa using hd _ h)
        · exact .inr fun hc => h.not_ge (mem_closedBall_zero_iff.1 hc)) with h | h
    · exact fun w hw => ⟨A.symm w, ball_subset_closedBall (h (mem_image_of_mem _ hw)),
        A.apply_symm_apply w⟩
    · exact absurd (mem_closedBall_zero_iff.2 hz) (h ⟨A z, hzQ, A.symm_apply_apply z⟩)
  · exact hd z heq hzQ

/-- A smooth parametrised open disc with local smooth left inverses, and a smooth injective map of
a band about a circle into it with injective differential: the disc is reparametrised so that on
the circle the two agree. -/
theorem exists_circle_parametrisation {q : ℂ → E3} (hq : ContDiffOn ℝ ∞ q (ball 0 1))
    (hqi : InjOn q (ball 0 1))
    (hR : ∀ a ∈ ball (0 : ℂ) 1, ∃ R : E3 → ℂ, ContDiffAt ℝ ∞ R (q a) ∧
      ∀ᶠ y in 𝓝 (q a), ∀ b ∈ ball (0 : ℂ) 1, q b = y → R y = b)
    {B : Set ℂ} (hB : IsOpen B) {f : ℂ → E3} (hf : ∀ z ∈ B, ContDiffAt ℝ ∞ f z)
    (hfd : ∀ z ∈ B, Injective (fderiv ℝ f z)) (hfi : InjOn f B)
    (hfq : ∀ z ∈ B, f z ∈ q '' ball 0 1) {r : ℝ} (hr : 0 < r) (hrB : sphere 0 r ⊆ B) :
    ∃ (p : ℂ → E3) (Ω : Set ℂ) (n : ℂ → ℂ), IsOpen Ω ∧ closedBall 0 r ⊆ Ω ∧
      (∀ z ∈ Ω, ContDiffAt ℝ ∞ p z ∧ p z ∈ q '' ball 0 1 ∧ Injective (fderiv ℝ p z)) ∧
      InjOn p Ω ∧ (∀ z : ℂ, ‖z‖ = r → p z = f z) ∧
      ∀ z ∈ B, ContinuousAt n z ∧ n z ∈ Ω ∧ p (n z) = f z := by
  set back := invFunOn q (ball 0 1)
  set m : ℂ → ℂ := fun z => back (f z)
  have hm : ∀ z ∈ B, m z ∈ ball (0 : ℂ) 1 ∧ q (m z) = f z := fun z hz =>
    ⟨invFunOn_mem (hfq z hz), invFunOn_eq (hfq z hz)⟩
  have hms : ∀ z ∈ B, ContDiffAt ℝ ∞ m z := fun z hz => by
    obtain ⟨hmz, hqm⟩ := hm z hz
    obtain ⟨R, hR1, hR2⟩ := hR _ hmz
    rw [hqm] at hR1 hR2
    refine (hR1.comp z (hf z hz)).congr_of_eventuallyEq ?_
    filter_upwards [(hf z hz).continuousAt.eventually hR2, hB.mem_nhds hz] with w h1 h2
    exact (h1 _ (hm w h2).1 (hm w h2).2).symm
  have hqd : ∀ a ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ q a := fun a ha =>
    (hq.contDiffAt (isOpen_ball.mem_nhds ha)).differentiableAt (by simp)
  have hmd : ∀ z ∈ B, Injective (fderiv ℝ m z) := fun z hz =>
    injective_fderiv_of_comp ((hms z hz).differentiableAt (by simp)) (hqd _ (hm z hz).1)
      (eventually_of_mem (hB.mem_nhds hz) fun w hw => (hm w hw).2.symm) (hfd z hz)
  set c : ℝ → ℂ := fun t => r • circleMap 0 1 (2 * π * t)
  have hcr : ∀ t, ‖c t‖ = r := fun t => by
    simp [c, hr.le]
  have hcB : ∀ t, c t ∈ B := fun t => hrB (mem_sphere_zero_iff_norm.2 (hcr t))
  have hc : PlaneCurves.IsLoop c := by
    simpa [c] using PlaneCurves.isLoop_circle.affine (0 : ℂ) hr.ne'
  have hloop : PlaneCurves.IsLoop fun t => m (c t) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun t => (hms _ (hcB t)).comp t hc.contDiff.contDiffAt,
      fun t => congrArg m (hc.periodic t), fun s t he => hc.inj s t (hfi (hcB s) (hcB t) ?_),
      fun t h0 => hc.deriv_ne t (hmd _ (hcB t) ?_)⟩
    · exact ((hm _ (hcB s)).2.symm.trans (congrArg q he)).trans (hm _ (hcB t)).2
    · rw [← fderiv_comp_deriv t ((hms _ (hcB t)).differentiableAt (by simp))
        (hc.contDiff.differentiable (by simp) t), map_zero]
      exact h0
  obtain ⟨T, -, hT⟩ := hloop.exists_motion_circle
  obtain ⟨J, hJn, hJc⟩ : ∃ J : ℂ ≃L[ℝ] ℂ, (∀ w, ‖J w‖ = ‖w‖) ∧
      ∀ t, T.toFun 1 (J (circleMap 0 1 (2 * π * t))) = m (c t) := by
    rcases hT with hT | hT
    · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun w => rfl, hT⟩
    · refine ⟨Complex.conjCLE, fun w => Complex.norm_conj w, fun t => ?_⟩
      rw [← hT t]
      simp [circleMap, ← Complex.exp_conj, map_ofNat]
  let A : ℂ ≃ₘ[ℝ] ℂ :=
    ⟨⟨fun z => T.toFun 1 (J (r⁻¹ • z)), fun w => r • J.symm (T.invFun 1 w),
      fun z => by simp [T.left_inv, hr.ne'], fun w => by simp [T.right_inv, hr.ne']⟩,
      (((T.contMDiff_toFun_apply 1).contDiff).comp
        (J.contDiff.comp (contDiff_id.const_smul r⁻¹))).contMDiff,
      ((J.symm.contDiff.comp ((T.contMDiff_invFun_apply 1).contDiff)).const_smul r).contMDiff⟩
  have hAm : ∀ z : ℂ, ‖z‖ = r → A z = m z := fun z hz => by
    obtain ⟨θ, hθ⟩ : r⁻¹ • z ∈ range (circleMap (0 : ℂ) 1) := by
      rw [range_circleMap, abs_one, mem_sphere_zero_iff_norm, norm_smul, hz, norm_inv,
        Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    have h := hJc (θ / (2 * π))
    simp only [c, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ, smul_inv_smul₀ hr.ne'] at h
    exact h
  -- the disc inside the loop stays in the open disc
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ < (1 : ℝ), ∀ z : ℂ, ‖z‖ = r → ‖A z‖ ≤ ρ := by
    obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
      (NormedSpace.sphere_nonempty.2 hr.le) A.continuous.norm.continuousOn
    refine ⟨‖A z‖, ?_, fun w hw => hmax (mem_sphere_zero_iff_norm.2 hw)⟩
    rw [hAm z (mem_sphere_zero_iff_norm.1 hz)]
    exact mem_ball_zero_iff.1 (hm z (hrB hz)).1
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hAball : ∀ z : ℂ, ‖z‖ ≤ r → ‖A z‖ < 1 := fun z hz => by
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ (r : ℂ) (by simp [hr.le]))
    refine lt_of_le_of_lt (not_lt.1 (apply_notMem_of_norm_le (A := A.toHomeomorph)
      (isPreconnected_setOf_lt_norm hrank hρ0) (fun hb => ?_) (fun w hw => not_lt.2 (hρ w hw)) hz))
      hρ1
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    have := hM (show ρ < ‖((|M| + ρ + 1 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [abs_nonneg M])
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self M]
  have hAd : ∀ z, Injective (fderiv ℝ A z) := fun z => by
    have h := ((A.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← mfderiv_eq_fderiv]
    exact h
  refine ⟨q ∘ A, A ⁻¹' ball 0 1, A.symm ∘ m, isOpen_ball.preimage A.continuous,
    fun z hz => mem_ball_zero_iff.2 (hAball z (mem_closedBall_zero_iff.1 hz)), fun z hz => ?_,
    fun a ha b hb h => A.injective (hqi ha hb h),
    fun z hz => (congrArg q (hAm z hz)).trans (hm z (hrB (mem_sphere_zero_iff_norm.2 hz))).2,
    fun z hz => ⟨A.symm.continuous.continuousAt.comp (hms z hz).continuousAt, ?_, ?_⟩⟩
  · refine ⟨(hq.contDiffAt (isOpen_ball.mem_nhds hz)).comp z A.contDiff.contDiffAt,
      ⟨_, hz, rfl⟩, ?_⟩
    obtain ⟨R, hR1, hR2⟩ := hR _ hz
    rw [fderiv_comp z (hqd _ hz) (A.contDiff.differentiable (by simp) z),
      ContinuousLinearMap.coe_comp]
    refine Injective.comp ?_ (hAd z)
    refine injective_fderiv_of_leftInverse (hqd _ hz) (hR1.differentiableAt (by simp)) ?_
    filter_upwards [(hq.contDiffAt (isOpen_ball.mem_nhds hz)).continuousAt.eventually hR2,
      isOpen_ball.mem_nhds hz] with b h1 h2
    exact h1 b h2 rfl
  · show A (A.symm (m z)) ∈ ball (0 : ℂ) 1
    rw [A.apply_symm_apply]
    exact (hm z hz).1
  · show q (A (A.symm (m z))) = f z
    rw [A.apply_symm_apply]
    exact (hm z hz).2

/-- A compact piece of a parametrised regular zero set thickens along the gradient to a smooth
coordinate system of space. -/
theorem exists_thickening {O : Set E3} {G : E3 → ℝ} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    {p : ℂ → E3} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hp : ∀ z ∈ Ω, ContDiffAt ℝ ∞ p z)
    (hpd : ∀ z ∈ Ω, Injective (fderiv ℝ p z)) (hpi : InjOn p Ω) (hpO : ∀ z ∈ Ω, p z ∈ O)
    (hpG : ∀ z ∈ Ω, G (p z) = 0) (hdG : ∀ z ∈ Ω, fderiv ℝ G (p z) ≠ 0)
    {C : Set ℂ} (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ (Ψ : ℂ × ℝ → E3) (U : Set (ℂ × ℝ)), IsOpen U ∧ C ×ˢ {0} ⊆ U ∧ U ⊆ Ω ×ˢ univ ∧
      InjOn Ψ U ∧ IsOpen (Ψ '' U) ∧
      (∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ x) ∧
      (∀ z, Ψ (z, 0) = p z) ∧ (∀ y ∈ Ψ '' U, ContDiffAt ℝ ∞ (invFunOn Ψ U) y) ∧
      ∀ z ∈ Ω, ∀ v : ℂ × ℝ,
        fderiv ℝ G (p z) (fderiv ℝ Ψ (z, 0) v) = v.2 * ‖fderiv ℝ G (p z)‖ ^ 2 := by
  let N : E3 → E3 := fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ G y)
  have hN : ∀ y ∈ O, ContDiffAt ℝ ∞ N y := fun y hy =>
    (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp y
      ((hG.contDiffAt (hO.mem_nhds hy)).fderiv_right (by simp))
  have hNdual : ∀ y, fderiv ℝ G y (N y) = ‖fderiv ℝ G y‖ ^ 2 := fun y => by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map]
  set Ψ : ℂ × ℝ → E3 := fun x => p x.1 + x.2 • N (p x.1)
  have hΨ : ∀ x ∈ Ω ×ˢ (univ : Set ℝ), ContDiffAt ℝ ∞ Ψ x := fun x hx =>
    ((hp _ hx.1).comp x contDiffAt_fst).add (contDiffAt_snd.smul
      (ContDiffAt.comp (g := N) (f := fun x : ℂ × ℝ => p x.1) x (hN _ (hpO _ hx.1))
        ((hp _ hx.1).comp x contDiffAt_fst)))
  have hΨ0 : ∀ z, Ψ (z, 0) = p z := fun z => by simp [Ψ]
  have hd : ∀ z ∈ Ω, ∀ v : ℂ × ℝ,
      fderiv ℝ Ψ (z, 0) v = fderiv ℝ p z v.1 + v.2 • N (p z) := fun z hz v => by
    have h1 : HasFDerivAt (fun x : ℂ × ℝ => p x.1)
        ((fderiv ℝ p z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, 0) :=
      HasFDerivAt.comp (g := p) ((z, 0) : ℂ × ℝ)
        ((hp z hz).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
    have h2 := hasFDerivAt_snd.smul
      (HasFDerivAt.comp (g := fun w => N w) ((z, 0) : ℂ × ℝ)
        ((hN _ (hpO z hz)).differentiableAt (by simp)).hasFDerivAt h1)
    have h3 : HasFDerivAt Ψ _ (z, 0) := h1.add h2
    rw [h3.fderiv]
    simp
  have hGd : ∀ z ∈ Ω, ∀ w, fderiv ℝ G (p z) (fderiv ℝ p z w) = 0 := fun z hz w => by
    have hGdiff := (hG.contDiffAt (hO.mem_nhds (hpO z hz))).differentiableAt (by simp)
    have h0 : fderiv ℝ (G ∘ p) z = 0 := by
      have hev : G ∘ p =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        eventually_of_mem (hΩ.mem_nhds hz) fun w hw => hpG w hw
      rw [hev.fderiv_eq]
      exact fderiv_const_apply 0
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp z hGdiff
      ((hp z hz).differentiableAt (by simp)), h0, zero_apply]
  have hform : ∀ z ∈ Ω, ∀ v : ℂ × ℝ,
      fderiv ℝ G (p z) (fderiv ℝ Ψ (z, 0) v) = v.2 * ‖fderiv ℝ G (p z)‖ ^ 2 := fun z hz v => by
    rw [hd z hz, map_add, map_smul, hGd z hz, zero_add, hNdual, smul_eq_mul]
  have hinj : ∀ z ∈ Ω, Injective (fderiv ℝ Ψ (z, 0)) := fun z hz =>
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h := hform z hz v
      rw [hv, map_zero] at h
      have h2 : v.2 = 0 := (mul_eq_zero.1 h.symm).resolve_right
        (pow_ne_zero _ (norm_ne_zero_iff.2 (hdG z hz)))
      rw [hd z hz, h2, zero_smul, add_zero] at hv
      exact Prod.ext (hpd z hz (hv.trans (map_zero _).symm)) h2
  set Reg : Set (ℂ × ℝ) := {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ x}
  have hRego : IsOpen Reg := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩
  have hCReg : C ×ˢ {0} ⊆ Reg := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (hΩ.prod isOpen_univ)
      (fun x hx => (hΨ x hx).contMDiffAt.contMDiffWithinAt) ⟨hCΩ hz, trivial⟩ ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj z (hCΩ hz), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ Ψ (z, 0)).toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 (hinj z (hCΩ hz))⟩
  have hloc : ∀ x ∈ Reg, ∃ u ∈ 𝓝 x, InjOn Ψ u := fun x ⟨Φ, hx, he⟩ =>
    ⟨Φ.source, Φ.open_source.mem_nhds hx, Φ.injOn.congr he.symm⟩
  obtain ⟨U₀, hU₀, hCU₀, hU₀i⟩ := InjOn.exists_isOpen_superset (f := Ψ)
    (fun a ha b hb h => by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      obtain ⟨ha1, rfl : a2 = 0⟩ := ha
      obtain ⟨hb1, rfl : b2 = 0⟩ := hb
      rw [hΨ0, hΨ0] at h
      rw [show a1 = b1 from hpi (hCΩ ha1) (hCΩ hb1) h]) (hC.prod isCompact_singleton)
    (fun x hx => (hΨ x ⟨hCΩ hx.1, trivial⟩).continuousAt) fun x hx => hloc x (hCReg hx)
  set U := U₀ ∩ Reg ∩ Ω ×ˢ univ
  have hUo : IsOpen U := (hU₀.inter hRego).inter (hΩ.prod isOpen_univ)
  have hUi : InjOn Ψ U := hU₀i.mono fun x hx => hx.1.1
  refine ⟨Ψ, U, hUo, fun x hx => ⟨⟨hCU₀ hx, hCReg hx⟩, hCΩ hx.1, trivial⟩, fun x hx => hx.2, hUi,
    isOpen_iff_mem_nhds.2 ?_, fun x hx => hx.1.2, hΨ0, ?_, hform⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, he⟩ := hx.1.2
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hUo) inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (he hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyU⟩, rfl⟩
    exact ⟨y, hyU, he hy⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hl := hx.1.2
    refine hl.localInverse_contMDiffAt.contDiffAt.congr_of_eventuallyEq ?_
    have hval : hl.localInverse (Ψ x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
    filter_upwards [hl.localInverse_eventuallyEq_right,
      hl.localInverse_contMDiffAt.continuousAt.eventually_mem
        (by rw [hval]; exact hUo.mem_nhds hx)] with y h1 h2
    conv_lhs => rw [← (show Ψ (hl.localInverse y) = y from h1)]
    exact hUi.leftInvOn_invFunOn h2

/-- A germ along the round circle of radius `r` that fixes it, keeps the plane, has injective
differentials, positive vertical differential, and does not move the outside of the circle in the
plane inside, extends to a diffeomorphism of space that keeps the plane. -/
theorem exists_plane_germ_extension {V : Set (ℂ × ℝ)} (hV : IsOpen V) {γ : ℂ × ℝ → ℂ × ℝ}
    (hγ : ∀ x ∈ V, ContDiffAt ℝ ∞ γ x) {r : ℝ} (hr : 0 < r)
    (hcirc : ∀ z : ℂ, ‖z‖ = r → ((z, 0) : ℂ × ℝ) ∈ V ∧ γ (z, 0) = (z, 0))
    (hplane : ∀ z : ℂ, ‖z‖ = r → ∀ᶠ w in 𝓝 z, (γ (w, 0)).2 = 0 ∧ (r < ‖w‖ → r ≤ ‖(γ (w, 0)).1‖))
    (hinj : ∀ z : ℂ, ‖z‖ = r → Injective (fderiv ℝ γ (z, 0)))
    (hvert : ∀ z : ℂ, ‖z‖ = r → 0 < (fderiv ℝ γ (z, 0) (0, 1)).2) :
    ∃ H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) r ×ˢ {(0 : ℝ)}), H x = γ x) ∧
      ∀ x, (H x).2 = 0 ↔ x.2 = 0 := by
  set D : ℂ × ℝ → (ℂ × ℝ →L[ℝ] ℂ × ℝ) := fun x => fderiv ℝ γ x
  have hd : ∀ z : ℂ, ‖z‖ = r → HasFDerivAt γ (D (z, 0)) (z, 0) := fun z hz =>
    ((hγ _ (hcirc z hz).1).differentiableAt (by simp)).hasFDerivAt
  -- the differential on the plane
  have hD2 : ∀ z : ℂ, ‖z‖ = r → ∀ v : ℂ, (D (z, 0) (v, 0)).2 = 0 := fun z hz v => by
    have hline : HasDerivAt (fun s : ℝ => ((z + s • v, 0) : ℂ × ℝ)) (v, 0) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z :
        HasDerivAt (fun s : ℝ => z + s • v) v 0).prodMk (hasDerivAt_const _ _)
    have h1 := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hd z hz).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)))
    have hev : (fun s : ℝ => (γ (z + s • v, 0)).2) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hc : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact (hc.eventually (hplane z hz)).mono fun s hs => hs.1
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const _ _)
  have hDrot : ∀ z : ℂ, ‖z‖ = r → D (z, 0) (Complex.I * z, 0) = (Complex.I * z, 0) := fun z hz => by
    have hrot : HasDerivAt (fun s : ℝ => ((Complex.exp ((s : ℂ) * Complex.I) * z, 0) : ℂ × ℝ))
        (Complex.I * z, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
      refine (h1.cexp.mul_const z).congr_deriv ?_
      simp
    have h1 := (hd z hz).comp_hasDerivAt_of_eq (0 : ℝ) hrot (by simp)
    rw [show γ ∘ (fun s : ℝ => ((Complex.exp ((s : ℂ) * Complex.I) * z, 0) : ℂ × ℝ)) =
      fun s : ℝ => ((Complex.exp ((s : ℂ) * Complex.I) * z, 0) : ℂ × ℝ) from funext fun s =>
        (hcirc _ (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hz, one_mul])).2] at h1
    exact h1.unique hrot
  have hDrad : ∀ z : ℂ, ‖z‖ = r → 0 < (conj z * (D (z, 0) (z, 0)).1).re := fun z hz => by
    set k := (conj z * (D (z, 0) (z, 0)).1).re
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ hr.ne')
    have hk : 0 ≤ k := by
      have hline : HasDerivAt (fun s : ℝ => ((s • z, 0) : ℂ × ℝ)) (z, 0) 1 :=
        (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const z :
          HasDerivAt (fun s : ℝ => s • z) z 1).prodMk (hasDerivAt_const _ _)
      have h1 : HasDerivAt (fun s : ℝ => (γ (s • z, 0)).1) (D (z, 0) (z, 0)).1 1 :=
        (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
          ((hd z hz).comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp))
      have h2 := h1.norm_sq
      rw [one_smul, (hcirc z hz).2] at h2
      have hk2 : 0 ≤ 2 * inner ℝ z (D (z, 0) (z, 0)).1 := by
        have hlim := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
          (nhdsWithin_mono _ (show Ioi (1 : ℝ) ⊆ {1}ᶜ from fun s hs => ne_of_gt hs))
        refine ge_of_tendsto hlim ?_
        have hc : Tendsto (fun s : ℝ => s • z) (𝓝 1) (𝓝 z) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [nhdsWithin_le_nhds (hc.eventually (hplane z hz)), self_mem_nhdsWithin]
          with s hs hs1
        have hs1' : 1 < s := hs1
        have hn : r ≤ ‖(γ (s • z, 0)).1‖ := hs.2 (by
          rw [norm_smul, hz, Real.norm_of_nonneg (by linarith)]; nlinarith)
        rw [slope_def_field, one_smul, (hcirc z hz).2]
        refine div_nonneg ?_ (by linarith)
        simp only [hz]
        nlinarith
      have hk' : inner ℝ z (D (z, 0) (z, 0)).1 = k := by
        rw [Complex.inner]
        simp [k, mul_comm]
      rw [hk'] at hk2
      linarith
    refine hk.lt_of_ne' fun hk0 => hz0 ?_
    have hm : z * conj z = (r ^ 2 : ℝ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    set b := (conj z * (D (z, 0) (z, 0)).1).im / r ^ 2
    have hD : D (z, 0) (z, 0) = b • ((Complex.I * z, 0) : ℂ × ℝ) := by
      refine Prod.ext ?_ (by simpa using hD2 z hz z)
      have hc : conj z * (D (z, 0) (z, 0)).1 = ((conj z * (D (z, 0) (z, 0)).1).im : ℂ) *
          Complex.I :=
        Complex.ext (hk0.trans (by simp)) (by simp)
      refine mul_left_cancel₀ (show (conj z : ℂ) ≠ 0 by simpa using hz0) ?_
      rw [hc, Prod.smul_fst, Complex.real_smul,
        show conj z * ((b : ℂ) * (Complex.I * z)) = b * (z * conj z) * Complex.I by ring, hm,
        ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity)]
    have := congrArg Prod.fst (hinj z hz (hD.trans ((congrArg (b • ·) (hDrot z hz)).symm.trans
      (map_smul _ _ _).symm)) : ((z, 0) : ℂ × ℝ) = b • (Complex.I * z, 0))
    simp only [Prod.smul_fst, Complex.real_smul] at this
    have h2 : z * (1 - (b : ℂ) * Complex.I) = 0 := by linear_combination this
    refine (mul_eq_zero.1 h2).resolve_right fun h => ?_
    have := congrArg Complex.re h
    simp at this
  -- a neighbourhood on which the vertical sign is kept
  set W : Set (ℂ × ℝ) := ⋃₀ {U | IsOpen U ∧ U ⊆ V ∧ ∀ x ∈ U, (0 < x.2 → 0 < (γ x).2) ∧
    (x.2 < 0 → (γ x).2 < 0) ∧ (x.2 = 0 → (γ x).2 = 0)}
  have hWo : IsOpen W := isOpen_sUnion fun U hU => hU.1
  have hWV : W ⊆ V := sUnion_subset fun U hU => hU.2.1
  have hCW : sphere (0 : ℂ) r ×ˢ {(0 : ℝ)} ⊆ W := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have hVd : ContDiffOn ℝ ∞ γ V := fun x hx => (hγ x hx).contDiffWithinAt
    have hdc : ContinuousOn (fun x => (D x (0, 1)).2) V :=
      continuous_snd.comp_continuousOn
        ((hVd.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem ((hdc.isOpen_inter_preimage hV isOpen_Ioi).mem_nhds
        ⟨(hcirc z hz').1, hvert z hz'⟩)
        ((continuous_fst.tendsto ((z, 0) : ℂ × ℝ)).eventually (hplane z hz')))
    refine ⟨ball (z, 0) ε, ⟨isOpen_ball, fun x hx => (hball hx).1.1, ?_⟩, mem_ball_self hε⟩
    intro x hx
    have h0 : (γ (x.1, 0)).2 = 0 := (hball hx).2.1
    have hx2 : |x.2| < ε := by
      have := (mem_ball.1 hx)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at this
      exact this.2
    have hmono : StrictMonoOn (fun t : ℝ => (γ (x.1, t)).2) (Ioo (-ε) ε) := by
      have hmem : ∀ t ∈ Ioo (-ε) ε, ((x.1, t) : ℂ × ℝ) ∈ ball ((z, 0) : ℂ × ℝ) ε := fun t ht => by
        have := (mem_ball.1 hx)
        rw [Prod.dist_eq, max_lt_iff] at this
        rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
        exact ⟨this.1, abs_lt.2 ht⟩
      have hderiv : ∀ t ∈ Ioo (-ε) ε,
          HasDerivAt (fun t : ℝ => (γ (x.1, t)).2) (D (x.1, t) (0, 1)).2 t := fun t ht =>
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
          (((hγ _ (hball (hmem t ht)).1.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t x.1).prodMk (hasDerivAt_id t)))
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      exact (hball (hmem t ht)).1.2
    have hmem0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa [h0] using hmono hmem0 (abs_lt.1 hx2) h
    · simpa [h0] using hmono (abs_lt.1 hx2) hmem0 h
    · rw [show x = (x.1, 0) from Prod.ext rfl h]
      exact h0
  -- the segment from the identity
  set fam : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => (1 - q.1) • q.2 + q.1 • γ q.2
  have hfam : ContDiffOn ℝ ∞ fam (univ ×ˢ W) := fun q hq =>
    (((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd).add (contDiffAt_fst.smul
      ((hγ q.2 (hWV hq.2)).comp q contDiffAt_snd))).contDiffWithinAt
  refine (exists_diffeomorph_germ_ker ((isCompact_sphere 0 r).prod isCompact_singleton) hWo hCW hfam
    (fun s _ y hy => ?_) (fun s hs y hy => ?_) (Eventually.of_forall fun y => by simp [fam])
    (ContinuousLinearMap.snd ℝ ℂ ℝ) fun s hs y hy => ?_).imp fun H hH => ⟨?_, hH.2⟩
  · obtain ⟨z, t⟩ := y
    obtain ⟨hz, rfl : t = 0⟩ := hy
    show (1 - s) • _ + s • γ (z, 0) = _
    rw [(hcirc z (mem_sphere_zero_iff_norm.1 hz)).2, ← add_smul, sub_add_cancel, one_smul]
  · obtain ⟨z, t⟩ := y
    obtain ⟨hz, rfl : t = 0⟩ := hy
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have hf : HasFDerivAt (fun x => fam (s, x))
        ((1 - s) • ContinuousLinearMap.id ℝ (ℂ × ℝ) + s • D (z, 0)) (z, 0) :=
      ((hasFDerivAt_id _).fun_const_smul (1 - s)).fun_add ((hd z hz').fun_const_smul s)
    rw [hf.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    set e := (D (z, 0) (0, 1)).2
    have he : 0 < e := hvert z hz'
    have hsplit : D (z, 0) v = D (z, 0) (v.1, 0) + v.2 • D (z, 0) (0, 1) := by
      rw [← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have hv' : (1 - s) • v + s • D (z, 0) v = 0 := hv
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv'
    have hpos : ∀ a : ℝ, 0 < a → 0 < (1 - s) + s * a := fun a ha => by
      rcases hs.2.lt_or_eq with h | rfl
      · nlinarith [hs.1]
      · linarith
    have hv2 : v.2 = 0 := by
      rw [hsplit] at h2
      simp [hD2 z hz'] at h2
      exact (mul_eq_zero.1 (show v.2 * ((1 - s) + s * e) = 0 by linarith)).resolve_right
        (hpos e he).ne'
    -- split the horizontal part
    have hm : conj z * z = (r ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz']
    set α := (conj z * v.1).re / r ^ 2
    set β := (conj z * v.1).im / r ^ 2
    have hv1 : v.1 = α • z + β • (Complex.I * z) := by
      refine mul_left_cancel₀ (show (conj z : ℂ) ≠ 0 by
        simpa using norm_ne_zero_iff.1 (hz' ▸ hr.ne')) ?_
      rw [mul_add, Complex.real_smul, Complex.real_smul,
        show conj z * ((α : ℂ) * z) = α * (conj z * z) by ring,
        show conj z * ((β : ℂ) * (Complex.I * z)) = β * Complex.I * (conj z * z) by ring, hm]
      have hα : α * r ^ 2 = (conj z * v.1).re := div_mul_cancel₀ _ (by positivity)
      have hβ : β * r ^ 2 = (conj z * v.1).im := div_mul_cancel₀ _ (by positivity)
      refine Complex.ext ?_ ?_ <;> simp [← hα, ← hβ, Complex.mul_re, Complex.mul_im, sq]
    have hvv : v = α • ((z, 0) : ℂ × ℝ) + β • ((Complex.I * z, 0) : ℂ × ℝ) :=
      Prod.ext (by simpa using hv1) (by simpa using hv2)
    have hDv : D (z, 0) v = α • D (z, 0) (z, 0) + β • ((Complex.I * z, 0) : ℂ × ℝ) := by
      rw [hvv, map_add, map_smul, map_smul, hDrot z hz']
    set u := (D (z, 0) (z, 0)).1
    have hk : 0 < (conj z * u).re := hDrad z hz'
    have h3 : (conj z * ((1 - s) • v.1 + s • (D (z, 0) v).1)).re = 0 := by
      rw [show (1 - s) • v.1 + s • (D (z, 0) v).1 = 0 from h1]
      simp
    rw [hDv, hv1] at h3
    simp [Complex.mul_re, Complex.mul_im] at h3 hk
    have hn : z.re * z.re + z.im * z.im = r ^ 2 := by
      rw [← hz', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hα : α = 0 := by
      have h4 : α * ((1 - s) * r ^ 2 + s * (z.re * u.re + z.im * u.im)) = 0 := by
        rw [← hn]
        linear_combination h3
      refine (mul_eq_zero.1 h4).resolve_right ?_
      rcases hs.2.lt_or_eq with h | rfl
      · have : 0 < (1 - s) * r ^ 2 := mul_pos (by linarith) (by positivity)
        nlinarith [hs.1]
      · linarith
    have hv3 : v = β • ((Complex.I * z, 0) : ℂ × ℝ) := by rw [hvv, hα, zero_smul, zero_add]
    rw [hDv, hα, zero_smul, zero_add, hv3, ← add_smul, sub_add_cancel, one_smul] at hv'
    rw [hv3, hv']
  · obtain ⟨U, ⟨-, -, hU⟩, hyU⟩ := mem_sUnion.1 hy
    obtain ⟨hp, hn, hz⟩ := hU y hyU
    show (1 - s) * y.2 + s * (γ y).2 = 0 ↔ y.2 = 0
    refine ⟨fun h => ?_, fun h => by rw [h, hz h]; ring⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hs.1.eq_or_lt with rfl | hs0
      · linarith
      · nlinarith [hn hlt, hs.2]
    · rcases hs.1.eq_or_lt with rfl | hs0
      · linarith
      · nlinarith [hp hgt, hs.2]
  · refine hH.1.mono fun y hy => ?_
    rw [hy]
    simp [fam]

end Canon.Smoothing

end
