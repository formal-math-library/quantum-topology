import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.ArcEnds
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows along segments of pairs

The two heights of a surgery pair are straight in the tube, so near a closed set free of
tangencies a field moves them at prescribed speeds and keeps the torus of radius one half. If a
part of the fibres outside the tube over a segment of pairs is open there, closed and free of
tangencies, its flow carries the fibre over one end of the segment to the one over the other.

## Main results

* `Canon.GordonLuecke.eq_add_smul_of_field`
* `Canon.GordonLuecke.SurgeryPair.exists_map_along_segment`
-/

noncomputable section

open Set Filter Function Metric Topology Bundle
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open Canon.PropertyR (contMDiffOn_invFun_range)
open Canon.PropertyR.SurgerySphere (contMDiff_sphereHeight)

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {F : SphereThree → V}

/-- The derivative of a function composed with a linear map. -/
private theorem mfderiv_clm_comp (Λ : V →L[ℝ] V') {x : SphereThree}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F x) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, V') (fun y => Λ (F y)) x v = Λ (mfderiv (𝓡 3) 𝓘(ℝ, V) F x v) :=
  DFunLike.congr_fun (Λ.hasFDerivAt.hasMFDerivAt.comp x hF.hasMFDerivAt).mfderiv v

/-- A map whose composite has surjective derivative has one. -/
private theorem surjective_mfderiv_of_comp {P : ℝ × ℝ × ℝ → SphereThree} {G : ℝ × ℝ × ℝ → V}
    {L : ℝ × ℝ × ℝ →L[ℝ] V} {q : ℝ × ℝ × ℝ}
    (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P q)
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F (P q)) (hG : HasFDerivAt G L q)
    (heq : F ∘ P =ᶠ[𝓝 q] G) (hL : Surjective L) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F (P q)) := fun v => by
  obtain ⟨u, rfl⟩ := hL v
  exact ⟨_, DFunLike.congr_fun (hasMFDerivAt_unique (hF.hasMFDerivAt.comp q hP.hasMFDerivAt)
    (hG.congr_of_eventuallyEq heq).hasMFDerivAt) u⟩

/-- A function whose derivative along a field is constant changes linearly along its curves. -/
theorem eq_add_smul_of_field {X : (x : SphereThree) → TangentSpace (𝓡 3) x}
    {f : SphereThree → V} {γ : ℝ → SphereThree} {c : V} {τ : ℝ} (hγ : IsMIntegralCurve γ X)
    (hf : ∀ s, |s| ≤ τ → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (γ s) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, V) f (γ s) (X (γ s)) = c) {t : ℝ} (ht : |t| ≤ τ) :
    f (γ t) = f (γ 0) + t • c := by
  have hd : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt (fun s => f (γ s) - s • c) 0 (Icc (-τ) τ) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := hf s (abs_le.2 hs)
    let A : ℝ →L[ℝ] V := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] V from
      mfderiv (𝓡 3) 𝓘(ℝ, V) f (γ s)).comp (mfderiv 𝓘(ℝ) (𝓡 3) γ s)
    have h : HasFDerivAt (fun s => f (γ s)) A s :=
      (h1.hasMFDerivAt.comp s (hγ s).mdifferentiableAt.hasMFDerivAt).hasFDerivAt
    have h3 : HasDerivAt (fun s => f (γ s)) c s := by
      refine h.hasDerivAt.congr_deriv ?_
      show mfderiv (𝓡 3) 𝓘(ℝ, V) f (γ s) (mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ)) = c
      rw [(hγ s).mfderiv]
      exact (congrArg _ (one_smul ℝ (X (γ s)))).trans h2
    simpa using (h3.fun_sub ((hasDerivAt_id' s).smul_const c)).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ :=
    abs_le.1 (by rw [abs_zero]; exact (abs_nonneg t).trans ht)
  have := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s _ => by simp) h0 (abs_le.1 ht)
  simp only [zero_mul, norm_le_zero_iff, zero_smul, sub_zero, sub_eq_zero] at this
  rw [← this, sub_add_cancel]

/-- Away from the poles the height has surjective derivative. -/
private theorem surjective_mfderiv_sphereHeight {x : SphereThree}
    (hx : x.1 3 ∈ Ioo (-1 : ℝ) 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x) :=
  LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x).toLinearMap) fun h =>
    PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero
      (by nlinarith [hx.1, hx.2] : x.1 3 ^ 2 ≠ 1) (ContinuousLinearMap.coe_injective h)

namespace SurgeryPair

variable (S : SurgeryPair) {lo hi lo' hi' : ℝ}

/-- The square of the distance from the core, read in the tube. -/
def radiusSq (x : SphereThree) : ℝ :=
  haveI : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  ‖(invFun S.tube x).2‖ ^ 2

/-- The square of the distance read on a point of the tube. -/
theorem radiusSq_tube (q : Circle × ℂ) : S.radiusSq (S.tube q) = ‖q.2‖ ^ 2 := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  rw [radiusSq, leftInverse_invFun S.seifert.1.isOpenEmbedding.injective]

/-- The square of the distance from the core is smooth on the tube. -/
theorem contMDiffOn_radiusSq :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.radiusSq (range S.tube) := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  exact (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
    (contMDiff_snd.comp_contMDiffOn (contMDiffOn_invFun_range S.seifert.1.isLocalDiffeomorph
      S.seifert.1.isOpenEmbedding.injective))

/-- The height of the image. -/
private def dualHeight (x : SphereThree) : ℝ := (S.map x).1 3

private theorem isOpen_offCore : IsOpen (coreCircle S.tube)ᶜ :=
  (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

private theorem contMDiffOn_dualHeight :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.dualHeight (coreCircle S.tube)ᶜ :=
  contMDiff_sphereHeight.comp_contMDiffOn S.contMDiffOn_map

private theorem mdifferentiableAt_heights {x : SphereThree} (hx : x ∉ coreCircle S.tube) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x :=
  (S.contMDiffOn_heights.contMDiffAt (S.isOpen_offCore.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The tube in polar coordinates. -/
private def polar (q : ℝ × ℝ × ℝ) : SphereThree :=
  S.tube (Circle.exp q.1, (q.2.2 : ℂ) * (Circle.exp q.2.1 : ℂ))

private theorem contMDiff_polar : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ S.polar := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ) * (Circle.exp q.2.1 : ℂ) := by
    simp only [Circle.coe_exp]
    have hc : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    exact (hc.comp (contDiff_snd.comp contDiff_snd)).mul
      (((hc.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_const).cexp)
  exact S.seifert.1.isLocalDiffeomorph.contMDiff.comp
    ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk hw.contMDiff)

private theorem radiusSq_polar (q : ℝ × ℝ × ℝ) : S.radiusSq (S.polar q) = q.2.2 ^ 2 := by
  rw [polar, radiusSq_tube, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem map_polar {q : ℝ × ℝ × ℝ} (hq : 0 < q.2.2) : S.map (S.polar q) =
    S.dualTube (Circle.exp (q.1 - S.framing * q.2.1), (q.2.2 : ℂ) * (Circle.exp q.2.1 : ℂ)) := by
  rw [polar, S.map_tube _ _ (mul_ne_zero (mod_cast hq.ne') (Circle.coe_ne_zero _)),
    Complex.arg_real_mul _ hq, Circle.exp_arg, ← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 2
  push_cast
  ring_nf

private theorem polar_notMem {q : ℝ × ℝ × ℝ} (hq : 0 < q.2.2) :
    S.polar q ∉ coreCircle S.tube := by
  rintro ⟨z, hz⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Circle.coe_ne_zero _)
    (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hz)).symm

variable {S}

private theorem exists_polar_eq {x : SphereThree} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hx : x ∈ S.tube '' (univ ×ˢ (norm ⁻¹' Icc a b))) :
    ∃ q : ℝ × ℝ × ℝ, S.polar q = x ∧ 0 < q.2.2 ∧ q.2.2 < 1 := by
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  refine ⟨(s, Complex.arg w, ‖w‖), ?_, ha.trans_le hw.1, hw.2.trans_lt hb⟩
  rw [polar, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- Straight in the tube, the height is that of the core near a point of the window. -/
private theorem eventually_height_polar (hk : IsLevelInterval S.tube lo hi) {q : ℝ × ℝ × ℝ}
    (hq : q.2.2 ∈ Ioo 0 1) (hg : (S.polar q).1 3 ∈ Ioo lo hi) :
    ∀ᶠ q' in 𝓝 q, (S.polar q').1 3 = (S.tube (Circle.exp q'.1, 0)).1 3 := by
  have hc : Continuous fun q => (S.polar q).1 3 :=
    contMDiff_sphereHeight.continuous.comp S.contMDiff_polar.continuous
  filter_upwards [hc.continuousAt.eventually_mem (Ioo_mem_nhds hg.1 hg.2),
    ((continuous_snd.comp continuous_snd).continuousAt (x := q)).eventually_mem
      (Ioo_mem_nhds hq.1 hq.2)] with q' h hr
  refine hk.straight _ _ ?_ (Or.inl (Ioo_subset_Icc_self h))
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ q'.2.2 from hr.1.le)]
  exact le_of_lt hr.2

/-- Straight in the dual tube, the height of the image is that of the dual core. -/
private theorem eventually_dualHeight_polar (hd : IsLevelInterval S.dualTube lo' hi')
    {q : ℝ × ℝ × ℝ} (hq : q.2.2 ∈ Ioo 0 1) (hg : S.dualHeight (S.polar q) ∈ Ioo lo' hi') :
    ∀ᶠ q' in 𝓝 q, S.dualHeight (S.polar q') =
      (S.dualTube (Circle.exp (q'.1 - S.framing * q'.2.1), 0)).1 3 := by
  have hc : ContinuousAt (fun q => S.dualHeight (S.polar q)) q :=
    (S.contMDiffOn_dualHeight.continuousOn.continuousAt
      (S.isOpen_offCore.mem_nhds (S.polar_notMem hq.1))).comp
      S.contMDiff_polar.continuous.continuousAt
  filter_upwards [hc.eventually_mem (Ioo_mem_nhds hg.1 hg.2),
    ((continuous_snd.comp continuous_snd).continuousAt (x := q)).eventually_mem
      (Ioo_mem_nhds hq.1 hq.2)] with q' h hr
  simp only [dualHeight, S.map_polar hr.1] at h ⊢
  refine hd.straight _ _ ?_ (Or.inl (Ioo_subset_Icc_self h))
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ q'.2.2 from hr.1.le)]
  exact le_of_lt hr.2

/-- The height of the core has non-zero derivative over an interval. -/
private theorem exists_hasDerivAt_core {f : Circle × ℂ → SphereThree}
    (hf : IsLevelInterval f lo hi) {s : ℝ} (hs : (f (Circle.exp s, 0)).1 3 ∈ Icc lo hi) :
    ∃ d ≠ 0, HasDerivAt (fun t => (f (Circle.exp t, 0)).1 3) d s := by
  have hd := hf.crossing _ hs
  have h := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  rw [← sub_self s] at h
  refine ⟨_, hd, ?_⟩
  simpa [← Circle.exp_add] using h.comp_sub_const s s

private theorem hasFDerivAt_core_radius {H : ℝ → ℝ} {d : ℝ} {q : ℝ × ℝ × ℝ}
    (hH : HasDerivAt H d q.1) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => (H q.1, q.2.2 ^ 2))
      ((d • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((2 * q.2.2) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
  refine (hH.comp_hasFDerivAt q hasFDerivAt_fst).prodMk ?_
  have := (hasFDerivAt_snd.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).pow 2
  simpa using this

/-- At a point of the torus shell over the window the height and the radius are independent. -/
private theorem surjective_mfderiv_height_radius (hk : IsLevelInterval S.tube lo hi)
    {x : SphereThree} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hx : x ∈ S.tube '' (univ ×ˢ (norm ⁻¹' Icc a b))) (hg : x.1 3 ∈ Ioo lo hi) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (y.1 3, S.radiusSq y)) x) := by
  obtain ⟨q, rfl, hq⟩ := exists_polar_eq ha hb hx
  have hev := eventually_height_polar hk hq hg
  obtain ⟨d, hd, hH⟩ := exists_hasDerivAt_core hk (hev.self_of_nhds ▸ Ioo_subset_Icc_self hg)
  refine surjective_mfderiv_of_comp (S.contMDiff_polar.mdifferentiableAt (by simp))
    ((contMDiff_sphereHeight.mdifferentiableAt (by simp)).prodMk_space
      ((S.contMDiffOn_radiusSq.contMDiffAt
        (S.seifert.1.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))).mdifferentiableAt
          (by simp)))
    (hasFDerivAt_core_radius hH)
    (hev.mono fun q' h => Prod.ext h (S.radiusSq_polar q')) fun v => ?_
  refine ⟨(v.1 / d, 0, v.2 / (2 * q.2.2)), ?_⟩
  have := hq.1
  ext <;> simp <;> field_simp

/-- At a point of the torus shell over the window the two heights and the radius are
independent. -/
private theorem surjective_mfderiv_heights_radius (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {x : SphereThree} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hx : x ∈ S.tube '' (univ ×ˢ (norm ⁻¹' Icc a b))) (hg : x.1 3 ∈ Ioo lo hi)
    (hg' : S.dualHeight x ∈ Ioo lo' hi') :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (S.heights y, S.radiusSq y)) x) := by
  obtain ⟨q, rfl, hq⟩ := exists_polar_eq ha hb hx
  have hev := eventually_height_polar hk hq hg
  have hev' := eventually_dualHeight_polar hd hq hg'
  obtain ⟨d, hd0, hH⟩ := exists_hasDerivAt_core hk (hev.self_of_nhds ▸ Ioo_subset_Icc_self hg)
  have hcore' : (S.dualTube (Circle.exp (q.1 - S.framing * q.2.1), 0)).1 3 ∈ Icc lo' hi' := by
    rw [← hev'.self_of_nhds]; exact Ioo_subset_Icc_self hg'
  obtain ⟨d', hd0', hH'⟩ := exists_hasDerivAt_core hd hcore'
  have hin : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1 - (S.framing : ℝ) * q.2.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) - (S.framing : ℝ) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    hasFDerivAt_fst.sub ((hasFDerivAt_fst.comp q hasFDerivAt_snd).const_mul _)
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 ^ 2) ((2 * q.2.2) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := by
    have := (hasFDerivAt_snd.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).pow 2
    simpa using this
  have hG := ((hH.comp_hasFDerivAt q hasFDerivAt_fst).prodMk
    (hH'.comp_hasFDerivAt q hin)).prodMk hr
  refine surjective_mfderiv_of_comp (S.contMDiff_polar.mdifferentiableAt (by simp))
    ((S.mdifferentiableAt_heights (S.polar_notMem hq.1)).prodMk_space
      ((S.contMDiffOn_radiusSq.contMDiffAt
        (S.seifert.1.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))).mdifferentiableAt
          (by simp)))
    hG
    ((hev.and hev').mono fun q' h => Prod.ext (Prod.ext h.1 h.2) (S.radiusSq_polar q')) fun v => ?_
  refine ⟨(v.1.1 / d, (v.1.1 / d - v.1.2 / d') / S.framing, v.2 / (2 * q.2.2)), ?_⟩
  have := hq.1
  have hn : (S.framing : ℝ) ≠ 0 := Int.cast_ne_zero.2 S.framing_ne_zero
  ext <;> simp <;> (field_simp; try ring)

/-- Off the core the points which are no tangencies form an open set. -/
theorem isOpen_compl_tangencies : IsOpen {x | x ∉ coreCircle S.tube ∧ x ∉ S.tangencies} :=
  isOpen_iff_mem_nhds.2 fun x ⟨hxc, hx⟩ => by
    have hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights x) :=
      not_not.1 fun h => hx ⟨hxc, h⟩
    obtain ⟨U₁, Y₁, hU₁, hxU₁, hU₁W, -, h₁⟩ := exists_local_field_mfderiv_eq S.isOpen_offCore
      S.contMDiffOn_heights hxc hsur ((1 : ℝ), (0 : ℝ))
    obtain ⟨U₂, Y₂, hU₂, hxU₂, -, -, h₂⟩ := exists_local_field_mfderiv_eq S.isOpen_offCore
      S.contMDiffOn_heights hxc hsur ((0 : ℝ), (1 : ℝ))
    filter_upwards [hU₁.mem_nhds hxU₁, hU₂.mem_nhds hxU₂] with y hy₁ hy₂
    refine ⟨hU₁W hy₁, fun h => h.2 fun w => ⟨w.1 • Y₁ y + w.2 • Y₂ y, ?_⟩⟩
    rw [map_add, map_smul, map_smul, h₁ y hy₁, h₂ y hy₂]
    show (w.1 * 1 + w.2 * 0, w.1 * 0 + w.2 * 1) = w
    simp only [mul_one, mul_zero, add_zero, zero_add]
    exact Prod.ext rfl rfl

/-- Near a closed set free of tangencies the heights move at given speeds along a field which
keeps the torus shell. -/
private theorem exists_straight_field (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {α β : ℝ} (hαβ : Icc α β ⊆ Ioo lo hi)
    {K₂ : Set SphereThree} (hK₂ : IsClosed K₂)
    (hoff : ∀ x ∈ K₂, x ∉ coreCircle S.tube ∧ x ∉ S.tangencies)
    (hin : ∀ x ∈ K₂, x.1 3 ∈ Icc α β ∧ S.dualHeight x ∈ Ioo lo' hi') (v : ℝ × ℝ) :
    ∃ X : (x : SphereThree) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
      (∀ x : SphereThree, x.1 3 ∈ Icc α β →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x (X x) = v.1) ∧
      (∀ x ∈ K₂, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.dualHeight x (X x) = v.2) ∧
      ∀ x ∈ S.tube '' (univ ×ˢ (norm ⁻¹' Icc (1 / 3) (2 / 3))),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.radiusSq x (X x) = (0 : ℝ) := by
  classical
  set K₁ := {x : SphereThree | x.1 3 ∈ Icc α β}
  set K₃ := S.tube '' (univ ×ˢ (norm ⁻¹' Icc (1 / 3 : ℝ) (2 / 3)))
  have hK₁ : IsClosed K₁ := isClosed_Icc.preimage contMDiff_sphereHeight.continuous
  have hK₃ : IsClosed K₃ :=
    ((isCompact_univ.prod ((isCompact_closedBall (0 : ℂ) (2 / 3)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun w hw => mem_closedBall_zero_iff.2 hw.2)).image
        S.seifert.1.isOpenEmbedding.continuous).isClosed
  have h21 : ∀ {x}, x ∈ K₂ → x ∈ K₁ := fun hx => (hin _ hx).1
  have hwin₁ : ∀ {x : SphereThree}, x ∈ K₁ → x.1 3 ∈ Ioo lo hi := fun hx => hαβ hx
  let t : (x : SphereThree) → Set (TangentSpace (𝓡 3) x) := fun x => {Y |
    (x ∈ K₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x Y = v.1) ∧
    (x ∈ K₂ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.dualHeight x Y = v.2) ∧
    (x ∈ K₃ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.radiusSq x Y = (0 : ℝ))}
  have ht : ∀ x, Convex ℝ (t x) := fun x => by
    have key : ∀ (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c : ℝ) (Y Z : EuclideanSpace ℝ (Fin 3))
        (a b : ℝ), a + b = 1 → Λ Y = c → Λ Z = c → Λ (a • Y + b • Z) = c :=
      fun Λ c Y Z a b hab hY hZ => by
        rw [map_add, map_smul, map_smul, hY, hZ, ← add_smul, hab, one_smul]
    exact fun Y hY Z hZ a b _ _ hab => ⟨fun h => key _ _ Y Z a b hab (hY.1 h) (hZ.1 h),
      fun h => key _ _ Y Z a b hab (hY.2.1 h) (hZ.2.1 h),
      fun h => key _ _ Y Z a b hab (hY.2.2 h) (hZ.2.2 h)⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (TangentSpace (𝓡 3) : SphereThree → Type _) t ht fun x => by
    have hrange : K₃ ⊆ range S.tube := image_subset_range _ _
    by_cases h₁ : x ∈ K₁
    swap
    · refine ⟨K₁ᶜ, hK₁.isOpen_compl.mem_nhds h₁, fun _ => 0,
        (Bundle.contMDiff_zeroSection (n := ∞) (IB := 𝓡 3) (F := EuclideanSpace ℝ (Fin 3)) ℝ
          (TangentSpace (𝓡 3) : SphereThree → Type _)).contMDiffOn,
        fun y hy => ⟨fun h => absurd h hy, fun h => absurd (h21 h) hy, fun _ => map_zero _⟩⟩
    by_cases h₃ : x ∈ K₃
    · by_cases h₂ : x ∈ K₂
      · obtain ⟨U, Y, hU, hxU, hUW, hY, hYv⟩ := exists_local_field_mfderiv_eq
          (G := fun y => (S.heights y, S.radiusSq y))
          (S.isOpen_offCore.inter S.seifert.1.isOpenEmbedding.isOpen_range)
          ((S.contMDiffOn_heights.mono inter_subset_left).prodMk_space
            (S.contMDiffOn_radiusSq.mono inter_subset_right))
          ⟨(hoff _ h₂).1, hrange h₃⟩
          (surjective_mfderiv_heights_radius hk hd (by norm_num) (by norm_num) h₃ (hwin₁ h₁)
            (hin _ h₂).2) (v, (0 : ℝ))
        refine ⟨U, hU.mem_nhds hxU, Y, hY, fun y hy => ?_⟩
        have hdF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
            (fun y => (S.heights y, S.radiusSq y)) y :=
          (S.mdifferentiableAt_heights (hUW hy).1).prodMk_space
            ((S.contMDiffOn_radiusSq.contMDiffAt (S.seifert.1.isOpenEmbedding.isOpen_range.mem_nhds
              (hUW hy).2)).mdifferentiableAt (by simp))
        exact ⟨fun _ => (mfderiv_clm_comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) hdF (Y y)).trans (by rw [hYv y hy]; rfl),
          fun _ => (mfderiv_clm_comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) hdF (Y y)).trans (by rw [hYv y hy]; rfl),
          fun _ => (mfderiv_clm_comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) hdF (Y y)).trans
            (by rw [hYv y hy]; rfl)⟩
      · obtain ⟨U, Y, hU, hxU, hUW, hY, hYv⟩ := exists_local_field_mfderiv_eq
          (G := fun y : SphereThree => (y.1 3, S.radiusSq y))
          S.seifert.1.isOpenEmbedding.isOpen_range
          (contMDiff_sphereHeight.contMDiffOn.prodMk_space S.contMDiffOn_radiusSq) (hrange h₃)
          (surjective_mfderiv_height_radius hk (by norm_num) (by norm_num) h₃ (hwin₁ h₁))
          (v.1, (0 : ℝ))
        refine ⟨U ∩ K₂ᶜ, inter_mem (hU.mem_nhds hxU) (hK₂.isOpen_compl.mem_nhds h₂), Y,
          hY.mono inter_subset_left, fun y hy => ?_⟩
        have hdF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
            (fun y : SphereThree => (y.1 3, S.radiusSq y)) y :=
          (contMDiff_sphereHeight.mdifferentiableAt (by simp)).prodMk_space
            ((S.contMDiffOn_radiusSq.contMDiffAt (S.seifert.1.isOpenEmbedding.isOpen_range.mem_nhds
              (hUW hy.1))).mdifferentiableAt (by simp))
        exact ⟨fun _ => (mfderiv_clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) hdF (Y y)).trans
            (by rw [hYv y hy.1]; rfl), fun h => absurd h hy.2,
          fun _ => (mfderiv_clm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) hdF (Y y)).trans
            (by rw [hYv y hy.1]; rfl)⟩
    · by_cases h₂ : x ∈ K₂
      · obtain ⟨U, Y, hU, hxU, hUW, hY, hYv⟩ := exists_local_field_mfderiv_eq S.isOpen_offCore
          S.contMDiffOn_heights (hoff _ h₂).1 (not_not.1 fun h => (hoff _ h₂).2 ⟨(hoff _ h₂).1, h⟩) v
        refine ⟨U ∩ K₃ᶜ, inter_mem (hU.mem_nhds hxU) (hK₃.isOpen_compl.mem_nhds h₃), Y,
          hY.mono inter_subset_left, fun y hy => ?_⟩
        have hdF := S.mdifferentiableAt_heights (hUW hy.1)
        exact ⟨fun _ => (mfderiv_clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) hdF (Y y)).trans
            (by rw [hYv y hy.1]; rfl),
          fun _ => (mfderiv_clm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) hdF (Y y)).trans
            (by rw [hYv y hy.1]; rfl), fun h => absurd h hy.2⟩
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          (contMDiff_sphereHeight.contMDiffOn) (mem_univ x)
          (surjective_mfderiv_sphereHeight (hk.subset (Ioo_subset_Icc_self (hwin₁ h₁)))) v.1
        exact ⟨U ∩ (K₂ᶜ ∩ K₃ᶜ), inter_mem (hU.mem_nhds hxU) (inter_mem
          (hK₂.isOpen_compl.mem_nhds h₂) (hK₃.isOpen_compl.mem_nhds h₃)), Y,
          hY.mono inter_subset_left, fun y hy =>
            ⟨fun _ => hYv y hy.1, fun h => absurd h hy.2.1, fun h => absurd h hy.2.2⟩⟩
  exact ⟨fun x => X x, X.contMDiff, fun x hx => (hX x).1 hx,
    fun x hx => (hX x).2.1 hx, fun x hx => (hX x).2.2 hx⟩

/-- While a flow stays in an open set where a function has constant derivative along it, the
function rises at constant speed. -/
private theorem eventually_eq_add_mul {X : (x : SphereThree) → TangentSpace (𝓡 3) x}
    {Φ : ℝ → SphereThree → SphereThree} (hΦc : Continuous fun p : ℝ × SphereThree => Φ p.1 p.2)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) X) {A : Set SphereThree} (hA : IsOpen A)
    {f : SphereThree → ℝ} {c : ℝ} (hf : ∀ y ∈ A, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = c) {x : SphereThree} {t : ℝ} (ht : Φ t x ∈ A) :
    ∀ᶠ s in 𝓝 t, Φ s x ∈ A ∧ f (Φ s x) = f (Φ t x) + (s - t) * c := by
  have hc : Continuous fun s => Φ s x := hΦc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨τ, hτ, hτA⟩ := nhds_basis_closedBall.mem_iff.1
    (hc.continuousAt.preimage_mem_nhds (hA.mem_nhds ht))
  filter_upwards [closedBall_mem_nhds t hτ] with s hs
  refine ⟨hτA hs, ?_⟩
  have h := eq_add_smul_of_field (f := f) (τ := τ) (hint (Φ t x)) (fun r hr => by
    rw [← hadd]
    exact hf _ (hτA (by simpa [Real.dist_eq] using hr))) (t := s - t)
    (by simpa [Real.dist_eq] using hs)
  simpa [← hadd, smul_eq_mul] using h

/-- A flow along a field tangent to the torus shell keeps the closed tube of radius one half and
the outside of the open one. -/
private theorem flow_keeps {X : (x : SphereThree) → TangentSpace (𝓡 3) x}
    {Φ : ℝ → SphereThree → SphereThree} (hΦc : Continuous fun p : ℝ × SphereThree => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) X)
    (hX : ∀ x ∈ S.tube '' (univ ×ˢ (norm ⁻¹' Icc (1 / 3) (2 / 3))),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.radiusSq x (X x) = (0 : ℝ)) (t : ℝ) (x : SphereThree) :
    (Φ t x ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 2)) ↔
      x ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 2))) ∧
    (Φ t x ∈ S.outside ↔ x ∈ S.outside) := by
  have hf := S.seifert.1.isOpenEmbedding
  set T := S.tube '' (univ ×ˢ sphere (0 : ℂ) (1 / 2))
  set C := S.tube '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))
  set A := S.tube '' (univ ×ˢ (norm ⁻¹' Ioo (1 / 3 : ℝ) (2 / 3)))
  set O := S.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 2))
  have hT : IsClosed T :=
    ((isCompact_univ.prod (isCompact_sphere _ _)).image hf.continuous).isClosed
  have hC : IsClosed C :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hA : IsOpen A := hf.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo.preimage continuous_norm))
  have hO : IsOpen O := hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hcont : ∀ y, Continuous fun s => Φ s y :=
    fun y => hΦc.comp (continuous_id.prodMk continuous_const)
  -- the times at which a point is on the torus are open and closed
  have hopen : ∀ y, IsOpen {s | Φ s y ∈ T} := fun y => isOpen_iff_mem_nhds.2 fun s hs => by
    have hsA : Φ s y ∈ A := image_mono (prod_mono subset_rfl fun w hw => by
      rw [mem_sphere_zero_iff_norm] at hw; simp [hw]; norm_num) hs
    filter_upwards [eventually_eq_add_mul hΦc hadd hint hA (f := S.radiusSq) (c := 0)
      (fun z hz => ⟨(S.contMDiffOn_radiusSq.contMDiffAt (hf.isOpen_range.mem_nhds
          (image_subset_range _ _ hz))).mdifferentiableAt (by simp),
        hX z (image_mono (prod_mono subset_rfl (preimage_mono Ioo_subset_Icc_self)) hz)⟩) hsA]
      with r hr
    obtain ⟨⟨q, -, hq⟩, h⟩ := hr
    obtain ⟨q₀, ⟨-, hq₀⟩, e₀⟩ := hs
    rw [← hq, ← e₀, radiusSq_tube, radiusSq_tube, mem_sphere_zero_iff_norm.1 hq₀, mul_zero,
      add_zero] at h
    exact ⟨q, ⟨trivial, mem_sphere_zero_iff_norm.2
      ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h)⟩, hq⟩
  have hkeep : ∀ s y, y ∈ T → Φ s y ∈ T := fun s y hy =>
    (IsClopen.eq_univ ⟨hT.preimage (hcont y), hopen y⟩ ⟨0, by simpa [h0] using hy⟩).symm.subset
      (mem_univ s)
  have hTC : ∀ {y}, y ∈ T → y ∈ C ∧ y ∈ S.outside := by
    rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨mem_image_of_mem _ ⟨trivial, sphere_subset_closedBall hw⟩,
      tube_mem_outside_iff.2 (mem_sphere_zero_iff_norm.1 hw).ge⟩
  by_cases hx : x ∈ T
  · exact ⟨iff_of_true (hTC (hkeep t x hx)).1 (hTC hx).1,
      iff_of_true (hTC (hkeep t x hx)).2 (hTC hx).2⟩
  -- off the torus a point stays on its side
  have hoffT : ∀ s, Φ s x ∉ T := fun s h =>
    hx (by simpa [← hadd, h0] using hkeep (-s) _ h)
  have hsub : range (fun s => Φ s x) ⊆ O ∪ Cᶜ := by
    rintro _ ⟨s, rfl⟩
    by_cases h : Φ s x ∈ C
    · obtain ⟨q, ⟨-, hq⟩, he⟩ := h
      exact Or.inl ⟨q, ⟨trivial, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq).lt_of_ne
        fun e => hoffT s ⟨q, ⟨trivial, mem_sphere_zero_iff_norm.2 e⟩, he⟩)⟩, he⟩
    · exact Or.inr h
  have hOC : O ⊆ C := image_mono (prod_mono subset_rfl ball_subset_closedBall)
  have hxr : x ∈ range (fun s => Φ s x) := ⟨0, h0 x⟩
  have htr : Φ t x ∈ range (fun s => Φ s x) := ⟨t, rfl⟩
  rcases (isPreconnected_range (hcont x)).subset_or_subset hO hC.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (hOC hy)) hsub with h | h
  · exact ⟨iff_of_true (hOC (h htr)) (hOC (h hxr)),
      iff_of_false (fun h' => h' (h htr)) (fun h' => h' (h hxr))⟩
  · exact ⟨iff_of_false (h htr) (h hxr),
      iff_of_true (fun h' => h htr (hOC h')) (fun h' => h hxr (hOC h'))⟩

/-- Over a segment of pairs a map carries the level of its start onto that of its end, keeps the
tube of radius one half and moves a part of the fibres free of tangencies, open among them, along
their components. -/
theorem exists_map_along_segment (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {q q' : ℝ × ℝ}
    (hseg : segment ℝ q q' ⊆ Ioo lo hi ×ˢ Ioo lo' hi') {K : Set SphereThree} (hK : IsClosed K)
    (hKF : K ⊆ S.outside ∩ S.heights ⁻¹' segment ℝ q q') (hKt : Disjoint K S.tangencies)
    (hKo : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, z ∈ S.outside ∩ S.heights ⁻¹' segment ℝ q q' → z ∈ K) :
    ∃ φ : SphereThree → SphereThree, Continuous φ ∧ Injective φ ∧
      (∀ x, φ x ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 2)) ↔
        x ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 2))) ∧
      (∀ x : SphereThree, x.1 3 = q.1 → (φ x).1 3 = q'.1) ∧
      ∀ x ∈ K, S.heights x = q → S.heights (φ x) = q' ∧
        φ x ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' segment ℝ q q') x := by
  classical
  set F := S.outside ∩ S.heights ⁻¹' segment ℝ q q' with hF
  set v := q' - q with hv
  obtain ⟨hq1, -⟩ := hseg (left_mem_segment ℝ q q')
  obtain ⟨hq1', -⟩ := hseg (right_mem_segment ℝ q q')
  obtain ⟨α, hα, hαq⟩ := exists_between (lt_min hq1.1 hq1'.1)
  obtain ⟨β, hβq, hβ⟩ := exists_between (max_lt hq1.2 hq1'.2)
  rw [lt_min_iff] at hαq
  rw [max_lt_iff] at hβq
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, q + t • v ∈ segment ℝ q q' := fun t ht => by
    rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hbetween : ∀ p ∈ segment ℝ q q', p.1 ∈ Ioo α β := fun p hp =>
    (convex_Ioo α β).segment_subset ⟨hαq.1, hβq.1⟩ ⟨hαq.2, hβq.2⟩
      (image_segment ℝ (LinearMap.fst ℝ ℝ ℝ).toAffineMap q q' ▸ mem_image_of_mem _ hp)
  set N := {x | x ∉ coreCircle S.tube ∧ x ∉ S.tangencies} ∩
    S.heights ⁻¹' (Ioo α β ×ˢ Ioo lo' hi')
  have hN : IsOpen N := (S.contMDiffOn_heights.continuousOn.mono fun x hx => hx.1)
    |>.isOpen_inter_preimage isOpen_compl_tangencies (isOpen_Ioo.prod isOpen_Ioo)
  obtain ⟨K₂, hK₂c, hKK₂, hK₂N⟩ := exists_compact_between hK.isCompact hN fun x hx =>
    ⟨⟨S.notMem_core_of_mem_outside (hKF hx).1, disjoint_left.1 hKt hx⟩,
      hbetween _ (hKF hx).2, (hseg (hKF hx).2).2⟩
  obtain ⟨X, hX, hX₁, hX₂, hX₃⟩ := exists_straight_field hk hd
    (fun a ha => ⟨hα.trans_le ha.1, ha.2.trans_lt hβ⟩) hK₂c.isClosed
    (fun x hx => (hK₂N hx).1) (fun x hx => ⟨Ioo_subset_Icc_self (hK₂N hx).2.1, (hK₂N hx).2.2⟩) v
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hint⟩ := exists_flow hX
  have hΦc : Continuous fun p : ℝ × SphereThree => Φ p.1 p.2 := hΦ.continuous
  have hcont : ∀ y, Continuous fun s => Φ s y :=
    fun y => hΦc.comp (continuous_id.prodMk continuous_const)
  have hkeep := flow_keeps hΦc hΦ0 hΦadd hint hX₃
  have hg : Continuous fun y : SphereThree => y.1 3 := contMDiff_sphereHeight.continuous
  -- the height moves at its speed over the whole level
  have hh : ∀ x : SphereThree, x.1 3 = q.1 → ∀ t ∈ Icc (0 : ℝ) 1,
      (Φ t x).1 3 = q.1 + t * v.1 := fun x hx => by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (s := {t | (Φ t x).1 3 = q.1 + t * v.1})
      ((isClosed_eq (hg.comp (hcont x)) (by fun_prop)).inter isClosed_Icc)
      (by simpa [hΦ0] using hx) ?_
    rintro t ⟨ht, htI⟩
    have hmem : (Φ t x).1 3 ∈ Ioo α β := by
      rw [show (Φ t x).1 3 = q.1 + t * v.1 from ht]
      simpa using hbetween _ (hline t (Ico_subset_Icc_self htI))
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [eventually_eq_add_mul hΦc hΦadd hint (isOpen_Ioo.preimage hg)
      (fun y hy => ⟨contMDiff_sphereHeight.mdifferentiableAt (by simp),
        hX₁ y (Ioo_subset_Icc_self hy)⟩) hmem] with s hs
    show (Φ s x).1 3 = q.1 + s * v.1
    rw [hs.2, show (Φ t x).1 3 = q.1 + t * v.1 from ht]
    ring
  -- the part follows the segment
  have hpart : ∀ x ∈ K, S.heights x = q → ∀ t ∈ Icc (0 : ℝ) 1,
      Φ t x ∈ K ∧ S.heights (Φ t x) = q + t • v := fun x hx hxq => by
    have hcl : IsClosed {p : ℝ × SphereThree | p.2 ∈ K ∧ S.heights p.2 = q + p.1 • v} := by
      have hc : ContinuousOn (fun p : ℝ × SphereThree => S.heights p.2 - p.1 • v) (univ ×ˢ K) :=
        (S.contMDiffOn_heights.continuousOn.comp continuousOn_snd fun p hp =>
          S.notMem_core_of_mem_outside (hKF hp.2).1).sub (by fun_prop)
      convert hc.preimage_isClosed_of_isClosed (isClosed_univ.prod hK) (isClosed_singleton (x := q))
        using 1
      ext p
      simp [sub_eq_iff_eq_add]
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (s := {t | Φ t x ∈ K ∧ S.heights (Φ t x) = q + t • v})
      ((hcl.preimage (continuous_id.prodMk (hcont x))).inter isClosed_Icc)
      (by simpa [hΦ0] using And.intro hx hxq) ?_
    rintro t ⟨⟨htK, ht⟩, htI⟩
    have hd₁ := eventually_eq_add_mul hΦc hΦadd hint isOpen_interior (f := fun y => y.1 3)
      (fun y hy => ⟨contMDiff_sphereHeight.mdifferentiableAt (by simp),
        hX₁ y (Ioo_subset_Icc_self (hK₂N (interior_subset hy)).2.1)⟩) (hKK₂ htK)
    have hd₂ := eventually_eq_add_mul hΦc hΦadd hint isOpen_interior (f := S.dualHeight)
      (fun y hy => ⟨(S.contMDiffOn_dualHeight.contMDiffAt (S.isOpen_offCore.mem_nhds
          (hK₂N (interior_subset hy)).1.1)).mdifferentiableAt (by simp),
        hX₂ y (interior_subset hy)⟩) (hKK₂ htK)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hd₁, mem_nhdsWithin_of_mem_nhds hd₂,
      mem_nhdsWithin_of_mem_nhds ((hcont x).continuousAt.preimage_mem_nhds (hKo _ htK)),
      Ioc_mem_nhdsGT htI.2] with s hs₁ hs₂ hsK hs
    have e : S.heights (Φ s x) = q + s • v := by
      have e₁ : (Φ t x).1 3 = q.1 + t * v.1 := congrArg Prod.fst ht
      have e₂ : S.dualHeight (Φ t x) = q.2 + t * v.2 := congrArg Prod.snd ht
      refine Prod.ext ?_ ?_
      · show (Φ s x).1 3 = q.1 + s * v.1
        rw [hs₁.2, e₁]; ring
      · show S.dualHeight (Φ s x) = q.2 + s * v.2
        rw [hs₂.2, e₂]; ring
    have hmem : q + s • v ∈ segment ℝ q q' := hline s ⟨htI.1.trans hs.1.le, hs.2⟩
    exact ⟨hsK ⟨(hkeep s x).2.2 (hKF hx).1, by rwa [mem_preimage, e]⟩, e⟩
  refine ⟨Φ 1, hΦc.comp (continuous_const.prodMk continuous_id),
    LeftInverse.injective (g := Φ (-1)) fun x => by rw [← hΦadd, neg_add_cancel, hΦ0],
    fun x => (hkeep 1 x).1, fun x hx => ?_, fun x hx hxq => ⟨?_, ?_⟩⟩
  · rw [hh x hx 1 (by simp)]; simp [hv]
  · rw [(hpart x hx hxq 1 (by simp)).2]; simp [hv]
  · refine (isPreconnected_Icc.image _ (hcont x).continuousOn).subset_connectedComponentIn
      ⟨0, by simp, hΦ0 x⟩ ?_ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hKF (hpart x hx hxq t ht).1

end SurgeryPair

end Canon.GordonLuecke

end
