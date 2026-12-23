import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.DiscArcs
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A profile and a phase for a disc and arcs

A disc and arcs outside it in a closed surface are given by two functions: a profile, a convex
quadratic near the disc, not positive exactly on it, and a circle-valued phase outside the open
disc that is one exactly on the arcs, across which its imaginary part is regular, transversally to
the profile at their ends.

## Main results

* `Canon.DiscArcs.exists_profile`
* `Canon.DiscArcs.exists_phase`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

namespace DiscArcs

/-- The arc of a disc with arcs. -/
def arc (c : DiscArcs X) (q : Fin c.numArcs) : Set X :=
  (c.segment q).point '' Icc (c.endTime q false) (c.endTime q true)

/-- The profile: a smooth function, small, a convex quadratic near the disc and not positive
exactly on it. -/
theorem exists_profile (c : DiscArcs X) :
    ∃ a : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a ∧ (∀ x, |a x| < 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 2 * c.radius →
        a (c.plane w) = (‖w‖ ^ 2 - c.radius ^ 2) / (10 * c.radius ^ 2)) ∧
      (∀ x, a x ≤ 0 ↔ x ∈ c.plane '' closedBall 0 c.radius) ∧
      (∀ x, a x = 0 ↔ x ∈ c.plane '' sphere 0 c.radius) ∧
      ∀ x, a x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a x ≠ 0 := by
  classical
  set D := c.plane
  set r := c.radius
  have hr := c.radius_pos
  have hDi := c.injective_plane
  have hDc : Continuous D := c.isLocalDiffeomorph.contMDiff.continuous
  let χ : ContDiffBump (0 : ℂ) := ⟨2 * r, 3 * r, by linarith, by linarith⟩
  let φ : ℂ → ℝ := fun w => χ w * ((‖w‖ ^ 2 - r ^ 2) / (10 * r ^ 2) - 1 / 2) + 1 / 2
  let a : X → ℝ := fun x => if x ∈ range D then φ (invFun D x) else 1 / 2
  have hval : ∀ w, a (D w) = φ w := fun w => by
    rw [show a (D w) = φ (invFun D (D w)) from if_pos (mem_range_self w),
      leftInverse_invFun hDi w]
  have hout : ∀ x ∉ D '' closedBall 0 (3 * r), a x = 1 / 2 := fun x hx => by
    by_cases h : x ∈ range D
    · obtain ⟨w, rfl⟩ := h
      rw [hval]
      simp [φ, χ.zero_of_le_dist (x := w) (le_of_lt (not_le.1 fun h' => hx ⟨w, h', rfl⟩))]
    · exact if_neg h
  have hφ : ContDiff ℝ ∞ φ :=
    (χ.contDiff.mul (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _ |>.sub
      contDiff_const)).add contDiff_const
  have ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a := fun x => by
    by_cases hx : x ∈ range D
    · refine (hφ.contMDiff.contMDiffAt.comp x ((contMDiffOn_invFun_of_isLocalDiffeomorph
        c.isLocalDiffeomorph hDi).contMDiffAt (c.isLocalDiffeomorph.isOpen_range.mem_nhds hx))
        ).congr_of_eventuallyEq ?_
      exact eventually_of_mem (c.isLocalDiffeomorph.isOpen_range.mem_nhds hx) fun y hy => if_pos hy
    · refine contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (((isCompact_closedBall _ _).image hDc).isClosed.isOpen_compl.mem_nhds
          fun h => hx (image_subset_range _ _ h)) hout)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hquad : ∀ w : ℂ, (‖w‖ ^ 2 - r ^ 2) / (10 * r ^ 2) < 0 ↔ ‖w‖ < r := fun w => by
    rw [div_neg_iff]
    simp [show 0 < 10 * r ^ 2 by positivity, (show ¬ 10 * r ^ 2 < 0 by nlinarith)]
    exact pow_lt_pow_iff_left₀ (norm_nonneg w) hr.le two_ne_zero
  have hpos : ∀ w : ℂ, r < ‖w‖ → 0 < φ w := fun w hw => by
    have h1 : 0 < (‖w‖ ^ 2 - r ^ 2) / (10 * r ^ 2) :=
      div_pos (sub_pos.2 (pow_lt_pow_left₀ hw hr.le two_ne_zero)) (by positivity)
    rcases χ.nonneg.eq_or_lt (b := χ w) with h | h
    · simp [φ, ← h]
    · have := χ.le_one (x := w)
      simp only [φ]
      nlinarith [mul_pos h h1]
  have hsmall : ∀ w : ℂ, ‖w‖ ≤ 2 * r → φ w = (‖w‖ ^ 2 - r ^ 2) / (10 * r ^ 2) := fun w hw => by
    simp [φ, χ.one_of_mem_closedBall (x := w) (mem_closedBall_zero_iff.2 hw)]
  have hzero : ∀ x, a x = 0 → x ∈ D '' sphere 0 r := by
    intro x hx
    by_cases h : x ∈ range D
    · obtain ⟨w, rfl⟩ := h
      rw [hval] at hx
      rcases lt_trichotomy ‖w‖ r with hlt | heq | hgt
      · rw [hsmall w (by linarith)] at hx
        exact absurd hx ((hquad w).2 hlt).ne
      · exact ⟨w, mem_sphere_zero_iff_norm.2 heq, rfl⟩
      · exact absurd hx (hpos w hgt).ne'
    · simp only [a, if_neg h] at hx
      norm_num at hx
  refine ⟨a, ha, fun x => ?_, fun w hw => by rw [hval, hsmall w hw], fun x => ?_,
    fun x => ⟨hzero x, ?_⟩, fun x hx hd => ?_⟩
  · by_cases hx : x ∈ range D
    · obtain ⟨w, rfl⟩ := hx
      rw [hval, abs_lt]
      rcases χ.nonneg.eq_or_lt (b := χ w) with h | h
      · constructor <;> simp [φ, ← h] <;> norm_num
      · have h3 : ‖w‖ < 3 * r := by
          by_contra hle
          exact h.ne' (χ.zero_of_le_dist (by simpa using not_lt.1 hle))
        have h4 := χ.le_one (x := w)
        have h5 : (‖w‖ ^ 2 - r ^ 2) / (10 * r ^ 2) < 1 := by
          rw [div_lt_one (by positivity)]
          nlinarith [norm_nonneg w]
        have h6 : -1 / 10 ≤ (‖w‖ ^ 2 - r ^ 2) / (10 * r ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [norm_nonneg w]
        simp only [φ]
        constructor <;> nlinarith
    · simp only [a, if_neg hx, abs_lt]
      norm_num
  · constructor
    · intro hx
      by_cases h : x ∈ range D
      · obtain ⟨w, rfl⟩ := h
        exact ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 fun hlt =>
          (hval w ▸ hx).not_gt (hpos w hlt)), rfl⟩
      · simp only [a, if_neg h] at hx
        norm_num at hx
    · rintro ⟨w, hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [hval, hsmall w (by linarith)]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg w) hw 2)) (by positivity)
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    simp [hval, hsmall w (by linarith), hw]
  · -- along the radius the profile rises
    obtain ⟨w, hw, rfl⟩ := hzero x hx
    rw [mem_sphere_zero_iff_norm] at hw
    let L : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (a ∘ D) w
    have hL : L = 0 := by
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (a ∘ D) w = _
      rw [mfderiv_comp w ((ha _).mdifferentiableAt (by simp))
        ((c.isLocalDiffeomorph.contMDiff w).mdifferentiableAt (by simp)), hd]
      exact ContinuousLinearMap.zero_comp _
    have hev : a ∘ D =ᶠ[𝓝 w] fun v => (‖v‖ ^ 2 - r ^ 2) / (10 * r ^ 2) :=
      eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖w‖ < 2 * r by linarith)) fun v hv => (hval v).trans (hsmall v (le_of_lt hv))
    have hq := ((((hasFDerivAt_id w).norm_sq).sub_const (r ^ 2)).mul_const
      (10 * r ^ 2)⁻¹).congr_of_eventuallyEq (hev.trans (Eventually.of_forall fun v => by
        simp [div_eq_mul_inv]))
    have := DFunLike.congr_fun ((hq.hasMFDerivAt.mfderiv.symm.trans hL)) w
    change (10 * r ^ 2)⁻¹ • (2 • innerSL ℝ w w) = (0 : ℝ) at this
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hw] at this
    simp [hr.ne', r] at this

omit [T2Space X] in
/-- A differential is onto where its composite with that of a map is. -/
private theorem surjective_mfderiv_of_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : X → V} {g : ℝ × ℝ → X} {p : ℝ × ℝ} (hG : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) G (g p))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p) {L : ℝ × ℝ →L[ℝ] V}
    (hL : HasFDerivAt (G ∘ g) L p) (hs : Surjective L) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, V) G (g p)) := by
  let T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := mfderiv (𝓡 2) 𝓘(ℝ, V) G (g p)
  have hc : HasFDerivAt (G ∘ g) (M.comp T) p :=
    (hG.hasMFDerivAt.comp p hg.hasMFDerivAt).hasFDerivAt
  intro v
  obtain ⟨u, hu⟩ := hs v
  exact ⟨T u, (DFunLike.congr_fun (hc.unique hL) u).trans hu⟩

/-- The phase: on the part outside the open disc a smooth map to the circle, one exactly on the
arcs, across which its imaginary part is regular, transversally to the profile at their ends. -/
theorem exists_phase (c : DiscArcs X) {a : X → ℝ} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (haw : ∀ w : ℂ, ‖w‖ ≤ 2 * c.radius →
      a (c.plane w) = (‖w‖ ^ 2 - c.radius ^ 2) / (10 * c.radius ^ 2))
    (hneg : ∀ x, a x ≤ 0 ↔ x ∈ c.plane '' closedBall 0 c.radius) :
    ∃ f : X → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ x, 0 ≤ a x → ‖f x‖ = 1 ∧ (f x = 1 ↔ x ∈ ⋃ q, c.arc q)) ∧
      (∀ x ∈ ⋃ q, c.arc q, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0) ∧
      ∀ x ∈ ⋃ q, c.arc q, a x = 0 →
        Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (a y, (f y).im)) x) := by
  classical
  set D := c.plane
  set r := c.radius
  have hr : 0 < r := c.radius_pos
  have hDi : Injective D := c.injective_plane
  let g : Fin c.numArcs → ℝ × ℝ → X := fun q => (c.segment q).tube
  have hg : ∀ q, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (g q) := fun q =>
    (c.segment q).isLocalDiffeomorph_tube
  have hgi : ∀ q, Injective (g q) := fun q => (c.segment q).injective_tube
  have hg0 : ∀ q t, g q (t, 0) = (c.segment q).point t := fun q t => (c.segment q).tube_zero t
  have harcK : ∀ q, IsCompact (c.arc q) := fun q =>
    isCompact_Icc.image (c.segment q).contMDiff_point.continuous
  obtain ⟨V, hV, hVd⟩ := exists_pairwise_disjoint_open harcK c.arcs_disjoint
  -- beyond the ends a segment enters the disc
  set N : Fin c.numArcs → ℝ → ℝ := fun q t => ‖invFun D ((c.segment q).point t)‖ ^ 2
  have hND : ∀ q b, ∀ᶠ t in 𝓝 (c.endTime q b), (c.segment q).point t ∈ range D := fun q b =>
    (c.segment q).contMDiff_point.continuous.continuousAt.preimage_mem_nhds
      (c.isLocalDiffeomorph.isOpen_range.mem_nhds (image_subset_range _ _ (c.end_mem q b)))
  have hNd : ∀ q b, HasDerivAt (N q) (deriv (N q) (c.endTime q b)) (c.endTime q b) ∧
      N q (c.endTime q b) = r ^ 2 := fun q b => by
    refine ⟨(DifferentiableAt.hasDerivAt ?_), ?_⟩
    · have hinv := ((contMDiffOn_invFun_of_isLocalDiffeomorph c.isLocalDiffeomorph hDi).contMDiffAt
        (c.isLocalDiffeomorph.isOpen_range.mem_nhds
          (image_subset_range _ _ (c.end_mem q b)))).comp (c.endTime q b)
        (c.segment q).contMDiff_point.contMDiffAt
      exact (hinv.contDiffAt.norm_sq ℝ).differentiableAt (by simp)
    · obtain ⟨w, hw, hwe⟩ := c.end_mem q b
      show ‖invFun D ((c.segment q).point (c.endTime q b))‖ ^ 2 = r ^ 2
      rw [← show D w = _ from hwe, leftInverse_invFun hDi w, mem_sphere_zero_iff_norm.1 hw]
  have hinball : ∀ q t, (c.segment q).point t ∈ range D → N q t < r ^ 2 →
      a ((c.segment q).point t) < 0 := fun q t ⟨w, hw⟩ hlt => by
    simp only [N, ← hw, leftInverse_invFun hDi w] at hlt
    have hw' : ‖w‖ < r := lt_of_pow_lt_pow_left₀ 2 hr.le hlt
    rw [← hw, haw w (by linarith)]
    exact div_neg_of_neg_of_pos (sub_neg.2 hlt) (by positivity)
  set I : Fin c.numArcs → Set ℝ := fun q => interior
    (Icc (c.endTime q false) (c.endTime q true) ∪ {t | a ((c.segment q).point t) < 0})
  have hI : ∀ q, Icc (c.endTime q false) (c.endTime q true) ⊆ I q := fun q t ht => by
    rw [mem_interior_iff_mem_nhds]
    rcases ht.1.eq_or_lt with h | h
    · subst h
      obtain ⟨hd, hN⟩ := hNd q false
      have hev := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio (c.endTime q false))
        self_notMem_Iio).1 hd.hasDerivWithinAt |>.eventually (Ioi_mem_nhds (c.deriv_start q))
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev, hND q false, eventually_le_nhds (c.endTime_lt q)] with s hs hsD hs1
      by_cases hlt : s < c.endTime q false
      · refine .inr (hinball q s hsD ?_)
        have h' := hs hlt
        rw [slope_def_field, hN] at h'
        rcases div_pos_iff.1 h' with ⟨-, h2⟩ | ⟨h1, -⟩
        · linarith
        · linarith
      · exact .inl ⟨not_lt.1 hlt, hs1⟩
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'
      obtain ⟨hd, hN⟩ := hNd q true
      have hev := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (c.endTime q true))
        self_notMem_Ioi).1 hd.hasDerivWithinAt |>.eventually (Iio_mem_nhds (c.deriv_end q))
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev, hND q true, eventually_ge_nhds (c.endTime_lt q)] with s hs hsD hs1
      by_cases hlt : c.endTime q true < s
      · refine .inr (hinball q s hsD ?_)
        have h' := hs hlt
        rw [slope_def_field, hN] at h'
        rcases div_neg_iff.1 h' with ⟨-, h2⟩ | ⟨h1, -⟩
        · linarith
        · linarith
      · exact .inl ⟨hs1, not_lt.1 hlt⟩
    · exact mem_of_superset (Icc_mem_nhds h h') subset_union_left
  set Ω : Fin c.numArcs → Set (ℝ × ℝ) := fun q => (g q) ⁻¹' V q ∩ Prod.fst ⁻¹' I q
  have hΩ : ∀ q, IsOpen (Ω q) := fun q =>
    ((hV q).1.preimage (hg q).contMDiff.continuous).inter (isOpen_interior.preimage continuous_fst)
  choose μ hμ hμ1 hμc hμs using fun q =>
    exists_contDiff_bump ((isCompact_Icc (a := c.endTime q false) (b := c.endTime q true)).prod
      (isCompact_singleton (x := (0 : ℝ)))) (hΩ q) fun ⟨t, u⟩ ⟨hp1, hp2⟩ => by
        obtain rfl : u = 0 := hp2
        exact ⟨(hV q).2 ⟨t, hp1, (hg0 q t).symm⟩, hI q hp1⟩
  -- the summand of an arc
  set flat : X → ℝ := fun x => expNegInvGlue (-a x)
  have hflat : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ flat :=
    expNegInvGlue.contDiff.contMDiff.comp (contDiff_neg.contMDiff.comp ha)
  let φ : ℝ × ℝ × ℝ → ℂ := fun s =>
    (2 * s.1 / (s.1 ^ 2 + s.2.1 ^ 2 + s.2.2) : ℝ) * ((s.1 : ℂ) + s.2.1 * Complex.I)
  let F : Fin c.numArcs → X → ℂ := fun q x =>
    if x ∈ g q '' tsupport (μ q) then
      φ (μ q (invFun (g q) x), (invFun (g q) x).2, flat x) else 0
  have hFg : ∀ q p, F q (g q p) = φ (μ q p, p.2, flat (g q p)) := fun q p => by
    by_cases hp : p ∈ tsupport (μ q)
    · dsimp only [F]
      rw [if_pos (mem_image_of_mem (g q) hp), leftInverse_invFun (hgi q) p]
    · dsimp only [F]
      rw [if_neg (mt (hgi q).mem_set_image.1 hp)]
      simp [φ, image_eq_zero_of_notMem_tsupport hp]
  have hden : ∀ q p, p ∈ tsupport (μ q) → 0 < μ q p ^ 2 + p.2 ^ 2 + flat (g q p) := fun q p hp => by
    have h1 := expNegInvGlue.nonneg (-a (g q p))
    by_contra hle
    have h2 : μ q p ^ 2 = 0 := by nlinarith [sq_nonneg (μ q p), sq_nonneg p.2]
    have h3 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg (μ q p), sq_nonneg p.2]
    have h4 : flat (g q p) = 0 := by nlinarith [sq_nonneg (μ q p), sq_nonneg p.2]
    obtain ⟨t, u⟩ := p
    obtain rfl : u = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    have ha0 : ¬ a ((c.segment q).point t) < 0 := by
      rw [← hg0]
      exact fun h => (expNegInvGlue.pos_of_pos (neg_pos.2 h)).ne' h4
    rcases interior_subset (hμs q hp).2 with ht | ht
    · rw [(hμ1 q).self_of_nhdsSet (t, (0 : ℝ)) ⟨ht, rfl⟩] at h2
      norm_num at h2
    · exact ha0 ht
  have hFs : ∀ q, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (F q) := fun q x => by
    by_cases hx : x ∈ g q '' tsupport (μ q)
    · obtain ⟨p, hp, rfl⟩ := hx
      have hev : F q =ᶠ[𝓝 (g q p)] fun x => φ (μ q (invFun (g q) x), (invFun (g q) x).2, flat x) :=
        eventually_of_mem ((hg q).isOpen_range.mem_nhds (mem_range_self p)) fun y ⟨z, hz⟩ => by
          rw [← hz, hFg]
          show _ = φ (μ q (invFun (g q) (g q z)), (invFun (g q) (g q z)).2, flat (g q z))
          rw [leftInverse_invFun (hgi q) z]
      have hinv := (contMDiffOn_invFun_of_isLocalDiffeomorph (hg q) (hgi q)).contMDiffAt
        ((hg q).isOpen_range.mem_nhds (mem_range_self p))
      have harg : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun x => (μ q (invFun (g q) x), (invFun (g q) x).2, flat x)) (g q p) :=
        ((hμ q).contMDiff.contMDiffAt.comp _ hinv).prodMk_space
          ((contDiff_snd.contMDiff.contMDiffAt.comp _ hinv).prodMk_space hflat.contMDiffAt)
      refine ((ContDiffAt.contMDiffAt (f := φ) ?_).comp _ harg).congr_of_eventuallyEq hev
      rw [leftInverse_invFun (hgi q) p]
      have hne := (hden q p hp).ne'
      refine (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ?_).mul ?_
      · exact (contDiffAt_const.mul contDiffAt_fst).div (((contDiffAt_fst.pow 2).add
          (contDiffAt_snd.fst.pow 2)).add contDiffAt_snd.snd) hne
      · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).add
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd.fst).mul contDiffAt_const)
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (((hμc q).isCompact.image (hg q).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hx)
        fun y hy => if_neg hy)
  have hsupp : ∀ q x, x ∉ V q → F q x = 0 := fun q x hx => if_neg fun ⟨p, hp, hpx⟩ =>
    hx (hpx ▸ (hμs q hp).1)
  let f : X → ℂ := fun x => -1 + ∑ q, F q x
  have hfV : ∀ q, ∀ x ∈ V q, f x = -1 + F q x := fun q x hx => by
    simp only [f]
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
    exact fun j _ hj => hsupp j x fun h => disjoint_left.1 (hVd hj) h hx
  have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hflat0 : ∀ x, 0 ≤ a x → flat x = 0 := fun x hx => expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx)
  have hcirc : ∀ x, 0 ≤ a x → ‖f x‖ = 1 ∧ (f x = 1 ↔ x ∈ ⋃ q, c.arc q) := fun x hx => by
    by_cases hV' : ∃ q, x ∈ g q '' tsupport (μ q)
    · obtain ⟨q, p, hp, rfl⟩ := hV'
      have hxV := (hμs q hp).1
      rw [hfV q _ hxV, hFg, hflat0 _ hx]
      have hd := hden q p hp
      rw [hflat0 _ hx, add_zero] at hd
      set m := μ q p
      set u := p.2
      have hz : -1 + φ (m, u, 0) = ((((m ^ 2 - u ^ 2) / (m ^ 2 + u ^ 2) : ℝ)) : ℂ) +
          ((2 * m * u / (m ^ 2 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [φ, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.re_ofReal_mul,
            Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
          field_simp
          ring
        · simp only [φ, Complex.add_im, Complex.neg_im, Complex.one_im, Complex.im_ofReal_mul,
            Complex.ofReal_im, Complex.I_im, mul_one, neg_zero, zero_add, add_zero]
          field_simp
      refine ⟨?_, ?_⟩
      · rw [hz, Complex.norm_def, Complex.normSq_add_mul_I, Real.sqrt_eq_one]
        field_simp
        ring
      · constructor
        · intro h1
          rw [hz] at h1
          have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
            div_eq_one_iff_eq hd.ne'] at hre
          have hu : u = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : u ^ 2 = 0)
          refine mem_iUnion.2 ⟨q, p.1, ?_, by rw [← hg0, show p = (p.1, 0) from Prod.ext rfl hu]⟩
          rcases interior_subset (hμs q hp).2 with ht | ht
          · exact ht
          · rw [mem_ofPred_eq, ← hg0, show (p.1, (0 : ℝ)) = p from Prod.ext rfl hu.symm] at ht
            exact absurd hx ht.not_ge
        · intro h1
          obtain ⟨j, t, ht, hte⟩ := mem_iUnion.1 h1
          obtain rfl : j = q := by_contra fun hne => disjoint_left.1 (hVd hne)
            (hte ▸ (hV j).2 (mem_image_of_mem _ ht)) hxV
          rw [← hg0] at hte
          have hpe := (hgi j hte).symm
          have hu : u = 0 := congrArg Prod.snd hpe
          have hm : m = 1 := by
            simp only [m, hpe]
            exact (hμ1 j).self_of_nhdsSet _ ⟨ht, rfl⟩
          rw [hz, hu, hm]
          norm_num
    · push Not at hV'
      have hf0 : f x = -1 := by
        simp only [f, add_eq_left]
        exact Finset.sum_eq_zero fun q _ => if_neg (hV' q)
      rw [hf0]
      refine ⟨by simp, iff_of_false hne1 fun h1 => ?_⟩
      obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 h1
      refine hV' q ⟨(t, 0), subset_tsupport _ ?_, hg0 q t⟩
      simp [(hμ1 q).self_of_nhdsSet (t, (0 : ℝ)) ⟨ht, rfl⟩]
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f :=
    contMDiff_const.add (contMDiff_finsetSum fun q _ => hFs q)
  -- the imaginary part across an arc
  have hderiv : ∀ q, ∀ t ∈ Icc (c.endTime q false) (c.endTime q true), 0 ≤ a (g q (t, 0)) →
      HasFDerivAt ((fun x => (f x).im) ∘ g q) ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0) := by
    intro q t ht ha0
    have hmem : (t, (0 : ℝ)) ∈ tsupport (μ q) := subset_tsupport _
      (by simp [(hμ1 q).self_of_nhdsSet (t, (0 : ℝ)) ⟨ht, rfl⟩])
    let k : ℝ × ℝ → ℝ := fun p => 2 / (1 + p.2 ^ 2 + flat (g q p))
    have hev : (fun x => (f x).im) ∘ g q =ᶠ[𝓝 (t, 0)] fun p => k p * p.2 := by
      filter_upwards [(hμ1 q).filter_mono (nhds_le_nhdsSet (show (t, (0 : ℝ)) ∈
        Icc (c.endTime q false) (c.endTime q true) ×ˢ {(0 : ℝ)} from ⟨ht, rfl⟩)),
        ((hV q).1.preimage (hg q).contMDiff.continuous).mem_nhds (hμs q hmem).1] with p hp hpV
      simp only [comp_apply, k, hfV q _ hpV, hFg, hp, φ, Complex.add_im, Complex.neg_im,
        Complex.one_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, one_pow,
        neg_zero, zero_add]
    have hk : DifferentiableAt ℝ k (t, 0) := by
      have hflatg : DifferentiableAt ℝ (fun p => flat (g q p)) (t, (0 : ℝ)) :=
        ((hflat.comp (hg q).contMDiff).contDiff.differentiable (by simp)) _
      have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 + p.2 ^ 2 + flat (g q p)) (t, 0) :=
        ((differentiableAt_const (1 : ℝ)).fun_add (differentiableAt_snd.fun_pow 2)).fun_add hflatg
      show DifferentiableAt ℝ (fun p : ℝ × ℝ => 2 / (1 + p.2 ^ 2 + flat (g q p))) (t, 0)
      simp only [div_eq_mul_inv]
      exact (hd1.fun_inv (by simp [hflat0 _ ha0])).const_mul 2
    refine ((hk.hasFDerivAt.mul hasFDerivAt_snd).congr_fderiv ?_).congr_of_eventuallyEq hev
    simp [k, hflat0 _ ha0]
  have harcA : ∀ q, ∀ t ∈ Icc (c.endTime q false) (c.endTime q true), 0 ≤ a (g q (t, 0)) :=
    fun q t ht => by
      rw [hg0]
      by_contra hlt
      obtain ⟨w, hw, hwe⟩ := (hneg _).1 (not_le.1 hlt).le
      have hend : ∀ b, t = c.endTime q b → False := fun b hb => by
        obtain ⟨v, hv, hve⟩ := c.end_mem q b
        have hvr : ‖v‖ = r := mem_sphere_zero_iff_norm.1 hv
        rw [hb, ← hve, haw v (by rw [hvr]; linarith), hvr, sub_self, zero_div] at hlt
        exact hlt le_rfl
      rcases ht.1.eq_or_lt with h | h
      · exact hend false h.symm
      rcases ht.2.eq_or_lt with h' | h'
      · exact hend true h'
      · exact c.outside q t ⟨h, h'⟩ ⟨w, hw, hwe⟩
  have hmd : ∀ x, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (f y).im) x := fun x =>
    ((Complex.imCLM.contMDiff.comp hf) x).mdifferentiableAt (by simp)
  have hgd : ∀ q p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (g q) p := fun q p =>
    ((hg q).contMDiff p).mdifferentiableAt (by simp)
  refine ⟨f, hf, hcirc, fun x hx h0 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hx
    rw [← hg0] at h0
    have hs := surjective_mfderiv_of_comp (hmd _) (hgd q _) (hderiv q t ht (harcA q t ht))
      fun v => ⟨(0, v / 2), by simp; ring⟩
    obtain ⟨v, hv⟩ := hs (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (α := ℝ) hv
  · obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hx
    rw [← hg0] at hx0 ⊢
    have hag : DifferentiableAt ℝ (a ∘ g q) (t, (0 : ℝ)) :=
      ((ha.comp (hg q).contMDiff).contDiff.differentiable (by simp)) _
    obtain ⟨b, hb⟩ : ∃ b, t = c.endTime q b := by
      rcases ht.1.eq_or_lt with h | h
      · exact ⟨false, h.symm⟩
      rcases ht.2.eq_or_lt with h' | h'
      · exact ⟨true, h'⟩
      · exact absurd ((hneg _).1 (hg0 q t ▸ hx0).le) (c.outside q t ⟨h, h'⟩)
    subst hb
    obtain ⟨hd, hN⟩ := hNd q b
    have hcurve : HasDerivAt (fun s => a ((c.segment q).point s))
        (deriv (N q) (c.endTime q b) / (10 * r ^ 2)) (c.endTime q b) := by
      refine ((hd.sub_const (r ^ 2)).div_const (10 * r ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [hND q b, hd.continuousAt.eventually_lt continuousAt_const
        (show N q (c.endTime q b) < (2 * r) ^ 2 by rw [hN]; nlinarith)] with s ⟨w, hw⟩ hs
      simp only [N, ← hw, leftInverse_invFun hDi w] at hs ⊢
      exact haw w (lt_of_pow_lt_pow_left₀ 2 (by positivity) hs).le
    have hfst : fderiv ℝ (a ∘ g q) (c.endTime q b, 0) (1, 0) =
        deriv (N q) (c.endTime q b) / (10 * r ^ 2) := by
      have h1 := hag.hasFDerivAt.comp_hasDerivAt (c.endTime q b)
        ((hasDerivAt_id' (c.endTime q b)).prodMk (hasDerivAt_const (c.endTime q b) (0 : ℝ)))
      refine h1.unique (hcurve.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      show a (g q (s, 0)) = _
      rw [hg0]
    have hne : deriv (N q) (c.endTime q b) / (10 * r ^ 2) ≠ 0 :=
      div_ne_zero (by cases b; exacts [(c.deriv_start q).ne', (c.deriv_end q).ne])
        (by positivity)
    refine surjective_mfderiv_of_comp
      (((ha _).mdifferentiableAt (by simp)).prodMk_space (hmd _)) (hgd q _)
      (hag.hasFDerivAt.prodMk (hderiv q _ ht (harcA q _ ht))) fun v => ?_
    set α := fderiv ℝ (a ∘ g q) (c.endTime q b, 0) (1, 0)
    set β := fderiv ℝ (a ∘ g q) (c.endTime q b, 0) (0, 1)
    refine ⟨((v.1 - v.2 / 2 * β) / α) • ((1, 0) : ℝ × ℝ) + (v.2 / 2) • ((0, 1) : ℝ × ℝ),
      Prod.ext ?_ ?_⟩
    · simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        ContinuousLinearMap.prod_apply]
      show (v.1 - v.2 / 2 * β) / α * α + v.2 / 2 * β = v.1
      rw [div_mul_cancel₀ _ (hfst.trans_ne hne : α ≠ 0), sub_add_cancel]
    · simp
      ring

end DiscArcs

end Canon

end
