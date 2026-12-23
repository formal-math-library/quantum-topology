/-
The change of the singular part of a propagator when the framing is turned.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.FrameTwist
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Turning the direction map

Let a direction map `G` on a three-manifold invert a framing `τ` along the diagonal of an open
set `O`, and let `Φ` be a map of `O` to the unit circle, one outside a closed set `K`.  Turning
`G` at a pair by the inverse of the mean of the two values of `Φ` gives a direction map of the
turned framing, and near the diagonal its solid angle is that of `G` plus the differential of an
antisymmetric one-form, smooth at all pairs of distinct points, which vanishes outside a given
neighbourhood of the diagonal of `O` and at pairs of points outside `K`.

## Main definitions and results

* `Manifold3.KKT.meanTurn Φ p`: the number of modulus one between the inverses of the two values.
* `Manifold3.KKT.turnedDirection G Φ`: the turned direction map.
* `Manifold3.KKT.exists_turn`: the one-form and the neighbourhood.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

private abbrev I₂ : ModelWithCorners ℝ (R3 × R3) (ModelProd R3 R3) := (𝓡 3).prod (𝓡 3)

variable {M : Type*}

/-- The conjugate of the sum of the values at the two points, scaled to modulus one. -/
def meanTurn (Φ : M → ℂ) (p : M × M) : ℂ :=
  ‖Φ p.1 + Φ p.2‖⁻¹ • starRingEnd ℂ (Φ p.1 + Φ p.2)

theorem meanTurn_swap (Φ : M → ℂ) (p : M × M) : meanTurn Φ p.swap = meanTurn Φ p := by
  rw [meanTurn, meanTurn, Prod.fst_swap, Prod.snd_swap, add_comm]

theorem norm_meanTurn {Φ : M → ℂ} {p : M × M} (h : Φ p.1 + Φ p.2 ≠ 0) : ‖meanTurn Φ p‖ = 1 := by
  rw [meanTurn, norm_smul, norm_inv, norm_norm, RCLike.norm_conj,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem meanTurn_eq_one {Φ : M → ℂ} {p : M × M} (h1 : Φ p.1 = 1) (h2 : Φ p.2 = 1) :
    meanTurn Φ p = 1 := by
  rw [meanTurn, h1, h2, one_add_one_eq_two, RCLike.norm_ofNat, map_ofNat, Complex.real_smul]
  norm_num

theorem meanTurn_self {Φ : M → ℂ} {x : M} (h : ‖Φ x‖ = 1) :
    meanTurn Φ (x, x) = starRingEnd ℂ (Φ x) := by
  rw [meanTurn, ← two_mul, norm_mul, h, map_mul, RCLike.norm_ofNat, map_ofNat, Complex.real_smul]
  push_cast
  ring

/-- A direction map turned at each pair by the mean turn. -/
def turnedDirection (G : M × M → R3) (Φ : M → ℂ) (p : M × M) : R3 :=
  turnEquiv (meanTurn Φ p) (G p)

theorem turnedDirection_swap {G : M × M → R3} (hG : ∀ p : M × M, G p.swap = -G p) (Φ : M → ℂ)
    (p : M × M) : turnedDirection G Φ p.swap = -turnedDirection G Φ p := by
  rw [turnedDirection, turnedDirection, meanTurn_swap, hG, map_neg]

theorem turnedDirection_eq_self (G : M × M → R3) {Φ : M → ℂ} {p : M × M} (h1 : Φ p.1 = 1)
    (h2 : Φ p.2 = 1) : turnedDirection G Φ p = G p := by
  refine Gauge.tubeCoord.injective ?_
  rw [turnedDirection, meanTurn_eq_one h1 h2, tubeCoord_turnEquiv one_ne_zero, axisTurn_one]
  rfl

/-- The point of the space of frames of a pair: parameter one, the direction, the turned frame. -/
def turnPoint (G : M × M → R3) (Φ : M → ℂ) (p : M × M) : FrameSpace :=
  (1, G p, turnFrame (meanTurn Φ p))

variable [TopologicalSpace M] [ChartedSpace R3 M]
  {τ : (p : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {G : M × M → R3} {Φ : M → ℂ}

/-- The mean turn is smooth where the values are and their sum is not zero. -/
theorem contMDiffAt_meanTurn {p : M × M} (h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ p.1)
    (h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ p.2) (h : Φ p.1 + Φ p.2 ≠ 0) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (meanTurn Φ) p := by
  have hs : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun q : M × M => Φ q.1 + Φ q.2) p :=
    (h1.comp p contMDiffAt_fst).add (h2.comp p contMDiffAt_snd)
  have hf : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • starRingEnd ℂ z) (Φ p.1 + Φ p.2) :=
    ((contDiffAt_id.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul Complex.conjCLE.contDiff.contDiffAt
  exact hf.contMDiffAt.comp p hs

/-- The point of the space of frames is smooth. -/
theorem contMDiffAt_turnPoint {p : M × M} (hG : ContMDiffAt I₂ 𝓘(ℝ, R3) ∞ G p)
    (h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ p.1) (h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ p.2)
    (h : Φ p.1 + Φ p.2 ≠ 0) : ContMDiffAt I₂ 𝓘(ℝ, FrameSpace) ∞ (turnPoint G Φ) p :=
  contMDiffAt_const.prodMk_space (hG.prodMk_space
    (contDiff_turnFrame.contMDiff.contMDiffAt.comp p (contMDiffAt_meanTurn h1 h2 h)))

omit [TopologicalSpace M] [ChartedSpace R3 M] in
/-- The turned direction is the combination of the turned frame. -/
theorem framePlace_turnPoint {p : M × M} (h : Φ p.1 + Φ p.2 ≠ 0) :
    framePlace (turnPoint G Φ p) = turnedDirection G Φ p :=
  framePlace_turnFrame (norm_ne_zero_iff.1 (by rw [norm_meanTurn h]; norm_num)) _ _

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {O K : Set M} {W R : Set (M × M)}

/-- **The turn of a direction map**: near the diagonal of `O` the solid angle of the turned map
is that of the map plus the differential of an antisymmetric one-form supported in a given
neighbourhood and away from the pairs of points outside `K`. -/
theorem exists_turn (hO : IsOpen O) (hK : IsClosed K) (hW : IsOpen W)
    (hWd : ∀ x ∈ O, (x, x) ∈ W) (hR : IsOpen R) (hRd : ∀ x ∈ O, (x, x) ∈ R)
    (hG : ∀ p ∈ R, ContMDiffAt I₂ 𝓘(ℝ, R3) ∞ G p) (hanti : ∀ p : M × M, G p.swap = -G p)
    (hdiag : ∀ x ∈ O, ∀ v : R3, mfderiv (𝓡 3) 𝓘(ℝ, R3) (fun y => G (x, y)) x (τ x v) = v)
    (hG0 : ∀ p ∈ R, p.1 ≠ p.2 → p.1 ∈ O → p.2 ∈ O → G p ≠ 0)
    (hΦ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ O) (hΦ1 : ∀ x ∈ O, ‖Φ x‖ = 1)
    (hΦK : ∀ x ∉ K, Φ x = 1) :
    ∃ (N : Set (M × M)) (ξ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ),
      IsOpen N ∧ N ⊆ W ∩ R ∩ O ×ˢ O ∧ (∀ x ∈ O, (x, x) ∈ N) ∧ (∀ p ∈ N, p.swap ∈ N) ∧
      (∀ p ∈ N, ContMDiffAt I₂ 𝓘(ℝ, R3) ∞ (turnedDirection G Φ) p) ∧
      (∀ x ∈ O, turnedDirection G Φ (x, x) = 0) ∧
      (∀ x ∈ O, ∀ v : R3, mfderiv (𝓡 3) 𝓘(ℝ, R3) (fun y => turnedDirection G Φ (x, y)) x
        (turnFraming τ Φ x v) = v) ∧
      (∀ p ∈ N, p.1 ≠ p.2 → turnedDirection G Φ p ≠ 0) ∧
      IsSmoothFormOn I₂ {p | p.1 ≠ p.2} ξ ∧ pullback I₂ I₂ Prod.swap ξ = -ξ ∧
      (∀ p, p ∉ W → ξ p = 0) ∧ (∀ p, p ∉ O ×ˢ O → ξ p = 0) ∧
      (∀ p : M × M, p.1 ≠ p.2 → p.1 ∉ O ∨ p.2 ∉ O → ∀ᶠ q in 𝓝 p, ξ q = 0) ∧
      (∀ p : M × M, p.1 ∉ K → p.2 ∉ K → ξ p = 0) ∧
      ∀ p ∈ N, p.1 ≠ p.2 →
        directionAngle I₂ (turnedDirection G Φ) p = directionAngle I₂ G p + extDeriv I₂ ξ p := by
  classical
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  set Q : Set (M × M) := (W ∩ R) ∩ {p | p ∈ O ×ˢ O ∧ Φ p.1 + Φ p.2 ≠ 0}
  have hQo : IsOpen Q := by
    refine (hW.inter hR).inter ?_
    have hc : ContinuousOn (fun p : M × M => Φ p.1 + Φ p.2) (O ×ˢ O) :=
      (hΦ.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1).add
        (hΦ.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2)
    exact hc.isOpen_inter_preimage (hO.prod hO) isOpen_compl_singleton
  set V : Set (M × M) := Q ∩ Prod.swap ⁻¹' Q
  have hVo : IsOpen V := hQo.inter (hQo.preimage continuous_swap)
  have hVd : ∀ x ∈ O, (x, x) ∈ V := fun x hx => by
    have : (x, x) ∈ Q := ⟨⟨hWd x hx, hRd x hx⟩, ⟨hx, hx⟩, fun h => by
      have h0 := hΦ1 x hx
      rw [← two_mul, mul_eq_zero] at h
      rw [h.resolve_left two_ne_zero, norm_zero] at h0
      exact zero_ne_one h0⟩
    exact ⟨this, this⟩
  have hVs : ∀ p ∈ V, p.swap ∈ V := fun p hp => ⟨hp.2, by simpa using hp.1⟩
  have hΦat : ∀ x ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ x := fun x hx =>
    hΦ.contMDiffAt (hO.mem_nhds hx)
  obtain ⟨f, hfs, hf, hf0⟩ := IsOpen.exists_contMDiff_support_eq (n := ⊤) (I := I₂)
    (s := {p : M × M | p.1 ≠ p.2}) (isOpen_ne_fun continuous_fst continuous_snd)
  obtain ⟨g, hgs, hg, hg0⟩ := IsOpen.exists_contMDiff_support_eq (n := ⊤) (I := I₂) (s := V) hVo
  set f₂ : M × M → ℝ := fun p => f p + f p.swap
  set g₂ : M × M → ℝ := fun p => g p + g p.swap
  have hswap : ContMDiff I₂ I₂ ∞ (Prod.swap : M × M → M × M) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hf₂ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ f₂ := hf.add (hf.comp hswap)
  have hg₂ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ g₂ := hg.add (hg.comp hswap)
  have hf_pos : ∀ p : M × M, p.1 ≠ p.2 → 0 < f₂ p := fun p hp => by
    have : p ∈ support f := hfs.symm ▸ hp
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf0 p) (Ne.symm this)) (hf0 _)
  have hf_diag : ∀ x, f₂ (x, x) = 0 := fun x => by
    have : (x, x) ∉ support f := by rw [hfs]; exact fun h => h rfl
    simp [f₂, notMem_support.1 this]
  have hg_out : ∀ p, p ∉ V → g₂ p = 0 := fun p hp => by
    have h1 : p ∉ support g := by rwa [hgs]
    have h2 : p.swap ∉ support g := by
      rw [hgs]
      exact fun h => hp (by simpa using hVs _ h)
    simp [g₂, notMem_support.1 h1, notMem_support.1 h2]
  have hg_pos : ∀ p ∈ V, 0 < g₂ p := fun p hp => by
    have : p ∈ support g := hgs.symm ▸ hp
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hg0 p) (Ne.symm this)) (hg0 _)
  -- one near the diagonal of `O`, zero outside `V` and near the other pairs of distinct points
  set χ : M × M → ℝ := fun p =>
    Real.smoothTransition (2 * (g₂ p / (f₂ p + g₂ p)) - 1 / 2)
  set D : Set (M × M) := {p | f₂ p + g₂ p ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun (hf₂.continuous.add hg₂.continuous) continuous_const
  have hne : ∀ p : M × M, p.1 ≠ p.2 → p ∈ D := fun p hp => by
    have h : 0 ≤ g₂ p := add_nonneg (hg0 _) (hg0 _)
    exact (add_pos_of_pos_of_nonneg (hf_pos p hp) h).ne'
  have hVD : ∀ p ∈ V, p ∈ D := fun p hp => by
    have h : 0 ≤ f₂ p := add_nonneg (hf0 _) (hf0 _)
    exact (add_pos_of_nonneg_of_pos h (hg_pos p hp)).ne'
  have hr : ∀ p ∈ D, ContMDiffAt I₂ 𝓘(ℝ, ℝ) ∞ (fun q => g₂ q / (f₂ q + g₂ q)) p := fun p hp =>
    (hg₂ p).div₀ ((hf₂ p).add (hg₂ p)) hp
  have hχ : ∀ p ∈ D, ContMDiffAt I₂ 𝓘(ℝ, ℝ) ∞ χ p := fun p hp => by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (2 * t - 1 / 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact h2.contMDiff.contMDiffAt.comp p (hr p hp)
  have hχ0 : ∀ p, g₂ p = 0 → χ p = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos (by norm_num [hp])
  have hχs : ∀ p, χ p.swap = χ p := fun p => by simp [χ, f₂, g₂, add_comm]
  have hχ_near : ∀ p : M × M, p.1 ≠ p.2 → p ∉ V → ∀ᶠ q in 𝓝 p, χ q = 0 := fun p hne' hp => by
    have hlim : Tendsto (fun q => g₂ q / (f₂ q + g₂ q)) (𝓝 p) (𝓝 0) := by
      have := (hr p (hne p hne')).continuousAt
      rwa [ContinuousAt, hg_out p hp, zero_div] at this
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ_one : ∀ x ∈ O, ∀ᶠ q in 𝓝 (x, x), χ q = 1 := fun x hx => by
    have hlim : Tendsto (fun q => g₂ q / (f₂ q + g₂ q)) (𝓝 (x, x)) (𝓝 1) := by
      have := (hr _ (hVD _ (hVd x hx))).continuousAt
      rwa [ContinuousAt, hf_diag, zero_add, div_self (hg_pos _ (hVd x hx)).ne'] at this
    filter_upwards [hlim.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))] with q hq
    exact Real.smoothTransition.one_of_one_le (by linarith)
  set V₀ : Set (M × M) := V ∩ {p | p.1 ≠ p.2}
  have hV₀ : IsOpen V₀ := hVo.inter (isOpen_ne_fun continuous_fst continuous_snd)
  have hZ : ∀ p ∈ V, ContMDiffAt I₂ 𝓘(ℝ, FrameSpace) ∞ (turnPoint G Φ) p := fun p hp =>
    contMDiffAt_turnPoint (hG p hp.1.1.2) (hΦat _ hp.1.2.1.1) (hΦat _ hp.1.2.1.2) hp.1.2.2
  have hq0 : ∀ p ∈ V₀, (turnPoint G Φ p).2.1 ≠ 0 := fun p hp =>
    hG0 p hp.1.1.1.2 hp.2 hp.1.1.2.1.1 hp.1.1.2.1.2
  have hfr : ∀ p ∈ V₀, IsFrame (turnPoint G Φ p).2.2 := fun p hp =>
    isFrame_turnFrame (norm_meanTurn hp.1.1.2.2)
  set ζ := pullback I₂ 𝓘(ℝ, FrameSpace) (turnPoint G Φ) rotationForm
  have hζ : IsSmoothFormOn I₂ V₀ ζ :=
    isSmoothFormOn_pullback_rotationForm hV₀ (fun p hp => hZ p hp.1) hq0
  set ξ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ := fun p => χ p • ζ p
  have hξ0 : ∀ p, p ∉ V → ξ p = 0 := fun p hp => by
    show χ p • ζ p = 0
    rw [hχ0 p (hg_out p hp), zero_smul]
  have hξnear : ∀ p : M × M, p.1 ≠ p.2 → p ∉ V → ∀ᶠ q in 𝓝 p, ξ q = 0 := fun p hne' hp =>
    (hχ_near p hne' hp).mono fun q hq => by
      show χ q • ζ q = 0
      rw [hq, zero_smul]
  have hξK : ∀ p : M × M, p.1 ∉ K → p.2 ∉ K → ξ p = 0 := fun p h1 h2 => by
    have hev : (fun q : M × M => turnFrame (meanTurn Φ q)) =ᶠ[𝓝 p] fun _ => turnFrame 1 := by
      filter_upwards [continuousAt_fst.eventually_mem (hK.isOpen_compl.mem_nhds h1),
        continuousAt_snd.eventually_mem (hK.isOpen_compl.mem_nhds h2)] with q a b
      rw [meanTurn_eq_one (hΦK _ a) (hΦK _ b)]
    by_cases hp : p ∈ V
    · refine (congrArg (χ p • ·) ?_).trans (smul_zero _)
      ext v
      refine (pullback_apply _ _ _ _).trans ((rotationForm_apply _ _).trans ?_)
      have hd := congrArg (fun L : R3 × R3 →L[ℝ] Fin 3 → R3 => L (v 0))
        (frameVelocity.hasFDerivAt.hasMFDerivAt.comp p
          ((hZ p hp).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ => turnFrame 1)
        (f₁ := ⇑frameVelocity ∘ turnPoint G Φ) hev, mfderiv_const] at hd
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 := congrFun hd (i + 1)
      show _ * inner ℝ _ ((show FrameSpace from
        mfderiv I₂ 𝓘(ℝ, FrameSpace) (turnPoint G Φ) p (v 0)).2.2 (i + 1)) = 0
      rw [show (show FrameSpace from mfderiv I₂ 𝓘(ℝ, FrameSpace) (turnPoint G Φ) p (v 0)).2.2
        (i + 1) = (0 : R3) from h0.symm, inner_zero_right, mul_zero]
    · exact hξ0 p hp
  have hξs : IsSmoothFormOn I₂ {p : M × M | p.1 ≠ p.2} ξ := fun p hp => by
    by_cases hpV : p ∈ V
    · exact IsSmoothFormOn.smul_fun_at hζ (fun q hq => hχ q (hne q hq.2)) p ⟨hpV, hp⟩
    · obtain ⟨Z, hZ0, hZo, hpZ⟩ := _root_.eventually_nhds_iff.1 (hξnear p hp hpV)
      exact (isSmoothFormOn_zero (U := Z)).congr hZo (fun q hq => hZ0 q hq) p hpZ
  set N : Set (M × M) := V ∩ interior {p | χ p = 1}
  have hGself : ∀ x, G (x, x) = 0 := fun x => by
    have := hanti (x, x)
    rw [Prod.swap_prod_mk] at this
    exact (smul_eq_zero.1 ((two_smul ℝ (G (x, x))).trans
      (eq_neg_iff_add_eq_zero.1 this))).resolve_left two_ne_zero
  have hG' : ∀ p ∈ V, ContMDiffAt I₂ 𝓘(ℝ, R3) ∞ (turnedDirection G Φ) p := fun p hp => by
    refine (contDiff_framePlace.contMDiff.contMDiffAt.comp p (hZ p hp)).congr_of_eventuallyEq ?_
    filter_upwards [hVo.mem_nhds hp] with q hq using (framePlace_turnPoint hq.1.2.2).symm
  refine ⟨N, ξ, hVo.inter isOpen_interior, fun p hp => ⟨hp.1.1.1, hp.1.1.2.1⟩,
    fun x hx => ⟨hVd x hx, mem_interior_iff_mem_nhds.2 (hχ_one x hx)⟩,
    fun p hp => ⟨hVs p hp.1, ?_⟩, fun p hp => hG' p hp.1,
    fun x _ => by rw [turnedDirection, hGself, map_zero], fun x hx v => ?_,
    fun p hp hne' h0 => hG0 p hp.1.1.1.2 hne' hp.1.1.2.1.1 hp.1.1.2.1.2
      ((LinearEquiv.map_eq_zero_iff _).1 h0),
    hξs, ?_, fun p hp => hξ0 p fun h => hp h.1.1.1, fun p hp => hξ0 p fun h => hp h.1.2.1,
    fun p hne' hp => hξnear p hne' fun h => hp.elim (fun h' => h' h.1.2.1.1) fun h' => h' h.1.2.1.2,
    hξK, fun p hp hne' => ?_⟩
  · refine interior_maximal (s := {p | χ p = 1}) (t := Prod.swap ⁻¹' interior {p | χ p = 1})
      (fun q (hq : q.swap ∈ interior {p | χ p = 1}) => ?_)
      (isOpen_interior.preimage continuous_swap) (by simpa using hp.2)
    show χ q = 1
    rw [← hχs]
    exact interior_subset (s := {p | χ p = 1}) hq
  · -- the differential on the diagonal
    set c : M → ℂ := fun y => meanTurn Φ (x, y)
    have hcs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ c x :=
      (contMDiffAt_meanTurn (hΦat _ hx) (hΦat _ hx) (hVd x hx).1.2.2).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have hGs : ContMDiffAt (𝓡 3) 𝓘(ℝ, R3) ∞ (fun y => G (x, y)) x :=
      (hG _ (hRd x hx)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    let Ψ : ℂ × R3 → R3 := fun q => Gauge.tubeCoord.symm (axisTurn q.1 (Gauge.tubeCoord q.2))
    have hev : (fun y => turnedDirection G Φ (x, y)) =ᶠ[𝓝 x] fun y => Ψ (c y, G (x, y)) := by
      filter_upwards [hcs.continuousAt.eventually_ne (show c x ≠ 0 from norm_ne_zero_iff.1
        (by rw [norm_meanTurn (hVd x hx).1.2.2]; norm_num))] with y hy
      exact Gauge.tubeCoord.injective ((tubeCoord_turnEquiv hy _).trans
        (Gauge.tubeCoord.apply_symm_apply _).symm)
    have hΨ : ContDiff ℝ ∞ Ψ :=
      Gauge.tubeCoord.symm.contDiff.comp ((contDiff_axisTurn.comp contDiff_fst).clm_apply
        (Gauge.tubeCoord.contDiff.comp contDiff_snd))
    have hΨd : ∀ (a : ℂ) (w : R3), fderiv ℝ Ψ (c x, (0 : R3)) (a, w) = Ψ (c x, w) := by
      intro a w
      have h1 : HasFDerivAt (fun q : ℂ × R3 => axisTurn q.1) (fderiv ℝ axisTurn (c x) ∘L
          ContinuousLinearMap.fst ℝ ℂ R3) (c x, (0 : R3)) :=
        HasFDerivAt.comp (f := fun q : ℂ × R3 => q.1) (c x, (0 : R3))
          (contDiff_axisTurn.differentiable (n := ∞) (by simp) (c x)).hasFDerivAt hasFDerivAt_fst
      have h2 := ((Gauge.tubeCoord.symm : (ℝ × ℂ) ≃L[ℝ] R3).hasFDerivAt.comp _
        (h1.clm_apply ((Gauge.tubeCoord : R3 ≃L[ℝ] ℝ × ℂ).hasFDerivAt.comp _ hasFDerivAt_snd)))
      rw [show fderiv ℝ Ψ (c x, (0 : R3)) = _ from h2.fderiv]
      simp [Ψ]
    have hd := congrArg (fun L : R3 →L[ℝ] R3 => L (turnFraming τ Φ x v))
      (((hΨ.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt).comp x
        (f := fun y => (c y, G (x, y))) ((hcs.prodMk_space hGs).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv
    rw [hev.mfderiv_eq]
    refine hd.trans ?_
    have hpair : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × R3) (fun y => (c y, G (x, y))) x _ :=
      ⟨(hcs.mdifferentiableAt (by simp)).hasMFDerivAt.1.prodMk
          (hGs.mdifferentiableAt (by simp)).hasMFDerivAt.1,
        (hcs.mdifferentiableAt (by simp)).hasMFDerivAt.2.prodMk
          (hGs.mdifferentiableAt (by simp)).hasMFDerivAt.2⟩
    rw [hpair.mfderiv]
    show fderiv ℝ Ψ (c x, G (x, x)) (_, _) = v
    rw [hGself, hΨd]
    have hv : mfderiv (𝓡 3) 𝓘(ℝ, R3) (fun y => G (x, y)) x (turnFraming τ Φ x v) =
        turnEquiv (Φ x) v := hdiag x hx _
    refine Gauge.tubeCoord.injective ?_
    show Gauge.tubeCoord (Gauge.tubeCoord.symm _) = _
    rw [Gauge.tubeCoord.apply_symm_apply]
    have hΦ0 : Φ x ≠ 0 := norm_ne_zero_iff.1 (by rw [hΦ1 x hx]; norm_num)
    obtain ⟨w, hw⟩ : ∃ w : R3,
        mfderiv (𝓡 3) 𝓘(ℝ, R3) (fun y => G (x, y)) x (turnFraming τ Φ x v) = w := ⟨_, rfl⟩
    show axisTurn (c x) (Gauge.tubeCoord (show R3 from
      mfderiv (𝓡 3) 𝓘(ℝ, R3) (fun y => G (x, y)) x (turnFraming τ Φ x v))) = _
    rw [hv, tubeCoord_turnEquiv hΦ0, ← ContinuousLinearMap.comp_apply, ← axisTurn_mul,
      show c x = starRingEnd ℂ (Φ x) from meanTurn_self (hΦ1 x hx), ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hΦ1 x hx]
    simp [axisTurn_apply]
  · funext p
    ext v
    rw [pullback_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
    show (χ p.swap • ζ p.swap) _ = -((χ p • ζ p) v)
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, hχs,
      ← smul_neg]
    by_cases hp : p ∈ V
    · refine congrArg (χ p • ·) ?_
      have hsw : MDifferentiableAt I₂ I₂ (Prod.swap : M × M → M × M) p :=
        mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
      have hz := (hZ _ (hVs p hp)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have h1 : turnPoint G Φ ∘ Prod.swap =ᶠ[𝓝 p] fun q =>
          ((turnPoint G Φ q).1, -(turnPoint G Φ q).2.1, (turnPoint G Φ q).2.2) :=
        Eventually.of_forall fun q => by simp [turnPoint, hanti, meanTurn_swap]
      have h2 := congrArg (fun A => A v) (pullback_rotationForm_neg
        ((hZ p hp).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) h1)
      rw [ContinuousAlternatingMap.neg_apply] at h2
      refine Eq.trans ?_ h2
      refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
      rw [mfderiv_comp p hz hsw]
      exact pullback_apply _ _ _ _
    · rw [hχ0 p (hg_out p hp), zero_smul, zero_smul]
  · have hp₀ : p ∈ V₀ := ⟨hp.1, hne'⟩
    have h := directionAngle_framePlace hV₀ (fun q hq => hZ q hq.1) (fun _ _ => rfl) hfr hq0 hp₀
    have hc : turnedDirection G Φ =ᶠ[𝓝 p] framePlace ∘ turnPoint G Φ := by
      filter_upwards [hVo.mem_nhds hp.1] with q hq using (framePlace_turnPoint hq.1.2.2).symm
    rw [directionAngle_congr hc, h]
    refine congrArg (directionAngle I₂ G p + ·) ?_
    refine (extDeriv_congr_of_eqOn (hV₀.inter isOpen_interior) (fun q hq => ?_)
      (show p ∈ V₀ ∩ interior {p | χ p = 1} from ⟨hp₀, hp.2⟩)).symm
    show χ q • ζ q = ζ q
    rw [show χ q = 1 from interior_subset (s := {p | χ p = 1}) hq.2, one_smul]

end Manifold3.KKT

end
