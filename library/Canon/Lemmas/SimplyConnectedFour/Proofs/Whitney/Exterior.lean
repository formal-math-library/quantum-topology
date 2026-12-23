/-
The exterior of the balls along the frontiers of Whitney discs.
-/
import Canon.Lemmas.Covering.BandRetract
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularCut
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Wedge

/-!
# The exterior of the balls along the discs

Models of finitely many Whitney discs with disjoint images of the neighbourhoods of the frontiers
carry small balls along the frontiers into the simply connected set `S`, the frontiers themselves
lying outside it.  Pushing the closed balls away from the frontiers onto their spheres retracts
`S` onto what is left when the balls are removed, so that this exterior is simply connected.  The
height of the ball is regular on the sphere, so the exterior is an oriented manifold with
boundary, and its boundary consists of the parts of the spheres in `S`.

## Main definitions

* `SimplyConnectedFour.exterior`: what is left of the set when the balls are removed.

## Main results

* `SimplyConnectedFour.eventually_exists_exterior`: the exterior for all small sizes.
* `SimplyConnectedFour.eventually_disjoint_closedWedge`: small balls miss a compact part of `S`.
-/

open Set Function Filter Topology Metric Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-! ### The sphere of one ball -/

/-- The function whose sublevel at zero, over the open disc, is the ball. -/
def ballExcess (δ : ℝ) (z : ℂ × ℂ) : ℝ :=
  discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 - δ * discHeight z.1

/-- It is smooth over the open disc. -/
theorem contDiffAt_ballExcess (δ : ℝ) {z : ℂ × ℂ} (hz : z.1 ∈ whitneyInterior) :
    ContDiffAt ℝ ∞ (ballExcess δ) z := by
  have hh : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => discHeight y.1) z :=
    (contDiffAt_discHeight hz).comp (f := Prod.fst) z contDiffAt_fst
  exact ((hh.pow 2).add (contDiffAt_snd.norm_sq ℝ)).sub (contDiffAt_const.mul hh)

/-- On the sphere of a small ball the differential does not vanish. -/
theorem fderiv_ballExcess_ne_zero {δ : ℝ} (hδ : δ < 1) {z : ℂ × ℂ}
    (hz : z.1 ∈ whitneyInterior) (h0 : ballExcess δ z = 0) :
    fderiv ℝ (ballExcess δ) z ≠ 0 := by
  intro hf
  obtain ⟨x, y⟩ := z
  obtain ⟨w, rfl⟩ : ∃ w, discPoint w = x := ⟨_, discPoint_discCoordinate hz⟩
  let G : ℂ × ℂ → ℝ := fun p => ballExcess δ (discPoint p.1, p.2)
  have hin : DifferentiableAt ℝ (fun p : ℂ × ℂ => (discPoint p.1, p.2)) (w, y) :=
    ((contDiff_discPoint.differentiable (by simp)).comp differentiable_fst).differentiableAt.prodMk
      differentiableAt_snd
  have hG : HasFDerivAt G (0 : ℂ × ℂ →L[ℝ] ℝ) (w, y) := by
    have h := ((contDiffAt_ballExcess δ hz).differentiableAt (by simp)).hasFDerivAt.comp (w, y)
      hin.hasFDerivAt
    rwa [hf, ContinuousLinearMap.zero_comp] at h
  have hline : ∀ u : ℂ × ℂ, HasDerivAt (fun s : ℝ => G ((w, y) + s • u)) 0 0 := fun u => by
    have hγ : HasDerivAt (fun s : ℝ => (w, y) + s • u) u 0 := by
      simpa only [id, one_smul] using
        HasDerivAt.const_add ((w, y) : ℂ × ℂ) (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
    have := hG.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    rwa [zero_apply] at this
  have hs : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := HasDerivAt.const_add 1 (hasDerivAt_id 0)
  have hH : discHeight (discPoint w) = (1 + ‖w‖ ^ 2)⁻¹ := discHeight_discPoint w
  have hHpos : 0 < (1 + ‖w‖ ^ 2)⁻¹ := by positivity
  -- in the direction of `y`
  have hy : y = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((1 + ‖w‖ ^ 2)⁻¹) ^ 2 + (1 + s) ^ 2 * ‖y‖ ^ 2 -
        δ * (1 + ‖w‖ ^ 2)⁻¹) (2 * ‖y‖ ^ 2) 0 := by
      refine (HasDerivAt.sub_const (δ * (1 + ‖w‖ ^ 2)⁻¹) (HasDerivAt.const_add
        (((1 + ‖w‖ ^ 2)⁻¹) ^ 2) (HasDerivAt.mul_const (HasDerivAt.pow hs 2)
          (‖y‖ ^ 2)))).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ => ((1 + ‖w‖ ^ 2)⁻¹) ^ 2 + (1 + s) ^ 2 * ‖y‖ ^ 2 -
        δ * (1 + ‖w‖ ^ 2)⁻¹) 0 0 := by
      refine (hline (0, y)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [G, ballExcess, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hH]
      rw [show y + s • y = (1 + s) • y by rw [add_smul, one_smul], norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    simpa using h1.unique h2
  have hH' : (1 + ‖w‖ ^ 2)⁻¹ = δ := by
    simp only [ballExcess, hy, norm_zero, hH] at h0
    nlinarith
  -- along the ray
  have h3 : HasDerivAt (fun s : ℝ => ((1 + (1 + s) ^ 2 * ‖w‖ ^ 2)⁻¹) ^ 2 -
      δ * (1 + (1 + s) ^ 2 * ‖w‖ ^ 2)⁻¹) (δ * (-(2 * ‖w‖ ^ 2) * δ ^ 2)) 0 := by
    have hp : HasDerivAt (fun s : ℝ => (1 + (1 + s) ^ 2 * ‖w‖ ^ 2)⁻¹)
        (-(2 * ‖w‖ ^ 2) * δ ^ 2) 0 := by
      refine (HasDerivAt.inv (HasDerivAt.const_add 1 (HasDerivAt.mul_const (HasDerivAt.pow hs 2)
        (‖w‖ ^ 2))) (show (1 : ℝ) + (1 + 0) ^ 2 * ‖w‖ ^ 2 ≠ 0 by positivity)).congr_deriv ?_
      rw [← hH']
      simp [div_eq_mul_inv, inv_pow]
    refine (HasDerivAt.sub (HasDerivAt.pow hp 2) (HasDerivAt.const_mul δ hp)).congr_deriv ?_
    simp only [add_zero, one_pow, one_mul, hH', Nat.cast_ofNat, pow_one,
      show (2 : ℕ) - 1 = 1 from rfl]
    ring
  have h4 : HasDerivAt (fun s : ℝ => ((1 + (1 + s) ^ 2 * ‖w‖ ^ 2)⁻¹) ^ 2 -
      δ * (1 + (1 + s) ^ 2 * ‖w‖ ^ 2)⁻¹) 0 0 := by
    refine (hline (w, 0)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [G, ballExcess, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
      discHeight_discPoint, hy, norm_zero]
    rw [show w + s • w = (1 + s) • w by rw [add_smul, one_smul], norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have h5 := h3.unique h4
  have hw : ‖w‖ ^ 2 = 0 := by
    rw [← hH'] at h5
    have hne : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
    simpa [hHpos.ne', hne] using h5
  rw [hw, add_zero, inv_one] at hH'
  exact hδ.ne hH'.symm

/-- A point of the closed ball off the sheets is over the open disc. -/
theorem mem_whitneyInterior_of_mem_closedWedge {δ : ℝ} {z : ℂ × ℂ} (hz : z ∈ closedWedge δ)
    (hs : z ∉ sheet ∪ sheet') : z.1 ∈ whitneyInterior := by
  by_contra hi
  have h := hz.2
  rw [discHeight_of_notMem hi] at h
  have h2 : z.2 = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    (le_antisymm (by simpa using h) (sq_nonneg _)))
  exact hs (edge_subset_sheets ⟨(mem_edge_or_mem_interior hz.1).resolve_right hi, h2⟩)

/-- Over the open disc there are no points of the sheets. -/
theorem notMem_sheets_of_fst_mem {z : ℂ × ℂ} (hz : z.1 ∈ whitneyInterior) :
    z ∉ sheet ∪ sheet' :=
  fun h => h.elim (fun h => hz.1.ne' h.1) fun h => hz.2.ne h.1

/-- **Pushing off the frontier.** A small closed ball less the frontier retracts onto its
sphere. -/
theorem exists_retraction_sphere {δ : ℝ} (hδ : δ < 1) :
    ∃ ρ : ℂ × ℂ → ℂ × ℂ, ContinuousOn ρ {z | z.1 ∈ whitneyInterior ∧ ballExcess δ z ≤ 0} ∧
      (∀ z : ℂ × ℂ, z.1 ∈ whitneyInterior → ballExcess δ z ≤ 0 →
        (ρ z).1 ∈ whitneyInterior ∧ ballExcess δ (ρ z) = 0) ∧
      ∀ z : ℂ × ℂ, z.1 ∈ whitneyInterior → ballExcess δ z = 0 → ρ z = z := by
  set K : Set (ℂ × ℂ) := {z | z.1 ∈ whitneyInterior ∧ ballExcess δ z ≤ 0} with hK
  -- the factor, the new coordinate
  let lam : ℂ × ℂ → ℝ := fun z => δ * discHeight z.1 / (discHeight z.1 ^ 2 + ‖z.2‖ ^ 2)
  let rad : ℂ × ℂ → ℝ := fun z => √((lam z * discHeight z.1)⁻¹ - 1) / ‖discCoordinate z.1‖
  have hfacts : ∀ z ∈ K, 0 < discHeight z.1 ∧ 0 < discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 ∧
      lam z * discHeight z.1 ∈ Icc (discHeight z.1) δ ∧ discCoordinate z.1 ≠ 0 := fun z hz => by
    have hh := discHeight_pos_iff.2 hz.1
    have hD : 0 < discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 := by positivity
    have h := hz.2
    simp only [ballExcess] at h
    have hd0 : 0 < δ := by nlinarith
    have hle : lam z * discHeight z.1 ∈ Icc (discHeight z.1) δ := by
      refine ⟨?_, ?_⟩
      · rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        nlinarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
        nlinarith [mul_nonneg hd0.le (sq_nonneg ‖z.2‖)]
    refine ⟨hh, hD, hle, fun hc => ?_⟩
    have : discHeight z.1 = 1 := by rw [discHeight_of_mem hz.1, hc]; simp
    linarith [hle.1, hle.2]
  have hhc : ContinuousOn (fun z : ℂ × ℂ => discHeight z.1) K := fun z hz =>
    ((contDiffAt_discHeight hz.1).continuousAt.comp (f := Prod.fst)
      continuousAt_fst).continuousWithinAt
  have hwc : ContinuousOn (fun z : ℂ × ℂ => discCoordinate z.1) K := fun z hz =>
    ((contDiffAt_discCoordinate hz.1).continuousAt.comp (f := Prod.fst)
      continuousAt_fst).continuousWithinAt
  have hlam : ContinuousOn lam K :=
    (continuousOn_const.mul hhc).div ((hhc.pow 2).add (continuous_snd.norm.pow 2).continuousOn)
      fun z hz => (hfacts z hz).2.1.ne'
  refine ⟨fun z => (discPoint (rad z • discCoordinate z.1), lam z • z.2), ?_,
    fun z hz hz' => ⟨discPoint_mem _, ?_⟩, fun z hz hz' => ?_⟩
  · have hrad : ContinuousOn rad K :=
      (Real.continuous_sqrt.comp_continuousOn (((hlam.mul hhc).inv₀ fun z hz =>
        ((hfacts z hz).1.trans_le (hfacts z hz).2.2.1.1).ne').sub continuousOn_const)).div
          hwc.norm fun z hz => norm_ne_zero_iff.2 (hfacts z hz).2.2.2
    exact (contDiff_discPoint.continuous.comp_continuousOn (hrad.smul hwc)).prodMk
      (hlam.smul continuous_snd.continuousOn)
  · obtain ⟨hh, hD, hle, hw⟩ := hfacts z ⟨hz, hz'⟩
    have hT : 0 < lam z * discHeight z.1 := hh.trans_le hle.1
    have h1 : 0 ≤ (lam z * discHeight z.1)⁻¹ - 1 :=
      sub_nonneg.2 ((one_le_inv₀ hT).2 (hle.2.trans hδ.le))
    have hn : ‖rad z • discCoordinate z.1‖ ^ 2 = (lam z * discHeight z.1)⁻¹ - 1 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw), Real.sq_sqrt h1]
    simp only [ballExcess]
    rw [discHeight_discPoint, hn, add_sub_cancel, inv_inv, norm_smul, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    simp only [lam]
    field_simp
    ring
  · obtain ⟨hh, hD, -, hw⟩ := hfacts z ⟨hz, hz'.le⟩
    have hl : lam z = 1 := by
      simp only [ballExcess] at hz'
      simp only [lam]
      rw [div_eq_one_iff_eq hD.ne']
      linarith
    have hr : rad z = 1 := by
      simp only [rad, hl, one_mul, discHeight_of_mem hz, inv_inv, add_sub_cancel_left,
        Real.sqrt_sq (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.2 hw)
    simp only [hl, hr, one_smul, discPoint_discCoordinate hz]

/-! ### The exterior -/

variable {X : ClosedFour} {S : Set X.carrier} {κ : Type} {F G : κ → SphereModel → X.carrier}
  {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)} {δ : ℝ}

/-- What is left of the set when the balls are removed. -/
def exterior (S : Set X.carrier) (Φ : κ → ℂ × ℂ → X.carrier) (δ : ℝ) : Set X.carrier :=
  S \ ⋃ k, Φ k '' wedge δ

variable (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
include hΦ

/-- The models are continuous near the frontiers. -/
theorem continuousOn_models (k : κ) : ContinuousOn (Φ k) (U k) := fun z hz =>
  ((hΦ k).isLocalDiffeomorphAt z
    ((hΦ k).subset hz)).contMDiffAt.continuousAt.continuousWithinAt

/-- The image of a closed ball is compact. -/
theorem isCompact_image_closedWedge (hδ : 0 ≤ δ) (hcap : ∀ k, closedWedge δ ⊆ U k) (k : κ) :
    IsCompact (Φ k '' closedWedge δ) :=
  (isCompact_closedWedge hδ).image_of_continuousOn ((continuousOn_models hΦ k).mono (hcap k))

/-- A point of `S` on a closed ball comes from over the open disc. -/
theorem fst_mem_of_apply_mem (hcap : ∀ k, closedWedge δ ⊆ U k) {k : κ} {z : ℂ × ℂ}
    (hz : z ∈ closedWedge δ) (hzS : Φ k z ∈ S) : z.1 ∈ whitneyInterior :=
  mem_whitneyInterior_of_mem_closedWedge hz
    (((hΦ k).mem_iff z ((hΦ k).subset (hcap k hz))).1 hzS)

/-- Small balls lie near all frontiers and have size less than one. -/
theorem eventually_closedWedge_subset [Finite κ] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 ∧ ∀ k, closedWedge δ ⊆ U k := by
  choose δ₀ hδ₀ hsub using fun k =>
    exists_closedWedge_subset (hΦ k).isOpen_nhd (hΦ k).edge_subset
  have hall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 ∧ ∀ k, δ ≤ δ₀ k :=
    (eventually_lt_nhds one_pos).and
      (eventually_all.2 fun k => eventually_le_nhds (hδ₀ k))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hall] with δ hpos h
  exact ⟨hpos, h.1, fun k => hsub k δ (mem_Ioi.1 hpos).le (h.2 k)⟩

/-- **Small balls miss a compact part of the set.** -/
theorem eventually_disjoint_closedWedge [Finite κ] {C : Set X.carrier} (hC : IsCompact C)
    (hCS : C ⊆ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, Disjoint C (Φ k '' closedWedge δ) := by
  refine eventually_all.2 fun k => ?_
  have hV : IsOpen (U k ∩ Φ k ⁻¹' Cᶜ) :=
    (continuousOn_models hΦ k).isOpen_inter_preimage (hΦ k).isOpen_nhd hC.isClosed.isOpen_compl
  obtain ⟨δ₀, hδ₀, hsub⟩ := exists_closedWedge_subset hV fun z hz =>
    ⟨(hΦ k).edge_subset hz, fun hzC => ((hΦ k).mem_iff z ((hΦ k).subset ((hΦ k).edge_subset
      hz))).1 (hCS hzC) (edge_subset_sheets hz)⟩
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
  refine disjoint_right.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (hsub δ hδ.1.le hδ.2 hz).2

variable (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k)) (hcap : ∀ k, closedWedge δ ⊆ U k)
include hdisj hcap

/-- Near the sphere of a ball the exterior is where the excess is not negative. -/
theorem apply_mem_exterior_iff {k : κ} {z : ℂ × ℂ} (hzU : z ∈ U k)
    (hz : z.1 ∈ whitneyInterior) : Φ k z ∈ exterior S Φ δ ↔ 0 ≤ ballExcess δ z := by
  refine ⟨fun h => not_lt.1 fun hlt =>
    h.2 (mem_iUnion.2 ⟨k, z, ⟨hz, sub_neg.1 hlt⟩, rfl⟩), fun h => ?_⟩
  refine ⟨((hΦ k).mem_iff z ((hΦ k).subset hzU)).2 (notMem_sheets_of_fst_mem hz), fun hb => ?_⟩
  obtain ⟨j, v, hv, hvz⟩ := mem_iUnion.1 hb
  have hvU := hcap j (wedge_subset_closedWedge δ hv)
  rcases eq_or_ne j k with rfl | hjk
  · rw [(hΦ j).injOn hvU hzU hvz] at hv
    exact h.not_gt (sub_neg.2 hv.2)
  · exact disjoint_left.1 (hdisj hjk) ⟨v, hvU, hvz⟩ ⟨z, hzU, rfl⟩

/-- The exterior is a neighbourhood of its points off the spheres only. -/
theorem exterior_mem_nhds_iff [Finite κ] (hS : IsOpen S) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    {x : X.carrier} (hx : x ∈ exterior S Φ δ) :
    exterior S Φ δ ∈ 𝓝 x ↔ x ∉ ⋃ k, Φ k '' (closedWedge δ \ wedge δ) := by
  refine ⟨fun h hs => ?_, fun h => ?_⟩
  · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hs
    have hzU := hcap k hz.1
    have hi := fst_mem_of_apply_mem hΦ hcap hz.1 hx.1
    have h0 : ballExcess δ z = 0 := le_antisymm (sub_nonpos.2 hz.1.2)
      (not_lt.1 fun hlt => hz.2 ⟨hi, sub_neg.1 hlt⟩)
    refine fderiv_ballExcess_ne_zero hδ1 hi h0 (IsLocalMin.fderiv_eq_zero ?_)
    filter_upwards [(hΦ k).isOpen_nhd.mem_nhds hzU,
      (isOpen_whitneyInterior.preimage continuous_fst).mem_nhds hi,
      ((hΦ k).isLocalDiffeomorphAt z
        ((hΦ k).subset hzU)).contMDiffAt.continuousAt.preimage_mem_nhds h] with w hwU hwi hwK
    rw [h0]
    exact (apply_mem_exterior_iff hΦ hdisj hcap hwU hwi).1 hwK
  · have hc : x ∉ ⋃ k, Φ k '' closedWedge δ := fun hc => by
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hc
      exact h (mem_iUnion.2 ⟨k, z, ⟨hz, fun hw => hx.2 (mem_iUnion.2 ⟨k, z, hw, rfl⟩)⟩, rfl⟩)
    filter_upwards [hS.mem_nhds hx.1, (isClosed_iUnion_of_finite fun k =>
      (isCompact_image_closedWedge hΦ hδ hcap k).isClosed).isOpen_compl.mem_nhds hc] with y hyS hy
    exact ⟨hyS, fun hb => hy ((iUnion_mono fun k => image_mono (wedge_subset_closedWedge δ)) hb)⟩

/-- At a point of a sphere the exterior is cut out by a regular function. -/
theorem exists_regular_level {k : κ} {z : ℂ × ℂ} (hδ1 : δ < 1) (hzU : z ∈ U k)
    (hi : z.1 ∈ whitneyInterior) (h0 : ballExcess δ z = 0) :
    ∃ (h : X.carrier → ℝ) (O : Set X.carrier), O ∈ 𝓝 (Φ k z) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ h O ∧ h (Φ k z) = 0 ∧
      mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) h (Φ k z) ≠ 0 ∧
      ∀ y ∈ O, y ∈ exterior S Φ δ ↔ 0 ≤ h y := by
  obtain ⟨e, hze, heq⟩ := (hΦ k).isLocalDiffeomorphAt z ((hΦ k).subset hzU)
  have htgt : Φ k z ∈ e.target := heq hze ▸ e.map_source hze
  have hinv : e.symm (Φ k z) = z := by
    rw [heq hze]
    exact e.left_inv hze
  have hsymm : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target := e.contMDiffOn_invFun
  let O : Set X.carrier := e.target ∩ e.symm ⁻¹' (U k ∩ Prod.fst ⁻¹' whitneyInterior)
  have hh : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (ballExcess δ ∘ e.symm) O := fun y hy =>
    (contDiffAt_ballExcess δ (z := e.symm y) hy.2.2).contMDiffAt.comp_contMDiffWithinAt y
      (hsymm.mono inter_subset_left y hy)
  have hO : O ∈ 𝓝 (Φ k z) := by
    refine inter_mem (e.open_target.mem_nhds htgt) ?_
    refine (hsymm.continuousOn.continuousAt (e.open_target.mem_nhds htgt)).preimage_mem_nhds ?_
    rw [hinv]
    exact ((hΦ k).isOpen_nhd.inter
      (isOpen_whitneyInterior.preimage continuous_fst)).mem_nhds ⟨hzU, hi⟩
  refine ⟨ballExcess δ ∘ e.symm, O, hO, hh, by rw [comp_apply, hinv, h0], fun hm => ?_,
    fun y hy => ?_⟩
  · refine fderiv_ballExcess_ne_zero hδ1 hi h0 ?_
    have hev : ballExcess δ =ᶠ[𝓝 z] (ballExcess δ ∘ e.symm) ∘ Φ k := by
      filter_upwards [e.open_source.mem_nhds hze] with w hw
      rw [comp_apply, comp_apply, heq hw]
      exact congrArg _ (e.left_inv hw).symm
    rw [← mfderiv_eq_fderiv, hev.mfderiv_eq, mfderiv_comp z
      ((hh.contMDiffAt hO).mdifferentiableAt (by simp))
      (((hΦ k).isLocalDiffeomorphAt z ((hΦ k).subset hzU)).contMDiffAt.mdifferentiableAt
        (by simp)), hm]
    exact ContinuousLinearMap.zero_comp _
  · have hy' : Φ k (e.symm y) = y :=
      (heq (e.map_target hy.1)).trans (e.right_inv hy.1)
    conv_lhs => rw [← hy']
    exact apply_mem_exterior_iff hΦ hdisj hcap hy.2.1 hy.2.2

/-- **Simple connectivity.** Pushing the balls away from the frontiers retracts `S` onto the
exterior. -/
theorem simplyConnectedSpace_exterior [Finite κ] [SimplyConnectedSpace ↥S] (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) : SimplyConnectedSpace ↥(exterior S Φ δ) := by
  classical
  obtain ⟨ρ, hρc, hρmem, hρid⟩ := exists_retraction_sphere hδ1
  have hemb : ∀ k, IsClosedEmbedding ((closedWedge δ).domRestrict (Φ k)) := fun k => by
    have := isCompact_iff_compactSpace.1 (isCompact_closedWedge hδ)
    exact Continuous.isClosedEmbedding ((continuousOn_models hΦ k).mono (hcap k)).domRestrict
      (injOn_iff_injective.1 ((hΦ k).injOn.mono (hcap k)))
  let piece : κ → Set ↥S := fun k =>
    {x | (x : X.carrier) ∈ range ((closedWedge δ).domRestrict (Φ k))}
  let K : Set ↥S := {x | (x : X.carrier) ∈ exterior S Φ δ}
  -- the point of a piece in its model
  let pre : ∀ k, piece k → closedWedge δ := fun k x =>
    (hemb k).toHomeomorph.symm ⟨((x : ↥S) : X.carrier), x.2⟩
  have hpre : ∀ k (x : piece k), Φ k (pre k x) = ((x : ↥S) : X.carrier) := fun k x =>
    congrArg Subtype.val
      ((hemb k).toHomeomorph.apply_symm_apply ⟨((x : ↥S) : X.carrier), x.2⟩)
  have hprei : ∀ k (x : piece k), (pre k x : ℂ × ℂ).1 ∈ whitneyInterior ∧
      ballExcess δ (pre k x) ≤ 0 := fun k x =>
    ⟨fst_mem_of_apply_mem hΦ hcap (pre k x).2 (by rw [hpre]; exact (x : ↥S).2),
      sub_nonpos.2 (pre k x).2.2⟩
  have hpushU : ∀ k (x : piece k), ρ (pre k x) ∈ U k := fun k x => by
    obtain ⟨h1, h2⟩ := hρmem _ (hprei k x).1 (hprei k x).2
    exact hcap k ⟨whitneyInterior_subset h1, sub_nonpos.1 h2.le⟩
  let R : ↥S → X.carrier := fun x =>
    if h : ∃ k, x ∈ piece k then Φ h.choose (ρ (pre h.choose ⟨x, h.choose_spec⟩)) else x
  have hRg : ∀ k (x : piece k), R x = Φ k (ρ (pre k x)) := by
    rintro k ⟨x, hx⟩
    have h : ∃ j, x ∈ piece j := ⟨k, hx⟩
    have hjk : h.choose = k := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne)
        ⟨_, hcap _ (pre h.choose ⟨x, h.choose_spec⟩).2, hpre _ ⟨x, h.choose_spec⟩⟩
        ⟨_, hcap _ (pre k ⟨x, hx⟩).2, hpre _ ⟨x, hx⟩⟩
    have hgen : ∀ j, j = k → ∀ hj : x ∈ piece j,
        Φ j (ρ (pre j ⟨x, hj⟩)) = Φ k (ρ (pre k ⟨x, hx⟩)) := by
      rintro j rfl hj
      rfl
    show (if h : ∃ j, x ∈ piece j then _ else _) = _
    rw [dif_pos h]
    exact hgen _ hjk _
  have hRK : ∀ x ∈ K, R x = x := fun x hx => by
    by_cases h : ∃ k, x ∈ piece k
    · obtain ⟨k, hk⟩ := h
      have h0 : ballExcess δ (pre k ⟨x, hk⟩) = 0 := le_antisymm (hprei k ⟨x, hk⟩).2
        ((apply_mem_exterior_iff hΦ hdisj hcap (hcap k (pre k ⟨x, hk⟩).2)
          (hprei k ⟨x, hk⟩).1).1 (by rw [hpre]; exact hx))
      rw [hRg k ⟨x, hk⟩, hρid _ (hprei k ⟨x, hk⟩).1 h0, hpre]
    · exact dif_neg h
  have hcover : ∀ x : ↥S, x ∈ K ∨ ∃ k, x ∈ piece k := fun x => by
    by_cases h : (x : X.carrier) ∈ ⋃ k, Φ k '' wedge δ
    · obtain ⟨k, z, hz, hzx⟩ := mem_iUnion.1 h
      exact Or.inr ⟨k, ⟨z, wedge_subset_closedWedge δ hz⟩, hzx⟩
    · exact Or.inl ⟨x.2, h⟩
  have hRmem : ∀ x, R x ∈ exterior S Φ δ := fun x => by
    rcases hcover x with h | ⟨k, hk⟩
    · rw [hRK x h]; exact h
    · obtain ⟨h1, h2⟩ := hρmem _ (hprei k ⟨x, hk⟩).1 (hprei k ⟨x, hk⟩).2
      rw [hRg k ⟨x, hk⟩]
      exact (apply_mem_exterior_iff hΦ hdisj hcap (hpushU k _) h1).2 h2.ge
  have hRc : Continuous R := by
    let A : Option κ → Set ↥S := fun o => o.elim K piece
    refine (locallyFinite_of_finite A).continuous (eq_univ_of_forall fun x => mem_iUnion.2 ?_)
      (fun o => ?_) fun o => ?_
    · rcases hcover x with h | ⟨k, hk⟩
      · exact ⟨none, h⟩
      · exact ⟨some k, hk⟩
    · rcases o with - | k
      · have hopen : IsOpen (⋃ k, Φ k '' wedge δ) := isOpen_iUnion fun k =>
          isOpen_iff_mem_nhds.2 fun _ ⟨z, hz, hzx⟩ => hzx ▸ by
            have hzN := (hΦ k).subset (hcap k (wedge_subset_closedWedge δ hz))
            obtain ⟨e, hze, heq⟩ := (hΦ k).isLocalDiffeomorphAt z hzN
            refine mem_of_superset ((e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
              (e.open_source.inter (isOpen_wedge δ)) inter_subset_left).mem_nhds
                ⟨z, ⟨hze, hz⟩, (heq hze).symm⟩) ?_
            rintro _ ⟨w, ⟨hw, hwb⟩, rfl⟩
            exact ⟨w, hwb, heq hw⟩
        have : (A none : Set ↥S) = (Subtype.val ⁻¹' (⋃ k, Φ k '' wedge δ))ᶜ :=
          Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
        rw [this]
        exact (hopen.preimage continuous_subtype_val).isClosed_compl
      · exact (hemb k).isClosed_range.preimage continuous_subtype_val
    · rcases o with - | k
      · exact continuous_subtype_val.continuousOn.congr hRK
      · rw [continuousOn_iff_continuous_domRestrict]
        have hp : Continuous fun x : piece k => (pre k x : ℂ × ℂ) :=
          continuous_subtype_val.comp ((hemb k).toHomeomorph.symm.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
        exact Continuous.congr ((continuousOn_models hΦ k).comp_continuous
          (hρc.comp_continuous hp fun x => hprei k x) fun x => hpushU k x) fun x => (hRg k x).symm
  have hret : K.IsRetractOf univ := ⟨subset_univ _, fun x => ⟨R x, (hRmem x).1⟩,
    continuousOn_univ.2 (hRc.subtype_mk _), fun x _ => hRmem x,
    fun x hx => Subtype.ext (hRK x hx)⟩
  let e : ↥K ≃ₜ ↥(exterior S Φ δ) :=
    { toFun := fun x => ⟨(x.1 : X.carrier), x.2⟩
      invFun := fun y => ⟨⟨(y : X.carrier), y.2.1⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have := hret.isSimplyConnected.simplyConnectedSpace
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

omit hcap in
/-- **The exterior for small sizes.** It is simply connected and an oriented manifold with
boundary the spheres in `S`; maps into it are smooth as soon as they are smooth into `X`. -/
theorem eventually_exists_exterior [Finite κ] (hS : IsOpen S) [SimplyConnectedSpace ↥S] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 ∧ (∀ k, closedWedge δ ⊆ U k) ∧
      SimplyConnectedSpace ↥(exterior S Φ δ) ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) ↥(exterior S Φ δ))
        (_ : IsManifold (𝓡∂ 4) ∞ ↥(exterior S Φ δ))
        (o : Manifold.Orientation (𝓡∂ 4) ↥(exterior S Φ δ)),
        ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : ↥(exterior S Φ δ) → X.carrier) ∧
        o.Preserves X.orientation (Subtype.val : ↥(exterior S Φ δ) → X.carrier) ∧
        (∀ x : ↥(exterior S Φ δ), (𝓡∂ 4).IsBoundaryPoint x ↔
          (x : X.carrier) ∈ ⋃ k, Φ k '' (closedWedge δ \ wedge δ)) ∧
        (∀ x : ↥(exterior S Φ δ), exterior S Φ δ ∈ 𝓝 (x : X.carrier) ↔
          (x : X.carrier) ∉ ⋃ k, Φ k '' (closedWedge δ \ wedge δ)) ∧
        ∀ {E' H' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
          {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
          {f : Y → ↥(exterior S Φ δ)} {s : Set Y} {y : Y},
          ContMDiffWithinAt J (𝓡∂ 4) ∞ (Subtype.val ∘ f) s y →
            ContMDiffWithinAt J (𝓡∂ 4) ∞ f s y := by
  filter_upwards [eventually_closedWedge_subset hΦ] with δ ⟨hδ, hδ1, hcap⟩
  have hnhds : ∀ x : ↥(exterior S Φ δ), exterior S Φ δ ∈ 𝓝 (x : X.carrier) ↔
      (x : X.carrier) ∉ ⋃ k, Φ k '' (closedWedge δ \ wedge δ) := fun x =>
    exterior_mem_nhds_iff hΦ hdisj hcap hS hδ.le hδ1 x.2
  have hK : ∀ x ∈ exterior S Φ δ, exterior S Φ δ ∈ 𝓝 x ∨ (𝓡∂ 4).IsInteriorPoint x ∧
      ∃ (h : X.carrier → ℝ) (O : Set X.carrier), O ∈ 𝓝 x ∧
        ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ h O ∧ h x = 0 ∧ mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) h x ≠ 0 ∧
        ∀ y ∈ O, y ∈ exterior S Φ δ ↔ 0 ≤ h y := fun x hx => by
    by_cases hs : x ∈ ⋃ k, Φ k '' (closedWedge δ \ wedge δ)
    · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hs
      have hi := fst_mem_of_apply_mem hΦ hcap hz.1 hx.1
      exact Or.inr ⟨HandleCalculus.Wall.isInteriorPoint _,
        exists_regular_level hΦ hdisj hcap hδ1 (hcap k hz.1) hi
          (le_antisymm (sub_nonpos.2 hz.1.2) (not_lt.1 fun hlt => hz.2 ⟨hi, sub_neg.1 hlt⟩))⟩
    · exact Or.inl ((exterior_mem_nhds_iff hΦ hdisj hcap hS hδ.le hδ1 hx).2 hs)
  obtain ⟨cs, hm, hval, hbij, hbd, hmaps⟩ := Manifold.exists_manifold_cut hK
  refine ⟨hδ1, hcap, simplyConnectedSpace_exterior hΦ hdisj hcap hδ.le hδ1, cs, hm,
    X.orientation.comap Subtype.val (hval.of_le (by simp)) hbij, hval,
    Manifold.Orientation.preserves_comap _ _ _ _, fun x => ?_, hnhds, hmaps⟩
  rw [hbd, hnhds, not_not, or_iff_right]
  exact fun hb => ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
    (HandleCalculus.Wall.isInteriorPoint _)

end SimplyConnectedFour
