/-
The side of an arc of a plane diagram towards the unbounded region.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Basic

/-!
# The side of an arc towards the unbounded region

At a point of a plane diagram that is no crossing the points a little to the right of the curve,
in whatever direction, lie in one region of the complement.  The side is outer if this region is
unbounded.  A homeomorphism of the plane with a positive differential at the point carries an
outer side to an outer side.

## Main definitions and results

* `LowDimensionalTopology.traceSet`: the union of the curves of a diagram.
* `LowDimensionalTopology.IsOuterSide`: the right side, for a direction of the curve, is outer.
* `LowDimensionalTopology.exists_right_region`: the connected region on one side.
* `LowDimensionalTopology.IsOuterSide.eventually`: every path leaving to that side enters the unbounded
  region.
* `LowDimensionalTopology.IsOuterSide.image`: images under homeomorphisms of the plane.
-/

open Set Filter Topology Diagram Diagram.PlaneDiagram
open scoped ContDiff

noncomputable section

namespace LowDimensionalTopology

variable {k : ℕ}

/-- The union of the curves of a plane diagram. -/
def traceSet (D : PlaneDiagram k) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ i t, D i t = x}

/-- The component of the point `x` in the complement of `K` is unbounded. -/
def UnboundedOff (K : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)

/-- The side to the right of `σ` times the velocity of `D i` at the time `s`, a time of no
crossing, lies in the unbounded region of the complement of the diagram. -/
def IsOuterSide (D : PlaneDiagram k) (i : Fin k) (s σ : ℝ) : Prop :=
  D i s ∉ D.crossings ∧ ∃ u, planeDet (σ • deriv (D i) s) u < 0 ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, UnboundedOff (traceSet D) (D i s + ε • u)

/-- Two points of a connected set off `K` lie in one component. -/
theorem unboundedOff_congr {K S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsPreconnected S)
    (hSK : Disjoint S K) {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) (hy : y ∈ S)
    (h : UnboundedOff K x) : UnboundedOff K y := by
  have hy' : y ∈ connectedComponentIn Kᶜ x :=
    hS.subset_connectedComponentIn hx (disjoint_left.1 hSK) hy
  rwa [UnboundedOff, ← connectedComponentIn_eq hy']

/-- The points of a diagram near a point of no crossing lie on one short arc. -/
private theorem exists_nhds_short_arc (D : PlaneDiagram k) (i : Fin k) (s : ℝ)
    (hs : D i s ∉ D.crossings) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O ∈ 𝓝 (D i s), ∀ j t, D j t ∈ O → ∃ a, |a| < δ ∧ D j t = D i (s + a) := by
  let K' : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ j, D j '' (Icc 0 (2 * Real.pi) ∩ {t | ¬ InArc i (s - δ) (s + δ) j t})
  have hK' : IsClosed K' := by
    refine isClosed_iUnion_of_finite fun j => ((IsCompact.inter_right isCompact_Icc ?_).image
      (D.contDiff j).continuous).isClosed
    refine isClosed_compl_iff.2 ?_
    have : {t : ℝ | InArc i (s - δ) (s + δ) j t} =
        ⋃ m : ℤ, if j = i then (fun t : ℝ => t + m * (2 * Real.pi)) ⁻¹' Ioo (s - δ) (s + δ)
          else ∅ := by
      ext t
      by_cases hj : j = i <;> simp [InArc, hj, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    show IsOpen {t : ℝ | InArc i (s - δ) (s + δ) j t}
    rw [this]
    refine isOpen_iUnion fun m => ?_
    split
    · exact isOpen_Ioo.preimage (continuous_id.add continuous_const)
    · exact isOpen_empty
  have hp : D i s ∉ K' := by
    simp only [K', mem_iUnion, not_exists]
    rintro j ⟨t, ⟨-, ht⟩, he⟩
    by_cases hsame : SameParam i j s t
    · obtain ⟨rfl, m, hm⟩ := hsame
      exact ht ⟨rfl, m, by constructor <;> linarith⟩
    · exact hs ⟨i, j, s, t, rfl, he, hsame⟩
  refine ⟨K'ᶜ, hK'.isOpen_compl.mem_nhds hp, fun j t ht => ?_⟩
  have harc : InArc i (s - δ) (s + δ) j t := by
    by_contra hnot
    refine ht (mem_iUnion.2 ⟨j, toIcoMod Real.two_pi_pos 0 t, ⟨?_, ?_⟩, ?_⟩)
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      exact ⟨h.1, by linarith [h.2]⟩
    · rintro ⟨hj, m, hm⟩
      refine hnot ⟨hj, m - toIcoDiv Real.two_pi_pos 0 t, ?_⟩
      convert hm using 1
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    · rw [toIcoMod, zsmul_eq_mul]
      exact (D.periodic j).sub_int_mul_eq _
  obtain ⟨rfl, m, hm⟩ := harc
  refine ⟨t + m * (2 * Real.pi) - s, abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
  rw [add_sub_cancel]
  exact ((D.periodic j).int_mul m t).symm

/-- **One side of a simple point.**  At a point of no crossing there is a connected set off the
diagram which every path leaving the point to the right of `σ` times the velocity enters. -/
theorem exists_right_region (D : PlaneDiagram k) (i : Fin k) (s : ℝ) (hs : D i s ∉ D.crossings)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected S ∧ Disjoint S (traceSet D) ∧
      ∀ (c : ℝ → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
        HasDerivAt c u 0 → c 0 = D i s → planeDet (σ • deriv (D i) s) u < 0 →
          ∀ᶠ ε : ℝ in 𝓝[>] 0, c ε ∈ S := by
  set d : EuclideanSpace ℝ (Fin 2) := deriv (D i) s
  let N : EuclideanSpace ℝ (Fin 2) := σ • !₂[-d 1, d 0]
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N
  have hd2 : 0 < d 0 * d 0 + d 1 * d 1 := by
    rcases em (d 0 = 0) with h0 | h0
    · have h1 : d 1 ≠ 0 := fun h1 => D.deriv_ne_zero i s (by
        ext j; fin_cases j <;> [exact h0; exact h1])
      rw [h0]
      simpa using mul_self_pos.2 h1
    · exact lt_of_lt_of_le (mul_self_pos.2 h0) (le_add_of_nonneg_right (mul_self_nonneg _))
  have hLdet : ∀ w : ℝ × ℝ,
      planeDet (σ • d) (L w) = w.2 * (σ * σ * (d 0 * d 0 + d 1 * d 1)) := fun w => by
    simp [L, N, planeDet]
    ring
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have h2 : w.2 = 0 := by
      have h := hLdet w
      rw [hw] at h
      simp only [planeDet, PiLp.zero_apply, mul_zero, sub_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_right
        (mul_ne_zero (mul_ne_zero hσ hσ) hd2.ne')
    have h1 : w.1 • d = 0 := by simpa [L, h2] using hw
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_right (D.deriv_ne_zero i s)) h2
  let Le : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hLinj
      (by simp)).toContinuousLinearEquiv
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun w => D i (s + w.1) + w.2 • N
  have hF : ContDiff ℝ ∞ F :=
    ((D.contDiff i).comp (contDiff_const.add contDiff_fst)).add (contDiff_snd.smul contDiff_const)
  have hF0 : F 0 = D i s := by simp [F]
  have hLe : (Le : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = L :=
    ContinuousLinearMap.ext fun w => rfl
  have hFd : HasStrictFDerivAt F (Le : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    refine hF.contDiffAt.hasStrictFDerivAt' ?_ (by simp)
    have hD : HasDerivAt (D i) d (s + (0 : ℝ × ℝ).1) := by
      simpa [d] using ((D.contDiff i).differentiable (by simp) s).hasDerivAt
    exact ((hD.hasFDerivAt.comp (0 : ℝ × ℝ) (hasFDerivAt_fst.const_add s)).add
      (hasFDerivAt_snd.smul_const N)).congr_fderiv (by rw [hLe]; ext <;> simp [L])
  set e := hFd.toOpenPartialHomeomorph F with he
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 e.open_source 0
    hFd.mem_toOpenPartialHomeomorph_source
  obtain ⟨O, hO, harc⟩ := exists_nhds_short_arc D i s hs (half_pos hη₀)
  obtain ⟨η₁, hη₁, hη₁O⟩ := Metric.eventually_nhds_iff.1
    (hF.continuous.continuousAt.eventually (hF0.symm ▸ hO : ∀ᶠ y in 𝓝 (F 0), y ∈ O))
  set η : ℝ := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  let Q : Set (ℝ × ℝ) := Ioo (-η) η ×ˢ Ioo (-η) 0
  have hQ : ∀ w ∈ Q, dist w 0 < η ∧ w.2 ≠ 0 := fun w hw => by
    refine ⟨?_, hw.2.2.ne⟩
    simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
    exact ⟨⟨hw.1.1, hw.1.2⟩, ⟨hw.2.1, hw.2.2.trans hη⟩⟩
  refine ⟨F '' Q, (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hF.continuous.continuousOn,
    disjoint_left.2 ?_, fun c u hc hc0 hu => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ ⟨j, t, hjt⟩
    obtain ⟨hdist, hne⟩ := hQ w hw
    obtain ⟨a, ha, hjt'⟩ := harc j t
      (hjt.symm ▸ hη₁O (hdist.trans_le (min_le_right _ _)))
    have hw' : w ∈ e.source := hball (Metric.mem_ball.2 (hdist.trans_le (min_le_left _ _)))
    have ha' : ((a, 0) : ℝ × ℝ) ∈ e.source := hball (by
      simp [Metric.mem_ball, Prod.norm_def, ha.trans (half_lt_self hη₀)])
    have heq : e w = e (a, 0) := by
      rw [he, hFd.toOpenPartialHomeomorph_coe, ← hjt, hjt']
      simp [F]
    exact hne (congrArg Prod.snd (e.injOn hw' ha' heq))
  · have hinv : HasStrictFDerivAt (hFd.localInverse F Le 0)
        (Le.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (D i s) := hF0 ▸ hFd.to_localInverse
    set G := hFd.localInverse F Le 0
    have hGc : HasDerivAt (fun ε => G (c ε)) (Le.symm u) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := c)
        (hc0.symm ▸ hinv.hasFDerivAt : HasFDerivAt G
          (Le.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (c 0)) hc
    have hG0 : G (c 0) = 0 := by
      rw [hc0, ← hF0]
      exact hFd.localInverse_apply_image
    have hsnd : (Le.symm u).2 < 0 := by
      have h := hLdet (Le.symm u)
      rw [show L (Le.symm u) = u from Le.apply_symm_apply u] at h
      rw [h] at hu
      exact neg_of_mul_neg_left hu (mul_nonneg (mul_self_nonneg σ) hd2.le)
    have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), dist (G (c ε)) 0 < η := by
      have h := hGc.continuousAt.tendsto
      rw [hG0] at h
      exact h (Metric.ball_mem_nhds 0 hη)
    have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (G (c ε)).2 < 0 := by
      have h := (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) hGc).tendsto_slope
      have h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), slope (Prod.snd ∘ fun ε => G (c ε)) 0 ε < 0 :=
        (h.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)) (Iio_mem_nhds hsnd)
      filter_upwards [h', self_mem_nhdsWithin] with ε hε hpos
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hG0, Prod.snd_zero, sub_zero,
        sub_zero] at hε
      exact neg_of_div_neg_left hε (mem_Ioi.1 hpos).le
    have hright : ∀ᶠ ε in 𝓝 (0 : ℝ), F (G (c ε)) = c ε := by
      have h := hc.continuousAt.tendsto
      rw [hc0, ← hF0] at h
      exact h.eventually hFd.eventually_right_inverse
    filter_upwards [hneg, hsmall.filter_mono nhdsWithin_le_nhds,
      hright.filter_mono nhdsWithin_le_nhds] with ε h1 h2 h3
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt,
      abs_lt] at h2
    exact ⟨G (c ε), ⟨⟨h2.1.1, h2.1.2⟩, ⟨h2.2.1, h1⟩⟩, h3⟩

variable {D D' : PlaneDiagram k} {i i' : Fin k} {s s' σ σ' : ℝ}

/-- **An outer side is outer in every direction.**  Every path leaving a point to an outer side
enters the unbounded region. -/
theorem IsOuterSide.eventually (h : IsOuterSide D i s σ) (hσ : σ ≠ 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)} (hc : HasDerivAt c u 0)
    (hc0 : c 0 = D i s) (hu : planeDet (σ • deriv (D i) s) u < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, UnboundedOff (traceSet D) (c ε) := by
  obtain ⟨hs, v, hv, hev⟩ := h
  obtain ⟨S, hS, hSK, henter⟩ := exists_right_region D i s hs hσ
  have hline : HasDerivAt (fun ε : ℝ => D i s + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (D i s)
  obtain ⟨ε₀, hε₀, hin⟩ := (hev.and (henter _ v hline (by simp) hv)).exists
  exact (henter c u hc hc0 hu).mono fun ε hε => unboundedOff_congr hS hSK hin hε hε₀

/-- A homeomorphism of the plane carries unbounded components to unbounded ones. -/
theorem unboundedOff_image (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {K : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} (h : UnboundedOff K x) :
    UnboundedOff (g '' K) (g x) := by
  intro hb
  have hx : x ∈ Kᶜ := by
    by_contra hx
    exact h (by rw [connectedComponentIn_eq_empty hx]; exact Bornology.isBounded_empty)
  refine h ?_
  have himg : g '' connectedComponentIn Kᶜ x = connectedComponentIn (g '' K)ᶜ (g x) := by
    rw [g.image_connectedComponentIn hx, g.image_compl]
  have hc := (himg.symm ▸ hb : Bornology.IsBounded (g '' connectedComponentIn Kᶜ x))
  refine ((hc.isCompact_closure.image g.symm.continuous).isBounded).subset ?_
  exact fun y hy => ⟨g y, subset_closure ⟨y, hy, rfl⟩, g.symm_apply_apply y⟩

/-- **Images of outer sides.**  A homeomorphism of the plane that carries one diagram onto
another carries an outer side to an outer side, if at the point its differential has positive
determinant and carries the velocity to the velocity up to the signs of the sides. -/
theorem IsOuterSide.image (h : IsOuterSide D i s σ) (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (htrace : traceSet D' = g '' traceSet D) (hp : D' i' s' = g (D i s))
    (hs' : D' i' s' ∉ D'.crossings)
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hg : HasFDerivAt g A (D i s))
    (hA : 0 < planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)))
    {r : ℝ} (hr : 0 < r) (hd : σ' • deriv (D' i') s' = r • A (σ • deriv (D i) s)) :
    IsOuterSide D' i' s' σ' := by
  obtain ⟨u, hu, -⟩ := h.2
  have hu' : planeDet (σ' • deriv (D' i') s') (A u) < 0 := by
    rw [hd, ← one_smul ℝ (A u), planeDet_smul_smul, mul_one, planeDet_map]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hA hu)
  have hσ' : σ' ≠ 0 := by
    rintro rfl
    simp [planeDet] at hu'
  have hline : HasDerivAt (fun ε : ℝ => D i s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (D i s)
  have himg : HasDerivAt (fun ε : ℝ => g (D i s + ε • u)) (A u) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hg) hline
  obtain ⟨S, hS, hSK, henter⟩ := exists_right_region D' i' s' hs' hσ'
  obtain ⟨ε₀, hε₀, hin⟩ := ((h.eventually hσ hline (by simp) hu).and
    (henter _ _ himg (by simp [hp]) hu')).exists
  have hub := htrace ▸ unboundedOff_image g hε₀
  have hline' : HasDerivAt (fun ε : ℝ => D' i' s' + ε • A u) (A u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A u)).const_add (D' i' s')
  exact ⟨hs', A u, hu', (henter _ _ hline' (by simp) hu').mono fun ε hε =>
    unboundedOff_congr hS hSK hin hε hub⟩

end LowDimensionalTopology
