/-
Solutions of the Seiberg-Witten equations near the zeros of the field where a surface ends.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.ReversedSurface
import Canon.Lemmas.SeibergWitten.MovingPath.LocalPhases
import Canon.Lemmas.SeibergWitten.VortexEnd.LineChart
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface

/-!
# Solutions near the zeros of the field

The surface ends at zeros of the field. There the zeros of solutions are as near to the surface as
where they come in, and two solutions whose zeros are near the surface differ by phases.

## Main results

* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.exists_isNearOver_zero`: the positions.
* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.exists_hasPhaseNear_zero`: the phases.
-/

open Complex Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open SeibergWitten.MovingPath (IsNearOver exists_le_dist zeroSet)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

section Coordinates

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hN : N.IsSlow 1)
  (h0 : ∀ y ∈ N.domain, N.field y = 0 → ∃ j, 0 ∈ (N.chart j).region ∧ (N.chart j).toFun 0 = y)
  {j : J} {s b c R : ℝ} (hs : s = 1 ∨ s = -1) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
  (hRN : ball 0 R ⊆ (N.chart j).region) (hμ : 2 * I * (N.chart j).rate = s * b)
  (hl : ∀ t, |t| < R → (N.chart j).length t = s * b * (c * t ^ 3)) {r : ℕ → ℝ}
  {W : ℕ → ℝ → Y → Fin 3 → ℝ} (hW : ∀ n t, ∀ y ∈ N.domain, W n t y = r n • N.field y)

include h0 hRN in
/-- In the coordinates the field is only zero at the centre. -/
private theorem eq_zero_of_field_eq_zero {p : ℝ × ℂ} (hp : p ∈ ball 0 R)
    (hp0 : N.field ((N.chart j).toFun p) = 0) : p = 0 := by
  have hD := subset_closure.trans (N.chart j).closure_subset (hRN hp)
  obtain ⟨i, h1, h2⟩ := h0 _ (.inr (mem_iUnion.2 ⟨j, p, subset_closure (hRN hp), rfl⟩)) hp0
  have h3 := (N.chart i).closure_subset (subset_closure h1)
  obtain rfl : i = j := by
    by_contra! h4
    exact disjoint_left.1 (N.disjoint h4) ⟨0, h3, rfl⟩ ⟨p, hD, h2.symm⟩
  exact (N.chart i).isFlatLine.injOn hD h3 h2.symm

include h hRN in
/-- The orbits are not in the coordinates. -/
private theorem core_ne_apply {p : ℝ × ℂ} (hp : p ∈ ball 0 R) (i : ι) (t : ℝ) :
    T i (t, 0) ≠ (N.chart j).toFun p := fun h1 =>
  disjoint_left.1 (h.disjoint_domain i)
    (.inr (.inr (mem_iUnion.2 ⟨j, p, subset_closure (hRN hp), rfl⟩)))
    ⟨(t, 0), by simpa using (T i).radius_pos, h1⟩

include hR hRN hμ hl hW in
/-- The perturbation near a zero of the field. -/
private theorem perturbation_eq (n : ℕ) (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ ball (0 : ℝ × ℂ) (R / 2)) :
    W n t ((N.chart j).toFun p) = (s * (r n * b)) • ((c * p.1 ^ 3) • (N.chart j).line +
      ((1 - 3 * c * p.1 ^ 2) * p.2.re) • (N.chart j).side -
        p.2.im • ((N.chart j).line ⨯₃ (N.chart j).side)) := by
  have hp' : p ∈ ball (0 : ℝ × ℂ) R := ball_subset_ball (half_le_self hR.le) hp
  have h1 := subset_closure (hRN hp')
  have h2 : |p.1| < R := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp')
  rw [hW n t _ (.inr (mem_iUnion.2 ⟨j, p, h1, rfl⟩)),
    (N.chart j).isFlatLine.apply_eq (b := s * b) (by rw [hμ]; push_cast; rfl) hl
      ((N.chart j).closure_subset h1) h2, smul_smul]
  congr 1
  ring

include hs hR hRN hμ hl hW in
/-- Flat coordinates near a zero of the field in which the surface is the positive half of the
line. -/
private theorem exists_coordinates : ∃ (φ : ℝ × ℂ → ℝ × ℂ) (v m : Fin 3 → ℝ) (w : ℍ[ℝ]),
    Continuous φ ∧ (∀ p, φ (φ p) = p ∧ (φ p).1 = s * p.1 ∧ ‖(φ p).2‖ = ‖p.2‖) ∧
      IsFlatRegion e v m (ball 0 (R / 2)) (fun p => (N.chart j).toFun (φ p)) ∧
      IsFlatFrame v (N.chart j).spin 1 (imQ m) w ∧
      ∀ n t, ∀ p ∈ ball (0 : ℝ × ℂ) (R / 2), W n t ((N.chart j).toFun (φ p)) = (s * (r n * b)) •
        ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)) := by
  have hZ := (N.chart j).isFlatLine
  have hf := hZ.isFlatRegion
  have hD : ball 0 (R / 2) ⊆ (N.chart j).source := (ball_subset_ball (half_le_self hR.le)).trans
    (hRN.trans (subset_closure.trans (N.chart j).closure_subset))
  have hW' := perturbation_eq hR hRN hμ hl hW
  rcases hs with rfl | rfl
  · exact ⟨id, (N.chart j).line, (N.chart j).side, (N.chart j).turn, continuous_id,
      fun p => ⟨rfl, (one_mul _).symm, rfl⟩, ⟨isOpen_ball, hf.contMDiffOn.mono hD,
        hf.dotProduct_line, hf.dotProduct_plane, hf.dotProduct_eq_zero,
        fun p hp => hf.mfderiv_apply p (hD hp)⟩, hZ.isFlatFrame, hW'⟩
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (-ContinuousLinearMap.id ℝ ℝ).prodMap conjCLE.toContinuousLinearMap
  have h1 : MapsTo L (ball 0 (R / 2)) (ball 0 (R / 2)) := fun p hp => by
    simpa [L, Prod.norm_def] using hp
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ L := L.contMDiff
  refine ⟨L, -(N.chart j).line, (N.chart j).side, imQ (N.chart j).side * (N.chart j).turn,
    L.continuous, fun p => ⟨Prod.ext (neg_neg _) (Complex.conj_conj _), by simp [L], by simp [L]⟩,
    ⟨isOpen_ball, (hf.contMDiffOn.mono hD).comp h2.contMDiffOn h1,
      by simpa using hf.dotProduct_line, hf.dotProduct_plane, by simpa using hf.dotProduct_eq_zero,
      fun p hp q => ?_⟩, ?_, fun n t p hp => ?_⟩
  · have h3 := ((hf.contMDiffAt (hD (h1 hp))).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      L.hasMFDerivAt
    refine (congrArg (fun N : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => N q) h3.mfderiv).trans
      ((hf.mfderiv_apply (L p) (hD (h1 hp)) (L q)).trans (Finset.sum_congr rfl fun k _ => ?_))
    refine congrArg (· • e k ((N.chart j).toFun (L p))) ?_
    simp [L, -cross_anticomm]
  · have hw := hZ.isFlatFrame
    refine ⟨by simpa using hw.direction, hw.spinorDirection, norm_one, hw.norm_normal,
      by rw [norm_mul, hw.norm_normal, hw.norm_spinor, one_mul], hw.inner_eq,
      by rw [imQ_neg, neg_mul, inner_neg_left, hw.inner_mul_eq, neg_zero], ?_⟩
    have h3 : imQ (N.chart j).line * imQ (N.chart j).side =
        -(imQ (N.chart j).side * imQ (N.chart j).line) := by
      rw [imQ_mul_imQ_eq, imQ_mul_imQ_eq, dotProduct_comm (N.chart j).side, hf.dotProduct_eq_zero,
        ← cross_anticomm, imQ_neg]
      simp
    rw [imQ_neg, neg_mul, ← mul_assoc, h3, neg_mul, neg_neg, mul_assoc, hw.imQ_mul, mul_assoc]
  · rw [hW' n t _ (h1 hp)]
    simp [L, -cross_anticomm]
    module

variable [T2Space Y] [CompactSpace Y] {M : ℕ} {κ : Y → EuclideanSpace ℝ (Fin M)} (hκ : Continuous κ)
  (hκ' : Function.Injective κ) {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2))

include h hN h0 hs hb hc hR hRN hl hκ hκ' hσ in
/-- Near a zero of the field the section is only small near the line. -/
private theorem exists_le_norm_chart {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ)
    (R / 2), η ≤ ‖p.2‖ ∨ s * p.1 ≤ -η → δ ≤ ‖σ' t ((N.chart j).toFun p)‖ := by
  have hf := (N.chart j).isFlatLine.isFlatRegion
  have hD : ball 0 R ⊆ (N.chart j).source :=
    hRN.trans (subset_closure.trans (N.chart j).closure_subset)
  have h1 : closedBall (0 : ℝ × ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  let A := (N.chart j).toFun '' {p ∈ closedBall (0 : ℝ × ℂ) (R / 2) | η ≤ ‖p.2‖ ∨ s * p.1 ≤ -η}
  let B := {y | (∃ t, (t, y) ∈ N.surface V Z) ∨ y ∈ N.domain ∧ N.field y = 0 ∨
    ∃ i t, k i ≠ 0 ∧ T i (t, 0) = y}
  have hA : IsCompact A := by
    refine ((isCompact_closedBall 0 (R / 2)).inter_right ?_).image_of_continuousOn
      (hf.contMDiffOn.continuousOn.mono (inter_subset_left.trans (h1.trans hD)))
    exact (isClosed_le continuous_const continuous_snd.norm).union
      (isClosed_le (continuous_const.mul continuous_fst) continuous_const)
  have hB (p : ℝ × ℂ) (hp : p ∈ ball 0 R) (hpB : (N.chart j).toFun p ∈ B) :
      p.2 = 0 ∧ 0 ≤ s * p.1 := by
    rcases hpB with ⟨t, ht⟩ | ⟨h2, h3⟩ | ⟨i, t, -, ht⟩
    · obtain ⟨h2, h3⟩ := (h.mem_surface_iff (hRN hp) (by simpa using (hN j).1 p.1) t).1 ht
      refine ⟨h2, ?_⟩
      rw [hl _ ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp))] at h3
      by_contra! h4
      have h5 : (s * p.1) ^ 3 < 0 := Odd.pow_neg (by decide) h4
      have h6 : s * b * (c * p.1 ^ 3) = b * c * (s * p.1) ^ 3 := by
        rcases hs with rfl | rfl <;> ring
      rw [h6] at h3
      exact h3.not_gt (mul_neg_of_pos_of_neg (mul_pos hb hc) h5)
    · simp [eq_zero_of_field_eq_zero h0 hRN hp h3]
    · exact absurd ht (core_ne_apply h hRN hp i t)
  have hAB : Disjoint A (closure B) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨hp, h2⟩, rfl⟩ h3
    have h4 : ∃ᶠ q in 𝓝 p, q.2 = 0 ∧ 0 ≤ s * q.1 := by
      rw [mem_closure_iff_frequently,
        ← (hf.isLocalDiffeomorphAt (he := he) (hD (h1 hp))).map_nhds_eq', frequently_map] at h3
      exact (h3.and_eventually (isOpen_ball.mem_nhds (h1 hp))).mono fun q hq => hB q hq.2 hq.1
    have h5 : IsClosed {q : ℝ × ℂ | q.2 = 0 ∧ 0 ≤ s * q.1} :=
      (isClosed_eq continuous_snd continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul continuous_fst))
    obtain ⟨h6, h7⟩ := h5.mem_of_frequently_of_tendsto h4 tendsto_id
    rcases h2 with h2 | h2
    · rw [show p.2 = 0 from h6, norm_zero] at h2
      linarith
    · have : 0 ≤ s * p.1 := h7
      linarith
  obtain ⟨c₀, hc₀, h2⟩ := exists_le_dist hκ hκ' hA.isClosed isClosed_closure hAB
  obtain ⟨δ, hδ, h3⟩ := hσ (c₀ / 2) (half_pos hc₀)
  refine ⟨δ, hδ, fun t p hp h4 => ?_⟩
  by_contra! h5
  obtain ⟨q, h6, h7⟩ := h3 t _ h5
  have h8 := h2 _ ⟨p, ⟨ball_subset_closedBall hp, h4⟩, rfl⟩ q.2
    (subset_closure (h7.imp (fun h7 => ⟨q.1, h7⟩) id))
  have h9 := h8.trans ((le_max_right _ _).trans h6)
  linarith

include h hN h0 hs hb hc hR hRN hl hμ hκ hκ' hσ hW in
/-- Flat coordinates near a zero of the field in which the surface is the positive half of the line,
and the section `σ'` is only small there. -/
private theorem exists_ray_coordinates : ∃ (f : ℝ × ℂ → Y) (v m : Fin 3 → ℝ) (w : ℍ[ℝ]),
    IsFlatRegion e v m (ball 0 (R / 2)) f ∧ InjOn f (ball 0 (R / 2)) ∧
      IsFlatFrame v (N.chart j).spin 1 (imQ m) w ∧
      (∀ p ∈ ball 0 (R / 2), direction he u (f p) = (N.chart j).spin) ∧
      (∀ n t, ∀ p ∈ ball (0 : ℝ × ℂ) (R / 2), W n t (f p) = (s * (r n * b)) •
        ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m))) ∧
      (∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) (R / 2),
        η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ' t (f p)‖) ∧
      (∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) (R / 2), 0 < p.1 → ((t, f p) ∈ N.surface V Z ↔ p.2 = 0)) ∧
      f '' ball 0 (R / 2) ⊆ (N.chart j).toFun '' (N.chart j).region ∧ f 0 ∉ N.offZeros T ∧
      ∀ l, 0 < l → l ≤ R / 8 →
        IsCompact (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) ∧
        f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l} ⊆
          (N.chart j).toFun '' (N.chart j).region ∩ N.offZeros T ∧
        f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l} ∈ 𝓝 ((N.chart j).toFun 0) := by
  obtain ⟨φ, v, m, w, hφ, hφφ, hf, hw, hW'⟩ := exists_coordinates hs hR hRN hμ hl hW
  have hZ := (N.chart j).isFlatLine
  have hRN' := hRN.trans subset_closure
  have hD := hRN'.trans (N.chart j).closure_subset
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 (ρ : ℝ) (p : ℝ × ℂ) (hp : p ∈ ball 0 ρ) : φ p ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, Prod.norm_def, (hφφ p).2.1, (hφφ p).2.2, norm_mul]
    rcases hs with rfl | rfl <;> simpa [Prod.norm_def] using hp
  have h2 (p : ℝ × ℂ) (hp : p ∈ ball 0 (R / 2)) : φ p ∈ ball 0 R :=
    ball_subset_ball (half_le_self hR.le) (h1 _ p hp)
  have h3 : φ 0 = 0 := by
    refine Prod.ext ?_ (norm_eq_zero.1 ?_)
    · rw [(hφφ 0).2.1]
      simp
    · rw [(hφφ 0).2.2]
      simp
  have h4 : N.field ((N.chart j).toFun 0) = 0 := by
    rw [hZ.apply_eq (b := s * b) (by rw [hμ]; push_cast; rfl) hl (hD (mem_ball_self hR))
      (by simpa using hR)]
    simp
  have h5' (l : ℝ) (hl0 : 0 < l) (hlR : l ≤ R / 8) :
      {p : ℝ × ℂ | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l} ⊆ ball 0 (R / 2) := fun p hp => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ (hp.2.2.trans_lt (by linarith))
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hp.1, hp.2.1]
  have h6' (p : ℝ × ℂ) (hp : p ∈ ball 0 (R / 2)) :
      (N.chart j).toFun (φ p) ∈ (N.chart j).toFun '' (N.chart j).region :=
    mem_image_of_mem _ (hRN (h2 p hp))
  refine ⟨fun p => (N.chart j).toFun (φ p), v, m, w, hf, fun p hp q hq hpq => ?_, hw,
    fun p hp => hZ.direction_eq _ (hD (h2 p hp)), hW', fun η hη => ?_, fun t p hp hp1 => ?_,
    image_subset_iff.2 h6', ?_, fun l hl0 hlR => ⟨?_, ?_, ?_⟩⟩
  · have h5 := hZ.injOn (hD (h2 p hp)) (hD (h2 q hq)) hpq
    rw [← (hφφ p).1, h5, (hφφ q).1]
  · obtain ⟨δ, hδ, h5⟩ := exists_le_norm_chart h hN h0 hs hb hc hR hRN hl hκ hκ' hσ hη
    refine ⟨δ, hδ, fun t p hp h6 => h5 t _ (h1 _ p hp) ?_⟩
    rwa [(hφφ p).2.1, (hφφ p).2.2, ← mul_assoc, hss, one_mul]
  · have h5 : 0 < s * b * (c * (s * p.1) ^ 3) := by
      have h5 : s * b * (c * (s * p.1) ^ 3) = b * (c * p.1 ^ 3) := by
        rcases hs with rfl | rfl <;> ring
      rw [h5]
      positivity
    rw [h.mem_surface_iff (hRN (h2 p hp)) (by simpa using (hN j).1 _) t,
      hl _ ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 (h2 p hp))), (hφφ p).2.1,
      and_iff_left h5, ← norm_eq_zero, (hφφ p).2.2, norm_eq_zero]
  · change (N.chart j).toFun (φ 0) ∉ _
    rw [h3]
    exact fun h5 => h5.1 (.inr (mem_iUnion.2 ⟨j, 0, hRN' (mem_ball_self hR), rfl⟩)) h4
  · have h5 : {p : ℝ × ℂ | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l} =
        Icc (l / 2) l ×ˢ closedBall 0 (2 * l) := by
      ext p
      simp [and_assoc]
    refine IsCompact.image_of_continuousOn ?_ (hf.contMDiffOn.continuousOn.mono (h5' l hl0 hlR))
    rw [h5]
    exact isCompact_Icc.prod (isCompact_closedBall 0 (2 * l))
  · rintro _ ⟨p, hp, rfl⟩
    have h6 := h2 p (h5' l hl0 hlR hp)
    refine ⟨h6' p (h5' l hl0 hlR hp), fun _ h7 => ?_, fun i t => core_ne_apply h hRN h6 i t⟩
    have h8 := (hφφ p).1
    rw [eq_zero_of_field_eq_zero h0 hRN h6 h7, h3] at h8
    have h9 := hp.1
    rw [← h8] at h9
    exact (half_pos hl0).not_ge h9
  · have h5 := (hf.isLocalDiffeomorphAt (he := he) (mem_ball_self (half_pos hR))).map_nhds_eq'
    rw [show (N.chart j).toFun 0 = (fun p => (N.chart j).toFun (φ p)) 0 by simp [h3], ← h5]
    refine image_mem_map (mem_of_superset (ball_mem_nhds 0 (half_pos hl0)) fun p hp => ?_)
    have h6 := mem_ball_zero_iff.1 hp
    exact ⟨((norm_fst_le p).trans_lt h6).le, by linarith [norm_snd_le p]⟩

end Coordinates

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {χ : J → Y → ℝ}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {q : ℕ} {b : Fin q → ℝ → ℝ}
  {η : Fin q → Y → Fin 3 → ℝ} (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hN : N.IsSlow 1)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ} (hW : ∀ n t, ∀ y ∈ N.domain, W n t y = r n • N.field y) {M : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin M)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) κ y))
  {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2)) {E : ℝ} {y : Y}
  (hy : y ∈ N.domain) (hy0 : N.field y = 0) {O : Set Y}
  (hO : ∀ j, (N.chart j).toFun '' (N.chart j).region ⊆ O)
include hR h hN hdir hn hr hW hκ hσ hy hy0 hO

/-- **Positions near a zero of the field**: the zeros of solutions are as near to the surface as
where they come in, up to a factor. -/
theorem StillSet.IsRigidSurface.exists_isNearOver_zero {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HasZeroLimitOver he u O E r W σ' z) : ∃ U ∈ 𝓝 y, ∃ (A' : Set Y) (C : ℝ), IsCompact A' ∧
      A' ⊆ O ∩ N.offZeros T ∧ ∀ A, IsCompact A → A ⊆ O ∩ N.offZeros T → ∀ η > 0, ∃ H₀ > 0,
        ∀ᶠ n in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
          IsNearOver κ A' H (zeroSet he u (W n) (z n)) (N.surface V Z) →
            IsNearOver κ (A ∩ U) (C * H + η / √(r n)) (zeroSet he u (W n) (z n))
              (N.surface V Z) := by
  have h0 (y : Y) := N.exists_eq_of_field_eq_zero hR.exists_length_eq hn (y := y)
  obtain ⟨j, -, rfl⟩ := h0 y hy hy0
  obtain ⟨s, b, c, R, hs, hb, hc, hR0, hRN, hμ, hl⟩ := hR.exists_length_eq j
  obtain ⟨f, v, m, w, hf, hi, hw, hfn, hWf, hσf, hS, hfN, hf0, h1⟩ := exists_ray_coordinates h hN
    h0 hs hb hc hR0 hRN hμ hl hW hκ.1.continuous hκ.2.1 hσ
  obtain ⟨l₀, hl₀, h2⟩ : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ C : ℝ, ∀ A, IsCompact A →
      f 0 ∉ A → ∀ η > 0, ∃ H₀ > 0, ∀ᶠ i in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
        IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) H
          (zeroSet he u (W i) (z i)) (N.surface V Z) →
        IsNearOver κ (A ∩ f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l}) (C * H + η / √(r i))
          (zeroSet he u (W i) (z i)) (N.surface V Z) := by
    rcases hs with rfl | rfl
    · exact MovingField.exists_isNearOver_zero hf (half_pos hR0) hi hw hdir hfn hb hc hr
        (by simpa only [one_mul] using hWf) hσf hκ hS (hz.mono (hfN.trans (hO j)))
    · exact MovingField.exists_isNearOver_reversed hf (half_pos hR0) hi hw hdir hfn hb hc hr
        (by simpa only [neg_one_mul] using hWf) hσf hκ hS (hz.mono (hfN.trans (hO j)))
  obtain ⟨l, hl0, hl1, hl2⟩ : ∃ l > 0, l ≤ l₀ ∧ l ≤ R / 8 :=
    ⟨min l₀ (R / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, h2⟩ := h2 l hl0 hl1
  obtain ⟨h3, h4, h5⟩ := h1 l hl0 hl2
  exact ⟨_, h5, _, C, h3, h4.trans (inter_subset_inter_left _ (hO j)),
    fun A hA hAO => h2 A hA fun h6 => hf0 (hAO h6).2⟩

/-- **Phases near a zero of the field** between two solutions whose zeros are near the surface. -/
theorem StillSet.IsRigidSurface.exists_hasPhaseNear_zero
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ i, HasZeroLimitOver he u O E r W σ' (z i))
    (hA : ∀ i A, IsCompact A → A ⊆ O ∩ N.offZeros T → ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z i n)) (N.surface V Z)) :
    ∃ U ∈ 𝓝 y, ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ U,
      HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y) := by
  have h0 (y : Y) := N.exists_eq_of_field_eq_zero hR.exists_length_eq hn (y := y)
  obtain ⟨j, -, rfl⟩ := h0 y hy hy0
  obtain ⟨s, b, c, R, hs, hb, hc, hR0, hRN, hμ, hl⟩ := hR.exists_length_eq j
  obtain ⟨f, v, m, w, hf, hi, hw, hfn, hWf, hσf, hS, hfN, hf0, h1⟩ := exists_ray_coordinates h hN
    h0 hs hb hc hR0 hRN hμ hl hW hκ.1.continuous hκ.2.1 hσ
  obtain ⟨l₀, hl₀, h2⟩ : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ →
      (∀ j, ∀ η > 0, ∀ᶠ i in atTop, IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l})
        (η / √(r i)) (zeroSet he u (W i) (z j i)) (N.surface V Z)) →
      ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ i in atTop, ∀ t,
        ∀ y ∈ f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l},
          HasPhaseNear he u K X δ (localScale (W i) (r i) t y) (z 0 i) (z 1 i) (t, y) := by
    rcases hs with rfl | rfl
    · exact MovingField.exists_hasPhaseNear_of_isNearOver hf (half_pos hR0) hi hw hdir hfn hb hc hr
        (by simpa only [one_mul] using hWf) hσf hκ hS fun i => (hz i).mono (hfN.trans (hO j))
    · exact MovingField.exists_hasPhaseNear_reversed hf (half_pos hR0) hi hw hdir hfn hb hc hr
        (by simpa only [neg_one_mul] using hWf) hσf hκ hS fun i => (hz i).mono (hfN.trans (hO j))
  obtain ⟨l, hl0, hl1, hl2⟩ : ∃ l > 0, l ≤ l₀ ∧ l ≤ R / 8 :=
    ⟨min l₀ (R / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨h3, h4, h5⟩ := h1 l hl0 hl2
  exact ⟨_, h5, h2 l hl0 hl1 fun i => hA i _ h3 (h4.trans (inter_subset_inter_left _ (hO j)))⟩

end SeibergWitten.VortexEnd
