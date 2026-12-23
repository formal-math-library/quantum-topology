import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A collar of a level surface which is a plane far out

Let the negative set of a smooth function on `ℝ² × ℝ` be a lower half space far out and its zero
level be regular. Its gradient, changed to the vertical unit vector far out, has a flow which
crosses the level upwards everywhere and is the vertical translation outside a cylinder.

## Main definitions

* `IsBentPlane h B`: the hypotheses on the function.

## Main results

* `IsBentPlane.exists_flow`: the flow.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

/-- A function which never decreases through zero is positive after each of its zeros. -/
theorem pos_of_hasDerivAt_pos_of_zero {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hpos : ∀ t, g t = 0 → 0 < g' t) {s t : ℝ} (hs : 0 ≤ g s) (hst : s < t) : 0 < g t := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  by_contra! ht
  obtain ⟨v, hv, hgv⟩ : ∃ v ∈ Ioc s t, g v < 0 := by
    rcases ht.lt_or_eq with hlt | heq
    · exact ⟨t, right_mem_Ioc.2 hst, hlt⟩
    have := ((hasDerivAt_iff_tendsto_slope.1 (hd t)).mono_left (nhdsLT_le_nhdsNE t)).eventually
      (eventually_gt_nhds (hpos t heq))
    obtain ⟨v, hv, hvI⟩ := (this.and (Ioo_mem_nhdsLT hst)).exists
    rw [slope_def_field, heq, sub_zero] at hv
    exact ⟨v, Ioo_subset_Ioc_self hvI,
      ((div_pos_iff.1 hv).resolve_left fun h => by linarith [h.2, hvI.2]).1⟩
  set S : Set ℝ := Icc s v ∩ g ⁻¹' Ici 0
  have hSne : S.Nonempty := ⟨s, left_mem_Icc.2 hv.1.le, hs⟩
  have hSb : BddAbove S := ⟨v, fun u hu => hu.1.2⟩
  obtain ⟨⟨hu1, hu2⟩, hu0⟩ :=
    (isClosed_Icc.inter (isClosed_Ici.preimage hc)).csSup_mem hSne hSb
  have huv : sSup S < v := hu2.lt_of_ne fun h => absurd hgv (not_lt.2 (h ▸ hu0))
  have hz : g (sSup S) = 0 := by
    refine (le_antisymm ?_ hu0)
    by_contra! hlt
    obtain ⟨u, hu, hgu⟩ := ((((hc.tendsto _).eventually (eventually_gt_nhds hlt)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT huv)).exists
    exact absurd (le_csSup hSb ⟨⟨hu1.trans hgu.1.le, hgu.2.le⟩, hu.le⟩) (not_le.2 hgu.1)
  have := ((hasDerivAt_iff_tendsto_slope.1 (hd (sSup S))).mono_left (nhdsGT_le_nhdsNE _)).eventually
    (eventually_gt_nhds (hpos _ hz))
  obtain ⟨u, hu, huI⟩ := (this.and (Ioo_mem_nhdsGT huv)).exists
  rw [slope_def_field, hz, sub_zero] at hu
  have : 0 < g u := (div_pos_iff_of_pos_right (sub_pos.2 huI.1)).1 hu
  exact absurd (le_csSup hSb ⟨⟨hu1.trans huI.1.le, huI.2.le⟩, this.le⟩) (not_le.2 huI.1)

/-- Space, read as a plane and a vertical line. -/
abbrev PlaneLine : Type := EuclideanSpace ℝ (Fin 2) × ℝ

/-- The squared Euclidean distance from the origin of a point of `ℝ² × ℝ`. -/
def planeLineSq (z : PlaneLine) : ℝ := ‖z.1‖ ^ 2 + z.2 ^ 2

/-- The squared distance is smooth. -/
theorem contDiff_planeLineSq : ContDiff ℝ ∞ planeLineSq :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)

/-- A ball of the squared distance is compact. -/
theorem isCompact_planeLineSq_le (B : ℝ) : IsCompact {z : PlaneLine | planeLineSq z ≤ B} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le contDiff_planeLineSq.continuous continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : PlaneLine)) (r := |B| + 1)).subset fun z hz => ?_)
  simp only [mem_ofPred_eq, planeLineSq] at hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  constructor <;> nlinarith [sq_abs z.2, norm_nonneg z.1, abs_nonneg z.2, abs_nonneg B,
    le_abs_self B, sq_nonneg (‖z.1‖ - 1), sq_nonneg (|z.2| - 1)]

/-- The zero level of the smooth function is regular, and from the squared distance `B` on its
negative set is the lower half space. -/
structure IsBentPlane (h : PlaneLine → ℝ) (B : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  regular : ∀ z, h z = 0 → fderiv ℝ h z ≠ 0
  neg_iff : ∀ z : PlaneLine, B ≤ planeLineSq z → (h z < 0 ↔ z.2 < 0)

namespace IsBentPlane

variable {h : PlaneLine → ℝ} {B : ℝ}

/-- Far out the zero level is the plane. -/
theorem eq_zero_iff (H : IsBentPlane h B) {z : PlaneLine}
    (hz : B < planeLineSq z) : h z = 0 ↔ z.2 = 0 := by
  have hσ : Continuous planeLineSq := contDiff_planeLineSq.continuous
  have hev : ∀ᶠ w in 𝓝 z, B ≤ planeLineSq w :=
    (hσ.tendsto z).eventually (eventually_gt_nhds hz) |>.mono fun w hw => le_of_lt hw
  constructor
  · intro h0
    refine le_antisymm ?_ (not_lt.1 fun hlt => ((H.neg_iff z hz.le).2 hlt).ne h0)
    by_contra! hpos
    refine H.regular z h0 (IsLocalMin.fderiv_eq_zero ?_)
    filter_upwards [hev, (continuous_snd.tendsto z).eventually (eventually_gt_nhds hpos)]
      with w hw hw2
    rw [h0]
    exact not_lt.1 fun hlt => (lt_irrefl (w.2)) (((H.neg_iff w hw).1 hlt).trans hw2)
  · intro h2
    refine le_antisymm ?_ (not_lt.1 fun hlt => ((H.neg_iff z hz.le).1 hlt).ne h2)
    have hc : Tendsto (fun s : ℝ => h (z.1, s)) (𝓝[<] 0) (𝓝 (h z)) := by
      rw [show z = (z.1, (0 : ℝ)) from Prod.ext rfl h2]
      exact ((H.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    have hline : Tendsto (fun s : ℝ => ((z.1, s) : PlaneLine)) (𝓝[<] 0) (𝓝 z) := by
      rw [show z = (z.1, (0 : ℝ)) from Prod.ext rfl h2]
      exact ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hline.eventually hev, self_mem_nhdsWithin] with s hs (hs' : s < 0)
    exact ((H.neg_iff _ hs).2 hs').le

/-- Far out on the level the vertical derivative is positive. -/
theorem fderiv_vertical_pos (H : IsBentPlane h B) {z : PlaneLine} (hz : B < planeLineSq z)
    (h0 : h z = 0) :
    0 < fderiv ℝ h z (0, 1) := by
  have hσ : Continuous planeLineSq := contDiff_planeLineSq.continuous
  have hd := (H.contDiff.differentiable (by simp) z).hasFDerivAt
  have hplane : ∀ q : EuclideanSpace ℝ (Fin 2), fderiv ℝ h z (q, 0) = 0 := by
    intro q
    have hl : HasDerivAt (fun s : ℝ => h (z + s • (q, 0))) (fderiv ℝ h z (q, 0)) 0 :=
      (show HasFDerivAt h (fderiv ℝ h z) (z + (0 : ℝ) • (q, 0)) by simpa using hd).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q, (0 : ℝ))).const_add z)
    refine hl.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hev : ∀ᶠ s : ℝ in 𝓝 0, B < planeLineSq (z + s • (q, 0)) :=
      ((hσ.comp (by fun_prop : Continuous fun s : ℝ => z + s • ((q, 0) : PlaneLine))).tendsto 0).eventually
        (eventually_gt_nhds (by simpa [Prod.mk_zero_zero] using hz))
    filter_upwards [hev] with s hs
    exact (H.eq_zero_iff hs).2 (by simp [(H.eq_zero_iff hz).1 h0])
  have hne : fderiv ℝ h z (0, 1) ≠ 0 := fun e => H.regular z h0 <| by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = (v.1, 0) + v.2 • ((0, 1) : PlaneLine) by ext <;> simp, map_add, map_smul, hplane,
      e]
    simp
  refine hne.lt_or_gt.resolve_left fun hneg => ?_
  have hl : HasDerivAt (fun s : ℝ => h (z + s • (0, 1))) (fderiv ℝ h z (0, 1)) 0 :=
    (show HasFDerivAt h (fderiv ℝ h z) (z + (0 : ℝ) • (0, 1)) by simpa using hd).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1) : PlaneLine)).const_add z)
  have hev : ∀ᶠ s : ℝ in 𝓝 0, B < planeLineSq (z + s • (0, 1)) :=
    ((hσ.comp (by fun_prop : Continuous fun s : ℝ => z + s • ((0, 1) : PlaneLine))).tendsto 0).eventually
      (eventually_gt_nhds (by simpa [Prod.mk_zero_zero] using hz))
  have := ((hasDerivAt_iff_tendsto_slope.1 hl).mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (eventually_lt_nhds hneg)
  obtain ⟨s, hs, hsB, hs0 : 0 < s⟩ :=
    (this.and ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  rw [slope_def_field, show h (z + (0 : ℝ) • ((0, 1) : PlaneLine)) = 0 by simpa using h0, sub_zero,
    sub_zero] at hs
  have hlt : h (z + s • (0, 1)) < 0 :=
    ((div_neg_iff.1 hs).resolve_left fun h => by linarith [h.2]).1
  have := (H.neg_iff _ hsB.le).1 hlt
  simp [(H.eq_zero_iff hz).1 h0] at this
  linarith

/-- There is a flow which crosses the level upwards at every point of it and which outside a
cylinder is the translation along the vertical line. -/
theorem exists_flow (H : IsBentPlane h B) : ∃ Φ : ℝ → PlaneLine → PlaneLine,
    ContDiff ℝ ∞ (fun q : ℝ × PlaneLine => Φ q.1 q.2) ∧ (∀ z, Φ 0 z = z) ∧
    (∀ s t z, Φ (s + t) z = Φ s (Φ t z)) ∧
    (∀ z : PlaneLine, B + 2 ≤ ‖z.1‖ ^ 2 → ∀ t, Φ t z = (z.1, z.2 + t)) ∧
    (∀ z, ∀ t > 0, 0 ≤ h z → 0 < h (Φ t z)) ∧
    ∀ z, h z = 0 → ∃ v, HasDerivAt (fun t => Φ t z) v 0 ∧ 0 < fderiv ℝ h z v := by
  set L : PlaneLine → (PlaneLine →L[ℝ] ℝ) := fderiv ℝ h
  have hL : ContDiff ℝ ∞ L := H.contDiff.fderiv_right le_rfl
  set e : Fin 2 → PlaneLine := fun i => (EuclideanSpace.single i 1, 0)
  set u : PlaneLine := (0, 1)
  let G : PlaneLine → PlaneLine := fun z => (L z (e 0) • EuclideanSpace.single 0 1 +
    L z (e 1) • EuclideanSpace.single 1 1, L z u)
  have hG : ContDiff ℝ ∞ G :=
    (((hL.clm_apply contDiff_const).smul contDiff_const).add
      ((hL.clm_apply contDiff_const).smul contDiff_const)).prodMk (hL.clm_apply contDiff_const)
  have hLG : ∀ z, L z (G z) = L z (e 0) ^ 2 + L z (e 1) ^ 2 + L z u ^ 2 := fun z => by
    rw [show G z = L z (e 0) • e 0 + L z (e 1) • e 1 + L z u • u by simp [G, e, u]]
    simp [sq]
  let lam : PlaneLine → ℝ := fun z => Real.smoothTransition (B + 2 - planeLineSq z)
  have hσ : ContDiff ℝ ∞ planeLineSq := contDiff_planeLineSq
  have hlam : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp (contDiff_const.sub hσ)
  let W : PlaneLine → PlaneLine := fun z => u + lam z • (G z - u)
  have hW : ContDiff ℝ ∞ W := contDiff_const.add (hlam.smul (hG.sub contDiff_const))
  have hW0 : ∀ z : PlaneLine, B + 2 ≤ planeLineSq z → W z = u := fun z hz => by
    simp [W, lam, Real.smoothTransition.zero_of_nonpos (show B + 2 - planeLineSq z ≤ 0 by linarith)]
  have hcs : HasCompactSupport fun z => W z - u := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : PlaneLine) (|B + 2| + 1))) fun z hz => ?_
    rw [hW0 z ?_, sub_self]
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 : 1 ≤ ‖z‖ := by linarith [abs_nonneg (B + 2)]
    have h2 : ‖z‖ ^ 2 ≤ planeLineSq z := by
      rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rw [Prod.norm_def, e] <;> simp only [planeLineSq, Real.norm_eq_abs, sq_abs] <;>
          nlinarith [sq_nonneg z.2, sq_nonneg ‖z.1‖]
    nlinarith [le_abs_self (B + 2)]
  obtain ⟨K, hK⟩ := (hW.sub contDiff_const).lipschitzWith_of_hasCompactSupport hcs (by simp)
  obtain ⟨C, hC⟩ := (hW.sub contDiff_const).continuous.bounded_above_of_compact_support hcs
  have hlip : LipschitzWith K W := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, show W a - W b = (W a - u) - (W b - u) by abel, ← dist_eq_norm]
    exact hK.dist_le_mul a b
  have hbd : ∀ z, ‖W z‖ ≤ Real.toNNReal (C + ‖u‖) := fun z => by
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    calc ‖W z‖ ≤ ‖W z - u‖ + ‖u‖ := norm_le_norm_sub_add _ _
      _ ≤ C + ‖u‖ := add_le_add_left (hC z) _
  obtain ⟨Φ, hΦ, h0, hadd, hd⟩ := exists_smoothFlow hlip hbd hW
  have htr : ∀ z : PlaneLine, B + 2 ≤ ‖z.1‖ ^ 2 → ∀ t, Φ t z = (z.1, z.2 + t) := fun z hz t => by
    have h1 : ∀ s, HasDerivAt (fun s : ℝ => ((z.1, z.2 + s) : PlaneLine)) (W (z.1, z.2 + s)) s :=
      fun s => by
      rw [hW0 _ (by simp only [planeLineSq]; nlinarith [sq_nonneg (z.2 + s)])]
      exact (hasDerivAt_const s z.1).prodMk ((hasDerivAt_id s).const_add z.2)
    exact congrFun (integralCurve_unique hlip (hd z) h1 (t₀ := 0) (by simp [h0])) t
  have hpos : ∀ z, h z = 0 → 0 < L z (W z) := fun z hz => by
    have hle := Real.smoothTransition.le_one (B + 2 - planeLineSq z)
    have hge := Real.smoothTransition.nonneg (B + 2 - planeLineSq z)
    have e1 : L z (W z) = (1 - lam z) * L z u + lam z * L z (G z) := by
      simp [W, map_add, map_smul, map_sub]
      ring
    have hGpos : 0 < L z (G z) := by
      rw [hLG]
      by_contra! hcon
      have a := sq_nonneg (L z (e 0))
      have b := sq_nonneg (L z (e 1))
      have c := sq_nonneg (L z u)
      refine H.regular z hz (ContinuousLinearMap.ext fun v => ?_)
      rw [show v = v.1 0 • e 0 + v.1 1 • e 1 + v.2 • u by
        ext i
        · fin_cases i <;> simp [e, u]
        · simp [e, u]]
      have za := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a)
      have zb := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) b)
      have zc := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) c)
      show L z (v.1 0 • e 0 + v.1 1 • e 1 + v.2 • u) = 0
      rw [map_add, map_add, map_smul, map_smul, map_smul, za, zb, zc, smul_zero, smul_zero,
        smul_zero, add_zero, add_zero]
    rw [e1]
    rcases le_or_gt (planeLineSq z) (B + 1) with hz1 | hz1
    · rw [show lam z = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
      simpa using hGpos
    · have hu : 0 < L z u := H.fderiv_vertical_pos (by linarith) hz
      rcases hge.eq_or_lt with h' | h'
      · simp [lam, ← h', hu]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hle) hu.le) (mul_pos h' hGpos)
  refine ⟨Φ, hΦ, h0, hadd, htr, fun z t ht hz => ?_, fun z hz =>
    ⟨W z, by simpa [h0] using hd z 0, hpos z hz⟩⟩
  refine pos_of_hasDerivAt_pos_of_zero
    (g := fun t => h (Φ t z)) (g' := fun t => L (Φ t z) (W (Φ t z)))
    (fun s => (H.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd z s))
    (fun s hs => hpos _ hs) (s := 0) (by simpa [h0] using hz) ht

end IsBentPlane

end Canon
