/-
The relative indices of the critical points near hills.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.LiftTerm
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.MonopoleFloer.Push.LiftRates

/-!
# The relative indices of lifts

Let critical points near smaller and smaller hills tend to a critical point of the datum without
hills.  The relative index between their terms vanishes in the end, except for the critical points
on the inner slope over an unstable one: there it is minus one.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.exists_relativeIndex_eq`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (HasGap)
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

/-- A function which is injective on a compact interval detects limits there. -/
private theorem tendsto_of_injOn {k : ℝ → ℝ} (hk : Continuous k) {a b x : ℝ}
    (h : InjOn k (Icc a b)) (hx : x ∈ Icc a b) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ Icc a b)
    (hks : Tendsto (fun n => k (s n)) atTop (𝓝 (k x))) : Tendsto s atTop (𝓝 x) :=
  isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hs fun _ hy hys => h hy hx
    (eq_of_nhds_neBot (NeBot.mono (hys.continuousAt_comp hk.continuousAt) (inf_le_inf_left _ hks)))

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

omit [T2Space Y] [ConnectedSpace Y] in
/-- The spinors of points which tend to a point, as sections. -/
theorem TendsToPair.tendsto_spinor {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ᶠ n in atTop, IsConfiguration e (c n)) (h₀ : IsConfiguration e c₀)
    {f : ℕ → FrameFields he SpinorPair} {f₀ : FrameFields he SpinorPair}
    (hf : ∀ᶠ n in atTop, ⇑(f n) = extendedSection (0, 0, (c n).spinor))
    (hf₀ : ⇑f₀ = extendedSection (0, 0, c₀.spinor)) :
    Tendsto (fun n => (f n : Completion (FrameFields he SpinorPair))) atTop (𝓝 f₀) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  refine ((Completion.continuous_coe _).tendsto f₀).comp (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ (h.tendsto_fieldNorm 0)
  filter_upwards [hc, hf] with n h1 h2
  refine norm_le_fieldNorm_of_le (x := (0, 0, (c n).spinor - c₀.spinor)) ?_
    ⟨h1.1.1.sub h₀.1.1, h1.1.2.sub h₀.1.2⟩ fun y => ?_
  · rw [FrameFields.coe_sub, h2, hf₀, ← map_sub]
    simp
  · simpa using Finset.sum_nonneg fun _ _ => sq_nonneg _

include hu hu0 hq

/-- The relative indices of points whose terms converge. -/
theorem TendsToPair.eventually_relativeIndex_eq
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (h : TendsToPair e c c₀) (hc : ∀ᶠ n in atTop, IsConfiguration e (c n))
    (h₀ : IsConfiguration e c₀)
    {B₀ : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB₀ : IsPointTerm hn q c₀ B₀) (hg₀ : HasGap (freeOperator (he := he) hn) 0 B₀)
    {φ : FrameFields he SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c₀.spinor)) {m : ℕ → ℝ}
    {m₀ : ℝ} (hm : Tendsto m atTop (𝓝 m₀))
    (hg : HasGap (freeOperator (he := he) hn) 0 (lineTerm B₀ φ m₀)) :
    ∀ᶠ n in atTop, ∀ (B b : Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair)) (f : FrameFields he SpinorPair),
      IsPointTerm hn q (c n) b → ⇑f = extendedSection (0, 0, (c n).spinor) →
        B = lineTerm b f (m n) → HasGap (freeOperator (he := he) hn) 0 B →
          relativeIndex (freeOperator (he := he) hn) B B₀ =
            relativeIndex (freeOperator (he := he) hn) (lineTerm B₀ φ m₀) B₀ := by
  have hT := (solvable_freeOperator hn hu hu0).toRegularOperator
  have hb (n : ℕ) : ∃ (b : Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair)) (f : FrameFields he SpinorPair),
      IsConfiguration e (c n) →
        IsPointTerm hn q (c n) b ∧ ⇑f = extendedSection (0, 0, (c n).spinor) := by
    by_cases hc : IsConfiguration e (c n)
    · obtain ⟨b, hb⟩ := exists_isPointTerm hn hu hu0 hq hc
      exact ⟨b, .mk _ _ (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hc.1.2⟩),
        fun _ => ⟨hb, rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose b f hbf using hb
  have h1 := tendsto_of_isPointTerm hu hu0 hq h₀ hc h (hc.mono fun n hn => (hbf n hn).1) hB₀
  have h2 := h.tendsto_spinor hc h₀ (hc.mono fun n hn => (hbf n hn).2) hφ
  filter_upwards [hc, (tendsto_lineTerm h1 h2 hm).eventually
    (eventually_relativeIndex_eq_zero hT hg)] with n h5 h6
  rintro B b' f' hb' hf' rfl hB
  obtain rfl := hb'.eq (hbf n h5).1
  obtain rfl : f' = f n := FrameFields.ext' (hf'.trans (hbf n h5).2.symm)
  rw [← relativeIndex_add hT hg hB hg₀, h6, zero_add]

/-- Changes of the term of a critical point on the boundary in the normal direction. -/
theorem IsPointTerm.relativeIndex_lineTerm
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c : BlownUp Y}
    {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB : IsPointTerm hn q c B) (hc : IsNondegenerate he u q c) (hr : c.radius = 0)
    {φ : FrameFields he SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) {m : ℝ}
    (hm : rate he u q c + m ≠ 0) :
    HasGap (freeOperator (he := he) hn) 0 (lineTerm B φ m) ∧
      relativeIndex (freeOperator (he := he) hn) (lineTerm B φ m) B =
        (if rate he u q c + m < 0 then 1 else 0) - if rate he u q c < 0 then 1 else 0 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h0 := hc.rate_ne_zero hu hu0 hq hr
  have h1 := hB.hasGap hu hu0 hq hc
  have h2 := hB.adjoint_spinor hu hu0 hq hc.1 hr hφ
  have h3 : ‖φ‖ = 1 := by
    have h : ∫ y, ‖c.spinor y‖ ^ 2 ∂frameVolume e.toFun = 1 := hc.1.1.2.2
    rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, norm_sq_extendedSection hφ]
    simpa using h
  have h4 := SemilinearFlow.relativeIndex_lineTerm h3 h2
    (solvable_freeOperator hn hu hu0).toRegularOperator h1 h0 hm (n := 0) (by rwa [add_zero])
  refine ⟨hasGap_lineTerm h3 h2 h1 hm, ?_⟩
  rwa [add_zero, lineTerm_zero] at h4

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {k : ℝ → ℝ} {C K : ℝ} {c₀ : BlownUp D.Slice} {s : ℕ → ℝ}

/-- Levels on the inner slope. -/
private theorem exists_tendsto_inner (hk : D.IsHillFor 0 k) (hk' : IsHillProfile k C K)
    (h₀ : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c₀) (hr : c₀.radius = 0)
    (hks : Tendsto (fun n => k (s n)) atTop
      (𝓝 (-rate D.isLocalFrameOn D.field D.perturbation c₀)))
    (hs : ∀ᶠ n in atTop, s n ∈ Ioo (1 / 4) (1 / 2)) :
    ∃ x < 1 / 2, 0 < x ∧ k x = -rate D.isLocalFrameOn D.field D.perturbation c₀ ∧
      Tendsto s atTop (𝓝 x) := by
  have h1 : StrictMonoOn k (Icc (1 / 4) (1 / 2)) := hk'.strictMonoOn.mono Icc_subset_Iic_self
  have hc := hk'.contDiff.continuous
  have h2 : -rate D.isLocalFrameOn D.field D.perturbation c₀ ∈ k '' Icc (1 / 4) (1 / 2) :=
    (isCompact_Icc.image hc).isClosed.mem_of_tendsto hks
      (hs.mono fun n hn => mem_image_of_mem k (Ioo_subset_Icc_self hn))
  obtain ⟨x, hx, hkx⟩ := h2
  refine ⟨x, hx.2.lt_of_ne fun h => ?_, by linarith [hx.1], hkx,
    tendsto_of_injOn hc h1.injOn hx (hs.mono fun n hn => Ioo_subset_Icc_self hn) (hkx ▸ hks)⟩
  exact hk.rate_ne c₀ h₀ hr (1 / 2) (by simp) (by rw [← h, hkx, neg_neg])

/-- Levels on the outer slope. -/
private theorem exists_tendsto_outer (hk : D.IsHillFor 0 k) (hk' : IsHillProfile k C K)
    (h₀ : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c₀) (hr : c₀.radius = 0)
    (hΛ : rate D.isLocalFrameOn D.field D.perturbation c₀ < 0)
    (hks : Tendsto (fun n => k (s n)) atTop
      (𝓝 (-rate D.isLocalFrameOn D.field D.perturbation c₀)))
    (hs : ∀ᶠ n in atTop, s n ∈ Ioi (1 / 2)) :
    ∃ x ∈ Ioo (1 / 2) 1, k x = -rate D.isLocalFrameOn D.field D.perturbation c₀ ∧
      Tendsto s atTop (𝓝 x) := by
  have hc := hk'.contDiff.continuous
  have hs : ∀ᶠ n in atTop, s n ∈ Icc (1 / 2) 1 := by
    filter_upwards [hs, hks.eventually_const_lt (neg_pos.2 hΛ)] with n h1 h2
    refine ⟨h1.le, le_of_not_gt fun h => ?_⟩
    rw [hk'.eq_zero _ h.le] at h2
    exact h2.false
  have h2 : -rate D.isLocalFrameOn D.field D.perturbation c₀ ∈ k '' Icc (1 / 2) 1 :=
    (isCompact_Icc.image hc).isClosed.mem_of_tendsto hks
      (hs.mono fun n hn => mem_image_of_mem k hn)
  obtain ⟨x, hx, hkx⟩ := h2
  refine ⟨x, ⟨hx.1.lt_of_ne' fun h => ?_, hx.2.lt_of_ne fun h => ?_⟩, hkx,
    tendsto_of_injOn hc hk'.strictAntiOn.injOn hx hs (hkx ▸ hks)⟩
  · exact hk.rate_ne c₀ h₀ hr (1 / 2) (by simp) (by rw [← h, hkx, neg_neg])
  · rw [h, hk'.eq_zero _ le_rfl] at hkx
    linarith

namespace Push

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {P : D.Push p σ k} {I : Set ℝ}
  {x : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass}

open Classical in
/-- The relative indices between critical points near hills and their limits. -/
theorem IsLiftIn.exists_relativeIndex_eq (hk : D.IsHillFor 0 k)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (h : P.IsLiftIn I x a)
    (hI : I = Ioo (1 / 4) (1 / 2) ∨ I = Ioi (1 / 2) ∧ a ∉ stableClasses _ _ _)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)) :
    ∃ (c : ℕ → BlownUp D.Slice) (c₀ : BlownUp D.Slice), a.IsRepresentedBy _ _ _ c₀ ∧
      ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (c n) ∧ (c n).radius ≠ 0 ∧ ∀ B B₀,
        IsPointTerm hn (P.datum n).perturbation (c n) B → IsPointTerm hn D.perturbation c₀ B₀ →
          relativeIndex (freeOperator (he := D.isLocalFrameOn) hn) B B₀ =
            if I = Ioo (1 / 4) (1 / 2) ∧ a ∈ unstableClasses _ _ _ then -1 else 0 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨c, c₀, h₀, hc, hx⟩ := h
  set s : ℕ → ℝ := fun n => (c n).radius ^ 2 / P.radius n ^ 2 with hs
  have hev : ∀ᶠ n in atTop, IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) (c n) ∧
      (c n).radius ≠ 0 ∧ s n ∈ I := hx.mono fun n hn => by
    refine ⟨(P.isCriticalPoint_iff n _).1 hn.1.1, fun h => ?_, hn.2⟩
    have h1 : (0 : ℝ) ∈ I := by simpa [h] using hn.2
    rcases hI with rfl | ⟨rfl, -⟩
    · exact absurd h1.1 (by norm_num)
    · exact absurd h1 (by norm_num)
  have hcc : ∀ᶠ n in atTop, IsConfiguration D.frame (c n) := hev.mono fun n hn => hn.1.1
  obtain ⟨B₀, hB₀⟩ := exists_isPointTerm hn hu hu0 D.isTame h₀.1.1
  have hg₀ := hB₀.hasGap hu hu0 D.isTame (ha.1 _ h₀.1)
  let f {c : BlownUp D.Slice} (h : IsConfiguration D.frame c) :
      FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ _ (contMDiff_extendedSection (w := (0, 0, c.spinor))
      ⟨contMDiff_const, contMDiff_const, h.1.2⟩)
  obtain ⟨m, hm, hg, hi⟩ : ∃ m, Tendsto (fun n => k (s n) + 2 * s n * deriv k (s n)) atTop (𝓝 m) ∧
      HasGap (freeOperator (he := D.isLocalFrameOn) hn) 0
        (lineTerm B₀ (f h₀.1.1) m) ∧
      relativeIndex (freeOperator (he := D.isLocalFrameOn) hn)
        (lineTerm B₀ (f h₀.1.1) m) B₀ =
          if I = Ioo (1 / 4) (1 / 2) ∧ a ∈ unstableClasses _ _ _ then -1 else 0 := by
    have hrate {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) :=
      h₀.rate_eq hu hu0 D.isTame hc
    rcases h₀.1.1.2.1.eq_or_lt with h0 | h0
    · have hU : a ∈ unstableClasses _ _ _ ↔ rate D.isLocalFrameOn D.field D.perturbation c₀ < 0 :=
        ⟨fun ⟨c, hc, _, h⟩ => (hrate hc).2 ▸ h, fun h => ⟨c₀, h₀, h0.symm, h⟩⟩
      have h1 : ∀ᶠ n in atTop, -rate D.isLocalFrameOn D.field D.perturbation (c n) = k (s n) := by
        filter_upwards [hev] with n hn
        have h1 : rate D.isLocalFrameOn D.field (P.hill n) (c n) * (c n).radius = 0 :=
          congrArg (fun v => v.2.1) hn.1.2
        have h2 := (blownGradient_add_radialTerm hu hu0 D.isTame
          (hk'.contDiff.comp (contDiff_id.div_const (P.radius n ^ 2))) hn.1.1).1
        rw [P.isPush.eq_add] at h1
        have h3 := h2.symm.trans ((mul_eq_zero.1 h1).resolve_right hn.2.1)
        exact neg_eq_of_add_eq_zero_right h3
      have hks := (hc.tendsto_rate hu hu0 D.isTame hcc h₀.1.1).neg.congr' h1
      have hlim {x : ℝ} (hx : Tendsto s atTop (𝓝 x)) : Tendsto
          (fun n => k (s n) + 2 * s n * deriv k (s n)) atTop (𝓝 (k x + 2 * x * deriv k x)) :=
        ((hk'.contDiff.continuous.add ((continuous_const.mul continuous_id).mul
          (hk'.contDiff.continuous_deriv (by simp)))).tendsto x).comp hx
      rcases hI with rfl | ⟨rfl, hst⟩
      · obtain ⟨x, hx1, hx0, hkx, hx⟩ := exists_tendsto_inner hk hk' h₀.1 h0.symm hks
          (hev.mono fun n hn => hn.2.2)
        have h2 := mul_pos (mul_pos two_pos hx0) (hk'.deriv_pos x hx1)
        obtain ⟨h3, h4⟩ := hB₀.relativeIndex_lineTerm hu hu0 D.isTame (ha.1 _ h₀.1) h0.symm
          (φ := f h₀.1.1) rfl (m := k x + 2 * x * deriv k x) (by rw [hkx]; linarith)
        refine ⟨_, hlim hx, h3, h4.trans ?_⟩
        rw [if_neg (by rw [hkx]; linarith), zero_sub]
        simp only [hU, true_and]
        split_ifs <;> simp
      · have h5 : rate D.isLocalFrameOn D.field D.perturbation c₀ < 0 :=
          lt_of_not_ge fun h => hst ⟨c₀, h₀, h0.symm, h.lt_of_ne'
            ((ha.1 _ h₀.1).rate_ne_zero hu hu0 D.isTame h0.symm)⟩
        obtain ⟨x, hx1, hkx, hx⟩ := exists_tendsto_outer hk hk' h₀.1 h0.symm h5 hks
          (hev.mono fun n hn => hn.2.2)
        have h2 : 2 * x * deriv k x < 0 :=
          mul_neg_of_pos_of_neg (by linarith [hx1.1]) (hk'.deriv_neg x hx1)
        obtain ⟨h3, h4⟩ := hB₀.relativeIndex_lineTerm hu hu0 D.isTame (ha.1 _ h₀.1) h0.symm
          (φ := f h₀.1.1) rfl (m := k x + 2 * x * deriv k x) (by rw [hkx]; linarith)
        refine ⟨_, hlim hx, h3, h4.trans ?_⟩
        rw [if_pos (by rw [hkx]; linarith), if_pos h5, sub_self, if_neg fun h => ?_]
        have h6 : (1 : ℝ) ∈ Ioo (1 / 4) (1 / 2) := h.1 ▸ (by norm_num : (1 : ℝ) ∈ Ioi (1 / 2))
        exact absurd h6.2 (by norm_num)
    · have h1 : ∀ᶠ n in atTop, 1 < s n := by
        filter_upwards [(P.isPush.tendsto.sub hc.tendsto_radius).eventually_lt_const
          (show 0 - c₀.radius < 0 by linarith)] with n hn
        have := P.isPush.pos n
        rw [hs, one_lt_div (pow_pos this 2)]
        exact pow_lt_pow_left₀ (by linarith) this.le two_ne_zero
      refine ⟨0, tendsto_const_nhds.congr' (h1.mono fun n hn => ?_), by rwa [lineTerm_zero], ?_⟩
      · have h2 : k =ᶠ[𝓝 (s n)] fun _ => 0 :=
          (lt_mem_nhds hn).mono fun x hx => hk'.eq_zero x (le_of_lt hx)
        beta_reduce
        rw [h2.eq_of_nhds, h2.deriv_eq]
        simp
      · rw [lineTerm_zero, if_neg fun h => ?_]
        · exact relativeIndex_self (solvable_freeOperator hn hu hu0).toRegularOperator hg₀
        · obtain ⟨c', hc', hr', -⟩ := h.2
          exact h0.ne' ((hrate hc').1.symm.trans hr')
  refine ⟨c, c₀, h₀, ?_⟩
  filter_upwards [hx, hev, hc.eventually_relativeIndex_eq hu hu0 D.isTame hcc h₀.1.1 hB₀ hg₀ rfl hm
    hg] with n h1 h2 h3
  refine ⟨h1.1, h2.2.1, fun B B₀' hB hB₀' => ?_⟩
  obtain rfl := hB₀'.eq hB₀
  obtain ⟨b, hb⟩ := exists_isPointTerm hn hu hu0 D.isTame h2.1.1
  have h4 := P.isPointTerm hk' h2.1 h2.2.1 hb (φ := f h2.1.1) rfl rfl
  rw [h3 B b (f h2.1.1) hb rfl (hB.eq h4) (hB.hasGap hu hu0 (P.isTame n)
    ((P.isAdmissiblePerturbation n).1 _ h1.1.1)), hi]

end Push

end FurtherProofs.MonopoleKnot.SliceDatum
