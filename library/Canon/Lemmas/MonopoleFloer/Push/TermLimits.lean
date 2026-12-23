/-
The terms of points which converge while hills shrink.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.FamilyTerm
import Canon.Lemmas.MonopoleFloer.Degrees.LiftLimits
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm
import Canon.Lemmas.MonopoleFloer.Reducible.LineTerms

/-!
# The terms of points near shrinking hills

Let points of the blow-up converge while hills shrink.  Then their terms of order zero for the data
with hills are near the term of the limit, up to the change of the equation for the radius.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.tendsto_pointTerm`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer UniformSpace SemilinearFlow
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open SeibergWitten (contMDiff_direction direction)

noncomputable section

set_option maxSynthPendingDepth 3

/-- Every point of the blow-up is a limit of points off the boundary. -/
theorem MonopoleFloer.exists_tendsToPair_radius {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : BlownUp Y}
    (hc : IsConfiguration e c) :
    ∃ r : ℕ → ℝ, (∀ j, IsConfiguration e ⟨c.form, r j, c.spinor⟩) ∧ (∀ j, r j ≠ 0) ∧
      TendsToPair e (fun j => ⟨c.form, r j, c.spinor⟩) c := by
  have hr0 (j : ℕ) : 0 < c.radius + 1 / (j + 1 : ℝ) :=
    add_pos_of_nonneg_of_pos hc.2.1 Nat.one_div_pos_of_nat
  refine ⟨fun j => c.radius + 1 / (j + 1), fun j => ⟨hc.1, (hr0 j).le, hc.2.2⟩,
    fun j => (hr0 j).ne', fun m => tendsto_const_nhds.congr fun j => ?_, ?_⟩
  · rw [sub_self, sub_self]
    exact (FurtherProofs.MonopoleKnot.fieldNorm_zero_field he m).symm
  · simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add c.radius

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {k : ℝ → ℝ} {C K : ℝ}

theorem continuous_hillRate (hk : ContDiff ℝ ∞ k) : Continuous (hillRate k) :=
  hk.continuous.add ((continuous_const.mul continuous_id).mul (hk.continuous_deriv (by simp)))

/-- The rates on a hill are bounded. -/
theorem exists_norm_hillRate_le (hk : IsHillProfile k C K) :
    ∃ M, ∀ s, 0 ≤ s → ‖hillRate k s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_hillRate hk.contDiff).continuousOn (s := Icc (0 : ℝ) 1)
  refine ⟨M, fun s hs => ?_⟩
  rcases le_or_gt s 1 with h | h
  · exact hM s ⟨hs, h⟩
  · have h1 : k =ᶠ[𝓝 s] fun _ => 0 := (lt_mem_nhds h).mono fun x hx => hk.eq_zero x (le_of_lt hx)
    rw [hillRate, h1.eq_of_nhds, h1.deriv_eq]
    simpa using (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)

namespace Push

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} (P : D.Push p σ k)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}

/-- The terms of points off the boundary. -/
private theorem tendsto_of_radius_ne (hk : IsHillProfile k C K) {c : BlownUp D.Slice}
    {c' : ℕ → BlownUp D.Slice} (h : TendsToPair D.frame c' c) (hc : IsConfiguration D.frame c)
    (hc' : ∀ᶠ n in atTop, IsConfiguration D.frame (c' n) ∧ (c' n).radius ≠ 0)
    {B : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hB : MonopoleFloer.IsPointTerm hn D.perturbation c B)
    {b : ℕ → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hb : ∀ᶠ n in atTop, MonopoleFloer.IsPointTerm hn (P.datum n).perturbation (c' n) (b n))
    {φ : FrameFields D.isLocalFrameOn SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) :
    Tendsto (fun n => b n - lineTerm B φ (hillRate k ((c' n).radius ^ 2 / P.radius n ^ 2)))
      atTop (𝓝 0) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq (n : ℕ) := isTame_add hu hu0 D.isTame (P.family.isTame (P.small n))
  have hT (n : ℕ) : ∃ (T : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))
      (f : FrameFields D.isLocalFrameOn SpinorPair), IsConfiguration D.frame (c' n) →
        MonopoleFloer.IsPointTerm hn (D.perturbation + P.family.map (P.small n)) (c' n) T ∧
          ⇑f = extendedSection (0, 0, (c' n).spinor) := by
    by_cases h : IsConfiguration D.frame (c' n)
    · obtain ⟨T, hT⟩ := MonopoleFloer.exists_isPointTerm hn hu hu0 (hq n) h
      exact ⟨T, .mk _ _ (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, h.1.2⟩),
        fun _ => ⟨hT, rfl⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose T f hTf using hT
  have h1 := tendsto_of_isPointTerm_family hu hu0 D.isTame P.family P.tendsto_small hc hc' h
    (hc'.mono fun n hn => (hTf n hn.1).1) hB
  have h2 := h.tendsto_spinor (hc'.mono fun n hn => hn.1) hc
    (hc'.mono fun n hn => (hTf n hn.1).2) hφ
  have h3 := (tendsto_lineTerm (tendsto_const_nhds (x := (0 :
    Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)))) h2
        (tendsto_const_nhds (x := (1 : ℝ)))).sub_const (lineTerm 0 φ 1)
  rw [sub_self] at h3
  obtain ⟨M, hM⟩ := exists_norm_hillRate_le hk
  have h4 : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n => hillRate k ((c' n).radius ^ 2 / P.radius n ^ 2)) :=
    isBoundedUnder_of ⟨M, fun n => hM _ (by positivity)⟩
  have h5 := (h1.sub_const B).add (h4.smul_tendsto_zero h3)
  rw [sub_self, add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [hc', hb] with n h6 h7
  rw [hill_add_eq] at h7
  rw [h7.eq ((hTf n h6.1).1.add_hill hu hu0 (hq n) hk (P.isPush.pos n) h6.1 h6.2
    (hTf n h6.1).2 rfl)]
  simp only [lineTerm, hillRate, zero_add, one_smul, smul_sub]
  abel

/-- Points off the boundary with almost the same terms. -/
private theorem exists_radius_ne (hk : IsHillProfile k C K) {n : ℕ} {c : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) {b : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hb : MonopoleFloer.IsPointTerm hn (P.datum n).perturbation c b)
    (B : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))
    (φ : FrameFields D.isLocalFrameOn SpinorPair) {ε : ℝ} (hε : 0 < ε) :
    ∃ r T, IsConfiguration D.frame ⟨c.form, r, c.spinor⟩ ∧ r ≠ 0 ∧ |r - c.radius| < ε ∧
      MonopoleFloer.IsPointTerm hn (P.datum n).perturbation ⟨c.form, r, c.spinor⟩ T ∧
        ‖T - lineTerm B φ (hillRate k (r ^ 2 / P.radius n ^ 2)) -
          (b - lineTerm B φ (hillRate k (c.radius ^ 2 / P.radius n ^ 2)))‖ < ε := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨r, hx, hr0, hr⟩ := exists_tendsToPair_radius D.isLocalFrameOn hc
  choose T hT using fun j => MonopoleFloer.exists_isPointTerm hn hu hu0 (P.isTame n) (hx j)
  have h1 := tendsto_of_isPointTerm hu hu0 (P.isTame n) hc (.of_forall hx) hr (.of_forall hT) hb
  replace hr := hr.tendsto_radius
  have h2 := h1.sub (((continuous_lineTerm (B₀ := B) (φ := φ)).comp
    (continuous_hillRate hk.contDiff)).tendsto _ |>.comp ((hr.pow 2).div_const (P.radius n ^ 2)))
  obtain ⟨j, h3, h4⟩ := ((Metric.tendsto_nhds.1 hr ε hε).and (Metric.tendsto_nhds.1 h2 ε hε)).exists
  exact ⟨r j, T j, hx j, hr0 j, h3, hT j, (dist_eq_norm _ _).symm.trans_lt h4⟩

/-- The terms of points near shrinking hills, on the sections of the frame. -/
private theorem tendsto_sub_lineTerm (hk : IsHillProfile k C K) {c : BlownUp D.Slice}
    {c' : ℕ → BlownUp D.Slice} (h : TendsToPair D.frame c' c) (hc : IsConfiguration D.frame c)
    (hc' : ∀ᶠ n in atTop, IsConfiguration D.frame (c' n))
    {B : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hB : MonopoleFloer.IsPointTerm hn D.perturbation c B)
    {b : ℕ → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hb : ∀ᶠ n in atTop, MonopoleFloer.IsPointTerm hn (P.datum n).perturbation (c' n) (b n))
    {φ : FrameFields D.isLocalFrameOn SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) :
    Tendsto (fun n => b n - lineTerm B φ (hillRate k ((c' n).radius ^ 2 / P.radius n ^ 2)))
      atTop (𝓝 0) := by
  have hr (n : ℕ) : ∃ r T, IsConfiguration D.frame (c' n) →
      MonopoleFloer.IsPointTerm hn (P.datum n).perturbation (c' n) (b n) →
      IsConfiguration D.frame ⟨(c' n).form, r, (c' n).spinor⟩ ∧ r ≠ 0 ∧
        |r - (c' n).radius| < 1 / (n + 1) ∧ MonopoleFloer.IsPointTerm hn (P.datum n).perturbation
          ⟨(c' n).form, r, (c' n).spinor⟩ T ∧
            ‖T - lineTerm B φ (hillRate k (r ^ 2 / P.radius n ^ 2)) - (b n -
              lineTerm B φ (hillRate k ((c' n).radius ^ 2 / P.radius n ^ 2)))‖ < 1 / (n + 1) := by
    by_cases h1 : IsConfiguration D.frame (c' n) ∧
        MonopoleFloer.IsPointTerm hn (P.datum n).perturbation (c' n) (b n)
    · obtain ⟨r, T, h2⟩ := P.exists_radius_ne hk h1.1 h1.2 B φ (Nat.one_div_pos_of_nat (n := n))
      exact ⟨r, T, fun _ _ => h2⟩
    · exact ⟨0, 0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose r T hT using hr
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hT' := (hc'.and hb).mono fun n hn => hT n hn.1 hn.2
  have h1 := (squeeze_zero_norm' (hT'.mono fun n hn => hn.2.2.1.le) h0).add h.tendsto_radius
  simp only [sub_add_cancel, zero_add] at h1
  have h2 := P.tendsto_of_radius_ne hk (c' := fun n => ⟨(c' n).form, r n, (c' n).spinor⟩)
    ⟨h.tendsto_fieldNorm, h1⟩ hc (hT'.mono fun n hn => ⟨hn.1, hn.2.1⟩) hB
      (hT'.mono fun n hn => hn.2.2.2.1) hφ
  have h3 := h2.sub (squeeze_zero_norm' (hT'.mono fun n hn => hn.2.2.2.2.le) h0)
  simpa only [sub_sub_cancel, sub_zero] using h3

end Push

open InstantonKnot

attribute [local instance] normedSections innerSections

/-- Changes of a term in the direction of a section, through an isometry. -/
private theorem termCongr_sub_lineTerm {S S' : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')
    (b B : Completion S →L[ℝ] Completion S) (φ : S) (m : ℝ) :
    termCongr U (b - lineTerm B φ m) = termCongr U b - termCongr U B -
      m • (innerSL ℝ (U φ : Completion S')).smulRight (U φ : Completion S') := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (completionCongr U).surjective x
  rw [termCongr_apply, sub_apply, lineTerm_apply, map_sub, map_add, map_smul, ← sub_sub, mul_smul]
  simp only [sub_apply, smul_apply, termCongr_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ← completionCongr_coe, LinearIsometryEquiv.inner_map_map]

variable (hk : D.IsHillFor 0 k) {p : D.Slice} {σ : BlownUp D.Slice → ℂ} (P : D.Push p σ k)

include hk

/-- **The terms of points near shrinking hills.** -/
theorem Push.tendsto_pointTerm {c : BlownUp D.Slice} {c' : ℕ → BlownUp D.Slice}
    (h : TendsToPair D.frame c' c) (hc : IsConfiguration D.frame c)
    (hc' : ∀ᶠ n in atTop, IsConfiguration D.frame (c' n)) {β : D.ZeroTerm} (hβ : D.IsPointTerm c β)
    {β' : ℕ → D.ZeroTerm} (hβ' : ∀ᶠ n in atTop, (P.datum n).IsPointTerm (c' n) (β' n)) :
    Tendsto (fun n => β' n - β - hillRate k ((c' n).radius ^ 2 / P.radius n ^ 2) • D.normalTerm c)
      atTop (𝓝 0) := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn _ hu hu0
  obtain ⟨B, hB⟩ := MonopoleFloer.exists_isPointTerm hn hu hu0 D.isTame hc
  obtain rfl := (isPointTerm_termCongr hB).eq hβ
  have hb (n : ℕ) : ∃ b, IsConfiguration D.frame (c' n) →
      MonopoleFloer.IsPointTerm hn (P.datum n).perturbation (c' n) b := by
    by_cases h : IsConfiguration D.frame (c' n)
    · exact (MonopoleFloer.exists_isPointTerm hn hu hu0 (P.isTame n) h).imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hb
  have hφ := contMDiff_extendedSection (w := (0, 0, c.spinor))
    ⟨contMDiff_const, contMDiff_const, hc.1.2⟩
  have h1 := P.tendsto_sub_lineTerm hk' h hc hc' hB (hc'.mono hb) (φ := .mk _ _ hφ) rfl
  refine (((termCongr D.sectionEquiv).continuous.tendsto' 0 0 (map_zero _)).comp h1).congr' ?_
  filter_upwards [hc', hβ'] with n h2 h3
  have h4 := (isPointTerm_termCongr (D := P.datum n) (hb n h2)).eq h3
  have h5 : D.normalTerm c = _ := dif_pos hφ
  exact (termCongr_sub_lineTerm _ _ _ _ _).trans
    (congrArg₂ (fun x y => x - _ - hillRate k _ • y) h4 h5.symm)

end FurtherProofs.MonopoleKnot.SliceDatum
