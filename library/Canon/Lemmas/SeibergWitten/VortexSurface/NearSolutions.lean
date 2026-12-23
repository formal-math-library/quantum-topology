/-
Solutions near the exact one, for small changes of a moving one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeDegree
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallLimits

/-!
# Near solutions are near with all derivatives

A solution for small changes of a moving one-form may be near the exact solution up to gauge
transformations that move with the time.  Then its energy is bounded.  So it is near the exact
solution with all derivatives at each time.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_forall_isNearPair`: trajectories near a pair in
  square mean are near it with all derivatives.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_exists_fieldNorm_le`
-/

open FarTopology.InstantonClosed Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Pairs

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The functional at the end of a path which is near a pair, up to gauge transformations that move,
if the gradient does not always grow. -/
private theorem exists_abs_chernSimonsDirac_end_le {x₀ : MonopoleFloer.Field Y}
    (hx₀ : IsSmoothField x₀) (C V : ℝ) : ∃ K, ∀ (l : Filter ℝ) [l.NeBot] (x : MonopoleFloer.Field Y)
      (z : ℝ → MonopoleFloer.Field Y) (g : ℝ → Y → ℂ) (κ : ℝ), IsSmoothField x →
      (∀ t, IsSmoothField (z t) ∧ g t ∈ gaugeGroup Y ∧
        chernSimonsDirac he u (gaugeField he u (g t) (z t)) = chernSimonsDirac he u (z t) + κ) →
      TendsToField e l z x →
      (∃ᶠ t in l, fieldNorm e 0 (MonopoleFloer.gradient he u (fun _ => 0) (z t)) ≤ C) →
      (∀ᶠ t in l, fieldNorm e 0 (gaugeField he u (g t) (z t) - x₀) ≤ V) →
      |chernSimonsDirac he u x + κ - chernSimonsDirac he u x₀| ≤ K := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨L, hL0, hL⟩ := exists_abs_chernSimonsDirac_sub_le he u hu hu0
  refine ⟨1 + L * (1 + fieldNorm e 0 (MonopoleFloer.gradient he u (fun _ => 0) x₀) + C) * V,
    fun l _ x z g κ hx hz hlim hC hV => ?_⟩
  have h1 := ((tendsToField_iff he (fun t => (hz t).1) hx).1 hlim 0).const_mul
    (L * (1 + fieldNorm e 0 (MonopoleFloer.gradient he u (fun _ => 0) x) + C))
  rw [mul_zero] at h1
  obtain ⟨t, h2, h3, h4⟩ := (hC.and_eventually ((h1.eventually_le_const one_pos).and hV)).exists
  obtain ⟨hzt, hg, hκ⟩ := hz t
  have h5 := hL x (z t) hx hzt
  have h6 := hL x₀ _ hx₀ (isSmoothField_gaugeField (he := he) hn hg hzt)
  have h7 : MonopoleFloer.gradient he u (fun _ => 0) (gaugeField he u (g t) (z t)) =
      turnField he u (g t) (MonopoleFloer.gradient he u (fun _ => 0) (z t)) :=
    gradient_gaugeField_of_equivariant hu0 hn hg hzt
      (Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul]))
  rw [h7, fieldNorm_zero_turnField hu0 hg, hκ] at h6
  have h8 : 0 ≤ fieldNorm e 0 (MonopoleFloer.gradient he u (fun _ => 0) (z t)) := Real.sqrt_nonneg _
  have h9 : 0 ≤ fieldNorm e 0 (MonopoleFloer.gradient he u (fun _ => 0) x₀) := Real.sqrt_nonneg _
  replace h5 := h5.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right h2 _) hL0) (Real.sqrt_nonneg _)).trans h3)
  replace h6 := h6.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) hL0) h4
    (Real.sqrt_nonneg _) (mul_nonneg hL0 (by linarith)))
  rw [abs_le] at *
  constructor <;> linarith

/-- **Trajectories near a pair** in square mean at a time are near it with all derivatives there, if
their energy is bounded. -/
theorem IsTameFamily.exists_forall_isNearPair
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q)
    (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (E : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ᶠ n in atTop, ∀ (z : ℝ → MonopoleFloer.Field Y) (s : ℝ),
      IsFlowOn he u (fun _ => p n) (Icc (s - 2) (s + 2)) z →
      ∫ t in (s - 2)..(s + 2), fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E →
      IsNearPair he u 0 η (z s) x → IsNearPair he u k ρ (z s) x := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  by_contra! H
  obtain ⟨l, hl, h⟩ := extraction_forall_of_frequently fun n : ℕ =>
    H _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose z s hz hE hzx hn' using h
  have hv (n : ℕ) : IsFlowOn he u (fun _ => p (l n)) (Icc (-2) 2) fun t => z n (s n + t) := by
    have h1 := (hz n).shift (s n)
    simp only [add_comm] at h1 ⊢
    refine h1.mono fun t ht => ?_
    constructor <;> linarith [ht.1, ht.2]
  have hvE (n : ℕ) {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (fun t => z n (s n + t)) t) ^ 2 ≤ E := by
    refine le_trans ?_ (hE n)
    simp only [add_comm (s n), timeDeriv_shift]
    rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (.of_forall fun _ => sq_nonneg _) ((continuous_fieldNorm_sq he
        (MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1) 0).intervalIntegrable _ _)
  have ha : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hb : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨φ, hφ, g, hg, w, hw, hlim⟩ := hp.exists_isFlowOn hu hu0 hq hpq isClosed_Icc
    ordConnected_Icc ⟨_, ha, _, hb, by norm_num⟩ hl.tendsto_atTop (E := fun _ _ => E)
    (fun n => (hv n).1) fun a ha b hb hab => .of_forall fun n =>
      ⟨(hv n).mono (Icc_subset_Icc (by linarith [ha.1]) (by linarith [hb.2])),
        hvE n (by linarith [ha.1]) (by linarith) (by linarith [hb.2])⟩
  have hzs (n : ℕ) := isSmoothField_slice (hz n).1 (s n)
  have h1 (k : ℕ) : Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) (z (φ n) (s (φ n))) -
      w 0)) atTop (𝓝 0) := by
    simpa using TendsToPath.tendsto_fieldNorm_gaugeField he hu hu0 (τ := fun n => s (φ n)) hg
      (z := fun n => z (φ n)) hlim (fun n => (hz _).1) hw.1 ha hb (by norm_num) (t := 0)
        ⟨by norm_num, by norm_num⟩ k
  obtain ⟨f, hf, rfl⟩ := exists_gaugeField_eq_of_forall_isNearPair hu hu0
    (isSmoothField_slice hw.1 0) hx fun ρ hρ => by
      obtain ⟨n, h2, h3⟩ := (((h1 0).eventually_le_const (half_pos hρ)).and
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually_le_const
          (half_pos hρ))).exists
      exact (IsNearPair.trans hu hu0 ⟨_, hg n, h2⟩ (hzx (φ n)) (hzs _) (isSmoothField_slice hw.1 0)
        hx).mono le_rfl ((add_le_add_right h3 _).trans_eq (add_halves ρ))
  obtain ⟨n, h2⟩ := ((tendsto_fieldNorm_gaugeField (he := he) hu hu0 hf (fun n =>
    isSmoothField_gaugeField (he := he) hn (hg n) (hzs (φ n))) (isSmoothField_slice hw.1 0) k
      (h1 k)).eventually_le_const hρ).exists
  rw [gaugeField_gaugeField hu0 hf (hg n)] at h2
  exact hn' (φ n) ⟨_, mul_mem_gaugeGroup (hg n) hf, h2⟩

/-- Trajectories near a path with a limit are near it with all derivatives at times near the
limit. -/
private theorem IsTameFamily.exists_mem_forall_isNearPair
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q)
    (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
    {l : Filter ℝ} {z : ℝ → MonopoleFloer.Field Y} (hzs : ∀ t, IsSmoothField (z t))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hl : TendsToField e l z x)
    {z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz' : ∀ᶠ t in l, ∀ n, IsFlowOn he u (fun _ => p n) (Icc (t - 2) (t + 2)) (z' n)) {A : ℝ}
    (hA : ∀ᶠ n in atTop, ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ A)
    (hn : ∀ r > 0, ∀ᶠ n in atTop, ∀ t, IsNearPair he u 0 r (z' n t) (z t)) (k : ℕ) {r : ℝ}
    (hr : 0 < r) : ∃ U ∈ l, ∀ᶠ n in atTop, ∀ t ∈ U, IsNearPair he u k r (z' n t) (z t) := by
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨η, hη, h1⟩ := hp.exists_forall_isNearPair hu hu0 hq hpq hx A k (half_pos hr)
  have h2 := (tendsToField_iff he hzs hx).1 hl
  refine ⟨_, hz'.and (((h2 0).eventually_le_const (half_pos hη)).and
    ((h2 k).eventually_le_const (half_pos hr))), ?_⟩
  filter_upwards [h1, hA, hn _ (half_pos hη)] with n h1 h3 h4 t ⟨ht, h5, h6⟩
  have hs := isSmoothField_slice (ht n).1 t
  obtain ⟨g, hg, h7⟩ := h4 t
  obtain ⟨g', hg', h8⟩ := h1 (z' n) t (ht n) (h3 _ _ (by linarith)) ⟨g, hg, (fieldNorm_sub_le he
    (isSmoothField_gaugeField (he := he) hdir hg hs) (hzs t) hx 0).trans
      ((add_le_add h7 h5).trans_eq (add_halves η))⟩
  refine ⟨g', hg', (fieldNorm_sub_le he (isSmoothField_gaugeField (he := he) hdir hg' hs) hx (hzs t)
    k).trans ?_⟩
  rw [fieldNorm_sub_comm he hx (hzs t)]
  linarith

end Pairs

namespace SliceDatum

/-- **Gauge transformations that move** change the functional by the same constant at all times. -/
private theorem exists_chernSimonsDirac_gaugeField_eq {D : SliceDatum} {γ : ℝ × D.Slice → ℂ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ p, ‖γ p‖ = 1) :
    ∃ κ : ℝ, ∀ t x, IsSmoothField x → chernSimonsDirac D.isLocalFrameOn D.field
      (gaugeField D.isLocalFrameOn D.field (fun y => γ (t, y)) x) =
        chernSimonsDirac D.isLocalFrameOn D.field x + κ := by
  have hu0 := D.field_ne_zero
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction e.isFrame D.field D.contMDiff_field hu0
  have hg (t : ℝ) : (fun y => γ (t, y)) ∈ gaugeGroup D.Slice :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun y => hγ1 _⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice =>
      gaugeQuaternion e.isFrame D.field (fun y => γ (p.1, y)) p.2 := by
    refine (((contMDiff_phaseFactor hn).comp contMDiff_snd).clm_apply hγ).congr fun p => ?_
    rw [gaugeQuaternion, ← mul_phaseFactor, one_mul]
    rfl
  refine ⟨-(2 * Real.pi ^ 2) * InstantonFloer.Closed.gaugeDegree e
    (gaugeQuaternion e.isFrame D.field fun y => γ (0, y)), fun t x hx => ?_⟩
  have h2 := gaugeDegree_eq_of_homotopy e (Gs := fun s => gaugeQuaternion e.isFrame D.field
    fun y => γ (s, y)) h1 (fun s => gaugeQuaternion_mem hu0 hn (hg s)) 0 t
  rw [h2, ← chernSimonsDirac_gaugeField_sub e D.contMDiff_field hu0 (hg t) hx]
  simp only [he]
  exact (add_sub_cancel _ _).symm

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (h : D.IsRigidLine w S b η x y z) (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E × E}
  (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
  (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => θ n p.1 p.2)
  (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
  (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0)
  {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
include h hε hθ hθS hθ0

section Lines

variable (hz : ∀ n, ∃ x' y', IsPerturbedLine D.isLocalFrameOn D.field
  (smallChange Q w (θ n) S (ε n)) x' y' (z' n))
include hz

/-- The energy of solutions near the exact one is bounded. -/
private theorem IsRigidLine.exists_eventually_integral_sq_le
    (hn : ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => 1) (z' n) z) :
    ∃ A, ∀ᶠ n in atTop, ∀ a b, a ≤ b →
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ A := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hx := h.isNondegenerate_left.1.smooth
  have hy := h.isNondegenerate_right.1.smooth
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  have hp := h.isTameFamily_smallChange Q hε hθ hθS hθ0
  have hpS (n : ℕ) : ∀ σ ∈ ({-1, 1} : Set ℝ), ∃ q, IsTame D.isLocalFrameOn D.field q ∧
      ∀ t, S + 1 ≤ σ * t → smallChange Q w (θ n) S (ε n) t = q := by
    rintro σ (rfl | rfl)
    · exact ⟨_, ((D.perturb (h.isTame (-S))).change Q (ε n).1).isTame, fun t ht =>
        h.smallChange_eq_left Q (hθS n) (by linarith)⟩
    · exact ⟨_, ((D.perturb (h.isTame S)).change Q (ε n).2).isTame, fun t ht =>
        h.smallChange_eq_right Q (hθS n) (by linarith)⟩
  obtain ⟨B, hB⟩ := hp.linear_bound
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_fieldInner he hu hu0 B
  set V := 2 * √((frameVolume D.frame).real univ) * 1
  obtain ⟨K₀, hK₀⟩ := exists_abs_chernSimonsDirac_end_le (he := he) hu hu0 hx (C * 2) (V + 1)
  obtain ⟨K₁, hK₁⟩ := exists_abs_chernSimonsDirac_end_le (he := he) hu hu0 hy (C * 2) (V + 1)
  obtain ⟨A, hA⟩ := hp.exists_forall_integral_sq_le hu hu0 hpS
    (chernSimonsDirac he D.field x - chernSimonsDirac he D.field y + K₀ + K₁)
  refine ⟨A, hn.mono fun n ⟨γ, hγ, hn⟩ => ?_⟩
  obtain ⟨x', y', hz'⟩ := hz n
  obtain ⟨g, hg, hy'⟩ := hz'.exists_tendsto_atTop
  have hs := isSmoothField_slice hz'.smooth
  have hxs := hz'.tendsto_atBot.isSmoothField he hs
  have hys := hy'.isSmoothField he hs
  have hflow : IsFlowOn he D.field (smallChange Q w (θ n) S (ε n)) univ (z' n) :=
    ⟨hz'.smooth, fun t _ => hz'.flow t⟩
  refine hA n x' _ (z' n) hflow hxs hys hz'.tendsto_atBot hy' ?_
  -- there are times far out at which the solution is slow
  obtain ⟨E, hE⟩ := hp.exists_forall_integral_sq_le hu hu0 hpS (chernSimonsDirac he D.field x' -
    chernSimonsDirac he D.field (gaugeField he D.field g y'))
  replace hE := hE n x' _ (z' n) hflow hxs hys hz'.tendsto_atBot hy' le_rfl
  have hslow (a : ℝ) : ∃ t ∈ Icc a (a + (|E| + 1)), fieldNorm D.frame 0
      (MonopoleFloer.gradient he D.field (fun _ => 0) (z' n t)) ≤ C * 2 := by
    have h0 := abs_nonneg E
    obtain ⟨t, ht, h1⟩ := exists_mul_le_integral (continuous_fieldNorm_sq he
      (MonopoleFloer.isSmoothFamily_timeDeriv hz'.smooth 1) 0)
        (show a ≤ a + (|E| + 1) by linarith)
    refine ⟨t, ht, ((hC _ _ (hs t) (isSmoothField_slice (hp.smooth n _ hz'.smooth) t)
      (hB n t _ (hs t))).2.trans (mul_le_mul_of_nonneg_left ?_ hC0))⟩
    have h2 : fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ≤ 1 := by
      have h2 : 0 ≤ fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) := Real.sqrt_nonneg _
      refine (sq_le_one_iff₀ h2).1 (le_of_mul_le_mul_right ?_ (show 0 < |E| + 1 by linarith))
      rw [add_sub_cancel_left] at h1
      linarith [hE a (a + (|E| + 1)) (by linarith), le_abs_self E]
    rw [hz'.flow t, fieldNorm_neg] at h2
    exact (add_le_add_right h2 1).trans_eq one_add_one_eq_two
  obtain ⟨κ, hκ⟩ := exists_chernSimonsDirac_gaugeField_eq hγ fun p => (hn p.1 p.2).1
  have hgt (t : ℝ) : (fun q => γ (t, q)) ∈ gaugeGroup D.Slice :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun q => (hn t q).1⟩
  have h1 (t : ℝ) := And.intro (hs t) (And.intro (hgt t) (hκ t _ (hs t)))
  have h2 {l : Filter ℝ} {x₀ : MonopoleFloer.Field D.Slice} (hx₀ : IsSmoothField x₀)
      (hl : TendsToField D.frame l z x₀) : ∀ᶠ t in l, fieldNorm D.frame 0
        (gaugeField he D.field (fun q => γ (t, q)) (z' n t) - x₀) ≤ V + 1 := by
    filter_upwards [((tendsToField_iff he hzs hx₀).1 hl 0).eventually_le_const one_pos] with t ht
    have h3 := isSmoothField_gaugeField (he := he) hdir (hgt t) (hs t)
    exact (fieldNorm_sub_le he h3 (hzs t) hx₀ 0).trans (add_le_add
      (fieldNorm_zero_le_of_forall_norm_le (isSmoothField_sub h3 (hzs t)) zero_le_one
        fun q => (hn t q).2.2) ht)
  have h3 := hK₀ atBot x' (z' n) _ κ hxs h1 hz'.tendsto_atBot (frequently_atBot.2 fun T => by
    obtain ⟨t, ht, h3⟩ := hslow (T - (|E| + 1))
    exact ⟨t, by linarith [ht.2], h3⟩) (h2 hx h.isMovingLine.tendsto_atBot)
  have h4 := hK₁ atTop _ (z' n) _ κ hys h1 hy' (frequently_atTop.2 fun T => by
    obtain ⟨t, ht, h3⟩ := hslow T
    exact ⟨t, ht.1, h3⟩) (h2 hy h.tendsto_atTop)
  linarith [(abs_le.1 h3).2, (abs_le.1 h4).1]

variable {A : ℝ} (hA : ∀ᶠ n in atTop, ∀ a b, a ≤ b →
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ A)
  (hn : ∀ r > 0, ∀ᶠ n in atTop, ∀ t, IsNearPair D.isLocalFrameOn D.field 0 r (z' n t) (z t))
include hA hn

/-- Solutions near the exact one in square mean are near it with all derivatives at bounded
times. -/
private theorem IsRigidLine.eventually_isNearPair_of_mem_Icc {T : ℝ} (hT : 1 ≤ T) (k : ℕ) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T,
      IsNearPair D.isLocalFrameOn D.field k r (z' n t) (z t) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  have hz' (n : ℕ) : IsFlowOn he D.field (smallChange Q w (θ n) S (ε n)) univ (z' n) := by
    obtain ⟨x', y', h1⟩ := hz n
    exact ⟨h1.smooth, fun t _ => h1.flow t⟩
  by_contra H
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  obtain ⟨ψ, hψ, g, hg, v, hv, hlim⟩ := ((h.isTameFamily_smallChange Q hε hθ hθS hθ0).comp
    hφ.tendsto_atTop).exists_subseq_isFlowOn_univ hu hu0 (q := fun t _ => (w t, 0))
      (fun _ _ => ⟨h.contMDiff_form, contMDiff_const⟩)
      (fun t x hx => (tendsto_smallChange Q hε hθ hθ0 t hx).comp hφ.tendsto_atTop)
      (z := fun n => z' (φ n)) (fun n => hz' _) (hφ.tendsto_atTop.eventually hA)
  have hvs := isSmoothField_slice hv.1
  have hgs (n : ℕ) : IsSmoothFamily fun t => gaugeField he D.field (g n) (z' (φ (ψ n)) t) :=
    isSmoothFamily_gaugeField he hu hu0 (hz' _).1 (G := fun _ => g n)
      ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  -- the limit is the exact solution at each time
  have h1 (t : ℝ) : ∃ f ∈ gaugeGroup D.Slice, gaugeField he D.field f (v t) = z t := by
    refine exists_gaugeField_eq_of_forall_isNearPair hu hu0 (hvs t) (hzs t) fun ρ hρ => ?_
    obtain ⟨n, h1, h2⟩ := ((hlim.eventually_fieldNorm_le he hgs hv.1 (mem_univ t)
      (mem_univ (t + 1)) le_rfl 0 (half_pos hρ)).and ((hφ.comp hψ).tendsto_atTop.eventually
        (hn _ (half_pos hρ)))).exists
    exact (IsNearPair.trans hu hu0 ⟨_, hg n, h1 t ⟨le_rfl, by linarith⟩⟩ (h2 t)
      (isSmoothField_slice (hz' _).1 t) (hvs t) (hzs t)).mono le_rfl (add_halves ρ).le
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T)
    ((continuous_fieldNorm_family he hv.1 k).prodMk
      (continuous_fieldNorm_family he h.isMovingLine.smooth k)).continuousOn
  obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 k R
  obtain ⟨n, h2⟩ := (hlim.eventually_fieldNorm_le he hgs hv.1 (mem_univ (-T)) (mem_univ T)
    (by linarith) k (show 0 < r / (C + 1) by positivity)).exists
  refine hφr (ψ n) fun t ht => ?_
  obtain ⟨f, hf, h3⟩ := h1 t
  refine ⟨_, mul_mem_gaugeGroup (hg n) hf, ?_⟩
  have h4 := gaugeField_add_smul (he := he) (u := D.field) (g := f) (v t)
    (gaugeField he D.field (g n) (z' (φ (ψ n)) t) - v t) 1
  rw [one_smul, one_smul, add_sub_cancel, h3, gaugeField_gaugeField hu0 hf (hg n)] at h4
  have h5 := hR t ht
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h5
  rw [h4, add_sub_cancel_left]
  refine (hC f hf _ (hvs t) ((le_abs_self _).trans h5.1) (h3 ▸ (le_abs_self _).trans h5.2) _
    (isSmoothField_sub (isSmoothField_slice (hgs n) t) (hvs t))).trans
      ((mul_le_mul_of_nonneg_left (h2 t ht) hC0).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Lines

/-- **Solutions near the exact one** are near it with all derivatives at each time, for small
changes of the moving one-form. -/
theorem IsRigidLine.eventually_exists_fieldNorm_le
    (hz : ∀ᶠ n in atTop, ∃ x' y', IsPerturbedLine D.isLocalFrameOn D.field
      (smallChange Q w (θ n) S (ε n)) x' y' (z' n))
    (hn : ∀ r > 0, ∀ᶠ n in atTop,
      IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ t, ∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame k (gaugeField D.isLocalFrameOn D.field g (z' n t) - z t) ≤ r := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  by_contra H
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop ((not_eventually.1 H).and_eventually hz)
  have hz' (n : ℕ) := (hφr n).2
  replace hε := hε.comp hφ.tendsto_atTop
  replace hθ0 := hθ0.comp hφ.tendsto_atTop
  replace hn (r : ℝ) (hr : 0 < r) := hφ.tendsto_atTop.eventually (hn r hr)
  obtain ⟨A, hA⟩ := h.exists_eventually_integral_sq_le Q hε (fun n => hθ _) (fun n => hθS _) hθ0 hz'
    (hn 1 one_pos)
  have hs (n : ℕ) : IsSmoothFamily (z' (φ n)) := by
    obtain ⟨x', y', h1⟩ := hz' n
    exact h1.smooth
  have hn0 (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, ∀ t,
      IsNearPair he D.field 0 r (z' (φ n) t) (z t) := by
    set V := 2 * √((frameVolume D.frame).real univ)
    have hV : 0 ≤ V := by positivity
    have hr' : 0 < r / (V + 1) := by positivity
    filter_upwards [hn _ hr'] with n ⟨γ, hγ, hn⟩ t
    have hg : (fun q => γ (t, q)) ∈ gaugeGroup D.Slice :=
      ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun q => (hn t q).1⟩
    refine ⟨_, hg, (fieldNorm_zero_le_of_forall_norm_le (isSmoothField_sub
      (isSmoothField_gaugeField (he := he) hdir hg (isSmoothField_slice (hs n) t)) (hzs t)) hr'.le
        fun q => (hn t q).2.2).trans ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨U, hU, h1⟩ := (isTameFamily_change (D := D.perturb (h.isTame (-S))) (Q := Q)
    hε.fst_nhds).exists_mem_forall_isNearPair hu hu0 (h.isTame (-S))
      (fun x hx => tendsto_perturbation_change hε.fst_nhds hx) hzs
      h.isNondegenerate_left.1.smooth h.isMovingLine.tendsto_atBot
      ((eventually_le_atBot (-S - 3)).mono fun t ht n => ⟨hs n, fun τ hτ => by
        obtain ⟨x', y', h2⟩ := hz' n
        rw [h2.flow τ, h.smallChange_eq_left Q (hθS _) (by linarith [hτ.2])]
        rfl⟩) hA hn0 k hr
  obtain ⟨U', hU', h2⟩ := (isTameFamily_change (D := D.perturb (h.isTame S)) (Q := Q)
    hε.snd_nhds).exists_mem_forall_isNearPair hu hu0 (h.isTame S)
      (fun x hx => tendsto_perturbation_change hε.snd_nhds hx) hzs
      h.isNondegenerate_right.1.smooth h.tendsto_atTop
      ((eventually_ge_atTop (S + 3)).mono fun t ht n => ⟨hs n, fun τ hτ => by
        obtain ⟨x', y', h2⟩ := hz' n
        rw [h2.flow τ, h.smallChange_eq_right Q (hθS _) (by linarith [hτ.1])]
        rfl⟩) hA hn0 k hr
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hU
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hU'
  have hab := And.intro (abs_nonneg a) (abs_nonneg b)
  obtain ⟨n, h1, h2, h3⟩ := (h1.and (h2.and (h.eventually_isNearPair_of_mem_Icc Q hε
    (fun n => hθ _) (fun n => hθS _) hθ0 hz' hA hn0 (T := |a| + |b| + 1) (by linarith) k
      hr))).exists
  refine (hφr n).1 fun t => ?_
  rcases le_or_gt t a with ht | ht
  · exact h1 t (ha t ht)
  rcases le_or_gt b t with ht' | ht'
  · exact h2 t (hb t ht')
  exact h3 t ⟨by linarith [neg_abs_le a], by linarith [le_abs_self b]⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
