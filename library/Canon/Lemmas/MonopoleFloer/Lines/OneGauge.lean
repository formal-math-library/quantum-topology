/-
One gauge transformation on a whole moving cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferLimits
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedNear
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowPhase

/-!
# One gauge transformation on a moving cylinder

Let the metric of a cylinder move near one time, and let a pair be near one irreducible pair of the
slice on each window, up to gauge transformations of the slice.  Then one gauge transformation of
the cylinder brings it near this pair everywhere, and its limits become given monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_turn_mem_near`: **one gauge transformation on the
  whole cylinder.**
-/

open Filter Manifold MonopoleFloer MeasureTheory Set
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Members of a set that fit on windows may be given far out. -/
private theorem exists_forall_windows {α : Type*} {G : Set α} {p : α → ℝ → Prop} {a b : α}
    (ha : a ∈ G) (hb : b ∈ G) (hpa : ∀ᶠ r in atBot, p a r) (hpb : ∀ᶠ r in atTop, p b r)
    (hw : ∀ τ : ℝ, ∃ h ∈ G, ∀ r ∈ Icc (τ - 1) (τ + 2), p h r) : ∃ (J : ℤ) (h : ℤ → α),
      (∀ j, h j ∈ G) ∧ (∀ j : ℤ, ∀ r ∈ Icc (j - 1 : ℝ) (j + 2), p (h j) r) ∧
        (∀ j ≤ -J, h j = a) ∧ ∀ j ≥ J, h j = b := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 hpa
  obtain ⟨n, hn⟩ := eventually_atTop.1 hpb
  choose h hh hp using hw
  set J := max 1 (max ⌈2 - m⌉ ⌈n + 1⌉)
  have h0 : 1 ≤ J := le_max_left _ _
  have h1 : 2 - m ≤ J := (Int.le_ceil _).trans (Int.cast_le.2 ((le_max_left _ _).trans
    (le_max_right _ _)))
  have h2 : n + 1 ≤ J := (Int.le_ceil _).trans (Int.cast_le.2 ((le_max_right _ _).trans
    (le_max_right _ _)))
  refine ⟨J, fun j => if j ≤ -J then a else if J ≤ j then b else h j, fun j => ?_,
    fun j r hr => ?_, fun j hj => if_pos hj, fun j hj => ?_⟩
  · dsimp only
    split_ifs
    exacts [ha, hb, hh j]
  · dsimp only
    split_ifs with h3 h4
    · refine hm r ?_
      have : (j : ℝ) ≤ -J := by exact_mod_cast h3
      linarith [hr.2]
    · refine hn r ?_
      have : (J : ℝ) ≤ j := by exact_mod_cast h4
      linarith [hr.1]
    · exact hp j r hr
  · dsimp only
    rw [if_neg (by omega), if_pos hj]

/-- The distance of two paths as fields on the cylinder. -/
private theorem norm_pathEquiv_sub_le (D : SliceDatum) (c : ℝ → D.Slice → ℝ)
    (z z' : ℝ → MonopoleFloer.Field D.Slice) (p : ℝ × D.Slice) :
    ‖D.pathEquiv (c, z) p - D.pathEquiv (0, z') p‖ ≤
      |c p.1 p.2| + ‖(z p.1).1 p.2 - (z' p.1).1 p.2‖ + ‖(z p.1).2 p.2 - (z' p.1).2 p.2‖ := by
  have h0 : D.pathEquiv (c - 0, z - z') p = D.pathEquiv (c, z) p - D.pathEquiv (0, z') p :=
    congrFun (D.pathLinear.map_sub (c, z) (0, z')) p
  rw [← h0, ← slicePair.norm_map, D.slicePair_pathEquiv, D.norm_toSection]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
  set a := (z p.1).1 p.2 - (z' p.1).1 p.2
  set b := (z p.1).2 p.2 - (z' p.1).2 p.2
  have h1 (k : Fin 3) : a k * a k ≤ ‖a‖ ^ 2 := by
    have h2 := norm_le_pi_norm a k
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  have h6 := abs_mul_abs_self (c p.1 p.2)
  have h7 := mul_nonneg (abs_nonneg (c p.1 p.2)) (norm_nonneg a)
  have h8 := mul_nonneg (abs_nonneg (c p.1 p.2)) (norm_nonneg b)
  have h9 := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  have h10 : (c - 0) p.1 p.2 = c p.1 p.2 := sub_zero _
  simp only [Fin.sum_univ_three, real_inner_self_eq_norm_sq, h10]
  change c p.1 p.2 * c p.1 p.2 + (‖b‖ ^ 2 + 1 / 4 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2)) ≤ _
  linarith [sq_nonneg ‖a‖]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- The distance of a gauge transform of a path from a constant path. -/
private theorem norm_gauge_sub_le {s s' : ℝ} (L : TimeLine s s') {g : ℝ × Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) {z : ℝ → MonopoleFloer.Field Y}
    {v : ℝ × Y → PairSpace} (hv : v = (P.datum 0).pathEquiv (0, z)) (x : MonopoleFloer.Field Y)
    {r : ℝ} {q : Y} (h1 : ‖g (r, q)‖ = 1) {w : MonopoleFloer.Field Y}
    (hw : gaugeField (P.isLocalFrameOn (L.toFun r)) (P.datum (L.toFun r)).field
      (fun y => g (r, y)) (z r) = w) :
    ‖gauge (P.lineFrame L) g v (r, q) - (P.datum 0).pathEquiv (0, fun _ => x) (r, q)‖ ≤
      ‖deriv (fun t => g (t, q)) r‖ + ‖w.1 q - x.1 q‖ + ‖w.2 q - x.2 q‖ := by
  subst hw hv
  have h2 := (P.comp L.contDiff).gauge_pathEquiv hg 0 z
  rw [← (P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0] at h2
  refine (congrArg (fun u : ℝ × Y → PairSpace => ‖u (r, q) - _‖) h2).trans_le ?_
  refine (norm_pathEquiv_sub_le (P.datum 0) (fun t y => (0 : ℝ → Y → ℝ) t y -
    ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im : ℝ → Y → ℝ)
    (fun t => gaugeField (P.isLocalFrameOn (L.toFun t)) (P.datum (L.toFun t)).field
      (fun y => g (t, y)) (z t) : ℝ → MonopoleFloer.Field Y) (fun _ => x) (r, q)).trans ?_
  refine add_le_add_left (add_le_add_left ?_ _) _
  change |0 - ((g (r, q))⁻¹ * deriv (fun t => g (t, q)) r).im| ≤ _
  rw [zero_sub, abs_neg]
  refine (Complex.abs_im_le_norm _).trans_eq ?_
  rw [norm_mul, norm_inv, h1, inv_one, one_mul]

omit [ConnectedSpace Y] in
/-- Pairs at near times have nearly the same components. -/
private theorem exists_norm_transfer_sub_le (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ s, |s - t| ≤ ρ → ∀ (x : MonopoleFloer.Field Y) y,
      ‖(P.transfer t s x).1 y - x.1 y‖ ≤ η * ‖x.1 y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y i j =>
    frameMatrix (P.isLocalFrameOn t) (P.frame s) y i j)
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (P.contMDiff_frameMatrix t i)) t
  have h1 : ∀ᶠ s in 𝓝 t, 3 * (C * |s - t|) ≤ η :=
    ((by fun_prop : Continuous fun s => 3 * (C * |s - t|)).tendsto' t 0
      (by simp)).eventually_le_const hη
  obtain ⟨ρ, hρ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hC.and h1)
  refine ⟨ρ, hρ, fun s hs x y => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (Metric.mem_closedBall.2 hs)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have h5 : ((P.transfer t s x).1 y - x.1 y) k =
      ∑ j, (frameMatrix (P.isLocalFrameOn t) (P.frame s) y k j -
        frameMatrix (P.isLocalFrameOn t) (P.frame t) y k j) * x.1 y j := by
    simp only [SeibergWitten.frameMatrix_self, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  have h6 (j : Fin 3) : ‖(frameMatrix (P.isLocalFrameOn t) (P.frame s) y k j -
      frameMatrix (P.isLocalFrameOn t) (P.frame t) y k j) * x.1 y j‖ ≤
        C * |s - t| * ‖x.1 y‖ := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (_ : Fin 3 → ℝ) j).trans
      ((norm_le_pi_norm (_ : Fin 3 → Fin 3 → ℝ) k).trans (h3 y))) (norm_le_pi_norm _ j)
        (norm_nonneg _) (by positivity)
  rw [h5]
  refine (norm_sum_le_of_le _ fun j _ => h6 j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Paths with a limit near `x`, up to gauge, are near `x`. -/
private theorem eventually_fieldNorm_le {t s δ : ℝ} {k : ℕ} {x a : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (ha : IsSmoothField a) {σ : ℝ → ℝ} {l : Filter ℝ}
    (hσ : ∀ᶠ r in l, σ r = s) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hza : TendsToField (P.frame s) l z a) {h : Y → ℂ} (hh : h ∈ gaugeGroup Y) (hδ : 0 < δ)
    (hax : fieldNorm (P.frame t) k (P.transfer s t
      (gaugeField (P.isLocalFrameOn s) (P.datum s).field h a) - x) ≤ δ) :
    ∀ᶠ r in l, fieldNorm (P.frame t) k (gaugeField (P.isLocalFrameOn t) (P.datum t).field h
      (P.transfer (σ r) t (z r)) - x) ≤ 2 * δ := by
  have hn (s : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn s) (P.datum s).field
    (P.datum s).contMDiff_field (P.datum s).field_ne_zero
  have hzs := isSmoothField_slice hz
  have h1 (r : ℝ) := isSmoothField_gaugeField (he := P.isLocalFrameOn s) (hn s) hh (hzs r)
  have h2 := isSmoothField_gaugeField (he := P.isLocalFrameOn s) (hn s) hh ha
  have h3 := (tendsToField_iff (P.isLocalFrameOn s) h1 h2).1 (hza.gaugeField (hn s) hh hzs ha)
  have h4 := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn t) (l := l) tendsto_const_nhds
    (s := fun _ => s) (t := fun _ => t) tendsto_const_nhds h1 h2
    (tendsto_fieldNorm_of_frame (P.isLocalFrameOn s) (P.isLocalFrameOn t) h1 h2 h3) k
  filter_upwards [hσ, h4.eventually_le_const hδ] with r h5 h6
  rw [h5, ← transfer_gaugeField]
  have h7 := fieldNorm_sub_le (P.isLocalFrameOn t) (isSmoothField_transfer (P := P) (s := s)
    (t := t) (h1 r)) (isSmoothField_transfer (P := P) (s := s) (t := t) h2) hx k
  linarith

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Pairs over moving metrics are a smooth path. -/
private theorem isSmoothFamily_transfer_comp {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (t : ℝ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFamily fun r => P.transfer (σ r) t (z r) := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => ((σ p.1, t), p.2) :=
    ((hσ.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 := P.contMDiff_frameMatrix_pair.comp h1
  exact ⟨contMDiff_pi_space.2 fun i => contMDiff_finsetSum (t := Finset.univ)
    (f := fun j (p : ℝ × Y) => frameMatrix (P.isLocalFrameOn (σ p.1)) (P.frame t) p.2 i j *
      (z p.1).1 p.2 j) fun j _ => ContMDiff.mul
        (contMDiff_pi_space.1 (contMDiff_pi_space.1 h2 i) j) (contMDiff_pi_space.1 hz.1 j), hz.2⟩

/-- **One gauge transformation on the whole line** brings a pair near `x` if it is so on each
window.  Its limits become given monopoles. -/
theorem exists_turn_mem_near (t : ℝ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx0 : x.2 ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {s s'} {L : TimeLine s s'},
      (∀ τ, |L.toFun τ - t| ≤ δ) → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}
        {A B : ∀ i, (Sum.elim (fun _ : Unit => c.datum) (fun _ : Unit => c'.datum) i).Monopole},
        (∀ i, (A i).toClass = (B i).toClass) →
        fieldNorm (P.frame t) 2 (P.transfer s t (B (.inl ())).1 - x) ≤ δ →
        fieldNorm (P.frame t) 2 (P.transfer s' t (B (.inr ())).1 - x) ≤ δ →
        ∀ {z : ℝ → MonopoleFloer.Field Y} {v : ℝ × Y → PairSpace}, IsSmoothFamily z →
          TendsToField (P.frame s) atBot z (A (.inl ())).1 →
          TendsToField (P.frame s') atTop z (A (.inr ())).1 →
          v = (P.datum 0).pathEquiv (0, z) → (P.line L).theory.IsField v →
          v ∈ ((P.toLine L).change c c').ends.near A →
          (∀ τ : ℝ, ∃ h ∈ gaugeGroup Y, ∀ r ∈ Icc (τ - 1) (τ + 2), fieldNorm (P.frame t) 2
            (gaugeField (P.isLocalFrameOn t) (P.datum t).field h
              (P.transfer (L.toFun r) t (z r)) - x) ≤ δ) →
          ∃ g : boundedGaugeGroup (P.lineFrame L),
            turn g v ∈ ((P.toLine L).change c c').ends.near B ∧
            ∀ p, ‖turn g v p - (P.datum 0).pathEquiv (0, fun _ => x) p‖ ≤ ε := by
  obtain ⟨X, hX⟩ := isCompact_univ.exists_bound_of_continuousOn hx.1.continuous.continuousOn
  have hX0 : 0 ≤ X := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact (norm_nonneg _).trans (hX y trivial)
  obtain ⟨δ₀, hδ₀, hw⟩ := SeibergWitten.VortexSurface.exists_phase_of_windows
    (he := P.isLocalFrameOn t) (P.datum t).contMDiff_field (P.datum t).field_ne_zero hx hx0
    (ε := ε / 4) (by positivity)
  obtain ⟨ρ, hρ, hρx⟩ := P.exists_norm_transfer_sub_le t (η := ε / 4 / (X + ε / 4))
    (by positivity)
  refine ⟨min (δ₀ / 2) ρ, by positivity, fun {s s' L} hL c c' A B hAB hBs hBs' z v hz hza hzb
    hv hvf hvn hwin => ?_⟩
  have hδ := min_le_left (δ₀ / 2) ρ
  have hδ' : 0 < min (δ₀ / 2) ρ := by positivity
  obtain ⟨h₀, hh₀, hB₀⟩ := ((A (.inl ())).isRepresentedBy.iff).1
    (hAB (.inl ()) ▸ (B (.inl ())).isRepresentedBy)
  obtain ⟨h₁, hh₁, hB₁⟩ := ((A (.inr ())).isRepresentedBy.iff).1
    (hAB (.inr ()) ▸ (B (.inr ())).isRepresentedBy)
  have e₀ := P.eventually_fieldNorm_le hx (A (.inl ())).2.smooth (σ := L.toFun) (by
    filter_upwards [eventually_lt_atBot (-L.bound)] with r hr using L.eq_left r hr) hz hza hh₀ hδ'
    (hB₀ ▸ hBs)
  have e₁ := P.eventually_fieldNorm_le hx (A (.inr ())).2.smooth (σ := L.toFun) (by
    filter_upwards [eventually_gt_atTop L.bound] with r hr using L.eq_right r hr) hz hzb hh₁ hδ'
    (hB₁ ▸ hBs')
  obtain ⟨J, h, hh, hJ, hJ₀, hJ₁⟩ := exists_forall_windows hh₀ hh₁ e₀ e₁ fun τ =>
    (hwin τ).imp fun h hh => ⟨hh.1, fun r hr => (hh.2 r hr).trans (by linarith)⟩
  obtain ⟨γ, hγ, hγh, hγx⟩ := hw _ (P.isSmoothFamily_transfer_comp L.contDiff t hz) h hh
    fun j r hr => (hJ j r hr).trans (by linarith)
  have hγ1 (p : ℝ × Y) : ‖γ p‖ = 1 := (hγx p.1 p.2).1
  have hn (p : ℝ × Y) : ‖gauge (P.lineFrame L) γ v p - (P.datum 0).pathEquiv (0, fun _ => x) p‖ ≤
      ε := by
    obtain ⟨r, q⟩ := p
    obtain ⟨-, h2, h3, h4⟩ := hγx r q
    set y := gaugeField (P.isLocalFrameOn t) (P.datum t).field (fun q => γ (r, q))
      (P.transfer (L.toFun r) t (z r))
    have h5 : gaugeField (P.isLocalFrameOn (L.toFun r)) (P.datum (L.toFun r)).field
        (fun y => γ (r, y)) (z r) = P.transfer t (L.toFun r) y := by
      rw [show y = _ from (P.transfer_gaugeField _).symm, transfer_transfer, transfer_self]
    refine (P.norm_gauge_sub_le L hγ hv x (hγ1 _) h5).trans ?_
    have h6 := hρx _ ((hL r).trans (min_le_right _ _)) y q
    have h7 : ‖y.1 q‖ ≤ X + ε / 4 := by
      linarith [norm_le_norm_add_norm_sub' (y.1 q) (x.1 q), hX q trivial]
    have h8 := h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [div_mul_cancel₀ _ (by positivity)] at h8
    have h9 := norm_sub_le_norm_sub_add_norm_sub ((P.transfer t (L.toFun r) y).1 q) (y.1 q)
      (x.1 q)
    have h10 : (P.transfer t (L.toFun r) y).2 = y.2 := rfl
    rw [h10]
    linarith
  have hγ₀ (r : ℝ) (hr : r ≤ -J - 1) (q : Y) : γ (r, q) = h₀ q := by
    have h1 : (⌊r⌋ : ℝ) ≤ ((-J - 1 : ℤ) : ℝ) := (Int.floor_le r).trans (by push_cast; exact hr)
    have h2 : ⌊r⌋ ≤ -J - 1 := Int.cast_le.1 h1
    rw [hγh ⌊r⌋ ((hJ₀ _ (by omega)).trans (hJ₀ _ (by omega)).symm) r
      ⟨Int.floor_le r, (Int.lt_floor_add_one r).le⟩, hJ₀ _ (by omega)]
  have hγ₁ (r : ℝ) (hr : J ≤ r) (q : Y) : γ (r, q) = h₁ q := by
    have h2 : J ≤ ⌊r⌋ := Int.le_floor.2 hr
    rw [hγh ⌊r⌋ ((hJ₁ _ (by omega)).trans (hJ₁ _ (by omega)).symm) r
      ⟨Int.floor_le r, (Int.lt_floor_add_one r).le⟩, hJ₁ _ (by omega)]
  obtain ⟨C, hC⟩ := hvf.2
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hx.2.continuous.continuousOn
  let g : boundedGaugeGroup (P.lineFrame L) :=
    ⟨fun p => ⟨γ p, mem_sphere_zero_iff_norm.2 (hγ1 p)⟩, hγ, C + (ε + (X + D)), fun p => by
      have h2 : gaugeForm (P.lineFrame L) γ p = (v p).fst - (gauge (P.lineFrame L) γ v p).fst :=
        (sub_sub_cancel _ _).symm
      have h3 := (P.datum 0).norm_pathEquiv_zero_le (fun _ => x) p
      have h4 := norm_le_norm_add_norm_sub' (gauge (P.lineFrame L) γ v p)
        ((P.datum 0).pathEquiv (0, fun _ => x) p)
      refine (congrArg norm h2).trans_le (norm_sub_le_of_le ((WithLp.norm_fst_le _ (v p)).trans
        (hC p)) ((WithLp.norm_fst_le _ (gauge (P.lineFrame L) γ v p)).trans ?_))
      linarith [hn p, hX p.2 trivial, hD p.2 trivial]⟩
  refine ⟨g, SpincBundle.Ends.turn_mem_near hvn g
    (h := fun i => i.casesOn (fun _ => h₀) fun _ => h₁) (R := J + 1) ?_ ?_ ?_, hn⟩
  · rintro (⟨⟩ | ⟨⟩)
    exacts [hh₀, hh₁]
  · rintro (⟨⟩ | ⟨⟩) τ y hτ
    · have h1 : ((P.toLine L).change c c').ends.map (.inl ()) (τ, y) = (τ - (L.bound + 20), y) :=
        Prod.ext (show τ + -1 * 20 + -1 * L.bound = _ by ring) rfl
      have h2 : J + 1 < -1 * τ := hτ
      exact (congrArg γ h1).trans (hγ₀ _ (by linarith [L.one_le_bound]) y)
    · have h1 : ((P.toLine L).change c c').ends.map (.inr ()) (τ, y) = (τ + (L.bound + 20), y) :=
        Prod.ext (show τ + 1 * 20 + 1 * L.bound = _ by ring) rfl
      have h2 : J + 1 < 1 * τ := hτ
      exact (congrArg γ h1).trans (hγ₁ _ (by linarith [L.one_le_bound]) y)
  · rintro (⟨⟩ | ⟨⟩)
    exacts [hB₀.symm, hB₁.symm]

end DataPath

end FurtherProofs.MonopoleKnot
