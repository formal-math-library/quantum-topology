/-
Monopoles on short steps between pairs near one monopole.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SlowFlows
import Canon.Lemmas.MonopoleFloer.Windows.NearFlows
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearPairs

/-!
# Monopoles on short steps near one monopole

Let `x` be a nondegenerate monopole for one time of a path of data.  We consider short steps near
this time, with perturbations near the one-forms of the path.  A monopole of dimension zero on such
a step may have limits near `x`.  Then it is near `x` at all times, up to gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_windows`: such monopoles.
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Pairs near a gauge transform of a pair near `x` are near `x`. -/
private theorem isNearPair_of_gaugeField {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {w y x : MonopoleFloer.Field Y} (hw : IsSmoothField w) (hy : IsSmoothField y)
    (hx : IsSmoothField x) {h : Y → ℂ} (hh : h ∈ gaugeGroup Y) {δ : ℝ}
    (h1 : fieldNorm e 0 (w - gaugeField he u h y) ≤ δ / 2) (h2 : fieldNorm e 0 (y - x) ≤ δ / 2) :
    IsNearPair he u 0 δ w x := by
  have h3 : IsNearPair he u 0 (δ / 2) w (gaugeField he u h y) :=
    ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
  have h4 : IsNearPair he u 0 (δ / 2) (gaugeField he u h y) x :=
    IsNearPair.gaugeField ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩ hu0 hh
  have h5 := isSmoothField_gaugeField (SeibergWitten.contMDiff_direction he u hu hu0) hh hy
  exact ((h3.symm hu hu0 hw h5).trans hu hu0 h4 h5 hw hx).mono le_rfl (add_halves δ).le

/-- Small one-forms are small for larger bounds, too. -/
private theorem IsSmallForm.mono {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {n : ℕ} {ρ ρ' : ℝ} {c : Fin n → ℝ}
    {b : ℝ → Y → Fin 3 → ℝ} (h : IsSmallForm e ρ c b) (hρ : 0 < ρ) (hρρ : ρ ≤ ρ') :
    IsSmallForm e ρ' c b where
  contMDiff := h.contMDiff
  fieldNorm_timeDeriv_le j k t hjk :=
    (h.fieldNorm_timeDeriv_le j k t (hjk.trans (inv_anti₀ hρ hρρ))).trans hρρ
  eq_zero := h.eq_zero

namespace DataPath

open SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Perturbations that tend to the one-form of the time `s` are near it. -/
private theorem eventually_isNearChange {P : DataPath Y V} {s : V} {q}
    (h : (P.datum s).TendsToForm q (P.form s)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ c : (P.datum s).Change, c.perturbation = q n → P.IsNearChange ρ c := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 : Tendsto (fun n => C * ‖ε n‖) atTop (𝓝 0) := by simpa using hε.norm.const_mul C
  filter_upwards [h1.eventually_le_const hρ] with n hn c hc x hx
  have h2 (x : MonopoleFloer.Field (P.datum s).Slice) : c.perturbation x -
      ((P.form s, 0) : MonopoleFloer.Field (P.datum s).Slice) = Q.map (ε n) x := by
    rw [hc, hq, add_sub_cancel_left]
  exact (congrArg (fieldNorm (P.frame s) 0) (h2 x)).trans_le ((hC _ x hx).trans
    (mul_le_mul_of_nonneg_right hn (by positivity)))

/-- Monopoles for near perturbations at near times have nearly the value of `x` if they are near
it. -/
private theorem exists_forall_abs_value_sub_le_of_near (P : DataPath Y V) (t : V)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {ε : ℝ} (hε : 0 < ε) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ δ > 0, ∀ s, ‖s - t‖ ≤ δ → ∀ {c : (P.datum s).Change}, P.IsNearChange δ c →
      ∀ y, IsStationary (P.isLocalFrameOn s) (P.datum s).field c.perturbation y →
        fieldNorm (P.frame t) 3 (P.transfer s t y - x) ≤ δ →
          |c.datum.value y 0 - (P.datum t).value x 0| ≤ ε := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ, hρ, h1⟩ := exists_forall_abs_value_sub_le P t (half_pos hε)
  obtain ⟨δ, hδ, h2⟩ := SliceDatum.exists_abs_functional_sub_le_of_near (D := P.datum t) hx
    (half_pos hε)
  refine ⟨min ρ δ, lt_min hρ hδ, fun s hs c hc y hy hyx => ?_⟩
  have h3 := h1 s (hs.trans (min_le_left _ _)) c.perturbation c.isTame
    (hc.mono (min_le_left _ _)) y hy.smooth
  have h4 := h2 _ (isSmoothField_transfer (P := P) (s := s) (t := t) hy.smooth)
    (hyx.trans (min_le_right _ _))
  have h5 : P.slopeNorm s y (c.perturbation y) = 0 :=
    (congrArg (fieldNorm (P.frame s) 0) hy.gradient_eq_zero).trans (fieldNorm_zero_right 0)
  have h6 : |c.datum.value y 0 - (P.datum t).value (P.transfer s t y) 0| ≤ ε / 2 :=
    h3.trans_eq (by rw [h5]; ring)
  have h7 : (P.datum t).value (P.transfer s t y) 0 - (P.datum t).value x 0 =
      (P.datum t).functional (P.transfer s t y) - (P.datum t).functional x := by
    simp only [SliceDatum.value]
    ring
  rw [← sub_add_sub_cancel _ ((P.datum t).value (P.transfer s t y) 0), ← add_halves ε]
  exact (abs_add_le _ _).trans (add_le_add h6 (h7 ▸ h4))

/-- Monopoles of the same classes and degrees have the same fall of the values. -/
private theorem value_sub_eq {D D' : SliceDatum} {g : D.CriticalClass} {g' : D'.CriticalClass}
    {a y : MonopoleFloer.Field D.Slice} {a' y' : MonopoleFloer.Field D'.Slice} {m : ℤ}
    (ha : g.IsRepresentedBy a) (hy : g.IsRepresentedBy y) (ha' : g'.IsRepresentedBy a')
    (hy' : g'.IsRepresentedBy y') (h : D.HasDegree y m) (h' : D'.HasDegree y' m)
    (hd : ∀ k, D.HasDegree a k → D'.HasDegree a' k) :
    D.value a 0 - D'.value a' 0 = D.value y 0 - D'.value y' 0 := by
  obtain ⟨l, hl, rfl⟩ := hy.iff.1 ha
  obtain ⟨l', hl', rfl⟩ := hy'.iff.1 ha'
  obtain ⟨k, hk, h1⟩ := h.gaugeField hy.isMonopole.smooth hl
  obtain ⟨k', hk', h2⟩ := h'.gaugeField hy'.isMonopole.smooth hl'
  obtain rfl := (hd k hk).eq hk'
  simp only [SliceDatum.value] at h1 h2 ⊢
  linarith

/-- Paths are near `x` at early times if a gauge transform of their limit is. -/
private theorem exists_isNearPair [MeasurableSpace Y] [BorelSpace Y] {P : DataPath Y V} {t s s' : V}
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {x y : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hy : IsSmoothField y) {h : Y → ℂ} (hh : h ∈ gaugeGroup Y)
    (hzy : TendsToField (P.frame s) atBot z
      (gaugeField (P.isLocalFrameOn s) (P.datum s).field h y)) {δ : ℝ} (hδ : 0 < δ)
    (hyx : fieldNorm (P.frame t) 0 (P.transfer s t y - x) ≤ δ / 2) :
    ∃ r, IsNearPair (P.isLocalFrameOn t) (P.datum t).field 0 δ
      (P.transfer ((TimeLine.step s s').toFun r) t (z r)) x := by
  have hu := (P.datum t).contMDiff_field
  have hu0 := (P.datum t).field_ne_zero
  set a := gaugeField (P.isLocalFrameOn s) (P.datum s).field h y with ha
  have has : IsSmoothField a := isSmoothField_gaugeField (SeibergWitten.contMDiff_direction
    (P.isLocalFrameOn s) _ (P.datum s).contMDiff_field (P.datum s).field_ne_zero) hh hy
  obtain ⟨C, hC⟩ := P.exists_fieldNorm_le_transfer t s
  have hzr := isSmoothField_slice hz
  have h1 := ((tendsToField_iff (P.isLocalFrameOn s) hzr has).1 hzy 0).const_mul C
  rw [mul_zero] at h1
  obtain ⟨r, h2, h3⟩ :=
    ((h1.eventually_le_const (half_pos hδ)).and (eventually_lt_atBot (-1))).exists
  refine ⟨r, ?_⟩
  rw [(TimeLine.step s s').eq_left r h3]
  have hT {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) : IsSmoothField (P.transfer s t w) :=
    isSmoothField_transfer hw
  refine isNearPair_of_gaugeField (Y := Y) (he := P.isLocalFrameOn t) (y := P.transfer s t y) hu hu0
    (hT (hzr r)) (hT hy) hx hh ?_ hyx
  have h4 := hC _ (hT (isSmoothField_sub (hzr r) has))
  rw [transfer_transfer, transfer_self, transfer_sub, ha, transfer_gaugeField] at h4
  exact h4.trans h2

/-- **Monopoles on short steps stay near a monopole** if their limits are near it and have the same
degree. -/
theorem exists_forall_eventually_windows [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y V)
    (t : V) {x : MonopoleFloer.Field Y} (hx : (P.datum t).IsNondegenerate x) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ {s s'},
      ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ {q q'}, (P.datum s).TendsToForm q (P.form s) →
      (P.datum s').TendsToForm q' (P.form s') → ∀ᶠ n in atTop, ∃ ρ > 0,
        ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, c.perturbation = q n →
        c'.perturbation = q' n → ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
          {W : (P.line (.step s s')).Continuation (hr.counted d) (hr'.counted d')},
          ((P.toLine (.step s s')).change c c').cylinders.IsShift W →
        ∀ {Q : (P.line (.step s s')).Family Unit}, Q.metric () = 1 → Q.IsCylindrical W →
        ∀ {b}, IsSmallForm (P.frame t) ρ ![-1, 0] b → (∀ v, (P.line (.step s s')).theory.IsField v →
          Q.term () v = ((P.comp (TimeLine.step s s').contDiff).datum 0).pathEquiv
            (0, fun r => P.stepPerturbation s s' (q n) (q' n) b r
              ((P.comp (TimeLine.step s s').contDiff).slice v r))) →
        ∀ {g g' y y' m}, g.IsRepresentedBy y → g'.IsRepresentedBy y' → c.datum.HasDegree y m →
          c'.datum.HasDegree y' m → fieldNorm (P.frame t) 3 (P.transfer s t y - x) ≤ δ →
          fieldNorm (P.frame t) 3 (P.transfer s' t y' - x) ≤ δ →
        ∀ {v}, v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits g g') →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) 0 →
          ∃ z a a', IsSmoothFamily z ∧ TendsToField (P.frame s) atBot z a ∧
            TendsToField (P.frame s') atTop z a' ∧ g.IsRepresentedBy a ∧ g'.IsRepresentedBy a' ∧
            (P.line (.step s s')).theory.IsGaugeEquivalent v ((P.datum 0).pathEquiv (0, z)) ∧
            ∀ τ : ℝ, ∃ h ∈ gaugeGroup Y, ∀ r ∈ Icc (τ - 1) (τ + 2), fieldNorm (P.frame t) k
              (gaugeField (P.isLocalFrameOn t) (P.datum t).field h
                (P.transfer ((TimeLine.step s s').toFun r) t (z r)) - x) ≤ ε := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨δ, hδ, hN⟩ := P.exists_forall_eventually_near t hx k hε
  obtain ⟨ρ₁, hρ₁, hD⟩ := P.exists_forall_isLineFlow_of_pos t 5 (half_pos hδ)
  obtain ⟨ρ₂, hρ₂, hV⟩ := P.exists_forall_abs_value_sub_le_of_near t hx.1.smooth
    (show 0 < δ / 256 by positivity)
  obtain ⟨ρ₃, hρ₃, hT⟩ := P.exists_forall_isNearTerm t hρ₁
  refine ⟨min (min (δ / 2) (ρ₁ / 4)) (min ρ₂ ρ₃), by positivity, ?_⟩
  intro s s' hs hs' q q' hq hq'
  simp only [le_min_iff] at hs hs'
  have hδ' := half_le_self hδ.le
  filter_upwards [hN (hs.1.1.trans hδ') (hs'.1.1.trans hδ') hq hq',
    eventually_isNearChange hq (lt_min hρ₂ hρ₃), eventually_isNearChange hq' (lt_min hρ₂ hρ₃)]
    with n ⟨η, hη, hn⟩ h1 h1'
  refine ⟨min η ρ₃, lt_min hη hρ₃, ?_⟩
  intro c c' hc hc' hr d hr' d' W hW Q hQ hQW b hb hQb g g' y y' m hg hg' hy hy' hyx hyx' v hv hvs
    hvd
  simp only [le_min_iff] at hyx hyx'
  have hL := TimeLine.isSlow_step hs.1.2 hs'.1.2
  obtain ⟨z, a, a', hvz, hz, hza, hza', ha, ha', hdeg, hE⟩ := hD (L := .step s s')
    (fun τ => ⟨hL.1 τ, hL.2 τ⟩) hW hQ hQW
    (hT hs.2.2 hs'.2.2 ((h1 c hc).mono (min_le_right _ _)) ((h1' c' hc').mono (min_le_right _ _))
      (hb.mono (lt_min hη hρ₃) (min_le_right _ _)) (hc ▸ hc' ▸ hQb)) hQb hv hvs
        (j := 0) (by simpa using hvd)
  have h2 : c.datum.value a 0 - c'.datum.value a' 0 = c.datum.value y 0 - c'.datum.value y' 0 :=
    value_sub_eq ha hg ha' hg' hy hy' fun k hk =>
      (congrArg (c'.datum.HasDegree a') (add_zero k)).mp (hdeg k hk)
  refine ⟨z, a, a', hz.1, hza, hza', ha, ha', hvz, hn (hb.mono (lt_min hη hρ₃)
    (min_le_left _ _)) hz (fun T T' hT => (hE T T' hT).trans ?_) ?_⟩
  · have h3 := abs_le.1 (hV s hs.2.1 ((h1 c hc).mono (min_le_left _ _)) y hg.isMonopole.1 hyx.2.1)
    have h4 := abs_le.1
      (hV s' hs'.2.1 ((h1' c' hc').mono (min_le_left _ _)) y' hg'.isMonopole.1 hyx'.2.1)
    rw [h2]
    linarith [h3.2, h4.1]
  · obtain ⟨h, hh, rfl⟩ := hg.iff.1 ha
    exact exists_isNearPair hz.1 hx.1.smooth hg.isMonopole.smooth hh hza hδ
      ((fieldNorm_mono (Nat.zero_le 3) _).trans hyx.1.1)

end DataPath

end FurtherProofs.MonopoleKnot
