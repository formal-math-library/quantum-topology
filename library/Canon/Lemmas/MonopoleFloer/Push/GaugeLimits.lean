/-
Limits of gauge equivalent points of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Push.BoundaryPoints
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit

/-!
# Limits of gauge equivalent points

The orbits of the gauge group are closed in the blow-up of the space of pairs, so limits of gauge
equivalent points are gauge equivalent.  Irreducible critical points of a regular perturbation are
isolated up to gauge, and critical points of perturbations with hills which tend to a point on the
boundary are unique up to gauge.

## Main results

* `MonopoleFloer.TendsToPair.areGaugeEquivalent`: limits of gauge equivalent points.
* `MonopoleFloer.TendsToPair.eventually_isRepresentedBy`: irreducible critical points are isolated.
* `MonopoleFloer.IsLift.eventually_areGaugeEquivalent`: lifts are unique.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- Convergence is kept by a gauge transformation. -/
theorem TendsToPair.gauge {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ᶠ n in atTop, IsSmoothField ((c n).form, (c n).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    TendsToPair e (fun n => (c n).gauge (e := e) he u g) (c₀.gauge (e := e) he u g) := by
  refine ⟨fun m => ?_, h.tendsto_radius⟩
  obtain ⟨C, -, hC⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 m
    (max (fieldNorm e m (c₀.form, c₀.spinor))
      (fieldNorm e m (gaugeField he u g (c₀.form, c₀.spinor))))
  have h1 := (h.tendsto_fieldNorm m).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun n => Real.sqrt_nonneg _) (hc.mono fun n hn => ?_) h1
  have h2 := hC g hg _ hc₀ (le_max_left _ _) (le_max_right _ _)
    ((c n).form - c₀.form, (c n).spinor - c₀.spinor) ⟨hn.1.sub hc₀.1, hn.2.sub hc₀.2⟩
  refine (congrArg _ ?_).trans_le h2
  have h3 := gaugeField_add_smul (he := he) (u := u) (g := g) (c₀.form, c₀.spinor)
    ((c n).form - c₀.form, (c n).spinor - c₀.spinor) 1
  rw [one_smul, one_smul, ← sub_eq_iff_eq_add'] at h3
  rw [← h3, Prod.mk_add_mk, add_sub_cancel, add_sub_cancel]
  rfl

omit [T2Space Y] hu hu0 in
include he in
/-- Constant sequences converge. -/
theorem tendsToPair_const {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    TendsToPair e (fun _ => c) c := by
  have h (m : ℕ) : fieldNorm e m (0 : Field Y) = 0 := by simpa using fieldNorm_smul he m hc 0
  exact ⟨fun m => by simp only [sub_self]; exact h m ▸ tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Limits of gauge equivalent points** are gauge equivalent. -/
theorem TendsToPair.areGaugeEquivalent {c c' : ℕ → BlownUp Y} {c₀ c₀' : BlownUp Y}
    (h : TendsToPair e c c₀) (h' : TendsToPair e c' c₀')
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (hc₀' : IsSmoothField (c₀'.form, c₀'.spinor))
    (hc : ∃ᶠ n in atTop, IsSmoothField ((c n).form, (c n).spinor) ∧
      AreGaugeEquivalent (e := e) he u (c n) (c' n)) :
    AreGaugeEquivalent (e := e) he u c₀ c₀' := by
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hc
  choose h1 g hg h2 using h1
  have hn := contMDiff_direction he u hu hu0
  have h3 : Tendsto (fun n => fieldNorm e 0 (gaugeField he u (g n) (c₀.form, c₀.spinor) -
      (c₀'.form, c₀'.spinor))) atTop (𝓝 0) := by
    have h3 := ((h.tendsto_fieldNorm 0).add (h'.tendsto_fieldNorm 0)).comp hφ.tendsto_atTop
    rw [add_zero] at h3
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) h3
    have h4 := isSmoothField_gaugeField (he := he) hn (hg n) (h1 n)
    have h5 := gaugeField_add_smul (he := he) (u := u) (g := g n) (c₀.form, c₀.spinor)
      ((c (φ n)).form - c₀.form, (c (φ n)).spinor - c₀.spinor) 1
    rw [one_smul, one_smul, Prod.mk_add_mk, add_sub_cancel, add_sub_cancel,
      ← sub_eq_iff_eq_add'] at h5
    have h6 := fieldNorm_sub_le he (isSmoothField_gaugeField hn (hg n) hc₀) h4 hc₀' 0
    rw [fieldNorm_sub_comm he (isSmoothField_gaugeField hn (hg n) hc₀) h4, h5,
      fieldNorm_zero_turnField hu0 (hg n)] at h6
    refine h6.trans_eq (congrArg _ ?_)
    simp only [h2]
    rfl
  obtain ⟨γ, hγ, h4⟩ := exists_gaugeField_eq_of_tendsto hu hu0 hc₀' hc₀ hg h3
  refine ⟨γ, hγ, BlownUp.ext (congrArg Prod.fst h4).symm ?_ (congrArg Prod.snd h4).symm⟩
  refine tendsto_nhds_unique (h'.tendsto_radius.comp hφ.tendsto_atTop) ?_
  exact (h.tendsto_radius.comp hφ.tendsto_atTop).congr fun n => by simp [h2, BlownUp.gauge]

end MonopoleFloer

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : CriticalClass he u q}
  {c c' : BlownUp Y}

/-- Classes with a common representative are equal. -/
theorem CriticalClass.IsRepresentedBy.unique (ha : a.IsRepresentedBy he u q c)
    (hb : b.IsRepresentedBy he u q c) : a = b := by
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hb
  rfl

/-- Representatives of one class are gauge equivalent. -/
theorem CriticalClass.IsRepresentedBy.areGaugeEquivalent (hu0 : ∀ x, u x ≠ 0)
    (h : a.IsRepresentedBy he u q c) (h' : a.IsRepresentedBy he u q c') :
    AreGaugeEquivalent (e := e) he u c c' := by
  obtain ⟨hc, rfl⟩ := h
  obtain ⟨hc', h'⟩ := h'
  have h1 : Equivalence fun c c' : {c : BlownUp Y // IsCriticalPoint he u q c} =>
      AreGaugeEquivalent he u c.1 c'.1 := (equivalence_areGaugeEquivalent hu0).comap Subtype.val
  exact h1.symm (h1.eqvGen_iff.1 (Quot.eqvGen_exact h'))

end MonopoleFloer

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
include hu hu0 hq hc

/-- **Irreducible critical points are isolated** up to gauge. -/
theorem TendsToPair.eventually_isRepresentedBy {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (h : TendsToPair e c c₀) (hr : 0 < c₀.radius) {a : CriticalClass he u q}
    (ha : a.IsRepresentedBy he u q c₀) (h' : ∀ᶠ n in atTop, IsCriticalPoint he u q (c n)) :
    ∀ᶠ n in atTop, a.IsRepresentedBy he u q (c n) := by
  have h1 (b : CriticalClass he u q) : ∀ᶠ n in atTop, b.IsRepresentedBy he u q (c n) → b = a := by
    by_contra hf
    simp only [not_eventually, Classical.not_imp] at hf
    obtain ⟨n, hn, hne⟩ := hf.exists
    obtain ⟨g, hg, h3⟩ := (tendsToPair_const (he := he) hn.1.1.1).areGaugeEquivalent hu hu0 h
      hn.1.1.1 ha.1.1.1 (hf.mono fun m hm => ⟨hn.1.1.1, hn.areGaugeEquivalent hu0 hm.1⟩)
    exact hne ((h3 ▸ hn.gauge hu hu0 hq hg).unique ha)
  filter_upwards [(finite_criticalClass hu hu0 hq hc 0).eventually_all.2 fun b _ => h1 b, h',
    h.tendsto_radius.eventually_const_lt hr] with n h2 h3 h4
  have h5 : rate he u q (c n) * (c n).radius = 0 := congrArg (fun v => v.2.1) h3.2
  have h6 : CriticalClass.IsRepresentedBy he u q (Quot.mk _ ⟨c n, h3⟩) (c n) := ⟨h3, rfl⟩
  exact h2 _ ⟨_, h6, by rw [(mul_eq_zero.1 h5).resolve_right h4.ne', abs_zero]⟩ h6 ▸ h6

variable {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K) {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (hq' : IsPush e k q δ q') {s : ℝ} {c c' : ℕ → BlownUp Y} {c₀ : BlownUp Y}
  (h : IsLift he u q' δ s c c₀)

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 hq hc in
include hq' in
/-- Some of the hills of a sequence. -/
theorem IsPush.comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsPush e k q (fun n => δ (φ n)) fun n => q' (φ n) :=
  ⟨fun _ => hq'.pos _, hq'.tendsto.comp hφ.tendsto_atTop, fun _ => hq'.eq_add _⟩

include h

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 hq hc in
/-- Lifts along a subsequence. -/
theorem IsLift.comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsLift he u (fun n => q' (φ n)) (fun n => δ (φ n)) s (fun n => c (φ n)) c₀ :=
  ⟨hφ.tendsto_atTop.eventually h.eventually_isCriticalPoint,
    ⟨fun m => (h.tendsToPair.tendsto_fieldNorm m).comp hφ.tendsto_atTop,
      h.tendsToPair.tendsto_radius.comp hφ.tendsto_atTop⟩, h.tendsto_div.comp hφ.tendsto_atTop⟩

include hk hq'

omit [ConnectedSpace Y] hc in
/-- Gauge transforms of lifts are lifts. -/
theorem IsLift.gauge (h₀ : IsSmoothField (c₀.form, c₀.spinor)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    IsLift he u q' δ s (fun n => (c n).gauge (e := e) he u g) (c₀.gauge (e := e) he u g) :=
  ⟨h.eventually_isCriticalPoint.mono fun n hn => (CriticalClass.IsRepresentedBy.gauge hu hu0
      (hq'.isTame hu hu0 hq hk n) hg ⟨hn, rfl⟩).1,
    h.tendsToPair.gauge hu hu0 (h.eventually_isCriticalPoint.mono fun _ hn => hn.1.1) h₀ hg,
    h.tendsto_div⟩

/-- **Lifts are unique** up to gauge. -/
theorem IsLift.eventually_areGaugeEquivalent (h₀ : IsCriticalPoint he u q c₀) (hr : c₀.radius = 0)
    (hs : s ∈ Ioo 0 1) (hs' : s ≠ 1 / 2) (hks : k s = -rate he u q c₀)
    (h' : IsLift he u q' δ s c' c₀) :
    ∀ᶠ n in atTop, AreGaugeEquivalent (e := e) he u (c n) (c' n) := by
  obtain ⟨_, -, -, h1⟩ := exists_isLift hu hu0 hq hc hk hq' h₀ hr hs hs' hks
  have h2 := equivalence_areGaugeEquivalent (he := he) hu0
  filter_upwards [h1 _ h, h1 _ h'] with n hn hn' using h2.trans (h2.symm hn) hn'

end MonopoleFloer
