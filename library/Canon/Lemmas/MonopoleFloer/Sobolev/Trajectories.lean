/-
Trajectories of Sobolev class on the blow-up are gauge equivalent to smooth ones.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Asymptotic
import Canon.Lemmas.MonopoleFloer.Sobolev.BoundedIntervals
import Canon.Lemmas.MonopoleFloer.Sobolev.Patching
import Canon.Lemmas.MonopoleFloer.Sobolev.TemporalGauge

/-!
# Trajectories of Sobolev class

The trajectories between critical points are smooth paths of smooth configurations here.  In the
source the configurations are of class `L²_k` and the gauge transformations of class `L²_{k+1}`.
Both give the same trajectories up to gauge.

## Main results

* `MonopoleFloer.IsTrajectoryOn.isSobolevTrajectory`: smooth trajectories are of Sobolev class.
* `MonopoleFloer.IsSobolevTrajectory.exists_isTrajectoryOn`: **trajectories of class `L²_k`** are
  gauge equivalent to smooth ones, if `k ≥ 5`.
* `MonopoleFloer.IsSobolevTrajectory.exists_isTrajectory`: the same for trajectories between
  critical points.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (contMDiff_slice jetNorm)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} {k : ℕ} {c : ℕ → ℝ → BlownUp Y} {ξ : ℕ → ℝ → Y → ℝ}

omit [T2Space Y] [ConnectedSpace Y] in
/-- **Smooth trajectories** are trajectories of Sobolev class. -/
theorem IsTrajectoryOn.isSobolevTrajectory {γ : ℝ → BlownUp Y}
    (h : IsTrajectoryOn he u (fun _ => q) univ γ) :
    IsSobolevTrajectory he u q k (fun _ => γ) fun _ _ => 0 where
  isSmoothTangentPath _ := h.isSmoothTangentPath
  isConfiguration _ := h.isConfiguration
  contMDiff _ := contMDiff_const
  isNear t r hr := .of_forall fun p => by
    simp only [IsNear, sub_self, abs_zero]
    exact ⟨(fieldNorm_zero_field he k).trans_lt hr, hr⟩
  jetNorm_lt t r hr := .of_forall fun p => by
    rw [sub_zero]
    exact (jetNorm_zero he (k + 1)).trans_lt hr
  velocity_lt t r hr := .of_forall fun p => by
    rw [velocityDefect_zero, h.tangentTimeDeriv_eq p.2 (mem_univ _), neg_add_cancel]
    exact ⟨(fieldNorm_zero_field he 0).trans_lt hr, abs_zero.trans_lt hr⟩

include hu hu0

omit [ConnectedSpace Y] in
/-- If gauge transformations carry points near `c₀` near `x`, then one carries `c₀` near `x`. -/
private theorem exists_isNear_gauge {x c₀ : BlownUp Y} (hx : IsConfiguration e x)
    (hc₀ : IsConfiguration e c₀) {c : ℕ → BlownUp Y} (hc : ∀ n, IsConfiguration e (c n))
    {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    (hl : ∀ r > 0, ∀ᶠ n in atTop, IsNear e k r c₀ ((c n).gauge he u (g n))) {r : ℝ} (hr : 0 < r)
    (h : ∃ g ∈ gaugeGroup Y, ∀ᶠ n in atTop, IsNear e k r x ((c n).gauge he u g)) :
    ∃ g ∈ gaugeGroup Y, IsNear e k (2 * r) x (c₀.gauge he u g) := by
  obtain ⟨g', hg', h⟩ := h
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC, h1⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 k
    (max (fieldNorm e k (c₀.form, c₀.spinor) + r) (fieldNorm e k (x.form, x.spinor) + r))
  obtain ⟨n, h2, h3, h4⟩ := (h.and ((hl r hr).and (hl (r / (C + 1)) (by positivity)))).exists
  have hG := mul_mem_gaugeGroup (inv_mem_gaugeGroup (hg n)) hg'
  have h5 : ((c n).gauge he u (g n)).gauge he u (fun y => (g n y)⁻¹ * g' y) =
      (c n).gauge he u g' := by
    rw [← gauge_gauge_point hu0 hg' (inv_mem_gaugeGroup (hg n)), gauge_inv_gauge hu0 (hg n)]
  have hp := (hc n).gauge hn (hg n) hu0
  have hp' := (hc n).gauge hn hg' hu0
  have hle {x c : BlownUp Y} (hx : IsConfiguration e x) (hc : IsConfiguration e c)
      (h : IsNear e k r x c) :
      fieldNorm e k (c.form, c.spinor) ≤ fieldNorm e k (x.form, x.spinor) + r := by
    have h6 := fieldNorm_add_le he k hx.1 (isSmoothField_sub hc.1 hx.1)
    rw [add_sub_cancel] at h6
    exact h6.trans (add_le_add_right h.1.le _)
  refine ⟨_, hG, ?_⟩
  generalize (c n).gauge he u (g n) = p at *
  rw [← h5] at h2 hp'
  generalize (fun y => (g n y)⁻¹ * g' y) = G at *
  have h6 := h1 G hG _ hp.1 ((hle hc₀ hp h3).trans (le_max_left _ _))
    ((hle hx hp' h2).trans (le_max_right _ _)) _ (isSmoothField_sub hc₀.1 hp.1)
  have h7 := gaugeField_add_smul (he := he) (u := u) (g := G) (p.form, p.spinor)
    ((c₀.form, c₀.spinor) - (p.form, p.spinor)) 1
  rw [one_smul, one_smul, add_sub_cancel] at h7
  constructor
  · have h8 := fieldNorm_sub_le he (isSmoothField_gaugeField hn hG hc₀.1) hp'.1 hx.1 k
    have h9 : gaugeField he u G (c₀.form, c₀.spinor) -
        ((p.gauge he u G).form, (p.gauge he u G).spinor) = turnField he u G
          ((c₀.form, c₀.spinor) - (p.form, p.spinor)) := sub_eq_of_eq_add' h7
    rw [h9] at h8
    rw [fieldNorm_sub_comm he hc₀.1 hp.1] at h6
    have h10 : fieldNorm e k ((p.form, p.spinor) - (c₀.form, c₀.spinor)) < r / (C + 1) := h4.1
    rw [lt_div_iff₀ (by positivity)] at h10
    have h11 : fieldNorm e k (((p.gauge he u G).form, (p.gauge he u G).spinor) -
      (x.form, x.spinor)) < r := h2.1
    have h12 : 0 ≤ fieldNorm e k ((p.form, p.spinor) - (c₀.form, c₀.spinor)) := Real.sqrt_nonneg _
    exact h8.trans_lt (by linarith)
  · have h8 := abs_sub_le c₀.radius p.radius x.radius
    rw [abs_sub_comm c₀.radius p.radius] at h8
    exact h8.trans_lt ((add_lt_add h3.2 h2.2).trans_eq (two_mul r).symm)

omit [ConnectedSpace Y] in
/-- **The limits modulo gauge** of a path of Sobolev class are those of the smooth path. -/
theorem IsSobolevAsymptoticTo.isAsymptoticTo {l : Filter ℝ} {x : BlownUp Y}
    (h : IsSobolevAsymptoticTo he u k l c x) (hl : Tendsto (fun t => |t|) l atTop)
    (hx : IsConfiguration e x) {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e (γ t))
    (hc : ∀ n t, IsConfiguration e (c n t)) {g : ℕ → ℝ → Y → ℂ} (hg : ∀ n t, g n t ∈ gaugeGroup Y)
    (hlim : ∀ t, ∀ r > 0, ∀ᶠ n in atTop, IsNear e k r (γ t) ((c n t).gauge he u (g n t))) :
    IsAsymptoticTo he u k l γ x := by
  have h1 {r : ℝ} (hr : 0 < r) : ∀ᶠ t in l, ∃ g ∈ gaugeGroup Y,
      IsNear e k r x ((γ t).gauge he u g) := (h (r / 2) (half_pos hr)).mono fun t ht => by
    have h2 := exists_isNear_gauge hu hu0 hx (hγ t) (fun n => hc n t) (fun n => hg n t) (hlim t)
      (half_pos hr) ht
    rwa [mul_div_cancel₀ r two_ne_zero] at h2
  let d (t : ℝ) (g : gaugeGroup Y) : ℝ := fieldNorm e k
    (gaugeField he u g ((γ t).form, (γ t).spinor) - (x.form, x.spinor))
  have hd (t : ℝ) : BddBelow (range (d t)) := ⟨0, by rintro _ ⟨g, rfl⟩; exact Real.sqrt_nonneg _⟩
  have : Nonempty (gaugeGroup Y) := ⟨_, const_mem_gaugeGroup norm_one⟩
  choose G hG using fun t : ℝ => exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ g, d t g) (show 0 < (|t| + 1)⁻¹ by positivity))
  refine ⟨fun t => G t, fun t => (G t).2, ?_, Metric.tendsto_nhds.2 fun r hr => ?_⟩
  · have h2 : Tendsto (fun t => (|t| + 1)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ hl)
    refine tendsto_order.2 ⟨fun r hr => .of_forall fun t => hr.trans_le (Real.sqrt_nonneg _),
      fun r hr => ?_⟩
    filter_upwards [h1 (half_pos hr), h2.eventually_lt_const (half_pos hr)] with t ht ht'
    obtain ⟨g, hg, ht, -⟩ := ht
    have h3 := (ciInf_le (hd t) ⟨g, hg⟩).trans_lt ht
    exact (hG t).trans (by linarith)
  · filter_upwards [h1 hr] with t ht
    obtain ⟨g, hg, -, ht⟩ := ht
    exact ht

/-- **Trajectories of Sobolev class** are gauge equivalent to smooth ones. -/
theorem IsSobolevTrajectory.exists_isTrajectoryOn (hq : IsTame he u q) (hk : 5 ≤ k)
    (h : IsSobolevTrajectory he u q k c ξ) :
    ∃ γ, IsTrajectoryOn he u (fun _ => q) univ γ ∧ IsSobolevEquivalent he u k c γ := by
  obtain ⟨θ, hθ, hθc, hc, h0⟩ := h.exists_temporalGauge hu hu0 hq (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 4 := ⟨k - 5, by omega⟩
  obtain ⟨γ, hγ, hl⟩ := exists_isTrajectoryOn_of_forall hu hu0 (he := he) (q := q)
    hc.isConfiguration hc.isNear fun S hS => by
      obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
      exact hc.exists_isTrajectoryOn_Icc hu hu0 hq (by omega) h0 hS
  exact ⟨γ, hγ, θ, hθ, hθc, hl⟩

/-- **Trajectories of Sobolev class between critical points** are gauge equivalent to smooth ones,
if all critical points are nondegenerate. -/
theorem IsSobolevTrajectory.exists_isTrajectory (hq : IsTame he u q)
    (hnd : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) (hk : 5 ≤ k)
    (h : IsSobolevTrajectory he u q k c ξ) {a b : CriticalClass he u q}
    (ha : ∃ x, a.IsRepresentedBy he u q x ∧ IsSobolevAsymptoticTo he u k atBot c x)
    (hb : ∃ x, b.IsRepresentedBy he u q x ∧ IsSobolevAsymptoticTo he u k atTop c x) :
    ∃ γ, IsTrajectory he u q a b γ ∧ IsSobolevEquivalent he u k c γ := by
  obtain ⟨γ, hγ, θ, hθ, hθc, hl⟩ := h.exists_isTrajectoryOn hu hu0 hq hk
  have h1 {l : Filter ℝ} (hl' : Tendsto (fun t => |t|) l atTop) {x : BlownUp Y}
      (hx : IsConfiguration e x) (h' : IsSobolevAsymptoticTo he u k l c x) :
      IsAsymptoticTo he u k l γ x :=
    h'.isAsymptoticTo hu hu0 hl' hx hγ.isConfiguration h.isConfiguration
      (g := fun n t y => Complex.exp (θ n t y * Complex.I)) (fun n t => by
        simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice (hθ n) t) 1)
      fun t r hr => ((tendsto_id.prodMk tendsto_const_pure).mono_right
        (prod_mono_right _ (pure_le_nhds t))).eventually (hl t r hr)
  obtain ⟨x, hx, ha⟩ := ha
  obtain ⟨y, hy, hb⟩ := hb
  exact ⟨γ, (isTrajectory_iff_isAsymptoticTo hu hu0 hq hnd (by omega)).2 ⟨hγ,
    ⟨x, hx, h1 tendsto_abs_atBot_atTop hx.1.1 ha⟩, y, hy, h1 tendsto_abs_atTop_atTop hy.1.1 hb⟩,
      θ, hθ, hθc, hl⟩

end MonopoleFloer
