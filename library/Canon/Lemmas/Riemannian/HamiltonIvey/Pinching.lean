/-
Hamilton-Ivey pinching along a Ricci flow of a closed three-manifold.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.HamiltonIvey.Local

/-!
# Hamilton-Ivey pinching

For a metric on a three-manifold and a tangent vector `v` let `X(v) = 2 Ric(v, v) / g(v, v) - R`;
the largest `X` at a point is minus the least eigenvalue of the curvature operator.  The metric is
pinched at time `t ≥ 0` if

* `R ≥ -3 / (1 + t)`;
* `R ≥ X (log ((1 + t) X) - 3)` whenever `X ≥ 1 / (1 + t)`.

A Ricci flow of a closed manifold that is pinched at a time `a ≥ 0` is pinched at all later times,
and every metric with all `X ≤ 1` is pinched at time `0`.

The estimate is a maximum principle: at a first time where it fails with `3` replaced by a larger
number, `Riemannian.HamiltonIvey.exists_pos_hasDerivWithinAt` applies in a chart.

* `Riemannian.HamiltonIvey.defectAt`: the number `X(v)`.
* `Riemannian.HamiltonIvey.IsPinched`: pinching at a time.
* `Riemannian.HamiltonIvey.IsPinched.of_isRicciFlowOn`: pinching is kept.
* `Riemannian.HamiltonIvey.neg_three_div_le_scal`, `bound_le_scal`: the two estimates.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian.HamiltonIvey

/-- The number `X(w)` is continuous in time, point and vector. -/
theorem continuousOn_defect {G : ℝ → Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
    {I : Set ℝ} {U : Set (Coord.Space 3)} (hG : Coord.IsMetricFamilyOn G I U) :
    ContinuousOn (fun p : (ℝ × Coord.Space 3) × (Fin 3 → ℝ) => defect (G p.1.1) p.1.2 p.2)
      ((I ×ˢ U) ×ˢ {w | w ≠ 0}) := by
  have hform : ∀ A : ℝ × Coord.Space 3 → Fin 3 → Fin 3 → ℝ,
      (∀ i j, ContinuousOn (fun q => A q i j) (I ×ˢ U)) →
      ContinuousOn (fun p : (ℝ × Coord.Space 3) × (Fin 3 → ℝ) =>
        Coord.form (A p.1) p.2 p.2) ((I ×ˢ U) ×ˢ {w | w ≠ 0}) := fun A hA => by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((hA i j).comp continuousOn_fst fun p hp => hp.1).mul
      (by fun_prop : Continuous fun p : (ℝ × Coord.Space 3) × (Fin 3 → ℝ) => p.2 i * p.2 j
        ).continuousOn
  exact ((continuousOn_const.mul (hform (fun q i j => Coord.ric (G q.1) i j q.2)
    fun i j => (hG.contDiffOn_ric i j).continuousOn)).div
      (hform (fun q i j => Coord.gram (G q.1) q.2 i j)
        fun i j => (hG.contDiffOn_gram i j).continuousOn)
      fun p hp => (form_gram_pos (hG.isMetricOn _ hp.1.1) hp.1.2 hp.2).ne').sub
    (hG.contDiffOn_scal.continuousOn.comp continuousOn_fst fun p hp => hp.1)

/-- The number `X(w)` does not change when `w` is scaled. -/
theorem defect_smul {n : ℕ} (g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ)
    (y : Coord.Space n) {c : ℝ} (hc : c ≠ 0) (w : Fin n → ℝ) :
    defect g y (c • w) = defect g y w := by
  have h : ∀ A : Fin n → Fin n → ℝ, Coord.form A (c • w) (c • w) = c ^ 2 * Coord.form A w w :=
    fun A => by
      simp only [Coord.form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [defect, h, h, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hc), defect]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The number `2 Ric(v, v) / g(v, v) - R` of a tangent vector. -/
noncomputable def defectAt (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (x : M) (v : TangentSpace (𝓡 3) x) : ℝ :=
  2 * ricciTensor g₀ x v v / g₀.inner x v v - Global.scal g₀ x

/-- The numbers `X(v)` at a point are the numbers `X(w)` in a chart around it. -/
theorem forall_defectAt_iff (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {x : M} (hx : x ∈ e.source) {P : ℝ → Prop} :
    (∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → P (defectAt g₀ x v)) ↔
      ∀ w : Fin 3 → ℝ, w ≠ 0 → P (defect (chartMetric g₀.inner e) (e x) w) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e x
  have hin : ∀ v : TangentSpace (𝓡 3) x,
      chartMetric g₀.inner e (e x) (L v) (L v) = g₀.inner x v v := fun v =>
    chartMetric_apply_mfderiv g₀ he hx v v
  have hL : ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → L v ≠ 0 := fun v hv h => by
    have := g₀.pos x v hv
    rw [← hin v, h] at this
    simp at this
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap)
      ((injective_iff_map_eq_zero L.toLinearMap).2 fun v h => by_contra fun hv => hL v hv h)
  have key : ∀ v : TangentSpace (𝓡 3) x,
      defectAt g₀ x v = defect (chartMetric g₀.inner e) (e x) (L v).ofLp := fun v => by
    have hm := isMetricOn_chartMetric g₀ he
    rw [defectAt, defect, ricciTensor_eq_ricci g₀ he hx, Global.scal_eq g₀ he hx, ← hin]
    change 2 * ricci _ _ (L v) (L v) / _ - _ = _
    rw [Coord.ricci_eq_sum_ric hm (e.map_source hx), Coord.apply_eq_sum_gram]
    simp only [Coord.form]
    refine congrArg₂ (fun a b => 2 * a / b - _) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨fun h w hw => ?_, fun h v hv => key v ▸ h _ fun h0 => hL v hv (WithLp.ofLp_injective 2 h0)⟩
  obtain ⟨v, hv⟩ := hsurj (WithLp.toLp 2 w)
  have hv0 : v ≠ 0 := fun h0 => hw (by
    have hL0 : L v = 0 := by rw [h0]; exact map_zero L
    rw [hv] at hL0
    simpa using congrArg WithLp.ofLp hL0)
  have e' := key v
  rw [show (L v).ofLp = w from congrArg WithLp.ofLp hv] at e'
  exact e' ▸ h v hv0

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  (fun x : M => TangentSpace (𝓡 3) x)} {b t k : ℝ}

/-- If `2 Ric - R g ≤ g`, then `R ≥ -3`. -/
theorem neg_three_le_scal {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {x : M}
    (h0 : ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → defectAt g₀ x v ≤ 1) :
    -3 ≤ Global.scal g₀ x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  rw [Global.scal_eq g₀ he hx]
  simpa using scal_ge_of_defect_le (isMetricOn_chartMetric g₀ he)
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hx)
    ((forall_defectAt_iff g₀ he hx (P := (· ≤ 1))).1 h0)

/-- The metric is pinched at time `t`: `R ≥ -3 / (1 + t)`, and `R ≥ X (log ((1 + t) X) - 3)`
for every `X ≥ 1 / (1 + t)`. -/
def IsPinched (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (t : ℝ) : Prop :=
  ∀ x : M, -3 / (1 + t) ≤ Global.scal g₀ x ∧
    ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → (1 + t)⁻¹ ≤ defectAt g₀ x v →
      bound (1 + t) 3 (defectAt g₀ x v) ≤ Global.scal g₀ x

/-- A metric with every `X ≤ 1` is pinched at time `0`. -/
theorem isPinched_zero {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
    (h0 : ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 → defectAt g₀ x v ≤ 1) :
    IsPinched g₀ 0 := fun x => by
  refine ⟨by simpa using neg_three_le_scal (h0 x), fun v hv hX => ?_⟩
  rw [add_zero, inv_one] at hX
  rw [add_zero, le_antisymm (h0 x v hv) hX]
  simpa [bound] using neg_three_le_scal (h0 x)

variable [CompactSpace M] {a : ℝ}

/-- The bound `R ≥ -3 / (1 + t)` is kept along a Ricci flow. -/
theorem neg_three_div_le_scal_Icc (h : IsRicciFlowOn g (Icc a b)) (ha : 0 ≤ a)
    (h0 : IsPinched (g a) a) (ht : t ∈ Icc a b) (x : M) :
    -3 / (1 + t) ≤ Global.scal (g t) x := by
  have h' := h.neg_div_le_scal (by norm_num) (d := (1 - a) / 2) (by linarith)
    (fun y => le_trans (le_of_eq (by rw [Nat.cast_ofNat]; ring)) (h0 y).1) ht x
  refine le_trans ?_ h'
  rw [Nat.cast_ofNat, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith [ht.1]) (by linarith [ht.1])

/-- With a constant above `3` the pinching is strict. -/
theorem bound_lt_scal (h : IsRicciFlowOn g (Icc a b)) (ha : 0 ≤ a) (h0 : IsPinched (g a) a)
    (hk : 3 < k) (ht : t ∈ Icc a b) (x : M) (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0)
    (hX : (1 + t)⁻¹ ≤ defectAt (g t) x v) :
    bound (1 + t) k (defectAt (g t) x v) < Global.scal (g t) x := by
  let Good : ℝ × M → Prop := fun p => ∀ v : TangentSpace (𝓡 3) p.2, v ≠ 0 →
    (1 + p.1)⁻¹ ≤ defectAt (g p.1) p.2 v →
      bound (1 + p.1) k (defectAt (g p.1) p.2 v) < Global.scal (g p.1) p.2
  suffices hgood : ∀ p ∈ Icc a b ×ˢ (univ : Set M), Good p from
    hgood (t, x) ⟨ht, trivial⟩ v hv hX
  clear! t x v
  have hpos : ∀ s ∈ Icc a b, 0 < 1 + s := fun s hs => by linarith [hs.1]
  -- the inverse of `1 + s` is where the bound is below every value of the scalar curvature
  have hbase : ∀ s ∈ Icc a b, ∀ x, -k / (1 + s) < Global.scal (g s) x := fun s hs x =>
    lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) (hpos s hs))
      (neg_three_div_le_scal_Icc h ha h0 hs x)
  have hchart : ∀ {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))},
      e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M → ∀ {s : ℝ} {x : M}, x ∈ e.source →
      (Good (s, x) ↔ ∀ w : Fin 3 → ℝ, w ≠ 0 →
        (1 + s)⁻¹ ≤ defect (chartMetric (g s).inner e) (e x) w →
        bound (1 + s) k (defect (chartMetric (g s).inner e) (e x) w) <
          Coord.scal (chartMetric (g s).inner e) (e x)) := fun {e} he {s x} hx => by
    rw [← Global.scal_eq (g s) he hx]
    exact forall_defectAt_iff (g s) he hx
      (P := fun X => (1 + s)⁻¹ ≤ X → bound (1 + s) k X < Global.scal (g s) x)
  -- the good pairs form a relatively open set
  have hopen : ∀ p ∈ Icc a b ×ˢ (univ : Set M), Good p →
      ∀ᶠ q in 𝓝[Icc a b ×ˢ univ] p, Good q := by
    rintro ⟨s₀, x₀⟩ ⟨hs₀, -⟩ hp
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ x₀
    have hx₀ : x₀ ∈ e.source := mem_chart_source _ x₀
    have hF := h.isMetricFamilyOn_chart he
    have hw : ∀ w : Fin 3 → ℝ, w ∈ Metric.sphere 0 1 → w ≠ 0 := fun w hw h0 => by
      simp [h0] at hw
    have key : ∀ᶠ q : ℝ × Coord.Space 3 in 𝓝 (s₀, e x₀), ∀ w ∈ Metric.sphere (0 : Fin 3 → ℝ) 1,
        q ∈ Icc a b ×ˢ e.target → (1 + q.1)⁻¹ ≤ defect (chartMetric (g q.1).inner e) q.2 w →
        bound (1 + q.1) k (defect (chartMetric (g q.1).inner e) q.2 w) <
          Coord.scal (chartMetric (g q.1).inner e) q.2 := by
      refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun w hws => ?_
      set S := (Icc a b ×ˢ e.target) ×ˢ {w : Fin 3 → ℝ | w ≠ 0}
      have hmem : ((s₀, e x₀), w) ∈ S := ⟨⟨hs₀, e.map_source hx₀⟩, hw w hws⟩
      have hD := continuousOn_defect hF _ hmem
      have hR := (hF.contDiffOn_scal.continuousOn.comp continuousOn_fst fun p hp => hp.1) _ hmem
      have hτ : ContinuousWithinAt (fun p : (ℝ × Coord.Space 3) × (Fin 3 → ℝ) => 1 + p.1.1) S
          ((s₀, e x₀), w) := (by fun_prop : Continuous _).continuousWithinAt
      have hev : ∀ᶠ p in 𝓝[S] ((s₀, e x₀), w),
          (1 + p.1.1)⁻¹ ≤ defect (chartMetric (g p.1.1).inner e) p.1.2 p.2 →
          bound (1 + p.1.1) k (defect (chartMetric (g p.1.1).inner e) p.1.2 p.2) <
            Coord.scal (chartMetric (g p.1.1).inner e) p.1.2 := by
        rcases lt_or_ge (defect (chartMetric (g s₀).inner e) (e x₀) w) (1 + s₀)⁻¹ with hlt | hge
        · filter_upwards [hD.eventually_lt (hτ.inv₀ (hpos s₀ hs₀).ne') hlt] with p hp hp'
          exact absurd hp' (not_le.2 hp)
        · have h0 : 0 < defect (chartMetric (g s₀).inner e) (e x₀) w :=
            (inv_pos.2 (hpos s₀ hs₀)).trans_le hge
          have hB := hD.mul (((hτ.mul hD).log (mul_pos (hpos s₀ hs₀) h0).ne').sub
            (continuousWithinAt_const (b := k)))
          filter_upwards [hB.eventually_lt hR ((hchart he hx₀).1 hp w (hw w hws) hge)]
            with p hp _ using hp
      filter_upwards [eventually_nhdsWithin_iff.1 hev,
        (isOpen_ne.preimage continuous_snd).mem_nhds (hw w hws)] with p hp hp0 hp1
      exact hp ⟨hp1, hp0⟩
    have hc : Tendsto (fun q : ℝ × M => (q.1, e q.2)) (𝓝 (s₀, x₀)) (𝓝 (s₀, e x₀)) :=
      continuousAt_fst.prodMk ((e.continuousAt hx₀).comp continuousAt_snd)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually key),
      nhdsWithin_le_nhds ((e.open_source.preimage continuous_snd).mem_nhds hx₀)]
      with ⟨s, x⟩ hq hq' hqx
    refine (hchart he hqx).2 fun w hw0 hwX => ?_
    have hn : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hw0)
    rw [← defect_smul _ _ hn w] at hwX ⊢
    exact hq' _ (by simp [norm_smul, hw0]) ⟨hq.1, e.map_source hqx⟩ hwX
  by_contra! hbad
  -- the first time where the estimate fails
  set B := {p ∈ Icc a b ×ˢ (univ : Set M) | ¬Good p} with hB
  have hBc : IsCompact B := by
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset ?_ fun p hp => hp.1
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro p hp
    by_cases hpI : p ∈ Icc a b ×ˢ (univ : Set M)
    · have := hopen p hpI (by_contra fun hp' => hp ⟨hpI, hp'⟩)
      filter_upwards [eventually_nhdsWithin_iff.1 this] with q hq hqB
      exact hqB.2 (hq hqB.1)
    · filter_upwards [(isClosed_Icc.prod isClosed_univ).isOpen_compl.mem_nhds hpI]
        with q hq hqB using hq hqB.1
  obtain ⟨p, hp, hp'⟩ := hbad
  obtain ⟨⟨t, x⟩, ⟨⟨ht, -⟩, hx⟩, hmin⟩ :=
    hBc.exists_isMinOn ⟨p, hp, hp'⟩ continuous_fst.continuousOn
  have hbefore : ∀ s ∈ Icc a b, s < t → ∀ z, Good (s, z) := fun s hs hst z =>
    by_contra fun hz => hst.not_ge (hmin (show (s, z) ∈ B from ⟨⟨hs, trivial⟩, hz⟩))
  have ht0 : a < t := by
    rcases ht.1.lt_or_eq with hlt | heq
    · exact hlt
    · subst heq
      refine absurd (fun v hv hX => ?_) hx
      have hX0 : 0 < defectAt (g a) x v := (inv_pos.2 (hpos a ht)).trans_le hX
      refine lt_of_lt_of_le ?_ ((h0 x).2 v hv hX)
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left hk _) hX0
  have hτ := hpos t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hne : (𝓝[Ico a t] t).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT ht0]
    infer_instance
  -- what continuity gives at the first time
  have hle : ∀ {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))},
      e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M → ∀ {z : M}, z ∈ e.source →
      ∀ w : Fin 3 → ℝ, w ≠ 0 → (1 + t)⁻¹ ≤ defect (chartMetric (g t).inner e) (e z) w →
      bound (1 + t) k (defect (chartMetric (g t).inner e) (e z) w) ≤
        Coord.scal (chartMetric (g t).inner e) (e z) ∧
      ((1 + t)⁻¹ < defect (chartMetric (g t).inner e) (e z) w →
        ∀ᶠ s in 𝓝[Ico a t] t,
          (1 + s)⁻¹ ≤ defect (chartMetric (g s).inner e) (e z) w ∧
          bound (1 + s) k (defect (chartMetric (g s).inner e) (e z) w) <
            Coord.scal (chartMetric (g s).inner e) (e z)) := fun {e} he {z} hz w hw hX => by
    have hF := h.isMetricFamilyOn_chart he
    have hz' := e.map_source hz
    have hD : ContinuousWithinAt (fun s => defect (chartMetric (g s).inner e) (e z) w)
        (Ico a t) t := by
      refine ((continuousOn_defect hF).comp (f := fun s => ((s, e z), w)) (by fun_prop)
        (fun s hs => ⟨⟨hs, hz'⟩, hw⟩) _ ht).mono ?_
      exact Ico_subset_Icc_self.trans hsub
    have hR : ContinuousWithinAt (fun s => Coord.scal (chartMetric (g s).inner e) (e z))
        (Ico a t) t := by
      refine (hF.contDiffOn_scal.continuousOn.comp (f := fun s => (s, e z)) (by fun_prop)
        (fun s hs => ⟨hs, hz'⟩) _ ht).mono ?_
      exact Ico_subset_Icc_self.trans hsub
    have hI : ∀ᶠ s in 𝓝[Ico a t] t, s ∈ Icc a b ∧ s < t := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hsub (Ico_subset_Icc_self hs), hs.2⟩
    have hτc : ContinuousWithinAt (fun s : ℝ => 1 + s) (Ico a t) t :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hev : (1 + t)⁻¹ < defect (chartMetric (g t).inner e) (e z) w →
        ∀ᶠ s in 𝓝[Ico a t] t, (1 + s)⁻¹ ≤ defect (chartMetric (g s).inner e) (e z) w ∧
          bound (1 + s) k (defect (chartMetric (g s).inner e) (e z) w) <
            Coord.scal (chartMetric (g s).inner e) (e z) := fun hlt => by
      filter_upwards [hI, (hτc.inv₀ hτ.ne').eventually_lt hD hlt] with s hs hs'
      exact ⟨hs'.le, (hchart he hz).1 (hbefore s hs.1 hs.2 z) w hw hs'.le⟩
    refine ⟨?_, hev⟩
    rcases hX.lt_or_eq with hlt | heq
    · exact le_of_tendsto_of_tendsto (hD.mul (((hτc.mul hD).log
        (mul_pos hτ ((inv_pos.2 hτ).trans hlt)).ne').sub (continuousWithinAt_const (b := k)))) hR
        ((hev hlt).mono fun s hs => hs.2.le)
    · rw [← heq, bound_inv hτ, ← Global.scal_eq (g t) he hz]
      exact (hbase t ht z).le
  -- a maximal number at a point where the estimate fails
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ x
  have hxe : x ∈ e.source := mem_chart_source _ x
  rw [hchart he hxe] at hx
  push Not at hx
  obtain ⟨w, hw, hX, hRle⟩ := hx
  have heq := le_antisymm hRle (hle he hxe w hw hX).1
  have hgt : -k / (1 + t) < bound (1 + t) k (defect (chartMetric (g t).inner e) (e x) w) := by
    rw [← heq, ← Global.scal_eq (g t) he hxe]
    exact hbase t ht x
  have hX' := (bound_deriv_pos hτ hX hgt).2
  have hmax : ∀ u, u ≠ 0 → defect (chartMetric (g t).inner e) (e x) u ≤
      defect (chartMetric (g t).inner e) (e x) w := fun u hu => by
    by_contra! hlt
    exact (bound_lt_bound hτ hX hgt hlt).not_ge
      (heq ▸ (hle he hxe u hu (hX.trans hlt.le)).1)
  have hnear : ∀ᶠ y in 𝓝 (e x), ∀ u, u ≠ 0 → (1 + t)⁻¹ ≤ defect (chartMetric (g t).inner e) y u →
      bound (1 + t) k (defect (chartMetric (g t).inner e) y u) ≤
        Coord.scal (chartMetric (g t).inner e) y := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with y hy u hu hu'
    rw [← e.right_inv hy] at hu' ⊢
    exact (hle he (e.map_target hy) u hu hu').1
  obtain ⟨d, hd, hderiv⟩ := exists_pos_hasDerivWithinAt (h.isFlowOn_chart he) h.ordConnected
    h.nontrivial ht (e.map_source hxe) hτ hw hX' heq hnear hmax
  have hnear' := (hle he hxe w hw hX).2 hX'
  rw [nhdsWithin_Ico_eq_nhdsLT ht0] at hnear'
  obtain ⟨r, hrt, hre⟩ := (mem_nhdsLT_iff_exists_Ico_subset).1
    (inter_mem hnear' (Ioo_mem_nhdsLT ht0))
  have har : a < r := (hre ⟨le_rfl, hrt⟩).2.1
  obtain ⟨s, hs, hneg⟩ := MaximumPrinciple.exists_lt_zero_of_hasDerivWithinAt_pos hrt
    (hderiv.mono ((Icc_subset_Icc_left har.le).trans hsub)) hd (sub_eq_zero.2 heq)
  linarith [(hre hs).1.2]

/-- **Hamilton-Ivey pinching is kept:** a Ricci flow of a closed three-manifold that is pinched at
the time `a ≥ 0` is pinched at every later time. -/
theorem IsPinched.of_isRicciFlowOn (h0 : IsPinched (g a) a) (h : IsRicciFlowOn g (Icc a b))
    (ha : 0 ≤ a) (ht : t ∈ Icc a b) : IsPinched (g t) t := fun x =>
  ⟨neg_three_div_le_scal_Icc h ha h0 ht x, fun v hv hX => by
    have hX0 : 0 < defectAt (g t) x v := (inv_pos.2 (by linarith [ht.1])).trans_le hX
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := bound_lt_scal h ha h0 (k := 3 + ε / defectAt (g t) x v)
      (by linarith [div_pos hε hX0]) ht x v hv hX
    rw [bound, ← sub_sub, mul_sub, mul_div_cancel₀ _ hX0.ne', ← bound] at this
    linarith⟩

variable {T : ℝ}

/-- A Ricci flow on `[0, T)` with every `X ≤ 1` at time `0` is pinched at every time. -/
theorem isPinched (h : IsRicciFlowOn g (Ico 0 T))
    (h0 : ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 → defectAt (g 0) x v ≤ 1)
    (ht : t ∈ Ico 0 T) : IsPinched (g t) t := by
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  exact (isPinched_zero h0).of_isRicciFlowOn
    (h.mono (fun s hs => ⟨hs.1, hs.2.trans_lt hbT⟩) ordConnected_Icc
      (Set.nontrivial_of_mem_mem_ne (left_mem_Icc.2 (ht.1.trans htb.le))
        (right_mem_Icc.2 (ht.1.trans htb.le)) (ht.1.trans_lt htb).ne))
    le_rfl ⟨ht.1, htb.le⟩

/-- **The scalar curvature of a pinched Ricci flow:** if every `X ≤ 1` at time `0`, then
`R ≥ -3 / (1 + t)`. -/
theorem neg_three_div_le_scal (h : IsRicciFlowOn g (Ico 0 T))
    (h0 : ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 → defectAt (g 0) x v ≤ 1)
    (ht : t ∈ Ico 0 T) (x : M) : -3 / (1 + t) ≤ Global.scal (g t) x :=
  (isPinched h h0 ht x).1

/-- **Hamilton-Ivey pinching:** if every `X ≤ 1` at time `0` on a closed three-manifold, then
`X (log ((1 + t) X) - 3) ≤ R` at every time `t` for every `X ≥ 1 / (1 + t)`. -/
theorem bound_le_scal (h : IsRicciFlowOn g (Ico 0 T))
    (h0 : ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 → defectAt (g 0) x v ≤ 1)
    (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0)
    (hX : (1 + t)⁻¹ ≤ defectAt (g t) x v) :
    bound (1 + t) 3 (defectAt (g t) x v) ≤ Global.scal (g t) x :=
  (isPinched h h0 ht x).2 v hv hX

end Riemannian.HamiltonIvey
