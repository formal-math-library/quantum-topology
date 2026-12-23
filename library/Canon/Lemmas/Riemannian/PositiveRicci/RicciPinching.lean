/-
Hamilton's pinching of the Ricci tensor along a Ricci flow in dimension three.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Coordinate.TensorMinimum
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.ThreeDim.TracelessEvolution
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The pinching `Ric > ε R g` is preserved

* `Riemannian.Coord.lap2_sub_mul_gram`: the Laplacian of a two-tensor less a multiple of the
  metric.
* `Riemannian.ThreeDim.pinching_rate_nonneg`: in dimension three the rate of `Ric - ε R g` on a
  null vector of this nonnegative form is not negative.
* `Riemannian.Global.forall_lt_ricciTensor_iff`: a strict lower bound of the Ricci tensor, read in
  a chart.
* `Riemannian.Global.eventually_forall_lt_ricciTensor`: on a closed manifold such a bound is an
  open condition.
* `Riemannian.IsRicciFlowOn.lt_ricciTensor`: `Ric > ε R g` at time `0` gives
  `Ric > ε e ^ (-t) R g` at time `t`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {T : Fin n → Fin n → Space n → ℝ} {f : Space n → ℝ}

/-- The Laplacian of a two-tensor less a function times the metric. -/
theorem lap2_sub_mul_gram (hg : IsMetricOn g U) (hy : y ∈ U)
    (hT : ∀ a b, ContDiffOn ℝ ∞ (T a b) U) (hf : ContDiffOn ℝ ∞ f U) (j k : Fin n) :
    lap2 g (fun a b z => T a b z - f z * gram g z a b) j k y =
      lap2 g T j k y - lap g f y * gram g y j k := by
  have hd : ∀ {h : Space n → ℝ}, ContDiffOn ℝ ∞ h U → ∀ z ∈ U, DifferentiableAt ℝ h z :=
    fun hh z hz => differentiableAt_of_contDiffOn hg.isOpen hh hz
  have hdG : ∀ a b, ∀ z ∈ U, DifferentiableAt ℝ (fun w => gram g w a b) z := fun a b =>
    hd (contDiffOn_gram hg a b)
  have h1 : ∀ l a b, ∀ z ∈ U, cov2 g (fun a b w => T a b w - f w * gram g w a b) l a b z =
      cov2 g T l a b z - pd l f z * gram g z a b := fun l a b z hz => by
    simp only [cov2, pd_sub (hd (hT a b) z hz) ((hd hf z hz).fun_mul (hdG a b z hz)),
      pd_mul (hd hf z hz) (hdG a b z hz), pd_gram hg hz, mul_sub, Finset.sum_sub_distrib, mul_add,
      Finset.mul_sum, mul_left_comm (gamma g _ _ _ _) (f z)]
    ring
  have hC := contDiffOn_cov2 hg hT
  have h2 : ∀ i l, cov3 g (cov2 g fun a b w => T a b w - f w * gram g w a b) i l j k y =
      cov3 g (cov2 g T) i l j k y - hess g f i l y * gram g y j k := fun i l => by
    have e : pd i (cov2 g (fun a b w => T a b w - f w * gram g w a b) l j k) y =
        pd i (cov2 g T l j k) y -
          (pd i (pd l f) y * gram g y j k + pd l f y * pd i (fun w => gram g w j k) y) := by
      rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) (h1 l j k)) i,
        pd_sub (hd (hC l j k) y hy)
          ((hd (contDiffOn_pd hg.isOpen hf l) y hy).fun_mul (hdG j k y hy)),
        pd_mul (hd (contDiffOn_pd hg.isOpen hf l) y hy) (hdG j k y hy)]
    simp only [cov3, e, h1 _ _ _ y hy, pd_gram hg hy, hess, cov1, mul_sub, sub_mul,
      Finset.sum_sub_distrib, mul_add, Finset.mul_sum, Finset.sum_mul,
      mul_left_comm (gamma g _ _ _ _) (pd l f y), mul_assoc]
    ring
  simp only [lap2, lap, h2, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

end Coord

namespace ThreeDim

open Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- **The rate of `Ric - ε R g` on a null vector is not negative**, where the form is nonnegative
near the point and the scalar curvature is positive: Hamilton's null vector condition. -/
theorem pinching_rate_nonneg (hg : IsMetricOn g U) (hy : y ∈ U) {ε : ℝ} (hε : 0 ≤ ε)
    (hR : 0 < scal g y)
    (hpos : ∀ᶠ z in 𝓝 y, ∀ w : Fin 3 → ℝ,
      0 ≤ ∑ a, ∑ b, w a * w b * (ric g a b z - ε * scal g z * gram g z a b))
    {v : Fin 3 → ℝ} (hv : ∑ a, ∑ b, v a * v b * (ric g a b y - ε * scal g y * gram g y a b) = 0) :
    0 ≤ ∑ a, ∑ b, v a * v b * (ricRate g a b y -
      ε * ((lap g (scal g) y + 2 * tensorInner g (ric g) (ric g) y) * gram g y a b +
        scal g y * (-2 * ric g a b y))) := by
  set G := gram g y with hG
  set S := ricMatrix g y with hS
  have hsum : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ),
      w ⬝ᵥ (M *ᵥ w) = ∑ a, ∑ b, w a * w b * M a b := fun M w => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hRA : scal g y = (G⁻¹ * S).trace := scal_eq_trace hg hy
  have hN : tensorInner g (ric g) (ric g) y = ((G⁻¹ * S) ^ 2).trace := by
    rw [← compInner_two, ← compSq_ricComp_eq_trace hg hy]
    rfl
  have hM : (S - (ε * (G⁻¹ * S).trace) • G).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · exact Matrix.IsHermitian.ext fun a b => by
        simp [S, G, ricMatrix, ric_symm hg hy a b, gram_symm hg y a b]
    · have := hpos.self_of_nhds w
      rw [star_trivial, hsum, ← hRA]
      simpa [S, G, ricMatrix] using this
  have hv' : v ⬝ᵥ ((S - (ε * (G⁻¹ * S).trace) • G) *ᵥ v) = 0 := by
    rw [hsum, ← hRA]
    simpa [S, G, ricMatrix] using hv
  have hnull : ∀ a, ∑ b, (ric g a b y - ε * scal g y * gram g y a b) * v b = 0 := fun a => by
    have h := congrFun ((hM.dotProduct_mulVec_zero_iff v).1 (by rwa [star_trivial])) a
    rw [← hRA] at h
    simpa [mulVec, dotProduct, S, G, ricMatrix] using h
  have hlap := sum_lap2_nonneg_of_null hg hy
    (S := fun a b z => ric g a b z - ε * scal g z * gram g z a b)
    (fun a b => (contDiffOn_ric hg a b).sub
      ((contDiffOn_const.mul (contDiffOn_scal hg)).mul (contDiffOn_gram hg a b)))
    (fun z hz a b => by simp only [ric_symm hg hz a b, gram_symm hg z a b]) hpos hv hnull
  have hlap' : 0 ≤ ∑ a, ∑ b, v a * v b *
      (lap2 g (ric g) a b y - ε * lap g (scal g) y * G a b) := by
    refine hlap.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    have hc : ContDiffOn ℝ ∞ (fun z => ε * scal g z) U := contDiffOn_const.mul (contDiffOn_scal hg)
    rw [show ∑ i, ∑ l, ginv g i l y * cov3 g (cov2 g fun a b z => ric g a b z -
      ε * scal g z * gram g z a b) i l a b y = lap2 g (fun a b z => ric g a b z -
      ε * scal g z * gram g z a b) a b y from rfl,
      lap2_sub_mul_gram hg hy (contDiffOn_ric hg) hc a b,
      show (fun z => ε * scal g z) = ε • scal g from rfl,
      lap_const_smul hg.isOpen (contDiffOn_scal hg) hy]
  have hreact := null_vector_reaction (posDef_gram hg hy) (isSymm_ricMatrix hg hy) hε (hRA ▸ hR)
    hM hv'
  simp only [hsum] at hreact
  have hsw : ∑ a, ∑ b, v a * v b * riemRic g b a y = ∑ a, ∑ b, v a * v b * riemRic g a b y := by
    rw [Finset.sum_comm]
    simp only [mul_comm (v _) (v _)]
  simp only [ricRate, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsw]
  have e : ∀ a b, riemRic g a b y = ((G⁻¹ * S) ^ 2).trace * G a b
      - (G⁻¹ * S).trace ^ 2 / 2 * G a b + 3 / 2 * (G⁻¹ * S).trace * S a b
      - 2 * (S * G⁻¹ * S) a b := fun a b => by
    rw [riemRic_eq hg hy a b]
    ring
  simp only [e, ricSq_eq, hN, hRA]
  refine (add_nonneg hlap' hreact).trans_eq ?_
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [S, G, ricMatrix, Matrix.of_apply]
  ring

end ThreeDim

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A strict bound of the Ricci tensor below by the metric at a point, read in a chart. -/
theorem forall_lt_ricciTensor_iff (h : ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) {c : ℝ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source) :
    (∀ v : TangentSpace (𝓡 n) x, v ≠ 0 → c * h.inner x v v < ricciTensor h x v v) ↔
      ∀ w : Coord.Space n, w ≠ 0 →
        c * chartMetric h.inner e (e x) w w < ricci (chartMetric h.inner e) (e x) w w := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e.symm y
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e (e.symm y)
  have hd := mdifferentiable_of_mem_atlas (I := 𝓡 n) he
  have hBA : ∀ w, B (A w) = w := fun w =>
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w)
      (hd.comp_symm_deriv hy)
  have hAB : ∀ v, A (B v) = v := fun v => by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
      (hd.symm_comp_deriv hx)
    rw [e.right_inv hy] at this
    exact this
  have hr : ∀ v : EuclideanSpace ℝ (Fin n), ricciTensor h (e.symm y) v v =
      ricci (chartMetric h.inner e) y (B v) (B v) := fun v => by
    refine (ricciTensor_eq_ricci h he hx v v).trans ?_
    rw [e.right_inv hy]
    rfl
  rw [e.right_inv hy]
  refine ⟨fun H w hw => ?_, fun H v hv => ?_⟩
  · have := (H (A w) fun h0 => hw (by rw [← hBA w]; exact (congrArg B h0).trans B.map_zero)).trans_eq
      (hr (A w))
    rw [hBA] at this
    exact this
  · have h1 := H (B v) fun h0 => hv (by
      exact (hAB v).symm.trans ((congrArg A h0).trans A.map_zero))
    refine lt_of_eq_of_lt ?_ (h1.trans_eq (hr v).symm)
    exact (congrArg (fun u => c * h.inner (e.symm y) u u) (hAB v)).symm

/-- The quadratic form `Ric - c R g` of a metric in coordinates, on components. -/
theorem ricci_sub_mul_eq_sum {g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ}
    {U : Set (Coord.Space n)} {y : Coord.Space n} (hg : IsMetricOn g U) (hy : y ∈ U) (a : ℝ)
    (w : Coord.Space n) :
    ricci g y w w - a * g y w w =
      ∑ i, ∑ j, w i * w j * (Coord.ric g i j y - a * Coord.gram g y i j) := by
  rw [Coord.ricci_eq_sum_ric hg hy, Coord.apply_eq_sum_gram]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **A strict lower bound `Ric > c R g` on a closed manifold is an open condition** on a
parameter on which the metric and the constant depend continuously. -/
theorem eventually_forall_lt_ricciTensor [CompactSpace M] {P : Type*} [TopologicalSpace P]
    (G : P → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (c : P → ℝ) {S : Set P}
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j, ContinuousOn
      (fun q : P × EuclideanSpace ℝ (Fin n) => Coord.ric (chartMetric (G q.1).inner e) i j q.2 -
        c q.1 * Coord.scal (chartMetric (G q.1).inner e) q.2 *
          Coord.gram (chartMetric (G q.1).inner e) q.2 i j) (S ×ˢ e.target))
    {p₀ : P} (hp₀ : p₀ ∈ S) (h₀ : ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
      c p₀ * scal (G p₀) x * (G p₀).inner x v v < ricciTensor (G p₀) x v v) :
    ∀ᶠ p in 𝓝[S] p₀, ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
      c p * scal (G p) x * (G p).inner x v v < ricciTensor (G p) x v v := by
  rw [eventually_nhdsWithin_iff]
  suffices h : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M), p ∈ S → ∀ v : TangentSpace (𝓡 n) x, v ≠ 0 →
      c p * scal (G p) x * (G p).inner x v v < ricciTensor (G p) x v v from
    h.mono fun p hp hpS x => hp x (mem_univ x) hpS
  refine isCompact_univ.eventually_forall_of_forall_eventually (P := fun p x => p ∈ S →
    ∀ v : TangentSpace (𝓡 n) x, v ≠ 0 →
      c p * scal (G p) x * (G p).inner x v v < ricciTensor (G p) x v v) fun x _ => ?_
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hx : x ∈ e.source := mem_chart_source _ x
  -- the form in the chart, on components
  set F : (P × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ := fun q =>
    ∑ i, ∑ j, q.2 i * q.2 j * (Coord.ric (chartMetric (G q.1.1).inner e) i j q.1.2 -
      c q.1.1 * Coord.scal (chartMetric (G q.1.1).inner e) q.1.2 *
        Coord.gram (chartMetric (G q.1.1).inner e) q.1.2 i j) with hFdef
  have hFeq : ∀ p, ∀ z ∈ e.target, ∀ w, F ((p, z), w) = ricci (chartMetric (G p).inner e) z w w -
      c p * scal (G p) (e.symm z) * chartMetric (G p).inner e z w w := fun p z hz w => by
    rw [scal_eq _ he (e.map_target hz), e.right_inv hz,
      ricci_sub_mul_eq_sum (isMetricOn_chartMetric (G p) he) hz]
  have hiff : ∀ p, ∀ z ∈ e.source, (∀ v : TangentSpace (𝓡 n) z, v ≠ 0 →
      c p * scal (G p) z * (G p).inner z v v < ricciTensor (G p) z v v) ↔
        ∀ w, w ≠ 0 → 0 < F ((p, e z), w) := fun p z hz => by
    rw [forall_lt_ricciTensor_iff _ he hz]
    simp only [hFeq p _ (e.map_source hz), e.left_inv hz, sub_pos]
  have hFc : ContinuousOn F ((S ×ˢ e.target) ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((Continuous.mul ?_ ?_).continuousOn).mul
        ((hF e he i j).comp continuous_fst.continuousOn fun q hq => hq.1) <;>
    exact (PiLp.continuous_apply 2 _ _).comp continuous_snd
  have hnear : ∀ᶠ q in 𝓝 (p₀, e x), ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      q.1 ∈ S → q.2 ∈ e.target → 0 < F (q, u) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := fun (q : P × EuclideanSpace ℝ (Fin n)) u => q.1 ∈ S → q.2 ∈ e.target → 0 < F (q, u))
      fun u hu => ?_
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu
    have hpos : 0 < F ((p₀, e x), u) := (hiff p₀ x hx).1 (h₀ x) u hu0
    have := (hFc ((p₀, e x), u) ⟨⟨hp₀, e.map_source hx⟩, mem_univ u⟩).eventually
      (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [eventually_nhdsWithin_iff.1 this] with q hq h1 h2 using
      hq ⟨⟨h1, h2⟩, mem_univ _⟩
  have hall : ∀ᶠ q in 𝓝 (p₀, e x), q.1 ∈ S → q.2 ∈ e.target → ∀ w, w ≠ 0 → 0 < F (q, w) := by
    filter_upwards [hnear] with q hq h1 h2 w hw
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have h := hq _ hu h1 h2
    have e1 : F (q, ‖w‖⁻¹ • w) = ‖w‖⁻¹ ^ 2 * F (q, w) := by
      simp only [hFdef, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have ht : Tendsto (fun q : P × M => (q.1, e q.2)) (𝓝 (p₀, x)) (𝓝 (p₀, e x)) :=
    continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd)
  filter_upwards [ht.eventually hall,
    (continuousAt_snd (p := (p₀, x))).eventually (e.open_source.mem_nhds hx)] with q hq hqs hqS
  exact (hiff q.1 q.2 hqs).2 (hq hqS (e.map_source hqs))

end Global

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T : ℝ}

/-- **Hamilton's pinching is preserved**: if `Ric > ε R g` at time `0` and the scalar curvature
stays positive, then `Ric > ε e ^ (-t) R g` at time `t`. -/
theorem IsRicciFlowOn.lt_ricciTensor (hg : IsRicciFlowOn g (Ico 0 T))
    (hR : ∀ t ∈ Ico 0 T, ∀ x, 0 < Global.scal (g t) x) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
      ε * Global.scal (g 0) x * (g 0).inner x v v < ricciTensor (g 0) x v v)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0) :
    ε * Real.exp (-t) * Global.scal (g t) x * (g t).inner x v v < ricciTensor (g t) x v v := by
  set c : ℝ → ℝ := fun s => ε * Real.exp (-s) with hc
  set Q : ℝ → Prop := fun s => ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
    c s * Global.scal (g s) x * (g s).inner x v v < ricciTensor (g s) x v v with hQ
  suffices h : Q t from h x v hv
  by_contra hbad
  have hcd : ∀ s, HasDerivAt c (-c s) s := fun s =>
    (((hasDerivAt_neg s).exp).const_mul ε).congr_deriv (by simp [hc])
  have hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, ∀ i j, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Coord.ric (chartMetric (g q.1).inner e) i j q.2 -
        c q.1 * Coord.scal (chartMetric (g q.1).inner e) q.2 *
          Coord.gram (chartMetric (g q.1).inner e) q.2 i j) (Ico 0 T ×ˢ e.target) :=
    fun e he i j => by
      have hm := hg.isMetricFamilyOn_chart he
      refine (hm.contDiffOn_ric i j).continuousOn.sub ((ContinuousOn.mul ?_
        hm.contDiffOn_scal.continuousOn).mul (hm.contDiffOn_gram i j).continuousOn)
      exact ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).comp
        continuous_fst).continuousOn
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  set B := {s | s ∈ Icc 0 t ∧ ¬ Q s}
  have hBcl : IsClosed B := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s hs
    rcases em (s ∈ Icc 0 t) with hs' | hs'
    · have := Global.eventually_forall_lt_ricciTensor g c hF (hsub hs')
        (not_not.1 fun hn => hs ⟨hs', hn⟩)
      filter_upwards [eventually_nhdsWithin_iff.1 this] with r hr hrB
      exact hrB.2 (hr (hsub hrB.1))
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs'] with r hr hrB using hr hrB.1
  obtain ⟨⟨t₀, ⟨ht₀, hnot⟩⟩, hmin⟩ : (∃ t₀, t₀ ∈ B) ∧ BddBelow B :=
    ⟨⟨t, right_mem_Icc.2 ht.1, hbad⟩, 0, fun s hs => hs.1.1⟩
  obtain ⟨⟨ht₁, hnot₁⟩, hlow⟩ := hBcl.isLeast_csInf ⟨t₀, ht₀, hnot⟩ hmin
  set t₁ := sInf B
  have hbefore : ∀ s ∈ Ico 0 t₁, Q s := fun s hs =>
    not_not.1 fun hn => hs.2.not_ge (hlow ⟨⟨hs.1, hs.2.le.trans ht₁.2⟩, hn⟩)
  have ht₁0 : 0 < t₁ := ht₁.1.lt_of_ne' fun h => hnot₁ (by
    rw [h]
    simpa [hQ, hc] using h0)
  have ht₁T := hsub ht₁
  obtain ⟨x, v, hv, hle⟩ : ∃ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 ∧
      ricciTensor (g t₁) x v v ≤ c t₁ * Global.scal (g t₁) x * (g t₁).inner x v v := by
    simpa [hQ] using hnot₁
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hy : e x ∈ e.target := e.map_source hx
  set G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun s => chartMetric (g s).inner e with hG
  have hf : Coord.IsFlowOn G (Ico 0 T) e.target := hg.isFlowOn_chart he
  -- the form in the chart is nonnegative up to the time `t₁` and vanishes on some vector there
  set Φ : ℝ → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ) → ℝ := fun s z w =>
    ∑ a, ∑ b, w a * w b * (Coord.ric (G s) a b z - c s * Coord.scal (G s) z *
      Coord.gram (G s) z a b) with hΦ
  have hΦeq : ∀ s, ∀ z ∈ e.target, ∀ w : EuclideanSpace ℝ (Fin 3), Φ s z w =
      ricci (G s) z w w - c s * Global.scal (g s) (e.symm z) * G s z w w := fun s z hz w => by
    rw [Global.scal_eq _ he (e.map_target hz), e.right_inv hz,
      Global.ricci_sub_mul_eq_sum (hf.isMetricOn s) hz]
  have hΦs : ∀ s ∈ Ico 0 t₁, ∀ z ∈ e.target, ∀ w, 0 ≤ Φ s z w := by
    intro s hs z hz w
    rcases eq_or_ne (WithLp.toLp 2 w) 0 with h | h
    · have : w = 0 := congrArg WithLp.ofLp h
      simp [hΦ, this]
    · have := (Global.forall_lt_ricciTensor_iff _ he (e.map_target hz)).1
        (hbefore s hs (e.symm z)) _ h
      rw [e.right_inv hz] at this
      have e1 := hΦeq s z hz (WithLp.toLp 2 w)
      simp only [G] at e1
      linarith
  have hΦd : ∀ z ∈ e.target, ∀ w, HasDerivWithinAt (fun s => Φ s z w)
      (∑ a, ∑ b, w a * w b * (Coord.ricRate (G t₁) a b z -
        c t₁ * ((Coord.lap (G t₁) (Coord.scal (G t₁)) z +
          2 * Coord.tensorInner (G t₁) (Coord.ric (G t₁)) (Coord.ric (G t₁)) z) *
            Coord.gram (G t₁) z a b + Coord.scal (G t₁) z * (-2 * Coord.ric (G t₁) a b z)) +
        c t₁ * Coord.scal (G t₁) z * Coord.gram (G t₁) z a b)) (Ico 0 T) t₁ :=
    fun z hz w => HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ =>
      (((hf.hasDerivWithinAt_ric hg.ordConnected hg.nontrivial ht₁T hz a b).sub
        (((hcd t₁).hasDerivWithinAt.mul
          (hf.hasDerivWithinAt_scal hg.ordConnected hg.nontrivial ht₁T hz)).mul
            (hf.hasDerivWithinAt t₁ ht₁T z hz a b))).const_mul _).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
  have hsubI : Ioo 0 t₁ ⊆ Ico 0 T := fun s hs => hsub ⟨hs.1.le, hs.2.le.trans ht₁.2⟩
  have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁0.ne]
    exact right_mem_Icc.2 ht₁0.le
  have hΦ₁ : ∀ z ∈ e.target, ∀ w, 0 ≤ Φ t₁ z w := fun z hz w =>
    ge_of_tendsto ((hΦd z hz w).continuousWithinAt.mono hsubI)
      (eventually_mem_nhdsWithin.mono fun s hs => hΦs s ⟨hs.1.le, hs.2⟩ z hz w)
  set w₁ : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e x v with hw₁
  have hzero : Φ t₁ (e x) w₁ = 0 := by
    refine le_antisymm ?_ (hΦ₁ _ hy _)
    rw [hΦeq t₁ _ hy, e.left_inv hx]
    have h1 : ricci (G t₁) (e x) w₁ w₁ = ricciTensor (g t₁) x v v :=
      (ricciTensor_eq_ricci (g t₁) he hx v v).symm
    have h2 : G t₁ (e x) w₁ w₁ = (g t₁).inner x v v := by
      have hvv : mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w₁ = v :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
          ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).symm_comp_deriv hx)
      have hxx : e.symm (e x) = x := e.left_inv hx
      change (g t₁).inner (e.symm (e x)) (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w₁)
        (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w₁) = _
      rw [hvv]
      exact congrArg (fun z => ((g t₁).inner z :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v v) hxx
    rw [h1, h2]
    linarith
  have hw₁0 : w₁ ≠ 0 := fun h => hv (by
    have := ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv hx).injective
    exact this (h.trans ((((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv hx)).map_zero).symm))
  -- at `t₁` the rate of the form on this vector is both nonpositive and positive
  have hrate := ThreeDim.pinching_rate_nonneg (hf.isMetricOn t₁) hy (ε := c t₁)
    (mul_pos hε (Real.exp_pos _)).le
    (by
      have := hR t₁ ht₁T x
      rwa [Global.scal_eq _ he hx] at this)
    (eventually_of_mem (e.open_target.mem_nhds hy) fun z hz w => hΦ₁ z hz w) hzero
  have hd := (hΦd (e x) hy w₁).mono hsubI
  rw [hasDerivWithinAt_iff_tendsto_slope' (fun h => h.2.false)] at hd
  have hnonpos := le_of_tendsto hd (eventually_mem_nhdsWithin.mono fun s hs => by
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hΦs s ⟨hs.1.le, hs.2⟩ _ hy _)
      (sub_nonpos.2 hs.2.le))
  simp only [mul_add, Finset.sum_add_distrib] at hnonpos hrate
  have hgram : 0 < ∑ a, ∑ b, w₁ a * w₁ b *
      (c t₁ * Coord.scal (G t₁) (e x) * Coord.gram (G t₁) (e x) a b) := by
    have h3 := mul_pos (mul_pos (mul_pos hε (Real.exp_pos (-t₁))) (hR t₁ ht₁T x))
      ((hf.isMetricOn t₁).pos (e x) hy w₁ hw₁0)
    rw [Global.scal_eq _ he hx, Coord.apply_eq_sum_gram, Finset.mul_sum] at h3
    refine h3.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [hc, G]; ring
  linarith

end Riemannian
