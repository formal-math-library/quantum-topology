/-
Metrics on a manifold as matrices on the ambient space.
-/
import Canon.Lemmas.RicciFlow.Ambient.Embedding

/-!
# Metrics as fields of matrices

With ambient data `A` of a closed manifold, a field `U` of `d × d` matrices on `M` gives the
field of forms `(v, w) ↦ ∑ U_ab (dι v)_a (dι w)_b`, symmetrised; conversely a metric `g` gives
the field `encode g` of positive definite matrices
`g (dr e_a, dr e_b) + ⟪(1 - P) e_a, (1 - P) e_b⟫`, where `P = dι ∘ dr`, whose form is `g`.

* `Riemannian.Ambient.formAt`, `Riemannian.Ambient.form`, `Riemannian.Ambient.form_pullback`.
* `Riemannian.Ambient.encode`, `form_encode`, `isPosForm_encode`, `contMDiff_encode`.
* `Riemannian.Ambient.ext`: the periodic extension of a function on `M`.
* `Riemannian.Ambient.metricOfField`: the metric of a smooth field of positive definite matrices.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

namespace Ambient

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n d : ℕ}

/-- The form `(v, w) ↦ ∑ U_ab (D v)_a (D w)_b`, symmetrised. -/
def formAt (U : Fin d → Fin d → ℝ) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ a, ∑ b, ((U a b + U b a) / 2) •
    ((ContinuousLinearMap.proj a).comp D).smulRight ((ContinuousLinearMap.proj b).comp D)

/-- The value of the form of a matrix. -/
@[simp]
theorem formAt_apply (U : Fin d → Fin d → ℝ) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    formAt U D v w = ∑ a, ∑ b, (U a b + U b a) / 2 * (D v a * D w b) := by
  simp [formAt]

/-- The form of a matrix is symmetric. -/
theorem formAt_symm (U : Fin d → Fin d → ℝ) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) : formAt U D v w = formAt U D w v := by
  simp only [formAt_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The quadratic form of a matrix needs no symmetrisation. -/
theorem formAt_self (U : Fin d → Fin d → ℝ) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    formAt U D v v = ∑ a, ∑ b, U a b * (D v a * D v b) := by
  have h : ∑ a, ∑ b, U b a * (D v a * D v b) = ∑ a, ∑ b, U a b * (D v a * D v b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [formAt_apply, add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div, h]
  ring

/-- The positive definite matrices, not assumed symmetric. -/
def IsPosForm (U : Fin d → Fin d → ℝ) : Prop :=
  ∀ ξ : Fin d → ℝ, ξ ≠ 0 → 0 < ∑ a, ∑ b, U a b * (ξ a * ξ b)

/-- The positive definite matrices form an open set. -/
theorem isOpen_isPosForm : IsOpen {U : Fin d → Fin d → ℝ | IsPosForm U} := by
  have hS : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere 0 1
  have hF : Continuous fun p : (Fin d → Fin d → ℝ) × (Fin d → ℝ) =>
      ∑ a, ∑ b, p.1 a b * (p.2 a * p.2 b) := by fun_prop
  have h : {U : Fin d → Fin d → ℝ | IsPosForm U} =
      {U | ∀ ξ ∈ Metric.sphere (0 : Fin d → ℝ) 1, 0 < ∑ a, ∑ b, U a b * (ξ a * ξ b)} := by
    ext U
    refine ⟨fun hU ξ hξ => hU ξ fun h0 => by simp [h0] at hξ, fun hU ξ hξ => ?_⟩
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have h1 := hU (‖ξ‖⁻¹ • ξ) (by simp [norm_smul, hn.ne'])
    have h2 : ∑ a, ∑ b, U a b * ((‖ξ‖⁻¹ • ξ) a * (‖ξ‖⁻¹ • ξ) b) =
        ‖ξ‖⁻¹ * ‖ξ‖⁻¹ * ∑ a, ∑ b, U a b * (ξ a * ξ b) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  rw [h, isOpen_iff_mem_nhds]
  intro U hU
  exact hS.eventually_forall_of_forall_eventually fun ξ hξ =>
    continuousAt_const.eventually_lt hF.continuousAt (hU ξ hξ)

/-- The form of a positive definite matrix is positive definite along an injective map. -/
theorem formAt_pos {U : Fin d → Fin d → ℝ} (hU : IsPosForm U)
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ} (hD : Function.Injective D)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : 0 < formAt U D v v := by
  rw [formAt_self]
  exact hU _ fun h => hv (hD (h.trans (map_zero D).symm))

/-- The form is smooth in the matrix and the map. -/
theorem contDiff_formAt :
    ContDiff ℝ ∞ fun p : (Fin d → Fin d → ℝ) × (EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ) =>
      formAt p.1 p.2 := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
  simp only [formAt_apply]
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
  have h : ∀ a b : Fin d, ContDiff ℝ ∞
      fun p : (Fin d → Fin d → ℝ) × (EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ) => p.1 a b :=
    fun a b => contDiff_pi.1 (contDiff_pi.1 contDiff_fst a) b
  exact (((h a b).add (h b a)).div_const 2).mul
    ((contDiff_pi.1 (contDiff_snd.clm_apply contDiff_const) a).mul
      (contDiff_pi.1 (contDiff_snd.clm_apply contDiff_const) b))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (A : Ambient n d M) {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The field of forms in a chart of a field of matrices given in the coordinates of the chart. -/
def form (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → Fin d → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  formAt (u y) (fderiv ℝ (A.coord e) y)

/-- The periodic extension of a function on the manifold. -/
def ext (u : M → ℝ) : (Fin d → ℝ) → ℝ :=
  Parabolic.periodize fun z => A.cutoff z * u (A.retr z)

/-- The periodic extension is periodic. -/
theorem isPeriodic_ext (u : M → ℝ) : Parabolic.IsPeriodic (A.ext u) :=
  Parabolic.isPeriodic_periodize _

/-- The periodic extension restricts to the function. -/
@[simp]
theorem ext_emb (u : M → ℝ) (x : M) : A.ext u (A.emb x) = u x := by
  rw [ext, Parabolic.periodize_of_mem_openCube (A.nhd_subset (A.emb_mem x)), A.cutoff_emb,
    A.retr_emb, one_mul]

/-- The periodic extension of a smooth function is smooth. -/
theorem contDiff_ext {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) : ContDiff ℝ ∞ (A.ext u) :=
  Parabolic.contDiff_periodize
    (tsupport_mul_subset_left.trans (A.tsupport_cutoff.trans A.nhd_subset))
    (A.contDiff_cutoff_mul (contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn A.contMDiffOn_retr)))

variable [IsManifold (𝓡 n) ∞ M]

/-- The forms of a smooth field are smooth. -/
theorem contDiffOn_form (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → Fin d → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ⊆ e.target) (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (A.form e u) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (A.coord e) z) U :=
    ((A.contDiffOn_coord he).fderiv_of_isOpen e.open_target (m := ∞) (by simp)).mono hU
  exact (contDiff_formAt (n := n) (d := d)).comp_contDiffOn
    (f := fun z => (u z, fderiv ℝ (A.coord e) z)) (hu.prodMk h1)

/-- A smooth field of positive definite matrices gives a metric in coordinates. -/
theorem isMetricOn_form (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → Fin d → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hU : U ⊆ e.target) (hu : ContDiffOn ℝ ∞ u U)
    (hp : ∀ z ∈ U, IsPosForm (u z)) : IsMetricOn (A.form e u) U where
  isOpen := hUo
  contDiffOn := A.contDiffOn_form he hU hu
  symm _ v w := formAt_symm _ _ v w
  pos z hz _ hv := formAt_pos (hp z hz) (A.injective_fderiv_coord he (hU hz)) hv

/-- **The forms of a field correspond under changes of charts.** -/
theorem form_pullback (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) {u u' : EuclideanSpace ℝ (Fin n) → Fin d → Fin d → ℝ}
    (hu : u =ᶠ[𝓝 y] u' ∘ (e' ∘ e.symm)) :
    PullsBackNear (A.form e u) (A.form e' u') (e' ∘ e.symm) y := by
  filter_upwards [hu, e.open_target.mem_nhds hy,
    (e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds (e'.open_source.mem_nhds hy')]
    with z hz hz1 hz2
  intro v w
  simp [form, hz, A.fderiv_coord_transition he he' hz1 hz2]

/-! ### The matrix field of a metric -/

variable (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x))

/-- The matrices `g (dr e_a, dr e_b) + ⟪(1 - P) e_a, (1 - P) e_b⟫` of a metric. -/
def encode (x : M) : Fin d → Fin d → ℝ := fun a b =>
  g.inner x (A.lift (chartAt (EuclideanSpace ℝ (Fin n)) x) (chartAt (EuclideanSpace ℝ (Fin n)) x x) a)
      (A.lift (chartAt (EuclideanSpace ℝ (Fin n)) x) (chartAt (EuclideanSpace ℝ (Fin n)) x x) b) +
    ∑ p, ((if a = p then 1 else 0) - A.projField a (A.emb x) p) *
      ((if b = p then 1 else 0) - A.projField b (A.emb x) p)

/-- The matrices of a metric in a chart. -/
theorem encode_symm_apply (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (a b : Fin d) :
    A.encode g (e.symm y) a b = chartMetric g.inner e y (A.lift e y a) (A.lift e y b) +
      ∑ p, ((if a = p then 1 else 0) - A.projField a (A.coord e y) p) *
        ((if b = p then 1 else 0) - A.projField b (A.coord e y) p) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (e.symm y)
  have hD : ∀ c, (mfderiv (𝓡 n) (𝓡 n) e.symm y (A.lift e y c) : EuclideanSpace ℝ (Fin n)) =
      A.lift (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm y))
        (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm y) (e.symm y)) c := fun c => by
    rw [← A.fderiv_transition_lift he hc hy (mem_chart_source _ _) c]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      L (A.lift e y c)) (LocalModels.mfderiv_symm_eq_fderiv he hy)
  show g.inner (e.symm y) _ _ + _ = g.inner (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y _)
    (mfderiv (𝓡 n) (𝓡 n) e.symm y _) + _
  rw [hD a, hD b]
  rfl

/-- **The form of the matrices of a metric is the metric.** -/
theorem form_encode (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target) :
    A.form e (fun z => A.encode g (e.symm z)) y = chartMetric g.inner e y := by
  ext v w
  set G := chartMetric g.inner e y with hG
  set D := fderiv ℝ (A.coord e) y with hD
  set K : Fin d → Fin d → ℝ := fun a p => (if a = p then 1 else 0) - A.projField a (A.coord e y) p
    with hK
  have hK0 : ∀ (x : EuclideanSpace ℝ (Fin n)) p, ∑ a, D x a * K a p = 0 := fun x p => by
    have h : ∑ a, D x a * A.projField a (A.coord e y) p = D x p := by
      conv_rhs => rw [← A.sum_smul_lift he hy x]
      simp [hD, map_sum, map_smul, A.projField_coord he hy]
    simp [hK, mul_sub, Finset.sum_sub_distrib, h]
  have hsym : ∀ a b, G (A.lift e y a) (A.lift e y b) = G (A.lift e y b) (A.lift e y a) :=
    fun a b => g.symm (e.symm y) _ _
  have hval : ∀ a b, (A.encode g (e.symm y) a b + A.encode g (e.symm y) b a) / 2 =
      G (A.lift e y a) (A.lift e y b) + ∑ p, K a p * K b p := fun a b => by
    rw [A.encode_symm_apply g he hy, A.encode_symm_apply g he hy, ← hG, hsym b a]
    simp only [hK, mul_comm (((if b = _ then (1 : ℝ) else 0)) - _)]
    ring
  have h1 : ∑ a, ∑ b, G (A.lift e y a) (A.lift e y b) * (D v a * D w b) = G v w := by
    conv_rhs => rw [← A.sum_smul_lift he hy v, ← A.sum_smul_lift he hy w]
    simp only [← hD, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, (∑ p, K a p * K b p) * (D v a * D w b) = 0 := by
    calc ∑ a, ∑ b, (∑ p, K a p * K b p) * (D v a * D w b)
        = ∑ a, ∑ b, ∑ p, D v a * K a p * (D w b * K b p) := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p, ∑ a, ∑ b, D v a * K a p * (D w b * K b p) :=
          (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
      _ = 0 := by simp only [← Finset.sum_mul_sum, hK0, mul_zero, Finset.sum_const_zero]
  simp only [form, formAt_apply, hval, ← hD, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]

/-- The matrices of a metric are positive definite. -/
theorem isPosForm_encode (x : M) : IsPosForm (A.encode g x) := by
  intro ξ hξ
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set L : EuclideanSpace ℝ (Fin n) := ∑ a, ξ a • A.lift c (c x) a with hL
  set q : Fin d → ℝ := fun p => ξ p - ∑ a, ξ a * A.projField a (A.emb x) p with hq
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hco : A.coord c (c x) = A.emb x := by simp [coord, c, c.left_inv (mem_chart_source _ x)]
  have h0 : ∀ a p, A.projField a (A.emb x) p = fderiv ℝ (A.coord c) (c x) (A.lift c (c x) a) p :=
    fun a p => by rw [← hco, A.projField_coord (chart_mem_atlas _ x) hcx]
  set G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner x with hG
  have key : ∑ a, ∑ b, A.encode g x a b * (ξ a * ξ b) = G L L + ∑ p, q p * q p := by
    have h1 : ∀ p, ∑ a, ξ a * ((if a = p then (1 : ℝ) else 0) - A.projField a (A.emb x) p) = q p :=
      fun p => by simp [hq, mul_sub, Finset.sum_sub_distrib]
    have henc : ∀ a b, A.encode g x a b = G (A.lift c (c x) a) (A.lift c (c x) b) +
        ∑ p, ((if a = p then 1 else 0) - A.projField a (A.emb x) p) *
          ((if b = p then 1 else 0) - A.projField b (A.emb x) p) := fun a b => rfl
    simp only [henc, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp only [hL, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · calc _ = ∑ a, ∑ b, ∑ p, ξ a * ((if a = p then 1 else 0) - A.projField a (A.emb x) p) *
            (ξ b * ((if b = p then 1 else 0) - A.projField b (A.emb x) p)) := by
            simp only [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ p, ∑ a, ∑ b, ξ a * ((if a = p then 1 else 0) - A.projField a (A.emb x) p) *
            (ξ b * ((if b = p then 1 else 0) - A.projField b (A.emb x) p)) :=
            (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by simp only [← Finset.sum_mul_sum, h1]
  rw [key]
  rcases eq_or_ne L 0 with h | h
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hξ
    have hqp : q p = ξ p := by
      have : ∑ a, ξ a * A.projField a (A.emb x) p = fderiv ℝ (A.coord c) (c x) L p := by
        simp [hL, h0, map_sum, map_smul]
      simp [hq, this, h]
    have h1 : q p * q p ≤ ∑ p, q p * q p :=
      Finset.single_le_sum (fun p _ => mul_self_nonneg (q p)) (Finset.mem_univ p)
    have h2 : 0 < q p * q p := mul_self_pos.2 (by rwa [hqp])
    simp only [h, map_zero, zero_add]
    linarith
  · exact add_pos_of_pos_of_nonneg (g.pos x L h) (Finset.sum_nonneg fun p _ => mul_self_nonneg _)

/-- The matrices of a metric are smooth in each chart. -/
theorem contDiffOn_encode (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (fun z => A.encode g (e.symm z)) e.target := by
  refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
  refine ContDiffOn.congr ?_ fun z hz => A.encode_symm_apply g he hz a b
  have hP : ∀ c p, ContDiffOn ℝ ∞ (fun z => A.projField c (A.coord e z) p) e.target := fun c p =>
    (contDiff_pi.1 (A.contDiff_projField c) p).comp_contDiffOn (A.contDiffOn_coord he)
  exact (((contDiffOn_chartMetric g he).clm_apply (A.contDiffOn_lift he a)).clm_apply
    (A.contDiffOn_lift he b)).add (ContDiffOn.sum fun p _ =>
      (contDiffOn_const.sub (hP a p)).mul (contDiffOn_const.sub (hP b p)))

/-- A function on the manifold that is smooth in each chart is smooth. -/
theorem contMDiff_of_contDiffOn_charts {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : M → F} (h : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ContDiffOn ℝ ∞ (u ∘ e.symm) e.target) : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ u := by
  intro x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞
      ((u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) ∘ chartAt (EuclideanSpace ℝ (Fin n)) x) x :=
    ((h _ hc).contDiffAt ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hx))).contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hx)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hx] with z hz
  simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hz]

/-- The matrices of a metric are a smooth function. -/
theorem contMDiff_encode : ContMDiff (𝓡 n) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ (A.encode g) :=
  contMDiff_of_contDiffOn_charts fun _ he => A.contDiffOn_encode g he

/-! ### The metric of a field -/

variable {A}

/-- The forms of a smooth field of positive definite matrices are metrics in all charts,
compatible with the transition maps. -/
theorem isLocalMetric_form {u : M → Fin d → Fin d → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ u) (hp : ∀ x, IsPosForm (u x)) :
    LocalModels.IsLocalMetric (E := EuclideanSpace ℝ (Fin n)) (X := M)
      (fun e => A.form e (u ∘ e.symm)) where
  contDiffOn e he := A.contDiffOn_form he subset_rfl (contMDiffOn_iff_contDiffOn.1
    (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he))))
  symm _ _ _ _ v w := formAt_symm _ _ v w
  pos _ he z hz _ hv := formAt_pos (hp _) (A.injective_fderiv_coord he hz) hv
  compat e he e' he' x hx hx' v w := by
    have hy := e.map_source hx
    have hy' : e.symm (e x) ∈ e'.source := by rwa [e.left_inv hx]
    have h := (A.form_pullback he he' hy hy' (u := u ∘ e.symm) (u' := u ∘ e'.symm) ?_).self_of_nhds
    · rw [h v w]
      simp [e.left_inv hx]
    · filter_upwards [(e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds
        (e'.open_source.mem_nhds hy')] with z hz
      simp [e'.left_inv hz]

variable (A)

/-- The metric of a smooth field of positive definite matrices. -/
def metricOfField {u : M → Fin d → Fin d → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ u) (hp : ∀ x, IsPosForm (u x)) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
  LocalModels.metric (isLocalMetric_form (A := A) hu hp)

/-- The metric of a field, in a chart, is the form of the field. -/
theorem chartMetric_metricOfField {u : M → Fin d → Fin d → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ u) (hp : ∀ x, IsPosForm (u x))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target) :
    chartMetric (A.metricOfField hu hp).inner e y = A.form e (u ∘ e.symm) y :=
  (isLocalMetric_form (A := A) hu hp).chartMetric_metric he hy

end Ambient

end Riemannian
