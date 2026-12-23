/-
Hamilton-Ivey pinching in terms of sectional curvature.
-/
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureBounds

/-!
# Pinching, sectional curvature and comparison of metrics

In dimension three `X(w)` is minus twice the sectional curvature of the plane orthogonal to `w`.
So pinching at a point passes to every metric and point where `R` and the least sectional curvature
are at least as large, as they are where a metric is bent in surgery.

* `Riemannian.HamiltonIvey.defect_eq`, `scal_eq_two_mul_sum`: the defect and `R` in an orthogonal
  basis.
* `Riemannian.HamiltonIvey.forall_le_sectionalCurvature_iff`: lower bounds of sectional curvature
  are upper bounds of `X`.
* `Riemannian.HamiltonIvey.IsPinchedIn`: pinching at a point, in coordinates.
* `Riemannian.HamiltonIvey.IsPinchedIn.of_sectionalCurvature`: the comparison.
* `Riemannian.HamiltonIvey.IsPinched.of_isRicciFlowOn_zero`: pinching along a flow that starts
  anew at time `0`.
-/

open scoped Manifold ContDiff
open Bundle Set Module Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian.HamiltonIvey

section Coordinates

open Coord

variable {g h : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
  {U V : Set (Space 3)} {y z : Space 3} {t : ℝ}

/-- The metric on a vector as a form in its components. -/
theorem form_gram_eq (g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (v : Space 3) :
    form (fun i j => gram g y i j) (fun i => v i) (fun i => v i) = g y v v := by
  rw [apply_eq_sum_gram v v]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The defect of a vector as an expression in the Ricci tensor. -/
theorem defect_eq_ricci (hg : IsMetricOn g U) (hy : y ∈ U) (v : Space 3) :
    defect g y (fun i => v i) = 2 * ricci g y v v / g y v v - scal g y := by
  rw [defect, form_gram_eq, ricci_eq_sum_ric hg hy]
  congr 3
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- In an orthogonal basis the defect of the last vector is `-2` times the sectional curvature of
the plane of the other two. -/
theorem defect_eq (hg : IsMetricOn g U) (hy : y ∈ U) (b : Basis (Fin 3) ℝ (Space 3))
    (hb : ∀ i j, i ≠ j → g y (b i) (b j) = 0) :
    defect g y (fun i => b 2 i) = -2 * sectionalCurvature g y (b 0) (b 1) := by
  have h1 := hg.ricci_div_add_ricci_div_eq hy b hb
  have h2 := hg.scal_eq_sum hy b hb
  rw [Fin.sum_univ_three] at h2
  rw [defect_eq_ricci hg hy, mul_div_assoc]
  linarith

/-- The scalar curvature is twice the sum of the sectional curvatures of the planes of an
orthogonal basis. -/
theorem scal_eq_two_mul_sum (hg : IsMetricOn g U) (hy : y ∈ U) (b : Basis (Fin 3) ℝ (Space 3))
    (hb : ∀ i j, i ≠ j → g y (b i) (b j) = 0) :
    scal g y = 2 * (sectionalCurvature g y (b 0) (b 1) + sectionalCurvature g y (b 0) (b 2)
      + sectionalCurvature g y (b 1) (b 2)) := by
  have h2 := hg.scal_eq_sum hy b hb
  rw [Fin.sum_univ_three] at h2
  have h01 := hg.ricci_div_add_ricci_div_eq hy b hb
  have h02 := hg.ricci_div_add_ricci_div_eq hy (b.reindex (Equiv.swap (1 : Fin 3) 2))
    (fun i j hij => by
      rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hb _ _ fun h => hij ((Equiv.swap (1 : Fin 3) 2).symm.injective h))
  have h12 := hg.ricci_div_add_ricci_div_eq hy
    (b.reindex ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)).symm)
    (fun i j hij => by
      rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hb _ _ fun h => hij (Equiv.injective _ h))
  simp [Basis.reindex_apply, Equiv.swap_apply_def] at h02 h12
  linarith

/-- Two vectors orthonormal in the plane orthogonal to a given vector. -/
theorem exists_orthogonal_basis_last (hg : IsMetricOn g U) (hy : y ∈ U) {v : Space 3} (hv : v ≠ 0) :
    ∃ b : Basis (Fin 3) ℝ (Space 3), b 2 = v ∧ ∀ i j, i ≠ j → g y (b i) (b j) = 0 := by
  have h3 : finrank ℝ (Space 3) = 3 := by simp
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (g y v : Space 3 →L[ℝ] ℝ).toLinearMap)
      (by simp [h3]))
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (g y v : Space 3 →L[ℝ] ℝ).toLinearMap.prod (g y p : Space 3 →L[ℝ] ℝ).toLinearMap)
      (by simp [h3]))
  have hvp : g y v p = 0 := hp
  obtain ⟨hvq, hpq⟩ : g y v q = 0 ∧ g y p q = 0 := by simpa [Prod.ext_iff] using hq
  have horth : ∀ i j : Fin 3, i ≠ j → g y (![p, q, v] i) (![p, q, v] j) = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [hvp, hvq, hpq, hg.symm y q p, hg.symm y p v,
        hg.symm y q v]
  have hne : ∀ i : Fin 3, ![p, q, v] i ≠ 0 := fun i => by
    fin_cases i <;> simp [hp0, hq0, hv]
  have hli : LinearIndependent ℝ ![p, q, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (fun x => g y x (![p, q, v] i)) hc
    simp only [map_sum, map_smul, map_zero, _root_.sum_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [horth j i hj, mul_zero]) (by simp)] at h
    exact (mul_eq_zero.1 h).resolve_right (hg.pos y hy _ (hne i)).ne'
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [h3]), ?_, ?_⟩
  · simp
  · simpa using horth

/-- The first two vectors of a basis are independent. -/
theorem linearIndependent_pair (b : Basis (Fin 3) ℝ (Space 3)) :
    LinearIndependent ℝ ![b 0, b 1] := by
  have := b.linearIndependent.comp ![0, 1] (by decide)
  rwa [show b ∘ ![0, 1] = ![b 0, b 1] by funext i; fin_cases i <;> rfl] at this

/-- Some vector has the largest defect. -/
theorem exists_forall_defect_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ w₀ : Fin 3 → ℝ, w₀ ≠ 0 ∧ ∀ w, w ≠ 0 → defect g y w ≤ defect g y w₀ := by
  obtain ⟨P, d, hP, hd⟩ := ThreeDim.exists_ricci_frame hg hy
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have e : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ),
      form (fun i j => A i j) (P *ᵥ u) (P *ᵥ u) = u ⬝ᵥ (Pᵀ * A * P) *ᵥ u := fun A u => by
    rw [form_eq_dotProduct, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u Pᵀ, vecMul_transpose]
  have hdef : ∀ u : Fin 3 → ℝ, defect g y (P *ᵥ u) =
      2 * (∑ i, d i * u i ^ 2) / (∑ i, u i ^ 2) - scal g y := fun u => by
    rw [defect, show (fun i j => ric g i j y) = fun i j => ricMatrix g y i j from rfl, e, e, hP, hd]
    simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have hinv : P * (Pᵀ * gram g y) = 1 := mul_eq_one_comm.1 hP
  refine ⟨P *ᵥ Pi.single p 1, fun h0 => ?_, fun w hw => ?_⟩
  · have h1 := e (gram g y) (Pi.single p 1)
    rw [hP, h0] at h1
    simp [form] at h1
  · obtain ⟨u, rfl⟩ : ∃ u, w = P *ᵥ u :=
      ⟨(Pᵀ * gram g y) *ᵥ w, by rw [mulVec_mulVec, hinv, one_mulVec]⟩
    have hu : 0 < ∑ i, u i ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h0 => hw ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).1 h0.symm
      rw [funext fun i => (pow_eq_zero_iff two_ne_zero).1 (h1 i (Finset.mem_univ i))]
      exact mulVec_zero P
    rw [hdef, hdef]
    have hs : ∑ i, d i * u i ^ 2 ≤ d p * ∑ i, u i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hp i (Finset.mem_univ i)) (sq_nonneg _)
    have : 2 * (∑ i, d i * u i ^ 2) / (∑ i, u i ^ 2) ≤ 2 * d p := by
      rw [div_le_iff₀ hu]
      linarith
    simpa [Pi.single_apply, Fin.sum_univ_three] using this

/-- The planes of an orthonormal pair are the planes of independent pairs. -/
theorem le_sectionalCurvature_of_defect_le (hg : IsMetricOn g U) (hy : y ∈ U) {K : ℝ}
    (hK : ∀ w, w ≠ 0 → defect g y w ≤ K) {u v : Space 3} (huv : LinearIndependent ℝ ![u, v]) :
    -K / 2 ≤ sectionalCurvature g y u v := by
  obtain ⟨p, q, hp, hq, hpq, hsame⟩ := hg.exists_orthonormal_pair hy huv
  rw [← hsame g U hg hy]
  have h3 : finrank ℝ (Space 3) = 3 := by simp
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (g y p : Space 3 →L[ℝ] ℝ).toLinearMap.prod (g y q : Space 3 →L[ℝ] ℝ).toLinearMap)
      (by simp [h3]))
  obtain ⟨hpr, hqr⟩ : g y p r = 0 ∧ g y q r = 0 := by simpa [Prod.ext_iff] using hr
  have hli : LinearIndependent ℝ ![p, q, r] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x => g y x p) hc
    have h1 := congrArg (fun x => g y x q) hc
    have h2 := congrArg (fun x => g y x r) hc
    simp [Fin.sum_univ_three, hp, hq, hpq, hpr, hqr, hg.symm y q p, hg.symm y r p, hg.symm y r q,
      (hg.pos y hy r hr0).ne'] at h0 h1 h2
    fin_cases i <;> assumption
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h3]) with hb
  have hbo : ∀ i j, i ≠ j → g y (b i) (b j) = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [hb] at hij ⊢ <;>
      simp [hpq, hpr, hqr, hg.symm y q p, hg.symm y r p, hg.symm y r q]
  have h := hK (fun i => b 2 i) fun h0 => hr0 (by
    ext i
    simpa [hb] using congrFun h0 i)
  rw [defect_eq hg hy b hbo] at h
  simp only [hb, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  linarith

/-- **Lower bounds of sectional curvature are upper bounds of `X`**: `ν` is at most the curvature
of every plane iff `X ≤ -2 ν` on all vectors. -/
theorem forall_le_sectionalCurvature_iff (hg : IsMetricOn g U) (hy : y ∈ U) {ν : ℝ} :
    (∀ u v, LinearIndependent ℝ ![u, v] → ν ≤ sectionalCurvature g y u v) ↔
      ∀ w, w ≠ 0 → defect g y w ≤ -2 * ν := by
  refine ⟨fun h w hw => ?_, fun h u v huv => ?_⟩
  · obtain ⟨b, hb, hbo⟩ := exists_orthogonal_basis_last hg hy (v := WithLp.toLp 2 w)
      fun h0 => hw (by simpa using h0)
    have hdef := defect_eq hg hy b hbo
    rw [hb] at hdef
    change defect g y w = _ at hdef
    linarith [h _ _ (linearIndependent_pair b)]
  · linarith [le_sectionalCurvature_of_defect_le hg hy h huv]

/-- Pinching at time `t` of a metric in coordinates at a point. -/
def IsPinchedIn (g : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ)
    (y : Coord.Space 3) (t : ℝ) : Prop :=
  -3 / (1 + t) ≤ Coord.scal g y ∧ ∀ w : Fin 3 → ℝ, w ≠ 0 → (1 + t)⁻¹ ≤ defect g y w →
    bound (1 + t) 3 (defect g y w) ≤ Coord.scal g y

/-- Pinching passes to a point where `R` is at least as large and every `X` is at most some `X` of
the first point. -/
theorem IsPinchedIn.of_le (hp : IsPinchedIn g y t) (ht : 0 ≤ t)
    (hR : Coord.scal g y ≤ Coord.scal h z)
    (hX : ∀ w, w ≠ 0 → ∃ u, u ≠ 0 ∧ defect h z w ≤ defect g y u) : IsPinchedIn h z t := by
  have hτ : 0 < 1 + t := by linarith
  refine ⟨hp.1.trans hR, fun w hw hw' => ?_⟩
  by_contra! hlt
  have hgt := (hp.1.trans hR).trans_lt hlt
  obtain ⟨u, hu, hle⟩ := hX w hw
  have hu' := (hp.2 u hu (hw'.trans hle)).trans hR
  rcases hle.lt_or_eq with hl | he
  · linarith [bound_lt_bound hτ hw' hgt hl]
  · rw [← he] at hu'
    linarith

/-- **Pinching passes to larger curvature:** to a point where `R` and the least sectional curvature
are at least as large. -/
theorem IsPinchedIn.of_sectionalCurvature (hp : IsPinchedIn g y t) (ht : 0 ≤ t)
    (hg : IsMetricOn g U) (hy : y ∈ U) (hh : IsMetricOn h V) (hz : z ∈ V)
    (hR : Coord.scal g y ≤ Coord.scal h z)
    (hK : ∀ ν, (∀ u v, LinearIndependent ℝ ![u, v] → ν ≤ sectionalCurvature g y u v) →
      ∀ u v, LinearIndependent ℝ ![u, v] → ν ≤ sectionalCurvature h z u v) :
    IsPinchedIn h z t := by
  obtain ⟨a, ha, hmax⟩ := exists_forall_defect_le hg hy
  refine hp.of_le ht hR fun w hw => ⟨a, ha, ?_⟩
  have := (forall_le_sectionalCurvature_iff hh hz).1
    (hK (-(defect g y a / 2)) ((forall_le_sectionalCurvature_iff hg hy).2 fun u hu => by
      linarith [hmax u hu])) w hw
  linarith

/-- A point of non-negative sectional curvature is pinched at every time. -/
theorem isPinchedIn_of_nonneg (hg : IsMetricOn g U) (hy : y ∈ U) (ht : 0 ≤ t)
    (h : ∀ u v, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature g y u v) :
    IsPinchedIn g y t := by
  have hX := (forall_le_sectionalCurvature_iff hg hy).1 h
  have hR := scal_ge_of_defect_le hg hy hX
  refine ⟨le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)) (by linarith),
    fun w hw hw' => ?_⟩
  have : 0 < (1 + t)⁻¹ := by positivity
  linarith [hX w hw]

end Coordinates

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {t : ℝ}

/-- In every chart a pinched metric is pinched at every point. -/
theorem IsPinched.isPinchedIn (h : IsPinched g₀ t)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {x : M} (hx : x ∈ e.source) :
    IsPinchedIn (chartMetric g₀.inner e) (e x) t := by
  rw [IsPinchedIn, ← Global.scal_eq g₀ he hx]
  exact ⟨(h x).1, (forall_defectAt_iff g₀ he hx
    (P := fun X => (1 + t)⁻¹ ≤ X → bound (1 + t) 3 X ≤ Global.scal g₀ x)).1 (h x).2⟩

/-- A metric pinched at every point in some chart around it is pinched. -/
theorem isPinched_of_chart (h : ∀ x : M, ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M,
    x ∈ e.source ∧ IsPinchedIn (chartMetric g₀.inner e) (e x) t) : IsPinched g₀ t := fun x => by
  obtain ⟨e, he, hx, hp⟩ := h x
  rw [IsPinchedIn, ← Global.scal_eq g₀ he hx] at hp
  exact ⟨hp.1, (forall_defectAt_iff g₀ he hx
    (P := fun X => (1 + t)⁻¹ ≤ X → bound (1 + t) 3 X ≤ Global.scal g₀ x)).2 hp.2⟩

/-- An upper bound of the scalar curvature bounds the curvature of pinched metrics. -/
theorem IsPinched.curvatureNorm_le_of_scal_le {Θ : ℝ} (h : IsPinched g₀ t) (ht : 0 ≤ t)
    (hR : ∀ x, Global.scal g₀ x ≤ Θ) (x : M) :
    curvatureNorm g₀ x ≤ 12 * (|Θ| + 3) + 6 * Real.exp 4 := by
  have h1 := h.curvatureNorm_le ht x
  have h2 : |Global.scal g₀ x| ≤ |Θ| + 3 := by
    have : -3 ≤ -3 / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact abs_le.2 ⟨by linarith [(h x).1, abs_nonneg Θ], by linarith [hR x, le_abs_self Θ]⟩
  have h3 : Real.exp 4 / (1 + t) ≤ Real.exp 4 :=
    div_le_self (Real.exp_pos 4).le (by linarith)
  linarith

variable [CompactSpace M] {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  (fun x : M => TangentSpace (𝓡 3) x)} {a T : ℝ}

/-- A Ricci flow that starts anew at time `0` from a metric pinched at the time `a` is pinched at
time `a + t`. -/
theorem IsPinched.of_isRicciFlowOn_zero (h0 : IsPinched (g 0) a) (ha : 0 ≤ a)
    (h : IsRicciFlowOn g (Ico 0 T)) (ht : t ∈ Ico 0 T) : IsPinched (g t) (a + t) := by
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have h' : IsRicciFlowOn (fun s => g (s - a)) (Icc a (a + b)) :=
    (h.comp_sub a).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) ordConnected_Icc
      (Set.nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by linarith [ht.1]))
        (right_mem_Icc.2 (by linarith [ht.1])) (by linarith [ht.1]))
  have := IsPinched.of_isRicciFlowOn (g := fun s => g (s - a)) (by simpa using h0) h' ha
    (t := a + t) ⟨by linarith [ht.1], by linarith⟩
  simpa using this

end Manifold

end Riemannian.HamiltonIvey
