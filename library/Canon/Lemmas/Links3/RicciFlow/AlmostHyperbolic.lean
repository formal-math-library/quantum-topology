/-
Almost hyperbolic metrics in orthonormal bases.
-/
import Canon.Lemmas.Links3.Riemannian.TwoTensorNorm
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Published3.RicciFlow.ThickThin

/-!
# Almost hyperbolic metrics

* `Published3.RicciFlow.isAlmostHyperbolicOn_iff`: the norm of `2 t Ric + g` in an orthonormal basis
  of the tangent space.
* `Published3.RicciFlow.isAlmostHyperbolicOn_of_sectionalCurvatureIn`,
  `Published3.RicciFlow.IsAlmostHyperbolicOn.sectionalCurvatureIn`: in dimension three the sectional
  curvatures are close to `-1 / (4 t)`.
-/

open Bundle
open scoped ContDiff Manifold

namespace Published3.RicciFlow

open _root_.Riemannian (ricciTensor)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Published3.Riemannian (SectionalCurvatureIn exists_orthonormal tensorNormSq
  tensorNormSq_bilinear ricciComponents)

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {t ξ : ℝ} {s : Set M}

/-- The squared norm of `2 t Ric + g` in an orthonormal basis of the tangent space. -/
theorem tensorNormSq_ricci_add_metric (x : M) {b : Fin n → TangentSpace (𝓡 n) x}
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    tensorNormSq (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (fun I y => 2 * t * ricciComponents (chartMetric g.inner (chartAt _ x)) I y +
        chartMetric g.inner (chartAt _ x) y (EuclideanSpace.single (I 0) 1)
          (EuclideanSpace.single (I 1) 1)) (chartAt (EuclideanSpace ℝ (Fin n)) x x) =
      ∑ i, ∑ j, (2 * t * ricciTensor g x (b i) (b j) + if i = j then 1 else 0) ^ 2 := by
  have hm := _root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hb' (i j : Fin n) : chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) (b i) (b j) = if i = j then 1 else 0 := by
    rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
    exact hb i j
  rw [tensorNormSq_bilinear hb' ((2 * t) • _root_.Riemannian.Plane.ricciLM hm hy +
    (ContinuousLinearMap.coeLM ℝ).comp (chartMetric g.inner (chartAt _ x)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x)).toLinearMap) _ fun I => ?_]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
    rw [← hb' i j]
    exact congrArg (fun r => 2 * t * r + _) (_root_.Riemannian.Plane.ricciLM_apply hm hy _ _)
  · exact (congrArg (fun r => 2 * t * r + _) (_root_.Riemannian.Plane.ricciLM_apply hm hy _ _)).symm

/-- Almost hyperbolic metrics in terms of orthonormal bases of the tangent spaces. -/
theorem isAlmostHyperbolicOn_iff :
    IsAlmostHyperbolicOn g t s ξ ↔ ∀ x ∈ s, ∀ b : Fin n → TangentSpace (𝓡 n) x,
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
        √(∑ i, ∑ j, (2 * t * ricciTensor g x (b i) (b j) + if i = j then 1 else 0) ^ 2) < ξ := by
  refine forall₂_congr fun x _ => ⟨fun h b hb => ?_, fun h => ?_⟩
  · rwa [← tensorNormSq_ricci_add_metric x hb]
  · obtain ⟨b, hb⟩ := exists_orthonormal g x
    rw [tensorNormSq_ricci_add_metric x hb]
    exact h b hb

section Three

open _root_.Riemannian (IsMetricOn ricci sectionalCurvature)

variable {m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
  EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
  {y : EuclideanSpace ℝ (Fin 3)} {a c : ℝ}

/-- A pair of vectors of a basis is independent. -/
private theorem linearIndependent_pair (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {i j : Fin 3} (hij : i ≠ j) : LinearIndependent ℝ ![b i, b j] := by
  have := b.linearIndependent.comp ![i, j] fun a c h => by
    fin_cases a <;> fin_cases c <;> simp_all
  rwa [show b ∘ ![i, j] = ![b i, b j] by funext a; fin_cases a <;> rfl] at this

/-- In dimension three bounds for the sectional curvatures give bounds for the Ricci tensor. -/
theorem ricci_mem_of_sectionalCurvature_mem (hm : IsMetricOn m U) (hy : y ∈ U)
    (h : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature m y u v ∈ Set.Icc a c)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ricci m y v v ∈ Set.Icc (2 * a * m y v v) (2 * c * m y v v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [← _root_.Riemannian.Plane.ricciLM_apply hm hy]
    simp
  obtain ⟨b, rfl, hb⟩ := _root_.Riemannian.HamiltonIvey.exists_orthogonal_basis_last hm hy hv
  have h1 := _root_.Riemannian.HamiltonIvey.scal_eq_two_mul_sum hm hy b hb
  have h2 := (_root_.Riemannian.HamiltonIvey.defect_eq_ricci hm hy (b 2)).symm.trans
    (_root_.Riemannian.HamiltonIvey.defect_eq hm hy b hb)
  have h02 := h _ _ (linearIndependent_pair b (i := 0) (j := 2) (by decide))
  have h12 := h _ _ (linearIndependent_pair b (i := 1) (j := 2) (by decide))
  have hp := hm.pos y hy _ hv
  rw [mul_div_assoc] at h2
  exact ⟨(le_div_iff₀ hp).1 (by linarith [h02.1, h12.1]),
    (div_le_iff₀ hp).1 (by linarith [h02.2, h12.2])⟩

/-- A plane is spanned by the first two vectors of an orthonormal basis. -/
theorem exists_orthonormal_plane (hm : IsMetricOn m U) (hy : y ∈ U)
    {u v : EuclideanSpace ℝ (Fin 3)} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ i j, m y (b i) (b j) = if i = j then 1 else 0) ∧
        sectionalCurvature m y (b 0) (b 1) = sectionalCurvature m y u v := by
  obtain ⟨p, q, hp, hq, hpq, hsame⟩ := hm.exists_orthonormal_pair hy huv
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (m y p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.prod
        (m y q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap) (by simp [h3]))
  obtain ⟨hpr, hqr⟩ : m y p r = 0 ∧ m y q r = 0 := by simpa [Prod.ext_iff] using hr
  have hrr := hm.pos y hy r hr0
  set k := (√(m y r r))⁻¹
  have hk : k * (k * m y r r) = 1 := by
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hrr.le, inv_mul_cancel₀ hrr.ne']
  have hb (i j : Fin 3) : m y (![p, q, k • r] i) (![p, q, k • r] j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [hp, hq, hpq, hpr, hqr, hk, hm.symm y q p, hm.symm y r p, hm.symm y r q]
  have hli : LinearIndependent ℝ ![p, q, k • r] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x => m y x (![p, q, k • r] i)) hc
    simpa only [map_sum, map_smul, sum_apply, smul_apply, hb, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero, zero_apply] using h0
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [h3]), fun i j => ?_, ?_⟩
  · simpa using hb i j
  · simpa using hsame m U hm hy

/-- An entry of a matrix is at most the root of the sum of the squares. -/
private theorem abs_le_sqrt_sum (f : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    |f i j| ≤ √(∑ i, ∑ j, f i j ^ 2) := by
  refine Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j => f i j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_)
  exact Finset.single_le_sum (f := fun i => ∑ j, f i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {t ε ξ : ℝ} {s : Set M}

/-- A metric on a three-manifold with sectional curvatures `κ` close to `-1 / (4 t)` is almost
hyperbolic at the time `t`. -/
theorem isAlmostHyperbolicOn_of_sectionalCurvatureIn (ht : 0 < t)
    (h : SectionalCurvatureIn g s {κ | |4 * t * κ + 1| ≤ ε}) (hξ : 3 * ε < ξ) :
    IsAlmostHyperbolicOn g t s ξ := by
  intro x hx
  obtain ⟨b, hb⟩ := exists_orthonormal g x
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) := b
  have hbm (i j : Fin 3) : chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x)
      (chartAt (EuclideanSpace ℝ (Fin 3)) x x) (c i) (c j) = if i = j then 1 else 0 := by
    rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
    exact hb i j
  have hm := _root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x)
  set m := chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x)
  set y := chartAt (EuclideanSpace ℝ (Fin 3)) x x
  set R := _root_.Riemannian.Plane.ricciLM hm hy
  have hR (i j : Fin 3) : ricciTensor g x (b i) (b j) = R (c i) (c j) :=
    (_root_.Riemannian.Plane.ricciLM_apply hm hy _ _).symm
  have h1 (v : EuclideanSpace ℝ (Fin 3)) :
      2 * t * R v v ∈ Set.Icc ((-1 - ε) * m y v v) ((-1 + ε) * m y v v) := by
    have h2 := ricci_mem_of_sectionalCurvature_mem hm hy (a := (-1 - ε) / (4 * t))
      (c := (-1 + ε) / (4 * t)) (fun u v huv => ?_) v
    · rw [← _root_.Riemannian.Plane.ricciLM_apply hm hy] at h2
      have e (k : ℝ) : 2 * t * (2 * (k / (4 * t)) * m y v v) = k * m y v v := by
        field_simp
        ring
      rw [← e (-1 - ε), ← e (-1 + ε)]
      exact ⟨mul_le_mul_of_nonneg_left h2.1 (by positivity),
        mul_le_mul_of_nonneg_left h2.2 (by positivity)⟩
    · have h3 : |4 * t * _root_.Riemannian.sectionalCurvature m y u v + 1| ≤ ε := h x hx u v huv
      rw [abs_le] at h3
      constructor
      · rw [div_le_iff₀ (by positivity)]
        linarith [h3.1]
      · rw [le_div_iff₀ (by positivity)]
        linarith [h3.2]
  have h2 (i j : Fin 3) : |2 * t * ricciTensor g x (b i) (b j) + if i = j then 1 else 0| ≤ ε := by
    rw [hR, abs_le]
    rcases eq_or_ne i j with rfl | hij
    · have h3 := h1 (c i)
      rw [hbm, if_pos rfl] at h3
      rw [if_pos rfl]
      constructor <;> linarith [h3.1, h3.2]
    · have h3 := h1 (c i + c j)
      have h4 := h1 (c i - c j)
      have hs : R (c j) (c i) = R (c i) (c j) := by
        simp only [R, _root_.Riemannian.Plane.ricciLM_apply]
        exact hm.ricci_comm hy _ _
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, add_apply, sub_apply,
        hbm, if_true, hs, if_neg hij, if_neg hij.symm] at h3 h4
      rw [if_neg hij]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  rw [tensorNormSq_ricci_add_metric x hb]
  have h0 := (abs_nonneg _).trans (h2 0 0)
  refine lt_of_le_of_lt (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hξ
  calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ε ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum
        fun j _ => sq_le_sq' (abs_le.1 (h2 i j)).1 (abs_le.1 (h2 i j)).2
    _ = (3 * ε) ^ 2 := by
      simp
      ring

/-- A metric on a three-manifold that is almost hyperbolic at the time `t` has sectional curvatures
`κ` close to `-1 / (4 t)`. -/
theorem IsAlmostHyperbolicOn.sectionalCurvatureIn (h : IsAlmostHyperbolicOn g t s ξ) :
    SectionalCurvatureIn g s {κ | |4 * t * κ + 1| < 3 * ξ} := by
  intro x hx u v huv
  have hm := _root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x)
  obtain ⟨b, hb, hK⟩ := exists_orthonormal_plane hm hy huv
  have hb0 (i j : Fin 3) (hij : i ≠ j) := (hb i j).trans (if_neg hij)
  have hb' (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    refine Eq.trans ?_ (hb i j)
    rw [_root_.Riemannian.LocalModels.chartMetric_chartAt g.inner x]
    rfl
  have h1 (i : Fin 3) := abs_lt.1 ((abs_le_sqrt_sum _ i i).trans_lt
    (isAlmostHyperbolicOn_iff.1 h x hx _ hb'))
  have h2 := hm.ricci_div_add_ricci_div_eq hy b hb0
  have h3 := hm.scal_eq_sum hy b hb0
  simp only [ricciTensor, if_true] at h1
  simp only [hb, if_true, div_one, Fin.sum_univ_three] at h2 h3
  have h4 := congrArg (fun r => 4 * t * r) h2
  have h5 := congrArg (fun r => 2 * t * r) h3
  simp only [mul_add] at h4 h5
  rw [← hK, Set.mem_ofPred_eq, abs_lt]
  constructor <;> linarith [h1 0, h1 1, h1 2]

end Three

end Published3.RicciFlow
