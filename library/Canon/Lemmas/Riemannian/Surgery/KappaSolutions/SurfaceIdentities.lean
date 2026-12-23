/-
Pointwise identities for the Ricci flow of surfaces with positive curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.Laplacian
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Harnack quantity of a surface flow

For a metric in two coordinates with scalar curvature `R > 0` and `L = log R`:

* `Riemannian.Coord.ric_eq_of_two`: the Ricci tensor is `(R / 2) g`.
* `Riemannian.Coord.harnackQuantity`: `Q = ΔL + R`.
* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_scal_of_two`: `∂R = ΔR + R²`.
* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_log_scal`: `∂L = Q + |dL|²`.
* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_harnackQuantity`:
  `∂Q = ΔQ + 2⟨dL, dQ⟩ + Q² + 2 |tracefree Hess L|²`.
* `Riemannian.Coord.pd_solitonIntegral`: if the Hessian of `L` is pure trace and `Q = a`, then
  `|dL|² + R - a L` has vanishing differential.
-/

open scoped ContDiff Topology
open Set Filter Finset

namespace Riemannian

namespace Coord

section Contraction

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The inner product of a multiple of the metric with a two-tensor is the multiple of its trace. -/
theorem tensorInner_eq_mul_trace (hg : IsMetricOn g U) (hy : y ∈ U)
    {S T : Fin n → Fin n → Space n → ℝ} {c : ℝ} (hS : ∀ i j, S i j y = c * gram g y i j) :
    tensorInner g S T y = c * ∑ k, ∑ l, ginv g k l y * T k l y := by
  have h : ∀ k l, ∑ i, ∑ j, ginv g i k y * ginv g j l y * gram g y i j = ginv g k l y := by
    intro k l
    rw [Finset.sum_comm]
    have e : ∀ j, ∑ i, ginv g i k y * ginv g j l y * gram g y i j =
        ginv g j l y * if j = k then 1 else 0 := fun j => by
      rw [← sum_gram_mul_ginv hg hy j k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [gram_symm hg y i j]; ring
    simp [e]
  simp only [tensorInner, hS]
  rw [Finset.sum_comm_cycle]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm_cycle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← h k l]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Contraction

variable {g : Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ} {U : Set (Space 2)} {y : Space 2}

/-- In two dimensions the Ricci tensor is half the scalar curvature times the metric. -/
theorem ric_eq_of_two (hg : IsMetricOn g U) (hy : y ∈ U) (i j : Fin 2) :
    ric g i j y = scal g y / 2 * gram g y i j :=
  ricci_eq_half_scal_mul hg hy (vec i) (vec j)

/-- Hamilton's Harnack quantity `Δ log R + R` of a surface. -/
noncomputable def harnackQuantity (g : Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ) (y : Space 2) : ℝ :=
  lap g (Real.log ∘ scal g) y + scal g y

/-- The logarithm of a positive scalar curvature is smooth. -/
theorem contDiffOn_log_scal (hg : IsMetricOn g U) (hpos : ∀ z ∈ U, 0 < scal g z) :
    ContDiffOn ℝ ∞ (Real.log ∘ scal g) U :=
  (contDiffOn_scal hg).log fun z hz => (hpos z hz).ne'

/-- The Harnack quantity is smooth. -/
theorem contDiffOn_harnackQuantity (hg : IsMetricOn g U) (hpos : ∀ z ∈ U, 0 < scal g z) :
    ContDiffOn ℝ ∞ (harnackQuantity g) U :=
  (contDiffOn_lap hg (contDiffOn_log_scal hg hpos)).add (contDiffOn_scal hg)

/-- The differential of `R` is `R` times that of `log R`. -/
theorem pd_scal_eq (hg : IsMetricOn g U) (hy : y ∈ U) (hpos : 0 < scal g y) (i : Fin 2) :
    pd i (scal g) y = scal g y * pd i (Real.log ∘ scal g) y := by
  rw [pd_comp_hasDerivAt (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_scal hg) hy)
    (Real.hasDerivAt_log hpos.ne'), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- The Laplacian of `R` is `R` times `Δ log R + |d log R|²`. -/
theorem lap_scal_eq (hg : IsMetricOn g U) (hy : y ∈ U) (hpos : 0 < scal g y) :
    lap g (scal g) y = scal g y * (lap g (Real.log ∘ scal g) y +
      gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) y) := by
  have hL : gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) y =
      (scal g y)⁻¹ ^ 2 * gradInner g (scal g) (scal g) y := by
    have hd := differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_scal hg) hy
    rw [gradInner_comp_left hd (Real.hasDerivAt_log hpos.ne'),
      gradInner_comp_right hd (Real.hasDerivAt_log hpos.ne')]
    ring
  have hΔ : lap g (Real.log ∘ scal g) y = (scal g y)⁻¹ * lap g (scal g) y +
      (-(scal g y ^ 2)⁻¹) * gradInner g (scal g) (scal g) y :=
    lap_comp (φ' := fun s => s⁻¹) hg.isOpen (contDiffOn_scal hg) hy
      ((eventually_gt_nhds hpos).mono fun s hs => Real.hasDerivAt_log hs.ne')
      (hasDerivAt_inv hpos.ne')
  rw [hΔ, hL]
  field_simp
  ring

/-- With a pure-trace Hessian of `L = log R` and constant Harnack quantity `a`, the soliton
integral `|dL|² + R - a L` has vanishing differential. -/
theorem pd_solitonIntegral (hg : IsMetricOn g U) (hy : y ∈ U) (hpos : ∀ z ∈ U, 0 < scal g z)
    (hE : lap g (Real.log ∘ scal g) y ^ 2 =
      2 * tensorInner g (hess g (Real.log ∘ scal g)) (hess g (Real.log ∘ scal g)) y)
    {a : ℝ} (hQ : harnackQuantity g y = a) (i : Fin 2) :
    pd i (fun z => gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) z + scal g z
      - a * Real.log (scal g z)) y = 0 := by
  set L := Real.log ∘ scal g with hLdef
  have hLs := contDiffOn_log_scal hg hpos
  have hd : ∀ {F : Space 2 → ℝ}, ContDiffOn ℝ ∞ F U → DifferentiableAt ℝ F y := fun hF =>
    differentiableAt_of_contDiffOn hg.isOpen hF hy
  have hG := hd (contDiffOn_gradInner hg hLs hLs)
  have hS := hd (contDiffOn_scal hg)
  have hH : ∀ p q, hess g L p q y = lap g L y / 2 * gram g y p q := fun p q => by
    simpa [lap] using eq_of_sq_trace_eq hg hy (hess g L) (by simpa [lap] using hE) p q
  have hgrad : pd i (gradInner g L L) y = lap g L y * pd i L y := by
    rw [pd_gradInner_self hg hLs hy i]
    have e : ∀ j k, ginv g j k y * (hess g L i j y * pd k L y) =
        lap g L y / 2 * (gram g y i j * ginv g j k y * pd k L y) := fun j k => by
      rw [hH]; ring
    have e' : ∑ j, ∑ k, gram g y i j * ginv g j k y * pd k L y = pd i L y := by
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, sum_gram_mul_ginv hg hy]
    have e'' : ∑ j, ∑ k, ginv g j k y * (hess g L i j y * pd k L y) =
        lap g L y / 2 * pd i L y := by
      rw [← e', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => e j k
    rw [e'']
    ring
  have h1 : pd i (fun z => gradInner g L L z + scal g z - a * L z) y =
      pd i (gradInner g L L) y + pd i (scal g) y - a * pd i L y := by
    rw [pd_sub (f := fun z => gradInner g L L z + scal g z) (h := fun z => a * L z) (hG.add hS)
      ((hd hLs).const_mul a), pd_add (f := gradInner g L L) (h := scal g) hG hS,
      pd_const_mul (hd hLs) a]
  refine h1.trans ?_
  rw [hgrad, pd_scal_eq hg hy (hpos y hy), ← hQ, harnackQuantity]
  ring

namespace IsFlowOn

variable {G : ℝ → Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ} {I : Set ℝ} {t : ℝ}

/-- On a surface `∂R = ΔR + R²`. -/
theorem hasDerivWithinAt_scal_of_two (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => scal (G s) y) (lap (G t) (scal (G t)) y + scal (G t) y ^ 2) I t := by
  refine (hG.hasDerivWithinAt_scal hI hI' ht hy).congr_deriv ?_
  rw [tensorInner_ric_self_eq (hG.isMetricOn t) hy]
  ring

variable (hG : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial)
  (hpos : ∀ s ∈ I, ∀ z ∈ U, 0 < scal (G s) z)
include hG hI hI' hpos

/-- On a positively curved surface `∂ log R = Q + |d log R|²`. -/
theorem hasDerivWithinAt_log_scal (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => Real.log (scal (G s) y)) (harnackQuantity (G t) y +
      gradInner (G t) (Real.log ∘ scal (G t)) (Real.log ∘ scal (G t)) y) I t := by
  refine ((hG.hasDerivWithinAt_scal_of_two hI hI' ht hy).log (hpos t ht y hy).ne').congr_deriv ?_
  rw [lap_scal_eq (hG.isMetricOn t) hy (hpos t ht y hy), harnackQuantity]
  field_simp [(hpos t ht y hy).ne']
  ring

/-- **Evolution of the Harnack quantity of a surface**: `∂Q = ΔQ + 2⟨dL, dQ⟩ + Q²` plus twice
the squared norm of the trace-free Hessian of `L = log R`. -/
theorem hasDerivWithinAt_harnackQuantity (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => harnackQuantity (G s) y)
      (lap (G t) (harnackQuantity (G t)) y
        + 2 * gradInner (G t) (Real.log ∘ scal (G t)) (harnackQuantity (G t)) y
        + harnackQuantity (G t) y ^ 2
        + (2 * tensorInner (G t) (hess (G t) (Real.log ∘ scal (G t)))
            (hess (G t) (Real.log ∘ scal (G t))) y
          - lap (G t) (Real.log ∘ scal (G t)) y ^ 2)) I t := by
  set g := G t
  have hg : IsMetricOn g U := hG.isMetricOn t
  have hp := hpos t ht
  set L := Real.log ∘ scal g with hL
  have hLs : ContDiffOn ℝ ∞ L U := contDiffOn_log_scal hg hp
  have hd : ∀ {F : Space 2 → ℝ}, ContDiffOn ℝ ∞ F U → DifferentiableAt ℝ F y := fun hF =>
    differentiableAt_of_contDiffOn hg.isOpen hF hy
  have hjoint : ContDiffOn ℝ ∞ (fun p : ℝ × Space 2 => Real.log (scal (G p.1) p.2)) (I ×ˢ U) :=
    (hG.isMetricFamilyOn hI hI').contDiffOn_scal.log fun p hp' => (hpos _ hp'.1 _ hp'.2).ne'
  have hQs := contDiffOn_harnackQuantity hg hp
  have hP := contDiffOn_gradInner hg hLs hLs
  have hlap := hG.hasDerivWithinAt_lap hI hI' (f := fun s => Real.log ∘ scal (G s))
    (f' := harnackQuantity g + gradInner g L L) hjoint ht hy
    fun z hz => hG.hasDerivWithinAt_log_scal hI hI' hpos ht hz
  refine (hlap.fun_add (hG.hasDerivWithinAt_scal_of_two hI hI' ht hy)).congr_deriv ?_
  rw [lap_add hg.isOpen hQs hP hy, bochner hg hLs hy, lap_scal_eq hg hy (hp y hy)]
  have hRic : ∀ T : Fin 2 → Fin 2 → Space 2 → ℝ,
      tensorInner g (ric g) T y = scal g y / 2 * ∑ k, ∑ l, ginv g k l y * T k l y := fun T =>
    tensorInner_eq_mul_trace hg hy (ric_eq_of_two hg hy)
  rw [hRic, hRic]
  change lap g (harnackQuantity g) y
      + (2 * tensorInner g (hess g L) (hess g L) y + 2 * gradInner g L (lap g L) y
        + 2 * (scal g y / 2 * gradInner g L L y))
      + 2 * (scal g y / 2 * lap g L y)
      + (scal g y * (lap g L y + gradInner g L L y) + scal g y ^ 2) = _
  have hgQ : gradInner g L (harnackQuantity g) y =
      gradInner g L (lap g L) y + scal g y * gradInner g L L y := by
    rw [show harnackQuantity g = lap g L + scal g from rfl,
      gradInner_add_right (hd (contDiffOn_lap hg hLs)) (hd (contDiffOn_scal hg))]
    congr 1
    simp only [gradInner, Finset.mul_sum, pd_scal_eq hg hy (hp y hy), ← hL]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hgQ, harnackQuantity, ← hL]
  ring

end IsFlowOn

end Coord

end Riemannian
