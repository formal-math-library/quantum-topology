/-
Metrics of given area density in a conformal class.
-/
import Canon.Lemmas.StableMappingClass.Recon.Structures.Metric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normalised metrics

Each conformal class of metrics on a surface has exactly one member with the area density of a
given metric.  Normalising a family of metrics this way gives a family of metrics, and does not
see positive factors.  So families of normalised metrics are families of complex structures.

## Main definitions

* `StableMappingClass.Recon.formDet`: the determinant of a form in the standard frame.
* `StableMappingClass.Recon.normalise g₀ g`: the member of the class of `g` with the area of `g₀`.

## Main results

* `StableMappingClass.Recon.IsMetricFamilyOn.normalise`.
* `StableMappingClass.Recon.normalise_pullbackField_normalise`: normalising commutes with pullback.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- The standard frame of the plane. -/
def planeBasis : Module.Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The determinant of a form in the standard frame. -/
def formDet (b : Plane →L[ℝ] Plane →L[ℝ] ℝ) : ℝ :=
  b (planeBasis 0) (planeBasis 0) * b (planeBasis 1) (planeBasis 1) -
    b (planeBasis 0) (planeBasis 1) * b (planeBasis 1) (planeBasis 0)

/-- The determinant scales by the square of a factor. -/
theorem formDet_smul (c : ℝ) (b : Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    formDet (c • b) = c ^ 2 * formDet b := by
  simp [formDet]
  ring

/-- The determinant of a composite with a linear map. -/
theorem formDet_bilinearComp (b : Plane →L[ℝ] Plane →L[ℝ] ℝ) (D : Plane →L[ℝ] Plane) :
    formDet (b.bilinearComp D D) =
      (planeBasis.repr (D (planeBasis 0)) 0 * planeBasis.repr (D (planeBasis 1)) 1 -
        planeBasis.repr (D (planeBasis 0)) 1 * planeBasis.repr (D (planeBasis 1)) 0) ^ 2 *
          formDet b := by
  have h : ∀ i, D (planeBasis i) = planeBasis.repr (D (planeBasis i)) 0 • planeBasis 0 +
      planeBasis.repr (D (planeBasis i)) 1 • planeBasis 1 := fun i => by
    conv_lhs => rw [← planeBasis.sum_repr (D (planeBasis i))]
    rw [Fin.sum_univ_two]
  simp only [formDet, ContinuousLinearMap.bilinearComp_apply]
  rw [h 0, h 1]
  simp
  ring

/-- The determinant of a metric is positive. -/
theorem formDet_pos {b : Plane →L[ℝ] Plane →L[ℝ] ℝ} (hs : ∀ u v, b u v = b v u)
    (hp : ∀ u, u ≠ 0 → 0 < b u u) : 0 < formDet b := by
  set e := planeBasis
  have h0 : 0 < b (e 0) (e 0) := hp _ (e.ne_zero 0)
  set u := b (e 0) (e 1) • e 0 - b (e 0) (e 0) • e 1 with hu
  have hu0 : u ≠ 0 := fun h => by
    have := congrArg (fun v => e.repr v 1) h
    exact h0.ne' (by simpa [hu] using this)
  have key : b u u = b (e 0) (e 0) * formDet b := by
    simp [hu, formDet, hs (e 1) (e 0), e]
    ring
  exact (mul_pos_iff_of_pos_left h0).1 (key ▸ hp u hu0)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The member of the conformal class of `g` with the area density of `g₀`. -/
def normalise (g₀ g : MetricField X) : MetricField X :=
  fun x => √(formDet (g₀ x) / formDet (g x)) • g x

omit [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] in
/-- A normalised metric has the given area. -/
theorem formDet_normalise {g₀ g : MetricField X} {x : X} (h₀ : 0 < formDet (g₀ x))
    (h : 0 < formDet (g x)) : formDet (normalise g₀ g x) = formDet (g₀ x) := by
  rw [normalise, formDet_smul, Real.sq_sqrt (div_nonneg h₀.le h.le), div_mul_cancel₀ _ h.ne']

omit [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] in
/-- A metric of the given area is normalised. -/
theorem normalise_eq_self {g₀ g : MetricField X} (h₀ : ∀ x, 0 < formDet (g₀ x))
    (h : ∀ x, formDet (g x) = formDet (g₀ x)) : normalise g₀ g = g :=
  funext fun x => by rw [normalise, h, div_self (h₀ x).ne', Real.sqrt_one, one_smul]

omit [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] in
/-- Normalising does not see a positive factor. -/
theorem normalise_smul {g₀ g g' : MetricField X} {c : X → ℝ} (hc : ∀ x, 0 < c x)
    (h : ∀ x, g' x = c x • g x) : normalise g₀ g' = normalise g₀ g :=
  funext fun x => by
    have e : √(formDet (g₀ x) / formDet (g' x)) = (c x)⁻¹ * √(formDet (g₀ x) / formDet (g x)) := by
      rw [h, formDet_smul, div_mul_eq_div_div, div_right_comm,
        Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hc x).le]
      ring
    rw [normalise, normalise, e, h, smul_smul, mul_right_comm, inv_mul_cancel₀ (hc x).ne', one_mul]

set_option maxSynthPendingDepth 3 in
omit [IsManifold (𝓡 2) ∞ X] in
/-- The ratio of the areas is read in any chart. -/
theorem formDet_div_inChart {g₀ g : MetricField X} (x₀ : X) {z : Plane}
    (hD : Bijective (planeDeriv (extChartAt (𝓡 2) x₀).symm z)) :
    formDet (g₀ ((extChartAt (𝓡 2) x₀).symm z)) / formDet (g ((extChartAt (𝓡 2) x₀).symm z)) =
      formDet (metricInChart g₀ x₀ z) / formDet (metricInChart g x₀ z) := by
  simp only [metricInChart, pullbackField, formDet_bilinearComp]
  set D := planeDeriv (extChartAt (𝓡 2) x₀).symm z
  refine (mul_div_mul_left _ _ (pow_ne_zero 2 fun h => ?_)).symm
  set e := planeBasis
  -- a vanishing determinant would give a kernel
  set a := e.repr (D (e 0)) 0
  set c := e.repr (D (e 0)) 1
  set b := e.repr (D (e 1)) 0
  set d := e.repr (D (e 1)) 1
  have hker : ∀ x y : ℝ, x * a + y * b = 0 → x * c + y * d = 0 → x = 0 ∧ y = 0 :=
      fun x y h₁ h₂ => by
    have h0 : D (x • e 0 + y • e 1) = 0 := e.repr.injective (Finsupp.ext fun i => by
      fin_cases i <;> simpa [a, b, c, d] using by assumption)
    have h1 := e.repr.injective.eq_iff.2 (hD.1 (h0.trans (map_zero _).symm))
    exact ⟨by simpa using congrArg (fun f => f 0) h1, by simpa using congrArg (fun f => f 1) h1⟩
  obtain ⟨hd, hc⟩ := hker d (-c) (by linarith) (by ring)
  obtain ⟨hb, ha⟩ := hker b (-a) (by ring) (by linarith)
  exact absurd (hker 1 0 (by simp [show a = 0 by linarith]) (by simp [show c = 0 by linarith])).1
    one_ne_zero

set_option maxSynthPendingDepth 3 in
/-- **Normalising a family of metrics gives a family of metrics.** -/
theorem IsMetricFamilyOn.normalise {g₀ : MetricField X} {U : Set P} {g : P → MetricField X}
    (hg₀ : IsMetricFamilyOn U fun _ => g₀) (hg : IsMetricFamilyOn U g) :
    IsMetricFamilyOn U fun p => normalise g₀ (g p) := by
  have hd : ∀ {g : P → MetricField X}, IsMetricFamilyOn U g → ∀ p ∈ U, ∀ x, 0 < formDet (g p x) :=
    fun h p hp x => formDet_pos (h.symm p hp x) (h.pos p hp x)
  refine ⟨fun x₀ => ?_, fun p hp x u v => ?_, fun p hp x u hu => ?_⟩
  · set T := (extChartAt (𝓡 2) x₀).target
    have hdet : ∀ {g : P → MetricField X}, IsMetricFamilyOn U g → ContDiffOn ℝ ∞
        (fun w : P × Plane => formDet (metricInChart (g w.1) x₀ w.2)) (U ×ˢ T) := fun h => by
      have e : ∀ i k, ContDiffOn ℝ ∞
          (fun w : P × Plane => metricInChart (_) x₀ w.2 (planeBasis i) (planeBasis k)) (U ×ˢ T) :=
        fun i k => ((h.contDiffOn x₀).clm_apply contDiffOn_const).clm_apply contDiffOn_const
      exact ((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0))
    have hbij : ∀ w ∈ U ×ˢ T, Bijective (planeDeriv (extChartAt (𝓡 2) x₀).symm w.2) :=
      fun w hw => bijective_planeDeriv_symm x₀ hw.2
    have hpos : ∀ {g : P → MetricField X}, IsMetricFamilyOn U g → ∀ w ∈ U ×ˢ T,
        0 < formDet (metricInChart (g w.1) x₀ w.2) := fun h w hw =>
      formDet_pos (fun u v => h.symm _ hw.1 _ _ _) fun u hu => h.pos _ hw.1 _ _ fun h0 =>
        hu ((hbij w hw).1 (h0.trans (map_zero _).symm))
    refine ((((hdet hg₀).div (hdet hg) fun w hw => (hpos hg w hw).ne').sqrt fun w hw =>
      (div_pos (hpos hg₀ w hw) (hpos hg w hw)).ne').smul (hg.contDiffOn x₀)).congr fun w hw => ?_
    simp only [Pi.smul_apply', Pi.div_apply]
    rw [← formDet_div_inChart (g₀ := g₀) (g := g w.1) x₀ (hbij w hw)]
    ext a b
    simp [metricInChart, pullbackField, Recon.normalise]
  · simp [Recon.normalise, hg.symm p hp x u v]
  · simp only [Recon.normalise, smul_apply, smul_eq_mul]
    exact mul_pos (Real.sqrt_pos.2 (div_pos (hd hg₀ p hp x) (hd hg p hp x))) (hg.pos p hp x u hu)

omit [IsManifold (𝓡 2) ∞ X] in
/-- **Normalising commutes with pullback.** -/
theorem normalise_pullbackField_normalise {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    {g₀ : MetricField X} {g₀' g : MetricField Y} (f : X → Y)
    (h₀ : ∀ y, 0 < formDet (g₀' y)) (h : ∀ y, 0 < formDet (g y)) :
    normalise g₀ (pullbackField f (normalise g₀' g)) = normalise g₀ (pullbackField f g) :=
  normalise_smul (c := fun x => √(formDet (g₀' (f x)) / formDet (g (f x))))
    (fun x => Real.sqrt_pos.2 (div_pos (h₀ _) (h _))) fun x => by
      ext u v
      simp [pullbackField, Recon.normalise]

end StableMappingClass.Recon
