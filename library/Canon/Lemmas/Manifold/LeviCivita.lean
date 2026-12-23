/-
The Levi-Civita derivative is metric and has no torsion.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Manifold.LeviCivita
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Riemannian.Pinched
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Properties of the Levi-Civita derivative

* `Manifold.mfderiv_inner_eq_leviCivita`: `d g(Y, Z) v = g(∇_v Y, Z) + g(Y, ∇_v Z)`.
* `Manifold.leviCivita_sub_leviCivita`: `∇_Y Z - ∇_Z Y = [Y, Z]`.
-/

open Bundle Module Set Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

namespace leviCivita

/-- The change of coordinates at a point of a chart is the derivative of the inverse chart. -/
theorem mfderiv_chartAt_symm {p : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).target) :
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p).symm z) =
      tangentCoordChange (𝓡 n) p ((extChartAt (𝓡 n) p).symm z)
        ((extChartAt (𝓡 n) p).symm z) := by
  refine (Riemannian.LocalModels.mfderiv_symm_eq_fderiv (chart_mem_atlas _ p) hz).trans ?_
  rw [tangentCoordChange_def]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Set.range_id,
    fderivWithin_univ]
  simp [(chartAt (EuclideanSpace ℝ (Fin n)) p).right_inv hz]
  rfl

/-- The metric in the chart is the coordinate expression of `g` in that chart. -/
theorem chartMetric_eq {p : M} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).target) :
    leviCivita.chartMetric g p z =
      Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
        (chartAt (EuclideanSpace ℝ (Fin n)) p) z := by
  ext a b
  simp only [leviCivita.chartMetric, ← mfderiv_chartAt_symm hz]
  rfl

/-- The metric in the chart is symmetric. -/
theorem chartMetric_symm (p : M) (z a b : EuclideanSpace ℝ (Fin n)) :
    chartMetric g p z a b = chartMetric g p z b a :=
  g.symm _ _ _

/-- The metric in the chart is differentiable at the point. -/
theorem differentiableAt_chartMetric (x : M) :
    DifferentiableAt ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have h : DifferentiableAt ℝ (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e)
      (e x) :=
    ((Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)).contDiffAt hy).differentiableAt
      (by simp)
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
  exact h.congr_of_eventuallyEq <| eventually_of_mem (e.open_target.mem_nhds hy) fun z hz =>
    chartMetric_eq g hz

/-- The metric in the chart is invertible at the point. -/
theorem isInvertible_chartMetric (x : M) :
    (chartMetric g x (extChartAt (𝓡 n) x x)).IsInvertible := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
  rw [chartMetric_eq g hy]
  exact (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)).isInvertible hy

/-- At the point itself the metric in the chart is the metric. -/
theorem chartMetric_self (x : M) (a b : TangentSpace (𝓡 n) x) :
    chartMetric g x (extChartAt (𝓡 n) x x) a b = g.inner x a b := by
  have key : ∀ q : M, q = x → g.inner q (tangentCoordChange (𝓡 n) x q q a)
      (tangentCoordChange (𝓡 n) x q q b) = g.inner x a b := by
    rintro q rfl
    exact congrArg₂ (fun u w : EuclideanSpace ℝ (Fin n) => g.inner q u w)
      (tangentCoordChange_self (mem_extChartAt_source q))
      (tangentCoordChange_self (mem_extChartAt_source q))
  exact key _ (extChartAt_to_inv x)

/-- At the point itself the field in the chart is the field. -/
theorem chartField_self (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
    chartField Y x (extChartAt (𝓡 n) x x) = Y x := by
  have key : ∀ q : M, q = x →
      tangentCoordChange (𝓡 n) q x q (Y q) = (Y x : EuclideanSpace ℝ (Fin n)) := by
    rintro _ rfl
    exact tangentCoordChange_self (mem_extChartAt_source _)
  exact key _ (extChartAt_to_inv x)

/-- A differentiable field is differentiable in the chart. -/
theorem differentiableAt_chartField {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x) :
    DifferentiableAt ℝ (chartField Y x) (extChartAt (𝓡 n) x x) := by
  have h := ((mdifferentiableAt_section (IB := 𝓡 n) Y).1 hY)
  rw [mdifferentiableAt_iff] at h
  have h2 := h.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, show range (𝓡 n) = univ from by simp, differentiableWithinAt_univ] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  rfl

/-- Near the point, the inner product of two fields is computed in the chart. -/
theorem inner_eventuallyEq (Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
    (fun z => g.inner ((extChartAt (𝓡 n) x).symm z) (Y ((extChartAt (𝓡 n) x).symm z))
        (Z ((extChartAt (𝓡 n) x).symm z))) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)]
      fun z => chartMetric g x z (chartField Y x z) (chartField Z x z) := by
  refine eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz => ?_
  have hs := (extChartAt (𝓡 n) x).map_target hz
  set q := (extChartAt (𝓡 n) x).symm z
  have hc : ∀ v, tangentCoordChange (𝓡 n) x q q (tangentCoordChange (𝓡 n) q x q v) = v := fun v =>
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hs⟩, mem_extChartAt_source q⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source q))
  exact (congrArg₂ (fun u w => g.inner q u w) (hc (Y q)) (hc (Z q))).symm

/-- The Lie bracket is computed in the chart at the point. -/
theorem mlieBracket_eq (Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
    (show EuclideanSpace ℝ (Fin n) from VectorField.mlieBracket (𝓡 n) Y Z x) =
      fderiv ℝ (chartField Z x) (extChartAt (𝓡 n) x x) (Y x) -
        fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x) (Z x) := by
  have hpull : ∀ V : (x : M) → TangentSpace (𝓡 n) x,
      (fun z => (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        (extChartAt (𝓡 n) x).symm V (range (𝓡 n)) z : EuclideanSpace ℝ (Fin n)))
      =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] chartField V x := by
    intro V
    refine eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz => ?_
    have hz' : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target := by simpa using hz
    have hs := (extChartAt (𝓡 n) x).map_target hz
    set q := (extChartAt (𝓡 n) x).symm z with hq
    simp only [VectorField.mpullbackWithin_apply, chartField, ← hq]
    rw [show range (𝓡 n) = univ from by simp, mfderivWithin_univ]
    have e : (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) x).symm z) =
        tangentCoordChange (𝓡 n) x q q := by
      rw [← mfderiv_chartAt_symm hz']
      simp
      rfl
    have hinv : (tangentCoordChange (𝓡 n) x q q).inverse = tangentCoordChange (𝓡 n) q x q :=
      ContinuousLinearMap.inverse_eq
        (ContinuousLinearMap.ext fun v =>
          (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hs⟩, mem_extChartAt_source q⟩).trans
            (tangentCoordChange_self (mem_extChartAt_source q)))
        (ContinuousLinearMap.ext fun v =>
          (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source q⟩, hs⟩).trans
            (tangentCoordChange_self hs))
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      L.inverse (V q)) e).trans (by rw [hinv])
  have hid : ∀ a : EuclideanSpace ℝ (Fin n),
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x) x).inverse a = a := by
    intro a
    rw [mfderiv_extChartAt_self]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a)
      ContinuousLinearMap.inverse_id
  rw [show range (𝓡 n) = univ from by simp] at hpull
  have key : ∀ fY fZ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      fY =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] chartField Y x →
      fZ =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] chartField Z x →
      VectorField.lieBracketWithin ℝ fY fZ univ (extChartAt (𝓡 n) x x) =
        fderiv ℝ (chartField Z x) (extChartAt (𝓡 n) x x) (Y x) -
          fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x) (Z x) := fun fY fZ h₁ h₂ => by
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
    simp only [h₁.fderiv_eq, h₂.fderiv_eq, h₁.self_of_nhds, h₂.self_of_nhds, chartField_self]
  rw [VectorField.mlieBracket, VectorField.mlieBracketWithin_apply]
  simp only [preimage_univ, univ_inter, show range (𝓡 n) = univ from by simp]
  exact (hid _).trans (key _ _ (hpull Y) (hpull Z))

end leviCivita

/-- The Levi-Civita derivative is compatible with the metric. -/
theorem mfderiv_inner_eq_leviCivita {Y Z : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x)
    (v : TangentSpace (𝓡 n) x) :
    (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x v) =
      g.inner x (leviCivita g Y x v) (Z x) + g.inner x (Y x) (leviCivita g Z x v) := by
  set z₀ := extChartAt (𝓡 n) x x
  have hG := leviCivita.differentiableAt_chartMetric g x
  have hy := leviCivita.differentiableAt_chartField hY
  have hz := leviCivita.differentiableAt_chartField hZ
  set G := leviCivita.chartMetric g x
  set a := leviCivita.chartField Y x
  set b := leviCivita.chartField Z x
  set u : EuclideanSpace ℝ (Fin n) := v
  have hd : (fderiv ℝ (fun z => G z (a z) (b z)) z₀) u =
      fderiv ℝ G z₀ u (a z₀) (b z₀) + G z₀ (fderiv ℝ a z₀ u) (b z₀) +
        G z₀ (a z₀) (fderiv ℝ b z₀ u) := by
    rw [fderiv_clm_apply (hG.clm_apply hy) hz, fderiv_clm_apply hG hy]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  have hc := Riemannian.fderiv_eq_christoffel
    (leviCivita.chartMetric_symm g x) (leviCivita.isInvertible_chartMetric g x) u (a z₀) (b z₀)
  have e : (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x v) =
      fderiv ℝ (fun z => G z (a z) (b z)) z₀ u := by
    rw [hf.mfderiv, show fderiv ℝ (fun z => G z (a z) (b z)) z₀ = fderiv ℝ _ z₀ from
      (leviCivita.inner_eventuallyEq g Y Z x).fderiv_eq.symm]
    simp [writtenInExtChartAt, Function.comp_def]
    rfl
  have hl : ∀ W : (x : M) → TangentSpace (𝓡 n) x,
      (leviCivita g W x v : EuclideanSpace ℝ (Fin n)) =
        fderiv ℝ (leviCivita.chartField W x) z₀ u +
          Riemannian.christoffel G z₀ u (leviCivita.chartField W x z₀) := fun W => by
    rw [leviCivita.chartField_self]
    rfl
  rw [e, hd, hc, ← leviCivita.chartMetric_self g x (leviCivita g Y x v) (Z x),
    ← leviCivita.chartMetric_self g x (Y x) (leviCivita g Z x v)]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (congrArg₂ (fun p q => G z₀ p q) (hl Y).symm (leviCivita.chartField_self Z x))
    (congrArg₂ (fun p q => G z₀ p q) (leviCivita.chartField_self Y x) (hl Z).symm))
  simp only [map_add, add_apply]
  ring

/-- The Levi-Civita derivative has no torsion. -/
theorem leviCivita_sub_leviCivita (Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
    leviCivita g Z x (Y x) - leviCivita g Y x (Z x) = VectorField.mlieBracket (𝓡 n) Y Z x := by
  refine Eq.trans ?_ (leviCivita.mlieBracket_eq Y Z x).symm
  simp only [leviCivita, Riemannian.christoffel_comm
    (leviCivita.chartMetric_symm g x) _ (Z x) (Y x)]
  abel

end Manifold
