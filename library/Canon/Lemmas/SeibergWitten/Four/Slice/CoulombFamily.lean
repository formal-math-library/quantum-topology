/-
The Coulomb gauge of a smooth family of Seiberg-Witten configurations.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.CoulombFamily
import Canon.Lemmas.Manifold.SpincFour.Operator.Forms
import Canon.Lemmas.SeibergWitten.Four.SmoothFamily.Gauge

/-!
# Coulomb gauge of a smooth family of configurations

Relative to a fixed connection a smooth family of configurations is moved into the slice `d*a = 0`
by gauge transformations that are jointly smooth in the parameter and the point, so that the
gauge images form a smooth family again.

## Main results

* `Manifold.SpincStructureFour.IsSmoothFamily.contDiffOn_formInChart_sub`: the one-forms of a
  smooth family relative to a connection.
* `Manifold.SpincStructureFour.IsSmoothFamily.exists_gaugeTransform_coulomb`: the projection to
  the slice.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P → Configuration S} {V : Set P}

/-- The one-forms of a smooth family relative to a fixed connection are jointly smooth in every
chart. -/
theorem IsSmoothFamily.contDiffOn_formInChart_sub (hc : IsSmoothFamily 𝓘(ℝ, P) c V)
    (A : DeterminantConnection S) {a : P → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hca : ∀ p, ∀ i, ∀ x ∈ S.baseSet i, (c p).connection.form i x = A.form i x + a p x) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun z : P × E4 => formInChartB (𝓡 4) x₀ (a z.1) z.2)
      (V ×ˢ (extChartAt (𝓡 4) x₀).target) := by
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  set i := S.indexAt ((extChartAt (𝓡 4) x₀).symm z)
  have hzD : z ∈ S.chartDomain i x₀ := ⟨hz, S.mem_baseSet_at _⟩
  have h : ContDiffOn ℝ ∞ (fun q : P × E4 =>
      formInChartB (𝓡 4) x₀ ((c q.1).connection.form i) q.2 -
        formInChartB (𝓡 4) x₀ (A.form i) q.2) (V ×ˢ S.chartDomain i x₀) :=
    (contMDiffOn_prod_self_iff.1 (hc.1 i x₀)).sub
      ((A.contDiffOn_form i x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)
  refine (((h.congr fun q hq => ?_) (p, z) ⟨hp, hzD⟩)).mono_of_mem_nhdsWithin ?_
  · refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [formInChart_apply, ContinuousAlternatingMap.sub_apply, hca q.1 i _ hq.2.2]
    exact (add_sub_cancel_left (A.form i _ _) _).symm
  · rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((S.isOpen_chartDomain i x₀).mem_nhds hzD))

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ P]

/-- **Projection of a smooth family to the Coulomb slice.**  For a fixed connection `A`, a smooth
family of configurations has a jointly smooth family of gauge transformations after which it is a
smooth family with connections `A + b` and `d*b = 0`. -/
theorem IsSmoothFamily.exists_gaugeTransform_coulomb (hc : IsSmoothFamily 𝓘(ℝ, P) c V)
    (hV : IsOpen V) (A : DeterminantConnection S) :
    ∃ (u : P → M → ℂ) (hu : ∀ p, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (u p)) (h1 : ∀ p x, ‖u p x‖ = 1)
      (b : P → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothFamily 𝓘(ℝ, P) (fun p => (c p).gaugeTransform (u p) (hu p) (h1 p)) V ∧
      ∀ p, IsSmoothForm (𝓡 4) (b p) ∧ codifferentialOne g o (b p) = 0 ∧ ∀ i, ∀ x ∈ S.baseSet i,
        ((c p).gaugeTransform (u p) (hu p) (h1 p)).connection.form i x = A.form i x + b p x := by
  choose a ha hca using fun p => A.exists_eq_addForm (c p).connection
  obtain ⟨f, hf, hF, hcoul⟩ := exists_coulomb_function_family g o hV ha
    (hc.contDiffOn_formInChart_sub A hca)
  have ht : ContDiff ℝ ∞ fun s : ℝ => CircleLattice.turn ((4 * Real.pi)⁻¹ * s) :=
    CircleLattice.contDiff_turn.comp (contDiff_const.mul contDiff_id)
  have hu : ∀ p, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞
      fun x => CircleLattice.turn ((4 * Real.pi)⁻¹ * f p x) := fun p => ht.comp_contMDiff (hf p)
  have hsm : ∀ p, IsSmoothForm (𝓡 4) fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) x) (Fin 0) (f p x) :=
    fun p => (isSmoothForm_constOfIsEmpty_iff _).2 (hf p)
  have hang : ∀ p, (4 * Real.pi) • angularForm (𝓡 4)
        (fun x => CircleLattice.turn ((4 * Real.pi)⁻¹ * f p x)) =
      extDeriv (𝓡 4) fun x =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) x) (Fin 0) (f p x) := by
    intro p
    funext x
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    have hd := ((hf p).mdifferentiableAt (by simp) (x := x))
    rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, extDeriv_constOfIsEmpty_apply _ x hd]
    have h2 := angularForm_exp_apply (𝓡 4)
      (g := fun y => (4 * Real.pi)⁻¹ * f p y) (hd.const_smul ((4 * Real.pi)⁻¹)) ![v]
    refine (congrArg ((4 * Real.pi) • ·) h2).trans ?_
    rw [show (fun y => (4 * Real.pi)⁻¹ * f p y) = (4 * Real.pi)⁻¹ • f p from rfl,
      const_smul_mfderiv hd]
    exact mul_inv_cancel_left₀ (show (4 * Real.pi : ℝ) ≠ 0 by positivity) _
  refine ⟨fun p x => CircleLattice.turn ((4 * Real.pi)⁻¹ * f p x), hu,
    fun p x => CircleLattice.norm_turn _,
    fun p => a p + extDeriv (𝓡 4) fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) x) (Fin 0) (f p x),
    hc.gaugeTransform hV hu _ (ht.contMDiff.comp_contMDiffOn hF), fun p => ⟨(ha p).add (hsm p).extDeriv,
      funext fun x => by rw [codifferentialOne, hcoul p]; rfl, fun i x hx => ?_⟩⟩
  rw [Configuration.gaugeTransform_form_apply, hca p i x hx, DeterminantConnection.addForm_form,
    ← Pi.smul_apply (4 * Real.pi) (angularForm (𝓡 4) _) x, hang p]
  exact add_assoc _ _ _

end Manifold.SpincStructureFour

end
