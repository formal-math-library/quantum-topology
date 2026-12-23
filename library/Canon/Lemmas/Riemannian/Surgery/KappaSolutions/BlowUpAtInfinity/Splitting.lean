/-
A line at the last time gives a parallel potential at all times.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.ProductBoxes
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SmoothSplitting
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.KernelConstant

/-!
# Lines split kappa solutions

In dimension three a line at the last time gives a parallel unit gradient there, which spans the
null line of the Ricci tensor.  The null line does not depend on time, so the same function is a
potential at all times.

* `Riemannian.IsMetricOn.hess_eq_zero_of_parallel`: a function whose gradient is parallel has
  vanishing Hessian.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_isParallelPotential`: the potential.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

/-- A function with parallel gradient has vanishing Hessian. -/
theorem IsMetricOn.hess_eq_zero_of_parallel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    {f : E → ℝ} {X : E → E} (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) {z : E} (hz : z ∈ U)
    (hX : DifferentiableAt ℝ X z) (hdual : ∀ x ∈ U, ∀ v, g x (X x) v = fderiv ℝ f x v)
    (hpar : ∀ u, fderiv ℝ X z u + christoffel g z u (X z) = 0) (u v : E) :
    fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (christoffel g z u v) := by
  have hd := (((hg.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt).clm_apply hX.hasFDerivAt
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (((hf.contDiffAt (hg.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) (hf2.unique
    (hd.congr_of_eventuallyEq (eventually_of_mem (hg.isOpen.mem_nhds hz)
      fun w hw => ContinuousLinearMap.ext fun v => (hdual w hw v).symm)))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_eq_christoffel hg.symm (hg.isInvertible hz)] at h1
  rw [h1, ← hdual z hz, show fderiv ℝ X z u = -christoffel g z u (X z) from
    eq_neg_of_add_eq_zero_left (hpar u), map_neg, neg_apply]
  ring

namespace KappaSolutions

open Coord (Space)

variable {M : Type*} [MetricSpace M] [ConnectedSpace M] [ProperSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

omit [ProperSpace M] in
/-- The scalar curvature of a kappa solution is positive everywhere. -/
theorem IsKappaSolution.scal_pos_everywhere (h : IsKappaSolution κ g) {t : ℝ} (ht : t ≤ 0)
    (x : M) : 0 < Global.scal (g t) x := by
  obtain ⟨y, hy⟩ := h.scal_pos (t - 1) (by linarith)
  exact h.flow.scal_pos_of_scal_pos (fun s hs => (h.nonneg s hs).scal_nonneg)
    (show t - 1 ∈ Iic (0 : ℝ) by simp only [mem_Iic]; linarith) hy ht (by linarith) x

/-- **A line at the time zero splits the solution at all times.** -/
theorem IsKappaSolution.exists_isParallelPotential (h : IsKappaSolution κ g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {γ : ℝ → M} (hγ : Isometry γ) : ∃ φ : M → ℝ, IsParallelPotential g φ := by
  have hK : ∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, ∀ u v : Space 3,
      LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature (chartMetric (g 0).inner e) y u v :=
    fun e he y hy => (h.nonneg 0 le_rfl).sectionalCurvature_nonneg he hy
  obtain ⟨b, -, -, -, -, -, -, hb, hpar⟩ := exists_parallel_function_of_line (g 0) hd hK hγ (γ 0)
  -- the gradient in a chart, with its properties at the time zero
  have hgrad : ∀ e ∈ atlas (Space 3) M, ∃ X : Space 3 → Space 3,
      ContDiffOn ℝ ∞ (b ∘ e.symm) e.target ∧ ContDiffOn ℝ ∞ X e.target ∧ ∀ z ∈ e.target,
        (∀ v, chartMetric (g 0).inner e z (X z) v = fderiv ℝ (b ∘ e.symm) z v) ∧
        chartMetric (g 0).inner e z (X z) (X z) = 1 ∧
        ∀ v, ricci (chartMetric (g 0).inner e) z v (X z) = 0 := by
    intro e he
    have hG := isMetricOn_chartMetric (g 0) he
    have hf : ContDiffOn ℝ ∞ (b ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.1 (hb.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))
    refine ⟨fun z => ContinuousLinearMap.inverse (chartMetric (g 0).inner e z)
      (fderiv ℝ (b ∘ e.symm) z), hf, fun z hz => ?_, fun z hz => ?_⟩
    · exact ((((hG.isInvertible hz).contDiffAt_map_inverse.comp z (hG.contDiffAt hz)).clm_apply
        ((hf.contDiffAt (e.open_target.mem_nhds hz)).fderiv_right (by simp)))).contDiffWithinAt
    set X := ContinuousLinearMap.inverse (chartMetric (g 0).inner e z) (fderiv ℝ (b ∘ e.symm) z)
    have hX : ∀ v, chartMetric (g 0).inner e z X v = fderiv ℝ (b ∘ e.symm) z v := fun v => by
      rw [(hG.isInvertible hz).self_apply_inverse]
    obtain ⟨-, T, hT, hTv, -⟩ := hpar e he z hz
    have hTX : T = X := by
      have h0 : ∀ v, chartMetric (g 0).inner e z (T - X) v = 0 := fun v => by
        rw [map_sub, sub_apply, hTv, hX, sub_self]
      exact sub_eq_zero.1 (by_contra fun hne => (hG.pos z hz _ hne).ne' (h0 _))
    refine ⟨hX, ?_, fun v =>
      (hG.ricci_gradient_eq_zero hz hf (fun y hy => (hpar e he y hy).1) hX v).2⟩
    rwa [hTX] at hT
  -- a null vector at the time zero
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  set e₀ := chartAt (Space 3) x₀
  have he₀ : e₀ ∈ atlas (Space 3) M := chart_mem_atlas _ x₀
  have hx₀ : x₀ ∈ e₀.source := mem_chart_source _ x₀
  obtain ⟨X₀, -, -, hX₀⟩ := hgrad e₀ he₀
  obtain ⟨-, h11, hnull⟩ := hX₀ (e₀ x₀) (e₀.map_source hx₀)
  obtain ⟨w, hw⟩ := ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he₀).mfderiv_bijective hx₀).surjective
    (X₀ (e₀ x₀))
  have hwnull : ricciTensor (g 0) x₀ w w = 0 := by
    rw [ricciTensor_eq_ricci (g := g 0) he₀ hx₀, hw]
    exact hnull _
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero] at hw
    refine zero_ne_one (α := ℝ) (Eq.trans ?_ h11)
    rw [show X₀ (e₀ x₀) = (0 : Space 3) from hw.symm, map_zero]
  refine ⟨b, hb, ?_, ?_⟩ <;> intro t ht e he
  all_goals
    obtain ⟨X, hf, hX, hX0⟩ := hgrad e he
    have hG := isMetricOn_chartMetric (g t) he
    have hG0 := isMetricOn_chartMetric (g 0) he
    have hsum : ∀ (G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (z : Space 3) (p : Fin 3),
        ∑ j, Coord.gram G z p j * X z j = G z (Coord.vec p) (X z) := fun G z p => by
      conv_rhs => rw [← Coord.sum_smul_vec (X z)]
      simp [map_sum, map_smul, Coord.gram, mul_comm]
    have hfield : ∀ z ∈ e.target,
        (∀ v, chartMetric (g t).inner e z (X z) v = fderiv ℝ (b ∘ e.symm) z v) ∧
          chartMetric (g t).inner e z (X z) (X z) = 1 ∧
          ∀ u, fderiv ℝ X z u + christoffel (chartMetric (g t).inner e) z u (X z) = 0 := by
      intro z hz
      have hξ : ∀ j, ContDiffOn ℝ ∞ (fun z => X z j) e.target := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hX
      have hquad : ∀ (G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (z : Space 3),
          ∑ j, ∑ k, Coord.gram G z j k * (X z j * X z k) = G z (X z) (X z) := fun G z => by
        rw [Coord.apply_eq_sum_gram]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      obtain ⟨h1, -, h2, h3⟩ := h.flow.parallel_null_field_of_le
        (fun s hs => (h.nonneg s hs).ricciTensor_nonneg) self_mem_Iic hw0 hwnull
        (fun s hs _ x => h.scal_pos_everywhere hs x) (s := -1) (Iic_mem_nhds (by norm_num))
        (by norm_num) he e.open_target subset_rfl hξ self_mem_Iic le_rfl
        (fun y hy => (hquad _ y).trans (hX0 y hy).2.1)
        (fun y hy p => by
          have := (hX0 y hy).2.2 (Coord.vec p)
          rw [Coord.ricci_eq_sum_ric hG0 hy] at this
          simpa [Coord.vec, Pi.single_apply, mul_comm] using this)
        (t := t) ht ht hz
      refine ⟨fun v => ?_, (hquad _ z).symm.trans h1, fun u => ?_⟩
      · rw [hG.symm z, ← (hX0 z hz).1, hG0.symm z, ← Coord.sum_smul_vec v]
        simp only [map_sum, map_smul, sum_apply, smul_apply, ← hsum, h2]
      · have := Coord.parallel_of_components (fun j => ((hξ j).contDiffAt
          (e.open_target.mem_nhds hz)).differentiableAt (by simp)) h3 u
        rwa [Coord.sum_smul_vec, show (fun x => ∑ j, X x j • Coord.vec j) = X from
          funext fun x => Coord.sum_smul_vec (X x)] at this
  · exact fun y hy => ⟨X y, (hfield y hy).2.1, (hfield y hy).1⟩
  · exact fun y hy u v => hG.hess_eq_zero_of_parallel hf hy
      ((hX.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
      (fun x hx => (hfield x hx).1) (hfield y hy).2.2 u v

end KappaSolutions

end Riemannian
