/-
The part of the angular form near the origin of the rays.
-/
import Canon.Lemmas.Manifold.AngularForm.Forms
import Canon.Lemmas.StatementNotions.SeamAgreement.FullRay

/-!
# The inner part of the angular form

The angular form is the integral of the Thom form along the rays from the time one on.  The integral
over the times from zero to one is smooth everywhere.

## Main definitions

* `StatementNotions.innerForm`: the integral over the times from zero to one.

## Main results

* `StatementNotions.isSmoothForm_innerForm`: smoothness.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

open AngularForm

/-- The integrals over the times from zero to one of two forms that differ by a change of
coordinates in the base. -/
theorem integral_radialKernel_precomp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {a b : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    {c c' : ℝ} {T : E →L[ℝ] E} {u : V}
    (h : ∀ v, c • a v = (c' • b v).compContinuousLinearMap (T.prodMap (.id ℝ V)))
    (hb : Continuous (radialKernel b u)) :
    (c' • ∫ ρ in (0 : ℝ)..1, radialKernel b u ρ).compContinuousLinearMap (T.prodMap (.id ℝ V)) =
      c • ∫ ρ in (0 : ℝ)..1, radialKernel a u ρ := by
  have hker : ∀ ρ, c • radialKernel a u ρ =
      ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin n)
        (T.prodMap (.id ℝ V)) (c' • radialKernel b u ρ) := fun ρ => by
    ext ξ
    refine (DFunLike.congr_fun (h (ρ • u)) _).trans (congrArg (c' • b (ρ • u)) (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [scaleSnd_apply]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  simp only [hker]
  exact (ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin n)
      (T.prodMap (.id ℝ V))) ((hb.const_smul c').intervalIntegrable (μ := volume) 0 1)).symm

/-- The integral over the times from zero to one varies smoothly on convex sets. -/
theorem contDiffOn_integral_radialKernel {n N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ}
    (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) {J : EuclideanSpace ℝ (Fin (n + 1)) → Jet (n + 1) N}
    (hJ : ContDiffOn ℝ ∞ J S) (hi : ∀ z ∈ S, (J z).1 ∈ immersive) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) =>
      ∫ ρ in (0 : ℝ)..1, radialKernel (n := n) (thomValue (d := n + 1) g (J q.1)) q.2 ρ)
      (S ×ˢ univ) := by
  set f : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) × ℝ →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ :=
    fun c => radialKernel (thomValue g (J c.1.1)) c.1.2 c.2
  have h : ContDiffOn ℝ ∞ (fun c : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) × ℝ
      => (c.2, (J c.1.1, c.1.2))) ((S ×ˢ univ) ×ˢ Icc 0 1) :=
    contDiff_snd.contDiffOn.prodMk ((hJ.comp (contDiff_fst.comp contDiff_fst).contDiffOn
      fun c hc => hc.1.1).prodMk (contDiff_snd.comp contDiff_fst).contDiffOn)
  have h1 := contDiffOn_radialKernel_thomValue (n := n) hg hε
  have hf : ContDiffOn ℝ ∞ f ((S ×ˢ univ) ×ˢ Icc 0 1) :=
    (h1.comp h fun c hc => ⟨mem_univ _, hi _ hc.1.1⟩).congr fun _ _ => rfl
  exact ConvexPrimitive.contDiffOn_parametric_integral (hS.prod convex_univ)
    (hu.prod uniqueDiffOn_univ) hf

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
  (D : AngularForm.Data I M N)

/-- The integral of the Thom form along the rays, over the times from zero to one. -/
def innerForm (q : M × EuclideanSpace ℝ (Fin N)) : TangentSpace
    (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) q [⋀^Fin n]→L[ℝ] ℝ :=
  show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ from
    D.chartSign q.1 • ∫ ρ in (0 : ℝ)..1, radialKernel (thomValue D.g (D.jet q.1)) q.2 ρ

/-- The inner part in a chart. -/
theorem formInChart_innerForm (x₀ : M) (u₀ : EuclideanSpace ℝ (Fin N))
    {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)}
    (hq : q.1 ∈ (extChartAt I x₀).target) :
    Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀) (innerForm D) q =
      D.signIn x₀ q.1 • ∫ ρ in (0 : ℝ)..1, radialKernel (thomValue D.g (D.jetIn x₀ q.1)) q.2 ρ := by
  set y := (extChartAt I x₀).symm q.1
  have h : ∀ v, D.signIn x₀ q.1 • thomValue D.g (D.jetIn x₀ q.1) v =
      (D.chartSign y • thomValue D.g (D.jet y) v).compContinuousLinearMap
        ((toCentre I x₀ y).prodMap (.id ℝ (EuclideanSpace ℝ (Fin N)))) :=
    fun v => D.thomValue_jetIn hq v
  refine Eq.trans ?_ (integral_radialKernel_precomp h (continuous_radialKernel (δ := D.jet y)
    D.contDiff_g D.support_g (D.derivAt_mem_immersive y) q.2))
  rw [Manifold.formInChartB, show (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (x₀, u₀)).symm q = (y, q.2) by rw [extChartAt_prod]; rfl]
  exact congrArg _ (tangentCoordChange_prod_self ((extChartAt I x₀).map_target hq) u₀ q.2)

/-- **The inner part is smooth.** -/
theorem isSmoothForm_innerForm :
    Manifold.IsSmoothForm (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (innerForm D) := by
  rintro ⟨x₀, u₀⟩
  rw [Data.target_prod_eq]
  refine ContDiffOn.congr ?_ fun q hq => formInChart_innerForm D x₀ u₀ hq.1
  refine ((D.contDiffOn_signIn x₀).comp contDiff_fst.contDiffOn fun q hq => hq.1).smul ?_
  rintro ⟨z, u⟩ ⟨hz, -⟩
  have hmem : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
    have h := extChartAt_target_mem_nhdsWithin' (I := I) ((extChartAt I x₀).map_target hz)
    rwa [(extChartAt I x₀).right_inv hz] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  have h := contDiffOn_integral_radialKernel (n := n) D.contDiff_g D.support_g
    ((convex_ball z r).inter I.convex_range)
    (by rw [inter_comm]; exact I.uniqueDiffOn.inter Metric.isOpen_ball)
    ((contDiffOn_jetField (uniqueDiffOn_target x₀) (D.contDiffOn_derivIn x₀)
      (fun _ h => D.derivIn_mem_immersive h) (D.contDiffOn_transIn x₀)).mono hball)
    fun z hz => D.derivIn_mem_immersive (hball hz)
  refine (h (z, u) ⟨⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x₀ hz⟩,
    mem_univ u⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Metric.ball z r ×ˢ univ,
      Metric.isOpen_ball.prod isOpen_univ, ⟨Metric.mem_ball_self hr, mem_univ u⟩, fun q hq =>
        ⟨⟨hq.1.1, extChartAt_target_subset_range x₀ hq.2.1⟩, mem_univ _⟩⟩)

end StatementNotions
