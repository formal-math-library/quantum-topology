/-
Sectional curvature of limits of metrics that converge with two derivatives.
-/
import Canon.Lemmas.Analysis.SecondDerivativeApply
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Riemannian.ConstantCurvature

/-!
# Sectional curvature passes to `C²` limits

* `Riemannian.IsMetricOn.apply_curvature_eq`: the lowered curvature in terms of the metric, its
  first two derivatives and the Christoffel symbols.
* `Riemannian.IsMetricOn.tendsto_sectionalCurvature`: if metrics converge at a point together
  with their first two derivatives, so do their sectional curvatures there.
-/

open Filter
open scoped Manifold ContDiff Topology
open Bundle

set_option maxSynthPendingDepth 3

namespace Riemannian

section Apply

variable {ι : Type*} {l : Filter ι}

/-- Values of convergent families of linear maps at convergent arguments converge. -/
theorem tendsto_clm_apply {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {T : ι → A →L[ℝ] F} {T₀ : A →L[ℝ] F} {a : ι → A}
    {a₀ : A} (hT : Tendsto T l (𝓝 T₀)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i => T i (a i)) l (𝓝 (T₀ a₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (T₀, a₀)).comp (hT.prodMk_nhds ha)

/-- Values of convergent families of bilinear maps at convergent arguments converge. -/
theorem tendsto_clm_apply₂ {F A B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : ι → A →L[ℝ] B →L[ℝ] F} {T₀ : A →L[ℝ] B →L[ℝ] F} {a : ι → A} {a₀ : A} {b : ι → B} {b₀ : B}
    (hT : Tendsto T l (𝓝 T₀)) (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => T i (a i) (b i)) l (𝓝 (T₀ a₀ b₀)) :=
  tendsto_clm_apply (tendsto_clm_apply hT ha) hb

/-- In finite dimension linear maps converge when their values do. -/
theorem tendsto_clm_of_forall_apply {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {T : ι → A →L[ℝ] F}
    {T₀ : A →L[ℝ] F} (h : ∀ a, Tendsto (fun i => T i a) l (𝓝 (T₀ a))) : Tendsto T l (𝓝 T₀) := by
  let e : (A →L[ℝ] F) ≃L[ℝ] Fin (Module.finrank ℝ A) → F :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing _)
  exact e.toHomeomorph.isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => h _)

end Apply

namespace IsMetricOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The lowered curvature tensor of a metric in coordinates in terms of the value, the first two
derivatives and the Christoffel symbols of the metric. -/
theorem apply_curvature_eq (h : IsMetricOn g U) (hy : y ∈ U) (u v w x : E) :
    g y (curvature g y u v w) x =
      (fderiv ℝ (fderiv ℝ g) y u v w x + fderiv ℝ (fderiv ℝ g) y u w v x -
          fderiv ℝ (fderiv ℝ g) y u x v w) / 2 - fderiv ℝ g y u (christoffel g y v w) x -
        ((fderiv ℝ (fderiv ℝ g) y v u w x + fderiv ℝ (fderiv ℝ g) y v w u x -
          fderiv ℝ (fderiv ℝ g) y v x u w) / 2 - fderiv ℝ g y v (christoffel g y u w) x) +
        christoffelLower g y u (christoffel g y v w) x -
        christoffelLower g y v (christoffel g y u w) x := by
  have hlow : ∀ z ∈ U, ∀ a b c, g z (christoffel g z a b) c =
      christoffelLower g z a b c := fun z hz a b c => by
    rw [christoffel, (h.isInvertible hz).self_apply_inverse]
  have hC := (h.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ p a b, g y (fderiv ℝ (christoffelCLM g) y p a b) x =
      (fderiv ℝ (fderiv ℝ g) y p a b x + fderiv ℝ (fderiv ℝ g) y p b a x -
        fderiv ℝ (fderiv ℝ g) y p x a b) / 2 - fderiv ℝ g y p (christoffel g y a b) x := by
    intro p a b
    have e1 := (hgd.clm_apply ((hC.clm_apply (hasFDerivAt_const a y)).clm_apply
      (hasFDerivAt_const b y))).clm_apply (hasFDerivAt_const x y)
    have d : ∀ r s t, HasFDerivAt (fun z => fderiv ℝ g z r s t) _ y := fun r s t =>
      ((SecondDerivative.hasFDerivAt_fderiv_apply (h.contDiffAt hy) r).clm_apply
        (hasFDerivAt_const s y)).clm_apply (hasFDerivAt_const t y)
    have e2 := (((d a b x).add (d b a x)).sub (d x a b)).mul_const (2⁻¹ : ℝ)
    have := congrArg (fun L : E →L[ℝ] ℝ => L p) (e1.unique (e2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => by
        simp only [christoffelCLM_apply, hlow z hz, christoffelLower_eq]
        exact div_eq_mul_inv _ _)))
    simp at this
    linarith
  rw [h.curvature_eq hy]
  simp only [map_add, map_sub, add_apply, sub_apply, key, christoffelCLM_apply, hlow y hy]

variable {ι : Type*} {l : Filter ι} {G : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {V : ι → Set E}

set_option synthInstance.maxHeartbeats 200000 in
-- evaluation of nested spaces of continuous linear maps needs a longer instance search
/-- **Sectional curvature is continuous in the `C²` topology**: if metrics converge at `y`
together with their first two derivatives, their sectional curvatures at `y` converge. -/
theorem tendsto_sectionalCurvature (hG : ∀ᶠ i in l, IsMetricOn (G i) (V i) ∧ y ∈ V i)
    (hg : IsMetricOn g U) (hy : y ∈ U) (h0 : Tendsto (fun i => G i y) l (𝓝 (g y)))
    (h1 : Tendsto (fun i => fderiv ℝ (G i) y) l (𝓝 (fderiv ℝ g y)))
    (h2 : Tendsto (fun i => fderiv ℝ (fderiv ℝ (G i)) y) l (𝓝 (fderiv ℝ (fderiv ℝ g) y)))
    {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    Tendsto (fun i => sectionalCurvature (G i) y u v) l (𝓝 (sectionalCurvature g y u v)) := by
  have hD : ∀ a b c, Tendsto (fun i => fderiv ℝ (G i) y a b c) l (𝓝 (fderiv ℝ g y a b c)) :=
    fun a b c => ((continuous_eval_const c).tendsto _).comp <|
      ((continuous_eval_const b).tendsto _).comp <| ((continuous_eval_const a).tendsto _).comp h1
  have hDD : ∀ a b c d, Tendsto (fun i => fderiv ℝ (fderiv ℝ (G i)) y a b c d) l
      (𝓝 (fderiv ℝ (fderiv ℝ g) y a b c d)) := fun a b c d =>
    ((continuous_eval_const d).tendsto _).comp <| ((continuous_eval_const c).tendsto _).comp <|
      ((continuous_eval_const b).tendsto _).comp <| ((continuous_eval_const a).tendsto _).comp h2
  have hΓ : ∀ a b, Tendsto (fun i => christoffel (G i) y a b) l (𝓝 (christoffel g y a b)) :=
    fun a b => tendsto_clm_apply (((hg.isInvertible hy).contDiffAt_map_inverse
      (n := 0)).continuousAt.tendsto.comp h0) (tendsto_clm_of_forall_apply fun c => by
        simp only [christoffelLower_eq]
        exact (((hD a b c).add (hD b a c)).sub (hD c a b)).div_const 2)
  have hM : ∀ (a c : E) {w : ι → E} {w₀ : E}, Tendsto w l (𝓝 w₀) →
      Tendsto (fun i => fderiv ℝ (G i) y a (w i) c) l (𝓝 (fderiv ℝ g y a w₀ c)) :=
    fun a c w w₀ hw => tendsto_clm_apply₂ (((continuous_eval_const a).tendsto _).comp h1) hw
      tendsto_const_nhds
  have hLw : ∀ (a c : E) {w : ι → E} {w₀ : E}, Tendsto w l (𝓝 w₀) →
      Tendsto (fun i => christoffelLower (G i) y a (w i) c) l
        (𝓝 (christoffelLower g y a w₀ c)) := fun a c w w₀ hw => by
    simp only [christoffelLower_eq]
    exact (((hM a c hw).add (tendsto_clm_apply₂ (tendsto_clm_apply h1 hw) tendsto_const_nhds
      tendsto_const_nhds)).sub (tendsto_clm_apply₂ (((continuous_eval_const c).tendsto _).comp h1)
        tendsto_const_nhds hw)).div_const 2
  have hnum : Tendsto (fun i => G i y (curvature (G i) y u v u) v) l
      (𝓝 (g y (curvature g y u v u) v)) := by
    rw [hg.apply_curvature_eq hy]
    refine Tendsto.congr' (hG.mono fun i hi => (hi.1.apply_curvature_eq hi.2 u v u v).symm) ?_
    exact ((((((hDD u v u v).add (hDD u u v v)).sub (hDD u v v u)).div_const 2).sub
      (hM u v (hΓ v u))).sub
      (((((hDD v u u v).add (hDD v u u v)).sub (hDD v v u u)).div_const 2).sub
        (hM v v (hΓ u u)))).add (hLw u v (hΓ v u)) |>.sub (hLw v v (hΓ u u))
  have hden : ∀ a b, Tendsto (fun i => G i y a b) l (𝓝 (g y a b)) := fun a b =>
    tendsto_clm_apply₂ h0 tendsto_const_nhds tendsto_const_nhds
  exact hnum.neg.div (((hden u u).mul (hden v v)).sub ((hden u v).pow 2))
    (gram_pos (g y) (hg.symm y) (hg.pos y hy) huv).ne'

end IsMetricOn

end Riemannian
