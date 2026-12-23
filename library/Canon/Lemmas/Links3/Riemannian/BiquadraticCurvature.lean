/-
The biquadratic form of the curvature by second derivatives of the metric.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.BiquadraticCurvature

/-!
# The biquadratic form of the curvature in coordinates

* `Published3.Riemannian.biquadraticCurvature_eq`: for a Riemannian metric `g` in coordinates,
  `g (R (u, v) v, u) = ∂_u ∂_v g (u, v) − ½ ∂_u² g (v, v) − ½ ∂_v² g (u, u) + g (Γ (u, v), Γ (u, v))
  − g (Γ (u, u), Γ (v, v))`.
-/

open Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

open _root_.Riemannian (IsMetricOn christoffel christoffelCLM christoffelCLM_apply christoffelLower
  christoffelLower_eq christoffel_comm fderiv_eq_christoffel fderiv_bilin_symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- **The biquadratic form of the curvature** by the second derivatives of the coefficients of the
metric and its Christoffel symbols. -/
theorem biquadraticCurvature_eq (hg : IsMetricOn g U) (hy : y ∈ U) (u v : E) :
    biquadraticCurvature g y u v = fderiv ℝ (fderiv ℝ g) y u v u v
      - 1 / 2 * fderiv ℝ (fderiv ℝ g) y u u v v - 1 / 2 * fderiv ℝ (fderiv ℝ g) y v v u u
      + g y (christoffel g y u v) (christoffel g y u v)
      - g y (christoffel g y u u) (christoffel g y v v) := by
  have hU := hg.isOpen.mem_nhds hy
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hCd := (hg.differentiableAt_christoffelCLM hy).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((((hg.contDiffAt hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))).hasFDerivAt
  have hl : ∀ z ∈ U, ∀ a b c, g z (christoffel g z a b) c =
      (fderiv ℝ g z a b c + fderiv ℝ g z b a c - fderiv ℝ g z c a b) / 2 := fun z hz a b c => by
    rw [christoffel, (hg.isInvertible hz).self_apply_inverse, christoffelLower_eq]
  have key : ∀ w a b c, g y (fderiv ℝ (christoffelCLM g) y w a b) c =
      (fderiv ℝ (fderiv ℝ g) y w a b c + fderiv ℝ (fderiv ℝ g) y w b a c
        - fderiv ℝ (fderiv ℝ g) y w c a b) / 2 - fderiv ℝ g y w (christoffel g y a b) c :=
    fun w a b c => by
      have hD : ∀ p q r, HasFDerivAt (fun z => fderiv ℝ g z p q r) _ y := fun p q r =>
        ((h2.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)).clm_apply
          (hasFDerivAt_const r y)
      have e1 := (((hD a b c).add (hD b a c)).sub (hD c a b)).mul_const (1 / 2)
      have e2 := (hgd.clm_apply ((hCd.clm_apply (hasFDerivAt_const a y)).clm_apply
        (hasFDerivAt_const b y))).clm_apply (hasFDerivAt_const c y)
      have := congrArg (fun L : E →L[ℝ] ℝ => L w) (e1.unique (e2.congr_of_eventuallyEq
        (eventually_of_mem hU fun z hz => by simp [hl z hz a b c]; ring)))
      simp at this
      linarith
  have hs : fderiv ℝ (fderiv ℝ g) y v u = fderiv ℝ (fderiv ℝ g) y u v :=
    (((hg.contDiffAt hy).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq v u
  have hsg : ∀ p q a b, fderiv ℝ (fderiv ℝ g) y p q a b = fderiv ℝ (fderiv ℝ g) y p q b a :=
    fun p q a b => by
      have e : ∀ r s, HasFDerivAt (fun z => fderiv ℝ g z q r s) _ y := fun r s =>
        ((h2.clm_apply (hasFDerivAt_const q y)).clm_apply (hasFDerivAt_const r y)).clm_apply
          (hasFDerivAt_const s y)
      have := congrArg (fun L : E →L[ℝ] ℝ => L p) ((e a b).unique ((e b a).congr_of_eventuallyEq
        (Eventually.of_forall fun z => fderiv_bilin_symm hg.symm z q a b)))
      simpa using this
  have hc := fderiv_eq_christoffel hg.symm (hg.isInvertible hy)
  have k1 := key u v v u
  have k2 := key v u v u
  rw [hc] at k1 k2
  rw [biquadraticCurvature, hg.curvature_eq hy]
  simp only [map_add, map_sub, add_apply, sub_apply, christoffelCLM_apply, k1, k2, hs,
    hsg u v v u, christoffel_comm hg.symm y v u]
  rw [hg.symm y (christoffel g y v v) (christoffel g y u u)]
  ring

end Published3.Riemannian
