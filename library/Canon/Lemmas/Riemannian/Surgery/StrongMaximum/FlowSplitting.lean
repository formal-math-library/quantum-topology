/-
A flow with a parallel null field of the Ricci tensor is locally a product flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.ProductCurvature
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Splitting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local product flows

Let `X` be a field, independent of time, that is parallel and in the null space of the Ricci tensor
for every metric `g t` of a Ricci flow, and of length one at one time.  Then `g t (X, ·)` does not
depend on time, so one system of coordinates splits all the metrics as `h t + ds²`, and `h t` is a
Ricci flow in one dimension less.

## Main results

* `Riemannian.Coord.parallel_of_components`: vanishing covariant derivative in components.
* `Riemannian.Coord.IsFlowOn.exists_product_flow`: the local product flow.
-/

open Set Filter Metric Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.Coord

/-- A field whose components have vanishing covariant derivative is parallel. -/
theorem parallel_of_components {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {z : Space n} {ξ : Fin n → Space n → ℝ}
    (hd : ∀ j, DifferentiableAt ℝ (ξ j) z)
    (h : ∀ i k, pd i (ξ k) z + ∑ j, gamma g k i j z * ξ j z = 0) (u : Space n) :
    fderiv ℝ (fun x => ∑ j, ξ j x • vec j) z u + christoffel g z u (∑ j, ξ j z • vec j) = 0 := by
  set A : Space n →L[ℝ] Space n := fderiv ℝ (fun x => ∑ j, ξ j x • vec j) z +
    (christoffelCLM g z).flip (∑ j, ξ j z • vec j)
  have hX : HasFDerivAt (fun x => ∑ j, ξ j x • vec j)
      (∑ j, (fderiv ℝ (ξ j) z).smulRight (vec j)) z :=
    HasFDerivAt.fun_sum fun j _ => (hd j).hasFDerivAt.smul_const (vec j)
  have hA : ∀ i, A (vec i) = 0 := fun i => by
    ext k
    rw [show (0 : Space n) k = 0 from rfl, ← h i k]
    simp [A, hX.fderiv, map_sum, map_smul, pd, gamma, vec, Pi.single_apply, mul_comm]
  show A u = 0
  rw [← sum_smul_vec u, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hA, smul_zero]

variable {n : ℕ} {G : ℝ → Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Space (n + 1))} {t₀ : ℝ} {y₀ : Space (n + 1)}

/-- The equation of a flow on two fixed vectors. -/
theorem IsFlowOn.hasDerivWithinAt_apply (hG : IsFlowOn G I U) {t : ℝ} (ht : t ∈ I)
    {y : Space (n + 1)} (hy : y ∈ U) (a b : Space (n + 1)) :
    HasDerivWithinAt (fun s => G s y a b) (-2 * ricci (G t) y a b) I t := by
  have e : (fun s => G s y a b) = fun s => ∑ i, ∑ j, a i * b j * gram (G s) y i j := funext fun s => by
    conv_lhs => rw [← sum_smul_vec a, ← sum_smul_vec b]
    simp [map_sum, map_smul, gram, Finset.mul_sum, mul_assoc, mul_left_comm]
    exact Finset.sum_comm
  rw [e, ricci_eq_sum_ric (hG.isMetricOn t) hy, Finset.mul_sum]
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum fun j _ =>
    ((hG.hasDerivWithinAt t ht y hy i j).const_mul (a i * b j)).congr_deriv (by ring)

/-- **The local product flow.**  Near each point the coordinates `(z, s)` of a parallel null field
of unit length split every metric of the flow as `h t + ds²`, with `h` a Ricci flow. -/
theorem IsFlowOn.exists_product_flow (hG : IsFlowOn G I U) (hI : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hy : y₀ ∈ U) {X : Space (n + 1) → Space (n + 1)} (hX : ContDiffOn ℝ ∞ X U)
    (hpar : ∀ t ∈ I, ∀ z ∈ U, ∀ u, fderiv ℝ X z u + christoffel (G t) z u (X z) = 0)
    (hunit : ∀ z ∈ U, G t₀ z (X z) (X z) = 1)
    (hnull : ∀ t ∈ I, ∀ z ∈ U, ∀ p, ∑ j, ric (G t) p j z * X z j = 0) :
    ∃ r > 0, ∃ (e : OpenPartialHomeomorph (Space n × ℝ) (Space (n + 1)))
      (h : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ),
      e.source = ball 0 r ×ˢ Ioo (-r) r ∧ e 0 = y₀ ∧ e.target ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ IsFlowOn h I (ball 0 r) ∧
      ∀ p ∈ e.source, fderiv ℝ e p (0, 1) = X (e p) ∧
        ∀ t ∈ I, (∀ a b σ τ, G t (e p) (fderiv ℝ e p (a, σ)) (fderiv ℝ e p (b, τ)) =
            h t p.1 a b + σ * τ) ∧
          ∀ a b, ricci (G t) (e p) (fderiv ℝ e p a) (fderiv ℝ e p b) = ricci (h t) p.1 a.1 b.1 := by
  -- the dual form does not depend on time
  have hricX : ∀ t ∈ I, ∀ z ∈ U, ∀ v, ricci (G t) z v (X z) = 0 := fun t ht z hz v => by
    rw [ricci_eq_sum_ric (hG.isMetricOn t) hz]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_congr rfl fun j _ => show v i * X z j * ric (G t) i j z =
      v i * (ric (G t) i j z * X z j) by ring, ← Finset.mul_sum, hnull t ht z hz, mul_zero]
  have hdual : ∀ t ∈ I, ∀ z ∈ U, G t z (X z) = G t₀ z (X z) := fun t ht z hz =>
    ContinuousLinearMap.ext fun v => by
      rw [(hG.isMetricOn t).symm, (hG.isMetricOn t₀).symm z (X z)]
      have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => hG.hasDerivWithinAt_apply hs hz v (X z))
        (C := 0) (fun s hs => by simp [hricX s hs z hz v]) ht₀ ht
      simpa [sub_eq_zero] using this
  obtain ⟨ρ, hρ, hρU, f, hf, hdf⟩ :=
    (hG.isMetricOn t₀).exists_potential_of_parallel hX (hpar t₀ ht₀) hy
  obtain ⟨r, hr, e, hsrc, he0, htgt, hes, hesymm, hp⟩ := exists_flow_coordinates (n := n)
    isOpen_ball (mem_ball_self hρ) (hX.mono hρU) hf
    (fun z hz => by rw [hdf z hz, hunit z (hρU hz)]) finrank_euclideanSpace_fin
  rw [hsrc] at hes hp
  have hmem : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, e p ∈ U := fun p h' =>
    hρU (htgt (e.map_source (hsrc ▸ h')))
  have hmρ : ∀ t, IsMetricOn (G t) (ball y₀ ρ) := fun t =>
    ⟨isOpen_ball, (hG.isMetricOn t).contDiffOn.mono hρU, (hG.isMetricOn t).symm,
      fun z hz => (hG.isMetricOn t).pos z (hρU hz)⟩
  set h : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun t => levelMetric (G t) e
  have hh : ∀ t, IsMetricOn (h t) (ball 0 r) := fun t =>
    (hG.isMetricOn t).isMetricOn_levelMetric hr hmem hes fun p h' => (hp p h').1.injective
  have hprod : ∀ t ∈ I, ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, ∀ a b σ τ,
      G t (e p) (fderiv ℝ e p (a, σ)) (fderiv ℝ e p (b, τ)) = h t p.1 a b + σ * τ :=
    fun t ht p h' => (hmρ t).product_of_parallel hr
      (fun p h' => htgt (e.map_source (hsrc ▸ h'))) hes (hX.mono hρU)
      (fun z hz => hpar t ht z (hρU hz))
      (fun z hz => by
        rw [hdual t ht z (hρU hz), ← hdf z hz]
        exact ((hf.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt)
      (fun p h' => (hp p h').2.1) (fun p h' => (hp p h').2.2) h'
  have hric : ∀ t ∈ I, ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, ∀ a b,
      ricci (G t) (e p) (fderiv ℝ e p a) (fderiv ℝ e p b) = ricci (h t) p.1 a.1 b.1 :=
    fun t ht p h' => ricci_eq_of_product (hG.isMetricOn t) (hh t) hmem hes (hprod t ht) h'
  refine ⟨r, hr, e, h, hsrc, he0, htgt.trans hρU, hsrc ▸ hes, hesymm, ⟨hh, ?_, ?_⟩,
    fun p h' => ⟨(hp p (hsrc ▸ h')).2.1, fun t ht =>
      ⟨hprod t ht p (hsrc ▸ h'), hric t ht p (hsrc ▸ h')⟩⟩⟩
  · have hP : IsOpen (ball (0 : Space n) r ×ˢ Ioo (-r) r) := isOpen_ball.prod isOpen_Ioo
    have hz : MapsTo (fun q : ℝ × Space n => ((q.2, 0) : Space n × ℝ)) (I ×ˢ ball 0 r)
        (ball 0 r ×ˢ Ioo (-r) r) := fun q hq => ⟨hq.2, neg_lt_zero.2 hr, hr⟩
    have hl : ContDiff ℝ ∞ fun q : ℝ × Space n => ((q.2, 0) : Space n × ℝ) :=
      contDiff_snd.prodMk contDiff_const
    have hD := (hes.fderiv_of_isOpen hP (m := ∞) (by simp)).comp hl.contDiffOn hz
    have hGe : ContDiffOn ℝ ∞ (fun q : ℝ × Space n => G q.1 (e (q.2, 0))) (I ×ˢ ball 0 r) :=
      hG.contDiffOn.comp (contDiff_fst.contDiffOn.prodMk (hes.comp hl.contDiffOn hz))
        fun q hq => ⟨hq.1, hmem _ (hz hq)⟩
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    exact ((hGe.clm_apply (hD.clm_apply (contDiffOn_const (c := ((u, 0) : Space n × ℝ))))).clm_apply
      (hD.clm_apply (contDiffOn_const (c := ((v, 0) : Space n × ℝ)))))
  · intro t ht z hz i j
    have h' : ((z, 0) : Space n × ℝ) ∈ ball 0 r ×ˢ Ioo (-r) r := ⟨hz, neg_lt_zero.2 hr, hr⟩
    have := hG.hasDerivWithinAt_apply ht (hmem _ h') (fderiv ℝ e (z, 0) (vec i, 0))
      (fderiv ℝ e (z, 0) (vec j, 0))
    rw [hric t ht _ h'] at this
    exact this

end Riemannian.Coord
