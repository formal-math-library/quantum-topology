/-
Einstein metrics in dimension three have constant sectional curvature.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Riemannian.Ricci
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Einstein metrics in dimension three

* `Riemannian.IsMetricOn.ricci_eq_sum`: the Ricci tensor in an orthogonal frame.
* `Riemannian.IsMetricOn.sectionalCurvature_eq_of_ricci_eq`: in dimension three `Ric = l g` at a
  point forces every sectional curvature there to be `l / 2`.
-/

open Module
open scoped ContDiff

namespace Riemannian

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The Ricci tensor in a frame that is orthogonal for the metric is the sum of
`g(R(b i, v) w, b i) / g(b i, b i)`. -/
theorem IsMetricOn.ricci_eq_sum (h : IsMetricOn g U) (hy : y ∈ U)
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (hb : ∀ i j, i ≠ j → g y (b i) (b j) = 0)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ricci g y v w = ∑ i, g y (curvature g y (b i) v w) (b i) / g y (b i) (b i) := by
  classical
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u => curvature g y u v w
      map_add' := fun p q => by
        simp only [h.curvature_eq hy, map_add, add_apply]
        abel
      map_smul' := fun s p => by
        simp only [h.curvature_eq hy, map_smul, smul_apply, RingHom.id_apply, smul_sub, smul_add] }
  have hcoord : ∀ x i, b.repr x i = g y x (b i) / g y (b i) (b i) := by
    intro x i
    rw [eq_div_iff (h.pos y hy _ (b.ne_zero i)).ne']
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum, sum_apply, Finset.sum_eq_single i
      (fun j _ hj => by simp [hb j i hj]) (by simp)]
    simp
  have h1 := LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L
  have h2 := LinearMap.trace_eq_matrix_trace ℝ b L
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply] at h1 h2
  simp only [← hcoord]
  refine Eq.trans ?_ (h1.symm.trans h2)
  simp [ricci, L, OrthonormalBasis.coe_toBasis_repr_apply]

/-- In dimension three, `Ric = l g` at a point forces every sectional curvature at that point to
be `l / 2`. -/
theorem IsMetricOn.sectionalCurvature_eq_of_ricci_eq
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)} (h : IsMetricOn g U)
    (hy : y ∈ U) {l : ℝ} (hl : ∀ v, ricci g y v v = l * g y v v)
    {u v : EuclideanSpace ℝ (Fin 3)} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature g y u v = l / 2 := by
  set B := g y with hB
  set R := curvature g y with hR
  have hs : ∀ a c, B a c = B c a := h.symm y
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hqu : 0 < B u u := h.pos y hy u hu
  -- an orthogonal frame whose first two vectors span the plane of `u` and `v`
  set v' := v - (B u v / B u u) • u with hv'
  have hv'0 : v' ≠ 0 := fun e => by
    refine (LinearIndependent.pair_iff' hu).mp huv (B u v / B u u) ?_
    exact (sub_eq_zero.mp e).symm
  have huv' : B u v' = 0 := by
    simp [hv', map_sub, map_smul]
    field_simp
    ring
  obtain ⟨w, hw, hw0⟩ : ∃ w, (B u w = 0 ∧ B v' w = 0) ∧ w ≠ 0 := by
    set P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ :=
      (B u).toLinearMap.prod (B v').toLinearMap with hP
    have : P.ker ≠ ⊥ := by
      intro hk
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
      simp at this
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨w, by simpa [hP, Prod.ext_iff] using hw, hw0⟩
  have hqv : 0 < B v' v' := h.pos y hy v' hv'0
  have hqw : 0 < B w w := h.pos y hy w hw0
  have hli : LinearIndependent ℝ ![u, v', w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hc
    have e0 := congrArg (B u) hc
    have e1 := congrArg (B v') hc
    have e2 := congrArg (B w) hc
    simp [huv', hw.1, hw.2, hs v' u, hs w u, hs w v', hqu.ne', hqv.ne', hqw.ne'] at e0 e1 e2
    intro i
    fin_cases i <;> assumption
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  have hbo : ∀ i j, i ≠ j → g y (b i) (b j) = 0 := by
    intro i j hij
    rw [← hB]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | simp [hb, huv', hw.1, hw.2, hs v' u, hs w u, hs w v']
  have hanti : ∀ a c d, R a c d = -R c a d := fun a c d => by
    simp only [hR, h.curvature_eq hy]
    abel
  have h34 : ∀ a c d e, B (R a c d) e = -B (R a c e) d := h.apply_curvature_swap hy
  have hself : ∀ a d e, B (R a a d) e = 0 := fun a d e => by
    have h0 : R a a d = 0 := by
      simp only [hR, h.curvature_eq hy]
      abel
    simp [h0]
  have hsame : ∀ a c, B (R c a a) c = B (R a c c) a := fun a c => by
    rw [hanti c a a, map_neg, neg_apply, h34 a c a c]
    simp
  have e0 := hl u
  have e1 := hl v'
  have e2 := hl w
  rw [h.ricci_eq_sum hy b hbo, Fin.sum_univ_three] at e0 e1 e2
  simp only [hb, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val, ← hB, ← hR, hself,
    zero_div] at e0 e1 e2
  rw [hsame u v', hsame u w] at e0
  rw [hsame v' w] at e1
  have key : B (R u v' v') u = l / 2 * (B u u * B v' v') := by
    field_simp at e0 e1 e2 ⊢
    apply mul_right_cancel₀ hqw.ne'
    linear_combination e0 + e1 - e2
  have hgram : B u u * B v v - B u v ^ 2 = B u u * B v' v' := by
    simp only [hv', map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs v u]
    field_simp
    ring
  have hnum : B (R u v' v') u = -B (R u v u) v := by
    have hlin : R u v' = fun d => R u v d := by
      funext d
      simp only [hR, h.curvature_eq hy, hv', map_sub, map_smul, sub_apply, smul_apply]
      module
    rw [hlin, h34]
    simp only [hv', map_sub, map_smul, smul_eq_mul]
    have := h34 u v u u
    linear_combination (B u v / B u u) * (1 / 2) * this
  rw [sectionalCurvature, ← hB, ← hR, hgram, ← hnum, key]
  field_simp

end Riemannian
