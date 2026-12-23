/-
The symbol of Clifford multiplication in a chart, and two-forms acting through it.
-/
import Canon.Lemmas.Manifold.SpincFour.CliffordInChart
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.TwoForm

/-!
# The symbol of Clifford multiplication in a chart

In a chart `φ` let `M m` be Clifford multiplication by the gradient of the `m`-th coordinate, read
in a frame of a spin-c structure.  Then `(M m)ᴴ M n + (M n)ᴴ M m = 2 gᵐⁿ` and a two-form with
components `β m n` acts on positive spinors as `-(1/2) ∑ β m n (M m)ᴴ M n`.

## Main results

* `Manifold.SpincStructureFour.conjTranspose_symbolMatrix_mul_add`: the Clifford relation.
* `Manifold.SpincStructureFour.cliffordTwoForm_chart`: the action of two-forms in a chart.
* `Manifold.SpincStructureFour.sum_coframe_mul_pos`: the inverse metric is positive.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace ContinuousAlternatingMap

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A two-form on two combinations of the same vectors. -/
theorem apply_pair_sum (β : W [⋀^Fin 2]→L[ℝ] V) {ι : Type*} [Fintype ι] (c d : ι → ℝ)
    (e : ι → W) : β ![∑ i, c i • e i, ∑ j, d j • e j] = ∑ i, ∑ j, (c i * d j) • β ![e i, e j] := by
  let m := β.toAlternatingMap.toMultilinearMap
  have hl : ∀ u v, m.toLinearMap ![0, v] 0 u = β ![u, v] := fun u v =>
    congrArg β (funext fun t => by fin_cases t <;> rfl)
  have hr : ∀ u v, m.toLinearMap ![u, 0] 1 v = β ![u, v] := fun u v =>
    congrArg β (funext fun t => by fin_cases t <;> rfl)
  rw [← hl, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.map_smul, hl, ← hr, _root_.map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, hr, smul_smul]

end ContinuousAlternatingMap

namespace Manifold

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- Every tangent vector at a point of a chart is given by coordinates. -/
theorem exists_chartPush_eq (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) (v : TangentSpace (𝓡 n) (φ.symm y)) :
    ∃ a, chartPush φ y a = v := by
  have h := (mdifferentiable_of_mem_atlas (I := 𝓡 n) hφ).symm_comp_deriv (x := φ.symm y)
    (φ.map_target hy)
  rw [φ.right_inv hy] at h
  exact ⟨mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y) v,
    congrArg (fun L : TangentSpace (𝓡 n) (φ.symm y) →L[ℝ] TangentSpace (𝓡 n) (φ.symm y) => L v) h⟩

/-- A vector of coordinates is the combination of the coordinate vectors. -/
theorem sum_apply_smul_single (a : EuclideanSpace ℝ (Fin n)) :
    ∑ m, a m • EuclideanSpace.single m (1 : ℝ) = a := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr a]
  simp

/-- The metric product of the image of the coframe with a vector is its coordinate. -/
theorem inner_chartPush_chartCoframe (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) (m : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    g.inner (φ.symm y) (chartPush φ y (chartCoframe g φ m y)) (chartPush φ y a) = a m :=
  chartMetric_chartCoframe hφ hy m a

/-- **The inverse metric is positive**, on tuples of vectors of an inner product space. -/
theorem sum_coframe_mul_pos (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p : Fin n → V} (hp : p ≠ 0) :
    0 < ∑ i, ∑ j, chartCoframe g φ j y i * ⟪p i, p j⟫ := by
  let e := stdOrthonormalBasis ℝ V
  set c := fun k => ∑ i, ⟪p i, e k⟫ • chartCoframe g φ i y with hc
  have hform : ∀ k, chartMetric g.inner φ y (c k) (c k) =
      ∑ i, ∑ j, ⟪p i, e k⟫ * ⟪p j, e k⟫ * chartCoframe g φ j y i := fun k => by
    simp only [hc, map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      chartMetric_chartCoframe hφ hy, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ k, chartMetric g.inner φ y (c k) (c k) =
      ∑ i, ∑ j, chartCoframe g φ j y i * ⟪p i, p j⟫ := by
    simp only [hform]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e.sum_inner_mul_inner (p i) (p j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (e k) (p j)]; ring
  rw [← hsum]
  have hpos := (Riemannian.isMetricOn_chartMetric g hφ).pos y hy
  have hnn : ∀ v, 0 ≤ chartMetric g.inner φ y v v := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.1 hp
  obtain ⟨k, hk⟩ : ∃ k, ⟪p i, e k⟫ ≠ 0 := by
    by_contra! h
    exact hi (e.repr.map_eq_zero_iff.1 (PiLp.ext fun k => by
      rw [e.repr_apply_apply, real_inner_comm, h k]; rfl))
  refine Finset.sum_pos' (fun k _ => hnn _) ⟨k, Finset.mem_univ k, hpos _ fun h0 => hk ?_⟩
  have := congrArg (fun z => chartMetric g.inner φ y z) h0
  have h1 : ∀ m, ⟪p m, e k⟫ = 0 := fun m => by
    have h2 := congrArg (fun L : _ →L[ℝ] ℝ => L (EuclideanSpace.single m 1)) this
    simp only [hc, map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      chartMetric_chartCoframe hφ hy, map_zero, _root_.zero_apply, smul_eq_mul] at h2
    simpa [Pi.single_apply] using h2
  exact h1 i

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {i : S.Index}
  {y : EuclideanSpace ℝ (Fin 4)}

/-- Clifford multiplication by the gradient of the `m`-th coordinate, in the frame `i`. -/
def symbolMatrix (i : S.Index) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (m : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  S.clifford i (φ.symm y) (chartPush φ y (chartCoframe g φ m y))

/-- The coefficient of a chart is the symbol, as a real linear map. -/
theorem chartClifford_eq_symbolMatrix (m : Fin 4) :
    chartClifford g φ (S.clifford i) m y =
      matrixRealCLM fun a b => S.symbolMatrix i φ m y a b :=
  rfl

/-- **The Clifford relation of the symbol.** -/
theorem conjTranspose_symbolMatrix_mul_add (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin 4)) M)
    (hy : y ∈ φ.target) (hi : φ.symm y ∈ S.baseSet i) (m l : Fin 4) :
    (S.symbolMatrix i φ m y)ᴴ * S.symbolMatrix i φ l y +
        (S.symbolMatrix i φ l y)ᴴ * S.symbolMatrix i φ m y =
      ((2 * chartCoframe g φ l y m : ℝ) : ℂ) • 1 := by
  rw [symbolMatrix, symbolMatrix, S.conjTranspose_clifford_mul_add hi,
    inner_chartPush_chartCoframe hφ hy]

/-- **The action of a two-form in a chart**: `ρ(β) = -(1/2) ∑ β m n (M m)ᴴ M n`. -/
theorem cliffordTwoForm_chart (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin 4)) M) (hy : y ∈ φ.target)
    (β : TangentSpace (𝓡 4) (φ.symm y) [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i (φ.symm y) β = (1 / 2 : ℝ) • ∑ m, ∑ l,
      β ![chartPush φ y (EuclideanSpace.single m 1), chartPush φ y (EuclideanSpace.single l 1)] •
        -((S.symbolMatrix i φ m y)ᴴ * S.symbolMatrix i φ l y) := by
  obtain ⟨b, hb, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin
    (φ.symm y)
  choose a ha using fun k => exists_chartPush_eq hφ hy (b k)
  have hsym : ∀ m, S.symbolMatrix i φ m y = ∑ k, a k m • S.clifford i (φ.symm y) (b k) := fun m => by
    set v := chartPush φ y (chartCoframe g φ m y) with hv
    have hexp : v = ∑ k, g.inner (φ.symm y) v (b k) • b k := by
      conv_lhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      conv_rhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, hb,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc : ∀ k, g.inner (φ.symm y) v (b k) = a k m := fun k => by
      rw [← ha k, inner_chartPush_chartCoframe hφ hy]
    rw [symbolMatrix, ← hv, hexp]
    simp only [map_sum, map_smul, hc]
  have hpush : ∀ k, b k = ∑ m, a k m • chartPush φ y (EuclideanSpace.single m 1) := fun k => by
    rw [← ha k]
    conv_lhs => rw [← sum_apply_smul_single (a k)]
    simp only [map_sum, map_smul]
  rw [cliffordTwoForm_eq_sum β hb]
  congr 1
  set B := fun m l : Fin 4 =>
    β ![chartPush φ y (EuclideanSpace.single m 1), chartPush φ y (EuclideanSpace.single l 1)] with hB
  set N := fun k l : Fin 4 =>
    -((S.clifford i (φ.symm y) (b k))ᴴ * S.clifford i (φ.symm y) (b l)) with hN
  have hL : ∀ k l, β ![b k, b l] = ∑ m, ∑ m', a k m * a l m' * B m m' := fun k l => by
    conv_lhs => rw [hpush k, hpush l, ContinuousAlternatingMap.apply_pair_sum]
    simp [hB, smul_eq_mul]
  have hR : ∀ m m', -((S.symbolMatrix i φ m y)ᴴ * S.symbolMatrix i φ m' y) =
      ∑ k, ∑ l, (a k m * a l m') • N k l := fun m m' => by
    simp only [hsym, hN, conjTranspose_sum, conjTranspose_smul, star_trivial, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  calc ∑ k, ∑ l, β ![b k, b l] • N k l
      = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          (a p.1 q.1 * a p.2 q.2 * B q.1 q.2) • N p.1 p.2 := by
        simp only [Fintype.sum_prod_type, hL, Finset.sum_smul]
    _ = ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
          B q.1 q.2 • (a p.1 q.1 * a p.2 q.2) • N p.1 p.2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
          rw [smul_smul]; congr 1; ring
    _ = _ := by simp only [Fintype.sum_prod_type, hR, Finset.smul_sum, hB]

end SpincStructureFour

end Manifold
