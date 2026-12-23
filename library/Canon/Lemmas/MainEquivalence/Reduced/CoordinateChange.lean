import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# Coordinates of a representation and the bundles of a torsor

A change of coordinates of a representation gives isomorphic bundles for each family of torsors on a
curve, so their first cohomologies vanish together.

## Main results

* `HopfAlgebra.AffineTorsor.vecMul_mem_rows`: the map of sections.
* `ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_of_mul_eq`: the first cohomology.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra Matrix
open ClassicalLanglands.Picard (TwoChartCurve)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c c' : Fin n → Fin n → H}
  {A A' : Matrix (Fin n) (Fin n) k}

/-- A change of coordinates of a representation carries the sections of its bundles. -/
theorem HopfAlgebra.AffineTorsor.vecMul_mem_rows {B : Type u} [CommRing B] [Algebra k B]
    (P : AffineTorsor k H B)
    (h : Matrix.of c * A.map (algebraMap k H) = A.map (algebraMap k H) * Matrix.of c')
    {v : Fin n → P} (hv : v ∈ P.rows c) : v ᵥ* A.map (algebraMap k P) ∈ P.rows c' := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have hv' := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv
  have h' (l) := congrFun (congrFun h l) j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, ← Algebra.commutes,
    ← Algebra.smul_def] at h'
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def,
    map_sum, map_smul, hv', Finset.smul_sum, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul',
    ← TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.tmul_sum, h']
  simp only [TensorProduct.tmul_sum]
  exact Finset.sum_comm

/-- If the first cohomology vanishes in some coordinates, it does in all. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_of_mul_eq {C : TwoChartCurve k}
    {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R)
    (h : Matrix.of c * A.map (algebraMap k H) = A.map (algebraMap k H) * Matrix.of c')
    (hA : A * A' = 1) {m : ℤ} (hT : Function.Surjective (T.cech c' m)) :
    Function.Surjective (T.cech c m) := fun z ↦ by
  have hA' (R : Type u) [CommRing R] [Algebra k R] :
      A.map (algebraMap k R) * A'.map (algebraMap k R) = 1 := by
    rw [← Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)]
  have h' : Matrix.of c' * A'.map (algebraMap k H) = A'.map (algebraMap k H) * Matrix.of c := by
    have h0 := mul_eq_one_comm.1 (hA' H)
    rw [← one_mul (Matrix.of c'), ← h0, mul_assoc _ _ (Matrix.of c'), ← h, mul_assoc, mul_assoc,
      hA', mul_one]
  obtain ⟨⟨x, y⟩, hxy⟩ := hT ⟨_, T.P.vecMul_mem_rows h z.2⟩
  refine ⟨(⟨_, T.P₀.vecMul_mem_rows h' x.2⟩, ⟨_, T.P₁.vecMul_mem_rows h' y.2⟩), Subtype.ext ?_⟩
  refine Eq.trans (b := ((T.cech c' m (x, y) : T.P.rows c') : Fin n → T.P) ᵥ*
    A'.map (algebraMap k T.P)) ?_ ?_
  · ext j
    simp [cech, AffineTorsor.Hom.mapRows, Matrix.vecMul, dotProduct, sub_mul,
      Finset.smul_sum]
  · rw [hxy, Matrix.vecMul_vecMul, hA', Matrix.vecMul_one]

end
