import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Nonzero
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation

/-!
# Coefficients of fundamental cycles of three-manifolds

A chain made of given singular tetrahedra is a fundamental cycle for one choice of coefficients at
most, as far as the tetrahedra with a point of their own are concerned.
-/

noncomputable section

open Module Set
open scoped Manifold

namespace Canon

variable {M : Type} [TopologicalSpace M] {ι : Type*} [Fintype ι] {f g : ι → ℤ} {i : ι} {x : M}

/-- At a point on one simplex only, a sum of simplices agrees with that one term. -/
theorem isNullAway_sum_sub_single {n : ℕ} {τ : ι → SingularSimplex M n}
    (hx : ∀ j, j ≠ i → x ∉ range (τ j)) :
    IsNullAway {x} (∑ j, f j • (τ j).toChain - f i • (τ i).toChain) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine isNullAway_of_mem (sum_mem fun j hj ↦ zsmul_mem (toChain_mem_chainsOf ?_) _)
  intro y hy hyx
  exact hx j (Finset.mem_erase.1 hj).1 (mem_singleton_iff.1 hyx ▸ hy)

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {τ : ι → SingularSimplex M 3}

/-- A point on one tetrahedron only determines its coefficient in a fundamental cycle. -/
theorem IsFundamentalCycle.coefficient_eq
    (hf : IsFundamentalCycle o (∑ j, f j • (τ j).toChain))
    (hg : IsFundamentalCycle o (∑ j, g j • (τ j).toChain)) (hx : ∀ j, j ≠ i → x ∉ range (τ j)) :
    f i = g i := by
  obtain ⟨σ, s, hσ, hs⟩ := (hg.hasLocalOrientationClass (m := 2) x).congr
    (c' := g i • (τ i).toChain) (by
      simpa using (isNullAway_sum_sub_single (f := g) hx).neg)
  obtain ⟨a, ha⟩ := (((hf.hasLocalOrientationClass (m := 2) x).isNullAway_sub
    BoundarylessManifold.isInteriorPoint (hg.hasLocalOrientationClass x)).sub
      (isNullAway_sum_sub_single (f := f) hx)).add
      (isNullAway_sum_sub_single (f := g) hx)
  obtain ⟨b, hb⟩ := hs
  have hse : s = 1 ∨ s = -1 := by
    obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> simp
  by_contra hne
  refine hσ.not_isNullAway_zsmul (k := (f i - g i) * s)
    (mul_ne_zero (sub_ne_zero.2 hne) (by rcases hse with rfl | rfl <;> norm_num))
    ⟨g i • a - (f i - g i) • b, ?_⟩
  have hmem := sub_mem (zsmul_mem ha (g i)) (zsmul_mem hb (f i - g i))
  simp only [zsmul_sub, zsmul_add, ← map_zsmul, ← mul_zsmul] at hmem
  rw [map_sub]
  convert hmem using 1
  simp only [sub_zsmul, mul_comm (g i) (f i), sub_mul]
  abel

end Canon

end
