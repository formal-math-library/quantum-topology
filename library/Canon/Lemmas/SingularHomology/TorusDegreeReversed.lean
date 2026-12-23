import Canon.Lemmas.SingularHomology.TorusDegree

/-!
# Reversed coordinates at a point of the torus

A chart at the origin of the torus `ℝ^(m+1) / ℤ^(m+1)` in which every coordinate is reversed has
the local class `(-1)^(m+1)` times that of the chart of the parametrisation.  So in odd
dimension no functional takes the value `1` on both: a normalisation by the reversed coordinates
is another orientation.

## Main results

* `Manifold.FlatTorus.localClass_reversed`: the sign of the reversed chart.
* `Manifold.FlatTorus.apply_localClass_reversed_one`: in dimension one a functional that is `1`
  on the standard class is `-1` on the reversed one.
-/

open Set Filter
open scoped Topology

namespace Manifold.FlatTorus

open AlgebraicTopology

/-- The local class of a chart at the origin that reverses every coordinate is `(-1)^(m+1)` times
that of the standard chart. -/
theorem localClass_reversed (m : ℕ) (c : ZeroSetChart (FlatTorus (m + 1)) (Fin (m + 1) → ℝ))
    (h0 : (0 : FlatTorus (m + 1)) ∈ c.nhd) (hZ : c.zeroSet ⊆ {0})
    (hrev : ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ), ∀ hy : param 0 y ∈ c.nhd,
      c.toMap ⟨param 0 y, hy⟩ = -y) :
    (c.localClass ℤ (m + 1)).hom (torusClass (m + 1)) =
      (-1 : ℤ) ^ (m + 1) • ((ZeroSetChart.coordChart (param 0)
        (isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom (torusClass (m + 1)) := by
  obtain ⟨ε, hε⟩ := exists_localClass_eq_sum_signs m
  refine ε.injective ?_
  rw [map_zsmul]
  have hstd : ε (((ZeroSetChart.coordChart (param 0) (isOpenEmbedding_param 0)).localClass ℤ
      (m + 1)).hom (torusClass (m + 1))) = 1 := by
    refine (hε _ Unit (fun _ => 0) (fun _ _ _ => rfl)
      (fun _ => show (0 : FlatTorus (m + 1)) ∈ range (param 0) from ⟨0, param_zero _⟩)
      (fun x hx => ?_) (fun _ _ => 1) fun i => ?_).trans (by simp)
    · rw [ZeroSetChart.zeroSet_coordChart] at hx
      exact ⟨(), ((Set.mem_singleton_iff.1 hx).trans (param_zero _)).symm⟩
    · refine Filter.Eventually.of_forall fun y hy j hj => ?_
      rw [congrFun (ZeroSetChart.coordChart_toMap_apply (param 0)
        (isOpenEmbedding_param 0) y hy) j]
      simpa using mul_self_pos.2 hj
  rw [hstd, smul_eq_mul, mul_one]
  refine (hε c Unit (fun _ => 0) (fun _ _ _ => rfl) (fun _ => h0)
    (fun x hx => ⟨(), (hZ hx).symm⟩) (fun _ _ => -1) fun i => ?_).trans (by simp)
  filter_upwards [hrev] with y hy hmem j hj
  rw [hy hmem]
  simpa using mul_self_pos.2 hj

/-- In dimension one a functional with the value `1` on the standard class has the value `-1` on
the class of the reversed chart. -/
theorem apply_localClass_reversed_one
    (L : relativeHomology ℤ (univ : Set (Fin 1 → ℝ)) ({0}ᶜ : Set (Fin 1 → ℝ))
      (subset_univ _) 1 →ₗ[ℤ] ℤ)
    (hL : L (((ZeroSetChart.coordChart (param 0) (isOpenEmbedding_param 0)).localClass ℤ 1).hom
      (torusClass 1)) = 1)
    (c : ZeroSetChart (FlatTorus 1) (Fin 1 → ℝ)) (h0 : (0 : FlatTorus 1) ∈ c.nhd)
    (hZ : c.zeroSet ⊆ {0})
    (hrev : ∀ᶠ y in 𝓝 (0 : Fin 1 → ℝ), ∀ hy : param 0 y ∈ c.nhd,
      c.toMap ⟨param 0 y, hy⟩ = -y) :
    L ((c.localClass ℤ 1).hom (torusClass 1)) = -1 := by
  rw [localClass_reversed 0 c h0 hZ hrev, map_zsmul, hL]
  rfl

end Manifold.FlatTorus
