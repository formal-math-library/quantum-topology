/-
Existence of tangent data with prescribed values near a closed set.
-/
import Canon.Lemmas.Manifold.Pontryagin.BundleData
import Canon.Lemmas.Manifold.Pontryagin.Cutoff

/-!
# Every compact manifold has tangent data

The tangent bundle of a compact manifold is a direct summand of a trivial bundle: the coordinates
in finitely many charts, cut off by a partition of unity, inject it and are inverted by the
cut-off inverse coordinates.  A smooth injection with a smooth left inverse given on an open set
is continued from any closed subset of it.

## Main results

* `Manifold.exists_tangentData_eq_of_isClosed`: data continuing given ones from a closed set.
* `Manifold.nonempty_tangentData`: data exist.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Tangent data continuing given ones.**  If `Φ` injects the tangent spaces at the points of
the open set `U` into `V` and `Ψ` is a left inverse, both smooth, then there are data with fibre
`V × Eⁿ` which are `Φ` and `Ψ` in the first factor near a given closed subset of `U`. -/
theorem exists_tangentData_eq_of_isClosed {U C : Set M} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) {Φ : M → E →L[ℝ] V} {Ψ : M → V →L[ℝ] E}
    (hΦ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞
      (fun y => (Φ y).comp (tangentCoordChange I x y y)) x)
    (hΨ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, V →L[ℝ] E) ∞
      (fun y => (tangentCoordChange I y x y).comp (Ψ y)) x)
    (hΨΦ : ∀ x ∈ U, ∀ v, Ψ x (Φ x v) = v) :
    ∃ (n : ℕ) (D : TangentData I M (V × (Fin n → E))), ∀ᶠ x in 𝓝ˢ C,
      D.incl x = (ContinuousLinearMap.inl ℝ V (Fin n → E)).comp (Φ x) ∧
      D.proj x = (Ψ x).comp (ContinuousLinearMap.fst ℝ V (Fin n → E)) := by
  classical
  obtain ⟨t, ht⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun c : M => (extChartAt I c).source) isOpen_extChartAt_source
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  let c : Fin t.card → M := fun k => (t.equivFin.symm k : M)
  have hcov : univ ⊆ ⋃ k, (extChartAt I (c k)).source := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨t.equivFin ⟨i, hi⟩, by simpa [c] using hxi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun k => (extChartAt I (c k)).source) (fun k => isOpen_extChartAt_source (c k)) hcov
  obtain ⟨χ, hχ, hχU, hχ1⟩ := exists_contMDiff_cutoff (I := I) hC hU hCU
  obtain ⟨W, hW, hCW, hW1⟩ : ∃ W, IsOpen W ∧ C ⊆ W ∧ ∀ x ∈ W, χ x = 1 :=
    (eventually_nhdsSet_iff_exists).1 hχ1
  obtain ⟨χ', hχ', hχ'W, hχ'1⟩ := exists_contMDiff_cutoff (I := I) hC hW hCW
  obtain ⟨η, hη, hηU, hη1⟩ := exists_contMDiff_cutoff (I := I) (isClosed_tsupport χ) hU hχU
  choose g hg hgU hg1 using fun k => exists_contMDiff_cutoff (I := I)
    (isClosed_tsupport (f k)) (isOpen_extChartAt_source (c k)) (hf k)
  have hηχ : ∀ x, η x * χ x = χ x := fun x => by
    by_cases hx : x ∈ tsupport χ
    · rw [hη1.self_of_nhdsSet x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hχχ' : ∀ x, (1 - χ' x) * (1 - χ x) = 1 - χ x := fun x => by
    by_cases hx : x ∈ W
    · rw [hW1 x hx, sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχ'W h), sub_zero, one_mul]
  let J : Fin t.card → M → E →L[ℝ] E := fun k x =>
    ((1 - χ x) * f k x) • tangentCoordChange I x (c k) x
  let L : Fin t.card → M → E →L[ℝ] E := fun k x =>
    ((1 - χ' x) * g k x) • tangentCoordChange I (c k) x x
  have hsum : ∀ x v, ∑ k, L k x (J k x v) = (1 - χ x) • v := fun x v => by
    have h1 : ∀ k, L k x (J k x v) = ((1 - χ x) * f k x) • v := fun k => by
      by_cases hx : x ∈ tsupport (f k)
      · have hs : x ∈ (extChartAt I (c k)).source := hf k hx
        simp only [J, L, smul_apply, map_smul, smul_smul]
        rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hs⟩, mem_extChartAt_source x⟩,
          tangentCoordChange_self (mem_extChartAt_source x), (hg1 k).self_of_nhdsSet x hx, mul_one]
        conv_lhs => rw [mul_right_comm, mul_comm (1 - χ x) (1 - χ' x), hχχ' x]
      · simp [J, image_eq_zero_of_notMem_tsupport hx]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_smul, ← Finset.mul_sum]
    congr 1
    rw [← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ x), mul_one]
  let incl : M → E →L[ℝ] V × (Fin t.card → E) := fun x =>
    (χ x • Φ x).prod (ContinuousLinearMap.pi fun k => J k x)
  let proj : M → V × (Fin t.card → E) →L[ℝ] E := fun x =>
    (η x • Ψ x).comp (ContinuousLinearMap.fst ℝ V _) +
      ∑ k, ((L k x).comp (ContinuousLinearMap.proj k)).comp (ContinuousLinearMap.snd ℝ V _)
  refine ⟨t.card, ⟨incl, proj, fun x v => ?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · have hv : η x • Ψ x (χ x • Φ x v) = χ x • v := by
      rw [map_smul, smul_smul, hηχ]
      by_cases hx : x ∈ tsupport χ
      · rw [hΨΦ x (hχU hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [incl, proj, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, smul_apply,
      sum_apply, hv, hsum]
    rw [← add_smul, add_sub_cancel, one_smul]
  · have h0 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞
        (fun y => χ y • (Φ y).comp (tangentCoordChange I x y y)) x :=
      contMDiffAt_smul_of_tsupport (hχ x) fun hx => hΦ x (hχU hx)
    have hk : ∀ k, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y => ((1 - χ y) * f k y) •
        (tangentCoordChange I y (c k) y).comp (tangentCoordChange I x y y)) x := fun k =>
      contMDiffAt_smul_of_tsupport ((contMDiffAt_const.sub (hχ x)).mul ((f k).contMDiff x))
        fun hx => contMDiffAt_coordChange_comp (hf k (tsupport_mul_subset_right hx))
    have heq : (fun y => (incl y).comp (tangentCoordChange I x y y)) = fun y =>
        (ContinuousLinearMap.inl ℝ V (Fin t.card → E)).comp
          (χ y • (Φ y).comp (tangentCoordChange I x y y)) +
        ∑ k, ((ContinuousLinearMap.inr ℝ V (Fin t.card → E)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin t.card => E) k)).comp
            (((1 - χ y) * f k y) •
              (tangentCoordChange I y (c k) y).comp (tangentCoordChange I x y y)) :=
      funext fun y => ContinuousLinearMap.ext fun v => by
        simp only [incl, J, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.single_apply]
        refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact (contMDiffAt_const.clm_comp h0).add
      (ContMDiffAt.sum fun k _ => contMDiffAt_const.clm_comp (hk k))
  · have h0 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] E) ∞
        (fun y => η y • (tangentCoordChange I y x y).comp (Ψ y)) x :=
      contMDiffAt_smul_of_tsupport (hη x) fun hx => hΨ x (hηU hx)
    have hk : ∀ k, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y => ((1 - χ' y) * g k y) •
        (tangentCoordChange I y x y).comp (tangentCoordChange I (c k) y y)) x := fun k =>
      contMDiffAt_smul_of_tsupport ((contMDiffAt_const.sub (hχ' x)).mul (hg k x))
        fun hx => contMDiffAt_comp_coordChange (hgU k (tsupport_mul_subset_right hx))
    have heq : (fun y => (tangentCoordChange I y x y).comp (proj y)) = fun y =>
        (η y • (tangentCoordChange I y x y).comp (Ψ y)).comp (ContinuousLinearMap.fst ℝ V _) +
        ∑ k, (((1 - χ' y) * g k y) •
              (tangentCoordChange I y x y).comp (tangentCoordChange I (c k) y y)).comp
          ((ContinuousLinearMap.proj k : (Fin t.card → E) →L[ℝ] E).comp
            (ContinuousLinearMap.snd ℝ V (Fin t.card → E))) :=
      funext fun y => ContinuousLinearMap.ext fun w => by
        simp [proj, L]
    rw [heq]
    exact (h0.clm_comp contMDiffAt_const).add
      (ContMDiffAt.sum fun k _ => (hk k).clm_comp contMDiffAt_const)
  · filter_upwards [hχ1, hχ'1, eventually_nhdsSet_iff_exists.2
      ⟨W, hW, hCW, fun x hx => hη1.self_of_nhdsSet x
        (subset_tsupport χ (by simp [Function.mem_support, hW1 x hx]))⟩] with x h1 h1' h2
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
    · simp [incl, J, h1]
      rfl
    · simp [proj, L, h1', h2]

/-- **Tangent data exist** on a compact manifold. -/
theorem nonempty_tangentData (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] :
    ∃ n : ℕ, Nonempty (TangentData I M (ℝ × (Fin n → E))) := by
  obtain ⟨n, D, -⟩ := exists_tangentData_eq_of_isClosed (I := I) (M := M) (V := ℝ)
    (U := ∅) (C := ∅) isOpen_empty isClosed_empty Subset.rfl (Φ := 0) (Ψ := 0)
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
  exact ⟨n, ⟨D⟩⟩

end Manifold

end
