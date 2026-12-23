import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# An open embedding of space from maps of its two half spaces

Let two sets `U`, `V` of a three-manifold receive continuous injective maps of the lower and the
upper half of a neighbourhood of the origin, equal on the plane between them and meeting the other
set there only. Glued and pulled back to all of space they are an open embedding in which `U` and
`V` are the two half spaces.

## Main results

* `Canon.exists_openEmbedding_of_halves`
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Maps of the two halves of a neighbourhood of the origin into `U` and `V`, equal on the plane
between and meeting the other set there only, glue to an open embedding of space with `U` and `V`
as its half spaces, which agrees with the lower map on the axes of the plane up to positive
reparametrisations. -/
theorem exists_openEmbedding_of_halves {U V : Set M} {A B : EuclideanSpace ℝ (Fin 3) → M}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : W ∈ 𝓝 0)
    (hA : ContinuousOn A (W ∩ {v | v 2 ≤ 0})) (hAi : InjOn A (W ∩ {v | v 2 ≤ 0}))
    (hB : ContinuousOn B (W ∩ {v | 0 ≤ v 2})) (hBi : InjOn B (W ∩ {v | 0 ≤ v 2}))
    (hAU : ∀ v ∈ W, v 2 ≤ 0 → A v ∈ U ∧ (A v ∈ V ↔ v 2 = 0))
    (hBV : ∀ v ∈ W, 0 ≤ v 2 → B v ∈ V ∧ (B v ∈ U ↔ v 2 = 0))
    (hAB : ∀ v ∈ W, v 2 = 0 → A v = B v) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧
      φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} ∧ φ 0 = A 0 ∧
      ∀ i : Fin 3, i ≠ 2 → ∀ᶠ r : ℝ in 𝓝 0, ∃ s, φ (EuclideanSpace.single i s) =
        A (EuclideanSpace.single i r) ∧ (0 < r → 0 < s) ∧ (r < 0 → s < 0) := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  set q := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) ε
  have hqball : ∀ v, q v ∈ ball 0 ε := fun v => by
    have h := q.map_source (x := v) (by simp [q])
    rwa [show q.target = ball 0 ε from OpenPartialHomeomorph.univBall_target _ hε] at h
  have hqinj : Function.Injective q := fun v w e => q.injOn (by simp [q]) (by simp [q]) e
  have hqc : Continuous q := OpenPartialHomeomorph.continuous_univBall _ _
  have hqk : ∀ v, ∃ k > (0 : ℝ), q v = k • v := fun v => ⟨ε * (√(1 + ‖v‖ ^ 2))⁻¹, by positivity, by
    simp [q, OpenPartialHomeomorph.univBall, dif_pos hε, OpenPartialHomeomorph.univUnitBall,
      OpenPartialHomeomorph.unitBallBall, smul_smul]⟩
  have hsign : ∀ v, (q v 2 ≤ 0 ↔ v 2 ≤ 0) ∧ (q v 2 = 0 ↔ v 2 = 0) ∧ (0 ≤ q v 2 ↔ 0 ≤ v 2) :=
    fun v => by
    obtain ⟨k, hk, e⟩ := hqk v
    simp [e, hk.ne', mul_nonpos_iff, mul_nonneg_iff, hk.not_ge, hk.le]
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun v => if v 2 ≤ 0 then A (q v) else B (q v)
  have hz : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hφc : Continuous φ := by
    refine continuous_if (fun v hv => ?_) ?_ ?_
    · exact hAB _ (hεW (hqball v))
        ((hsign v).2.1.2 (frontier_le_subset_eq hz continuous_const hv))
    · exact hA.comp hqc.continuousOn fun v hv => ⟨hεW (hqball v), (hsign v).1.2
        ((isClosed_le hz continuous_const).closure_eq.subset hv)⟩
    · refine hB.comp hqc.continuousOn fun v hv => ⟨hεW (hqball v), (hsign v).2.2.2 ?_⟩
      exact closure_lt_subset_le continuous_const hz (by simpa only [not_le] using hv)
  have hA' : ∀ v, v 2 ≤ 0 → φ v = A (q v) := fun v h => if_pos h
  have hB' : ∀ v, 0 ≤ v 2 → φ v = B (q v) := fun v h => by
    rcases h.eq_or_lt with h' | h'
    · rw [hA' v h'.ge, hAB _ (hεW (hqball v)) ((hsign v).2.1.2 h'.symm)]
    · exact if_neg h'.not_ge
  have hU : φ ⁻¹' U = {v | v 2 ≤ 0} := by
    ext v
    refine ⟨fun hv => le_of_not_gt fun h : 0 < v 2 => h.ne' ?_, fun h => ?_⟩
    · have hb := hBV _ (hεW (hqball v)) ((hsign v).2.2.2 h.le)
      rw [mem_preimage, hB' v h.le, hb.2] at hv
      exact (hsign v).2.1.1 hv
    · rw [mem_preimage, hA' v h]
      exact (hAU _ (hεW (hqball v)) ((hsign v).1.2 h)).1
  have hV : φ ⁻¹' V = {v | 0 ≤ v 2} := by
    ext v
    refine ⟨fun hv => le_of_not_gt fun h : v 2 < 0 => h.ne ?_, fun h => ?_⟩
    · have ha := hAU _ (hεW (hqball v)) ((hsign v).1.2 h.le)
      rw [mem_preimage, hA' v h.le, ha.2] at hv
      exact (hsign v).2.1.1 hv
    · rw [mem_preimage, hB' v h]
      exact (hBV _ (hεW (hqball v)) ((hsign v).2.2.2 h)).1
  have hφi : Function.Injective φ := fun v w e => by
    have hh : ∀ v w, φ v = φ w → v 2 ≤ 0 → w 2 ≤ 0 := fun v w e h => by
      have : v ∈ φ ⁻¹' U := hU.symm ▸ h
      rw [mem_preimage, e] at this
      exact (Set.ext_iff.1 hU w).1 this
    rcases le_or_gt (v 2) 0 with h | h
    · have h' := hh v w e h
      rw [hA' v h, hA' w h'] at e
      exact hqinj (hAi ⟨hεW (hqball v), (hsign v).1.2 h⟩ ⟨hεW (hqball w), (hsign w).1.2 h'⟩ e)
    · have h' : 0 ≤ w 2 := (lt_of_not_ge fun hw => h.not_ge (hh w v e.symm hw)).le
      rw [hB' v h.le, hB' w h'] at e
      exact hqinj (hBi ⟨hεW (hqball v), (hsign v).2.2.2 h.le⟩
        ⟨hεW (hqball w), (hsign w).2.2.2 h'⟩ e)
  refine ⟨φ, .of_continuous_injective_isOpenMap hφc hφi (isOpenMap_of_injective_interior
    (n := 3) (fun x => by rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial)
    (fun x => by rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial) hφc hφi), hU, hV, ?_,
    fun i hi => ?_⟩
  · rw [hA' 0 (by simp)]
    simp [q, OpenPartialHomeomorph.univBall_apply_zero]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr
  have hrb : EuclideanSpace.single i r ∈ q.target := by
    rw [show q.target = ball 0 ε from OpenPartialHomeomorph.univBall_target _ hε]
    simpa using hr
  obtain ⟨k, hk, e⟩ := hqk (q.symm (EuclideanSpace.single i r))
  rw [q.right_inv hrb] at e
  have hv : q.symm (EuclideanSpace.single i r) = EuclideanSpace.single i (r / k) := by
    have h := congrArg (k⁻¹ • ·) e
    simp only [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at h
    rw [← h]
    ext j
    by_cases hj : j = i <;> simp [hj, div_eq_inv_mul]
  refine ⟨r / k, ?_, fun h => div_pos h hk, fun h => div_neg_of_neg_of_pos h hk⟩
  rw [← hv, hA' _ (by rw [hv]; simp [hi.symm]), q.right_inv hrb]

end Canon

end
