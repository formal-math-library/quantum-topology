/-
Unit fields near compact sets.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState

/-!
# Unit fields

A field that has length one near a compact set need not have length one everywhere.  If the set lies
in a star-shaped chart, then a unit field agrees with it there.

## Main results

* `SeibergWitten.HeegaardPlug.exists_unit_field_eq`: the unit field.
* `SeibergWitten.HeegaardPlug.exists_unit_field_of_contMDiffAt`: the same near a point, for a field
  that is given there only.
* `SeibergWitten.HeegaardPlug.ExactField.codifferential_eq_zero`: exact fields have no divergence.
-/

open Filter Manifold Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

/-- **A unit field in a star-shaped chart** is near compact sets part of a global unit field. -/
theorem exists_unit_field_eq {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f)
    (h0 : 0 ∈ f.source) (hs : StarConvex ℝ 0 f.source) (h1 : ∀ y ∈ f.target, v y ⬝ᵥ v y = 1)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKf : K ⊆ f.source) :
    ∃ v' : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' ∧ (∀ y, v' y ⬝ᵥ v' y = 1) ∧
      ∀ p ∈ K, v' =ᶠ[𝓝 (f p)] v := by
  classical
  obtain ⟨L, hL, hKL, hLf⟩ := exists_compact_between hK f.open_source hKf
  obtain ⟨l, hl1, hl0, hl⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℂ × ℝ) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hl' : ContDiff ℝ ∞ l := l.contMDiff.contDiff
  -- the points move towards the centre of the chart
  let m (p : ℂ × ℝ) : ℂ × ℝ := l p • p
  have hm (p : ℂ × ℝ) (hp : p ∈ f.source) : m p ∈ f.source := by
    have h2 := hs hp (sub_nonneg.2 (hl p).2) (hl p).1 (sub_add_cancel 1 (l p))
    rwa [smul_zero, zero_add] at h2
  let v' (y : M) : Fin 3 → ℝ := if y ∈ f.target then v (f (m (f.symm y))) else v (f 0)
  have hv' (y : M) (hy : y ∈ f.target) : v' =ᶠ[𝓝 y] fun y => v (f (m (f.symm y))) :=
    eventually_of_mem (f.open_target.mem_nhds hy) fun y hy => if_pos hy
  refine ⟨v', fun y => ?_, fun y => ?_, fun p hp => ?_⟩
  · by_cases hy : y ∈ f.target
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hv' y hy)
      have h2 := hf.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds hy)
      exact hv.contMDiffAt.comp y ((hf.contMDiffOn.contMDiffAt
        (f.open_source.mem_nhds (hm _ (f.map_target hy)))).comp y
          ((hl'.smul contDiff_id).contMDiff.contMDiffAt.comp y h2))
    · have h2 : IsClosed (f '' L) := (hL.image_of_continuousOn (f.continuousOn.mono hLf)).isClosed
      refine (contMDiffAt_const (c := v (f 0))).congr_of_eventuallyEq ?_
      filter_upwards [h2.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hy (h ▸ f.map_source (hLf hp))]
        with x hx
      by_cases hxt : x ∈ f.target
      · have h3 : l (f.symm x) = 0 := hl0 _ fun h => hx ⟨_, h, f.right_inv hxt⟩
        simp only [v', m, if_pos hxt, h3, zero_smul]
      · exact if_neg hxt
  · by_cases hy : y ∈ f.target
    · simp only [v', if_pos hy]
      exact h1 _ (f.map_source (hm _ (f.map_target hy)))
    · simp only [v', if_neg hy]
      exact h1 _ (f.map_source h0)
  · have hp' := hKf hp
    have h2 : ∀ᶠ y in 𝓝 (f p), l (f.symm y) = 1 := by
      have h3 := f.continuousAt_symm (f.map_source hp')
      rw [ContinuousAt, f.left_inv hp'] at h3
      exact h3.eventually ((eventually_nhdsSet_iff_forall.1 hl1) p hp)
    filter_upwards [h2, f.open_target.mem_nhds (f.map_source hp')] with y hy hyt
    simp only [v', m, if_pos hyt, hy, one_smul, f.right_inv hyt]

/-- **A unit field near a star-shaped set** of a chart is part of a global unit field. -/
theorem exists_unit_field_eq_of_starConvex {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKf : K ⊆ f.source) (h0 : 0 ∈ K) (hs : StarConvex ℝ 0 K)
    (h1 : ∀ p ∈ K, ∀ᶠ y in 𝓝 (f p), v y ⬝ᵥ v y = 1) :
    ∃ v' : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' ∧ (∀ y, v' y ⬝ᵥ v' y = 1) ∧
      ∀ p ∈ K, v' =ᶠ[𝓝 (f p)] v := by
  have h2 : IsOpen {y | ∀ᶠ y in 𝓝 y, v y ⬝ᵥ v y = 1} := isOpen_setOfPred_eventually_nhds
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open (f.isOpen_inter_preimage h2)
    fun p hp => ⟨hKf hp, h1 p hp⟩
  let f' := f.restrOpen _ (Metric.isOpen_thickening (δ := δ) (E := K))
  have hf' : f'.source = Metric.thickening δ K := inter_eq_right.2 fun p hp => (hδK hp).1
  have hKf' : K ⊆ f'.source := hf' ▸ Metric.self_subset_thickening hδ K
  refine exists_unit_field_eq hv (f := f') ⟨hf.contMDiffOn.mono inter_subset_left,
    hf.contMDiffOn_symm.mono inter_subset_left⟩ (hKf' h0) ?_ (fun y hy => ?_) hK hKf'
  · rw [hf', ← add_ball_zero]
    simpa using hs.add ((convex_ball (0 : ℂ × ℝ) δ).starConvex (Metric.mem_ball_self hδ))
  · exact f'.right_inv hy ▸ (hδK (hf' ▸ f'.map_target hy)).2.self_of_nhds

/-- **A unit field near a point** is part of a global unit field. -/
theorem exists_unit_field_of_contMDiffAt [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    {v : M → Fin 3 → ℝ} {x : M}
    (hv : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1) :
    ∃ v' : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' ∧ (∀ y, v' y ⬝ᵥ v' y = 1) ∧
      v' =ᶠ[𝓝 x] v := by
  have hx : v x ⬝ᵥ v x = 1 := hv.self_of_nhds.2
  have h1 : Continuous fun a : Fin 3 → ℝ => a ⬝ᵥ v x := by
    simp only [dotProduct]
    fun_prop
  obtain ⟨K, hK, hKc, hKv⟩ := exists_mem_nhds_isClosed_subset
    (hv.and (hv.self_of_nhds.1.continuousAt.eventually (h1.continuousAt.eventually
      (lt_mem_nhds (hx.symm ▸ one_pos : 0 < v x ⬝ᵥ v x)))))
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 3) (n := (⊤ : ℕ∞)) (isClosed_singleton (x := x))
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hK))
  let w (y : M) : Fin 3 → ℝ := v x + χ y • (v y - v x)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w := fun y => by
    by_cases hy : y ∈ K
    · exact contMDiffAt_const.add (χ.contMDiff.contMDiffAt.smul
        ((hKv hy).1.1.sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := v x)).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz
      simp [w, hχ0 z hz]
  have hw0 (y : M) : 0 < w y ⬝ᵥ w y := by
    have h3 : w y ⬝ᵥ v x = 1 - χ y + χ y * (v y ⬝ᵥ v x) := by
      simp only [w, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul, hx]
      ring
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg (w y k)) fun h => ?_
    rw [dotProduct_self_eq_zero.1 h.symm, zero_dotProduct] at h3
    by_cases hy : y ∈ K
    · have h4 : χ y = 1 := le_antisymm (hχ y).2 (by
        linarith [mul_nonneg (hχ y).1 (hKv hy).2.le])
      rw [h4, one_mul, sub_self, zero_add] at h3
      exact (hKv hy).2.ne h3
    · rw [hχ0 y hy] at h3
      norm_num at h3
  have hww : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => w y ⬝ᵥ w y :=
    .sum fun k _ => (contMDiff_pi_space.1 hw k).mul (contMDiff_pi_space.1 hw k)
  refine ⟨fun y => (√(w y ⬝ᵥ w y))⁻¹ • w y, fun y => ?_, fun y => ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => (√s)⁻¹) (w y ⬝ᵥ w y) :=
      (Real.contDiffAt_sqrt (hw0 y).ne').inv (Real.sqrt_pos.2 (hw0 y)).ne'
    exact (h3.contMDiffAt.comp y hww.contMDiffAt).smul hw.contMDiffAt
  · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt (hw0 y).le, inv_mul_cancel₀ (hw0 y).ne']
  · rw [nhdsSet_singleton] at hχ1
    filter_upwards [hχ1, hv] with y hy hy1
    have h3 : w y = v y := by simp [w, hy]
    simp [h3, hy1.2]

/-- **A field that has length one near a point** agrees with a global unit field there. -/
theorem exists_unit_field_eventuallyEq [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {x : M} (h1 : ∀ᶠ y in 𝓝 x, v y ⬝ᵥ v y = 1) :
    ∃ v' : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' ∧ (∀ y, v' y ⬝ᵥ v' y = 1) ∧
      v' =ᶠ[𝓝 x] v :=
  exists_unit_field_of_contMDiffAt (h1.mono fun y hy => ⟨hv y, hy⟩)

/-- **Exact fields** have no divergence. -/
theorem ExactField.codifferential_eq_zero [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (E : ExactField o) (x : M) :
    FrameHodge.codifferential E.isFrame (fun k y => E.field y k) x = 0 :=
  curlField_eq_of_extDeriv_apply E.extDeriv_apply ▸
    codifferential_curlField E.isFrame E.isSmoothForm x

end SeibergWitten.HeegaardPlug
