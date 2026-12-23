/-
Solutions at all times are near the vacuum where the zeros are far away, with uniform bounds.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.MovingPath.Vacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.NearIdentity

/-!
# The vacuum at all times

The zeros of a solution are near those of a section with bounded derivatives. Where this section is
not small the solution is near the vacuum, at all times, with the same constants.

## Main results

* `SeibergWitten.MovingPath.exists_nhds_norm_sub_le`: functions with bounded derivatives at near
  points.
* `SeibergWitten.MovingPath.exists_vacuum_near`: the vacuum near a point.
* `SeibergWitten.MovingPath.exists_vacuum_over`: **the vacuum at all times**.
-/

open Filter FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (HasBoundedDerivs exists_ambient)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- Functions with bounded derivatives have a bound of the first derivatives. -/
theorem exists_derivSize_one_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
    (hf : HasBoundedDerivs e f) : ∃ M, ∀ t y, derivSize e 1 f t y ≤ M := by
  obtain ⟨B, hB⟩ := hf.exists_norm_le []
  choose K hK using fun k => hf.exists_norm_le [k]
  refine ⟨B + (K 0 + ∑ k : Fin 3, K k.succ), fun t y => add_le_add (hB t y) ?_⟩
  rw [Fintype.sum_option]
  refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
  · exact (congrArg norm (VortexSurface.pathDeriv_unit_zero f t y)).symm.trans_le (hK 0 t y)
  · exact (congrArg norm (VortexSurface.pathDeriv_unit_succ f t y k)).symm.trans_le (hK _ t y)

/-- Functions whose first derivatives have the bound `M` at near points, for all times. -/
theorem exists_nhds_norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (M : ℝ) (x : Y) {ε : ℝ}
    (hε : 0 < ε) : ∃ N ∈ 𝓝 x, ∃ η > 0, ∀ f : ℝ → Y → V, IsSmoothFunctionFamily f →
      (∀ t y, derivSize e 1 f t y ≤ M) → ∀ s t, |t - s| ≤ η → ∀ y ∈ N, ‖f t y - f s x‖ ≤ ε := by
  have : Nonempty Y := ⟨x⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨C, hC, h1⟩ := A.exists_norm_apply_sub_le (W := V)
  have h2 : ∀ᶠ y in 𝓝 x, C * M * ‖A.emb y - A.emb x‖ < ε / 2 := by
    have h3 : Continuous fun y => C * M * ‖A.emb y - A.emb x‖ :=
      continuous_const.mul (A.contMDiff_emb.continuous.sub continuous_const).norm
    exact h3.continuousAt.eventually_lt_const (by simpa using half_pos hε)
  refine ⟨_, h2, ε / 2 / (|M| + 1), by positivity, fun f hf hM s t hst y hy => ?_⟩
  have h3 (i : Option (Fin 3)) (t : ℝ) (y : Y) : ‖pathDeriv e i f t y‖ ≤ M :=
    (derivSize_pathDeriv_le 0 f i t y).trans (hM t y)
  have h4 := h1 (f t) M (hf.contMDiff t) (fun y => ⟨(norm_le_derivSize 1 f t y).trans (hM t y),
    fun i => h3 (some i) t y⟩) y x
  have h5 : ‖f t x - f s x‖ ≤ M * ‖t - s‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun s => f s x)
      (fun t _ => hf.differentiableAt x t) (fun t _ => h3 none t x) (mem_univ s) (mem_univ t)
  have h6 : M * ‖t - s‖ ≤ ε / 2 := by
    refine (mul_le_mul ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) hst
      (abs_nonneg _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have h7 := norm_add_le (f t y - f t x) (f t x - f s x)
  rw [sub_add_sub_cancel] at h7
  linarith [hy.out]

variable [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {O K : Set Y} {σ : ℝ → Y → ℍ[ℝ]}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **The vacuum near a point** at a time, if the solution is not small near it. Over the empty set
`IsLineOver` is the bound of the energy. -/
theorem exists_vacuum_near (D E : ℝ) {x : Y} {N : Set Y} (hN : N ∈ 𝓝 x) {η : ℝ} (hη : 0 < η) :
    ∃ A ∈ 𝓝 x, A ⊆ N ∧ ∃ κ, 1 ≤ κ ∧ ∀ l v r z t, κ ≤ r → IsLineOver he u ∅ D E l v r z →
      (∀ s, |s - t| ≤ η → ∀ y ∈ N, IsFieldAt e D l v s y ∧ IsPathAt he u l v r z s y ∧
        4 * defect l z s y ≤ l s y) → ∀ y ∈ A, IsBoundedAt he u l v κ r z t y ∧
          r * |defect l z t y| ≤ κ ∧
            gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ κ := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨B, hB, hBN, hBc⟩ := local_compact_nhds hN
  obtain ⟨A, hA, hAB, hAc⟩ := local_compact_nhds (interior_mem_nhds.2 hB)
  have hAN := (hAB.trans interior_subset).trans hBN
  obtain ⟨κ, hκ, h1⟩ := exists_vacuum_inside (he := he) (u := u) hdir hn D |E|
    ((isCompact_Icc (a := -η) (b := η)).prod hBc) ((isCompact_singleton (x := (0 : ℝ))).prod hAc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono (by simpa using hη) hAB)
  refine ⟨A, hA, hAN, κ, hκ, fun l v r z t hr hz h y hy => ?_⟩
  have hr1 : 1 ≤ r := hκ.trans hr
  have h2 := h1 (fun s => l (s + t)) (fun s => v (s + t)) r (fun s => z (s + t)) hr
    (fun p hp => ?_) ?_ (0, y) ⟨rfl, hy⟩
  · obtain ⟨h4, h5, -, h6, -⟩ := h2
    have h7 := h4.of_comp_add_const
      ((zero_add t).symm ▸ (h t (by simpa using hη.le) y (hAN hy)).2.1)
    have h8 := (gradientNorm_comp_add_const (he := he) (u := u) (fun t => (z t).1)
      (fun t => (z t).2) t 0 y).symm.trans_le h6
    rw [zero_add] at h7 h8
    exact ⟨h7, by simpa [defect] using h5, h8⟩
  · obtain ⟨h4, h5, h6⟩ := h (p.1 + t) (by simpa using abs_le.2 hp.1) p.2 (hBN hp.2)
    exact ⟨h4.comp_add_const t, h5.comp_add_const t, h6⟩
  · refine ((hz.comp_add_const t).setIntegral_le (by linarith) (isCompact_Icc.prod hBc)).1.trans ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self E) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 two_ne_zero) (abs_nonneg E))

/-- **The vacuum at all times**, where the section `σ` is not small. -/
theorem exists_vacuum_over (D E : ℝ) {δ : ℝ} (hδ : 0 < δ) (hσ : HasBoundedDerivs e σ)
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      IsLineOver he u O D E l v r z →
      (∀ t, ∀ y ∈ O, δ ≤ 2 * ‖σ t y‖ → 4 * defect l z t y ≤ l t y) →
      ∀ t, ∀ y ∈ K, δ ≤ ‖σ t y‖ → IsBoundedAt he u l v κ r z t y ∧
        r * |defect l z t y| ≤ κ ∧
          gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ κ := by
  refine hK.induction_on (p := fun K => ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      IsLineOver he u O D E l v r z →
      (∀ t, ∀ y ∈ O, δ ≤ 2 * ‖σ t y‖ → 4 * defect l z t y ≤ l t y) →
      ∀ t, ∀ y ∈ K, δ ≤ ‖σ t y‖ → IsBoundedAt he u l v κ r z t y ∧
        r * |defect l z t y| ≤ κ ∧
          gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ κ)
    ⟨1, le_rfl, by simp⟩ (fun S S' hS ⟨κ, hκ, h⟩ => ⟨κ, hκ, fun l v r z hr hz hs t y hy =>
      h l v r z hr hz hs t y (hS hy)⟩) ?_ fun x hx => ?_
  · rintro S S' ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩
    refine ⟨max κ κ', hκ.trans (le_max_left _ _), fun l v r z hr hz hs t y hy hyσ => ?_⟩
    have hr0 : 0 < r := by linarith [le_max_left κ κ']
    rcases hy with hy | hy
    · obtain ⟨h1, h2, h3⟩ := h l v r z ((le_max_left _ _).trans hr) hz hs t y hy hyσ
      exact ⟨h1.mono (le_max_left _ _) hr0, h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := h' l v r z ((le_max_right _ _).trans hr) hz hs t y hy hyσ
      exact ⟨h1.mono (le_max_right _ _) hr0, h2.trans (le_max_right _ _),
        h3.trans (le_max_right _ _)⟩
  obtain ⟨M, hM⟩ := exists_derivSize_one_le hσ
  obtain ⟨N, hN, η, hη, h1⟩ := exists_nhds_norm_sub_le (V := ℍ[ℝ]) he M x
    (by positivity : 0 < δ / 4)
  obtain ⟨A, hA, hAN, κ, hκ, h2⟩ := exists_vacuum_near (he := he) (u := u) hdir hn D E
    (inter_mem hN (hO.mem_nhds (hKO hx))) hη
  refine ⟨A, mem_nhdsWithin_of_mem_nhds hA, κ, hκ, fun l v r z hr hz hs t y hy hyσ =>
    h2 l v r z t hr ⟨hz.smooth, by simp, by simp, hz.integral_le⟩ (fun s hst q hq =>
      ⟨hz.isFieldAt _ _ hq.2, hz.isPathAt _ _ hq.2, hs _ _ hq.2 ?_⟩) y hy⟩
  have h3 := h1 σ hσ.contMDiff hM t s hst q hq.1
  have h4 := h1 σ hσ.contMDiff hM t t (by simpa using hη.le) y (hAN hy).1
  have h5 := norm_sub_le (σ t y - σ t x) (σ s q - σ t x)
  rw [sub_sub_sub_cancel_right] at h5
  linarith [norm_le_norm_sub_add (σ t y) (σ s q)]

end SeibergWitten.MovingPath
