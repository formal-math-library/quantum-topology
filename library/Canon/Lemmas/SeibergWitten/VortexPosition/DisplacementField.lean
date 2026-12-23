/-
The displacement of subsets near a holomorphic curve, as a normal field of the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedChart
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetChart

/-!
# The displacement as a normal field

If subsets of the product of the line with a three-manifold are nearly graphs over holomorphic
curves, in coordinates near each point of the limit, the limits of these functions, divided by the
distances, are one bounded normal field of the limit curve.

## Main results

* `SeibergWitten.VortexPosition.exists_displacementField`
-/

open Complex Filter Function Metric SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {N : ℕ}
  {ι : Y → EuclideanSpace ℝ (Fin N)} {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ}
  {Z S : ℕ → Set (ℝ × Y)} {Z' Ω : Set (ℝ × Y)} {δ : ℕ → ℝ}

/-- **The displacement is a bounded normal field.** -/
theorem exists_displacementField
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι ∧ Injective ι ∧
      ∀ y, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y))
    (hδ : Tendsto δ atTop (𝓝[>] 0)) (hΩ : IsOpen Ω)
    (h1 : ∀ Q, IsCompact Q → Q ⊆ Ω → ∀ᶠ n in atTop, ∀ p ∈ Q, p ∈ S n →
      ∃ q ∈ Z n, dist (p.1, ι p.2) (q.1, ι q.2) ≤ δ n)
    (h2 : ∀ p ∈ Z' ∩ Ω, ∃ K Ψ J Ψ' J' g, Ψ' 0 = p ∧ IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g) :
    ∃ V : ℝ × Y → ℍ[ℝ], (∃ M, ∀ p, ‖V p‖ ≤ M) ∧ ∀ K Ψ J Ψ' J' g,
      IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g → ∀ ζ ∈ ball (0 : ℂ) 1, Ψ' (ζ, 0) ∈ Ω →
        ∃ a, boxQuaternion he Ψ' (ζ, 0) (a, g ζ) = V (Ψ' (ζ, 0)) := by
  let f (p : ℝ × Y) : ℝ × EuclideanSpace ℝ (Fin N) := (p.1, ι p.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ f :=
    ContMDiff.prodMk_space (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)) (hι.1.comp contMDiff_snd)
  have hfi : Topology.IsInducing f :=
    .prodMap .id (hι.1.continuous.isClosedEmbedding hι.2.1).isInducing
  obtain ⟨A, M, hM0, hM, hA⟩ := exists_fderiv_comp_box_eq (he := he) hι
  have hinj (y : Y) : Injective (A y) := (injective_iff_map_eq_zero _).2 fun x hx => by
    simpa [hx] using hM y x
  have key (p : ℝ × Y) : ∃ ξ : ℍ[ℝ], ‖ξ‖ ≤ M ∧ (p ∈ Z' ∩ Ω → ∀ K Ψ J Ψ' J' g,
      IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g → ∀ ζ ∈ ball (0 : ℂ) 1, Ψ' (ζ, 0) = p →
        ∃ a, boxQuaternion he Ψ' (ζ, 0) (a, g ζ) = ξ) := by
    by_cases hp : p ∈ Z' ∩ Ω
    swap
    · exact ⟨0, by simpa using hM0, fun h3 => (hp h3).elim⟩
    obtain ⟨K₀, Ψ₀, J₀, Ψ₀', J₀', g₀, rfl, h₀⟩ := h2 p hp
    obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
    -- zeros that tend to the point
    have h3 : ∀ᶠ n in atTop, ∃ z, Ψ₀ n (0, z) ∈ S n ∧ ‖z‖ ≤ (‖g₀ 0‖ + 1) * δ n := by
      filter_upwards [h₀.eventually_norm_sub_le 0 1 one_pos one_pos, hδ1] with n h3 (h4 : 0 < δ n)
      obtain ⟨⟨z, hz, hzS⟩, h5⟩ := h3 0 (mem_closedBall_self le_rfl)
      refine ⟨z, hzS, ?_⟩
      have h6 := norm_le_norm_add_norm_sub' z (δ n * g₀ 0)
      rw [norm_mul, norm_real, Real.norm_of_nonneg h4.le] at h6
      linarith [h5 z hz hzS]
    obtain ⟨z, hz⟩ := h3.choice
    have hz0 : Tendsto z atTop (𝓝 0) := by
      refine squeeze_zero_norm' (hz.mono fun n hn => hn.2) ?_
      simpa using hδ0.const_mul (‖g₀ 0‖ + 1)
    let P (n : ℕ) : ℝ × Y := Ψ₀ n (0, z n)
    have hP : Tendsto P atTop (𝓝 (Ψ₀' 0)) :=
      (tendsto_axisChart h₀.eventually_isAxisChart h₀.tendsto (mem_ball_self two_pos)).comp
        (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds hz0))
    -- near points on the surfaces
    obtain ⟨B, hB, hBΩ, hBc⟩ := local_compact_nhds (hΩ.mem_nhds hp.2)
    have h4 : ∀ᶠ n in atTop, ∃ q, q ∈ Z n ∧ dist (f (P n)) (f q) ≤ δ n := by
      filter_upwards [h1 B hBc hBΩ, hP.eventually_mem hB, hz] with n h3 h4 h5 using h3 _ h4 h5.1
    obtain ⟨Q, hQ⟩ := h4.choice
    have hQ' : Tendsto Q atTop (𝓝 (Ψ₀' 0)) := by
      refine hfi.tendsto_nhds_iff.2 (tendsto_iff_dist_tendsto_zero.2 ?_)
      refine squeeze_zero' (.of_forall fun n => dist_nonneg) (hQ.mono fun n hn =>
        (dist_triangle_left _ _ (f (P n))).trans (add_le_add_left hn.2 _)) ?_
      have h3 := ((hf.continuous.tendsto _).comp hP).dist (tendsto_const_nhds (x := f (Ψ₀' 0)))
      rw [dist_self] at h3
      simpa using hδ0.add h3
    -- a limit of the displacements
    let 𝒰 : Ultrafilter ℕ := .of atTop
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨W, hW, hWl⟩ := (isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N))
      1).ultrafilter_le_nhds (𝒰.map fun n => (δ n)⁻¹ • (f (P n) - f (Q n))) (by
        refine tendsto_principal.2 (h𝒰 ?_)
        filter_upwards [hQ, hδ1] with n h5 (h6 : 0 < δ n)
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h6.le,
          inv_mul_le_one₀ h6, ← dist_eq_norm]
        exact h5.2)
    have key {K Ψ J Ψ' J' g} (h : IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g) {ζ : ℂ}
        (hζ : ζ ∈ ball 0 1) (hζp : Ψ' (ζ, 0) = Ψ₀' 0) :
        ∃ a, A (Ψ₀' 0).2 (boxQuaternion he Ψ' (ζ, 0) (a, g ζ)) = W := by
      have h5 : (ζ, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 := by
        simpa using (mem_ball_zero_iff.1 hζ).trans one_lt_two
      have h6 := hA Ψ' (ζ, 0) ((h.isAxisChart.isBox.contMDiffOn.contMDiffAt
        (isOpen_ball.mem_nhds h5)).mdifferentiableAt (by simp))
      have h7 : Injective (fderiv ℝ (fun q => f (Ψ' q)) (ζ, 0)) := by
        rw [h6]
        exact (hinj _).comp (boxQuaternion_injective (h.isAxisChart.isBox.injective_boxDeriv _ h5))
      rw [← hζp] at hP hQ' ⊢
      obtain ⟨a, ha⟩ := h.exists_fderiv_eq hδ hf hζ h7 h𝒰 (hP.mono_left h𝒰)
        (h𝒰 (hz.mono fun n hn => hn.1)) (hQ'.mono_left h𝒰) (h𝒰 (hQ.mono fun n hn => hn.1)) hWl
      exact ⟨a, by rw [← ha, h6]; rfl⟩
    obtain ⟨a₀, ha₀⟩ := key h₀ (mem_ball_self one_pos) rfl
    refine ⟨boxQuaternion he Ψ₀' (0, 0) (a₀, g₀ 0), (hM (Ψ₀' 0).2 _).trans ?_,
      fun _ K Ψ J Ψ' J' g h ζ hζ hζp => ?_⟩
    · rw [ha₀]
      exact mul_le_of_le_one_right hM0 (mem_closedBall_zero_iff.1 hW)
    · obtain ⟨a, ha⟩ := key h hζ hζp
      exact ⟨a, hinj _ (ha.trans ha₀.symm)⟩
  choose V hV hV' using key
  refine ⟨V, ⟨M, hV⟩, fun K Ψ J Ψ' J' g h ζ hζ hζΩ => hV' _ ⟨?_, hζΩ⟩ K Ψ J Ψ' J' g h ζ hζ rfl⟩
  exact (h.isAxisChart.mem_iff _ (by simpa using (mem_ball_zero_iff.1 hζ).trans one_lt_two)).2 rfl

end SeibergWitten.VortexPosition
