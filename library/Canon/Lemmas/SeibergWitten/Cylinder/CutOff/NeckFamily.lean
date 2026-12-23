/-
The cut-offs of a neck as the neck grows.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndPiece

/-!
# Cut-offs of growing necks

As the capped profile grows the cut-offs between the piece with cylindrical ends and the collar
can be placed further and further out and made flatter and flatter: their derivatives tend to
zero and near every compact set of the piece they are eventually one.  Outside the middle half of
the collar they are one.

## Main results

* `SeibergWitten.Cylinder.IsCollar.exists_neckFamily`: the cut-offs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **Cut-offs of growing necks.** -/
theorem IsCollar.exists_neckFamily (hU : IsCollar he u U τ) [Nonempty (endPiece hU)] :
    ∃ (N₀ : ℝ) (j : ℝ → OpenPartialHomeomorph (endPiece hU) M) (δ : ℝ → ℝ)
      (χ : ℝ → endPiece hU → ℝ) (χ' ψ : ℝ → M → ℝ), 2 ≤ N₀ ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n, N₀ ≤ n → ⇑(j n) = Subtype.val ∧
        IsFrameIdentification (endFrame hU) (stretchFrame U τ (cappedProfile n) e) (j n) ∧
        IsSharedCutoff (stretchFrame U τ (cappedProfile n) e) (j n) (δ n) (χ n) (χ' n) ∧
        IsSharedCutoff (stretchFrame U τ (cappedProfile n) e)
          (OpenPartialHomeomorph.ofSet U hU.isOpen) (δ n) (ψ n) (ψ n) ∧
        (∀ y, χ' n y ^ 2 + ψ n y ^ 2 = 1) ∧
        ∀ y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' n y = 1) ∧
      ∀ K, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, χ n =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨C, -, hC⟩ := hU.exists_neckCutoffs
  set a₀ := endCoord (1 / 4)
  set N₀ := max 2 (2 * Real.exp (2 * |a₀| + 3))
  -- the distance to the cut-off and its length
  set a : ℝ → ℝ := fun n => (Real.log (max n N₀ / 2) - 1) / 2
  have hN : ∀ n, 2 ≤ max n N₀ := fun n => (le_max_left _ _).trans (le_max_right _ _)
  have ha : ∀ n, a₀ ≤ a n ∧ 0 < a n ∧ 2 / max n N₀ ≤ Real.exp (-(a n + a n + 1)) := fun n => by
    have hpos : 0 < max n N₀ / 2 := by linarith [hN n]
    have h1 : 2 * |a₀| + 3 ≤ Real.log (max n N₀ / 2) := by
      rw [Real.le_log_iff_exp_le hpos]
      linarith [(le_max_right 2 _).trans (le_max_right n N₀)]
    refine ⟨?_, ?_, le_of_eq ?_⟩
    · simp only [a]
      linarith [le_abs_self a₀]
    · simp only [a]
      linarith [abs_nonneg a₀]
    · rw [show a n + a n + 1 = Real.log (max n N₀ / 2) by simp only [a]; ring, Real.exp_neg,
        Real.exp_log hpos, inv_div]
  have hex : ∀ n, ∃ (j : OpenPartialHomeomorph (endPiece hU) M) (χ : endPiece hU → ℝ)
      (χ' ψ : M → ℝ), ⇑j = Subtype.val ∧
      j.source = Subtype.val ⁻¹' (U ∩ τ ⁻¹' Icc (-(1 / max n N₀)) (1 / max n N₀))ᶜ ∧
      IsFrameIdentification (endFrame hU) (stretchFrame U τ (cappedProfile (max n N₀)) e) j ∧
      IsSharedCutoff (stretchFrame U τ (cappedProfile (max n N₀)) e) j (C / a n) χ χ' ∧
      IsSharedCutoff (stretchFrame U τ (cappedProfile (max n N₀)) e)
        (OpenPartialHomeomorph.ofSet U hU.isOpen) (C / a n) ψ ψ ∧
      (∀ y, χ' y ^ 2 + ψ y ^ 2 = 1) ∧ (∀ y, (y ∈ U → 1 / 4 ≤ |τ y|) → χ' y = 1) ∧
      ∀ x : endPiece hU, x ∈ j.source →
        ((x : M) ∈ U → 1 / 4 ≤ |τ x| ∨ endCoord (τ x) ≤ a n) → χ x = 1 := fun n => by
    obtain ⟨j, hj0, hsrc, htgt, hj⟩ := hU.exists_endIdentification (hN n)
    obtain ⟨χ, χ', ψ, h1, h2, hsq, hfar, hone⟩ :=
      hC (a n) (a n) _ (ha n).1 (ha n).2.1 (hN n) (ha n).2.2 j hj0 hsrc htgt
    refine ⟨j, χ, χ', ψ, hj0, hsrc, hj, h1, h2, hsq, fun y hy => (hfar y hy).1, fun x hx h => ?_⟩
    rw [← h1.apply_eq x hx, hj0]
    by_cases hxU : (x : M) ∈ U
    · rcases h hxU with h4 | hle
      · exact (hfar _ fun _ => h4).1
      · exact hone _ hxU (hU.mem_endPiece.1 x.2 hxU) hle
    · exact (hfar _ fun h' => absurd h' hxU).1
  choose j χ χ' ψ hj0 hsrc hj h1 h2 hsq hfar hone using hex
  have hlim : Tendsto a atTop atTop := by
    have h := Real.tendsto_log_atTop.comp
      ((tendsto_atTop_mono (fun n => le_max_left n N₀) tendsto_id).atTop_div_const two_pos)
    exact (tendsto_atTop_add_const_right atTop (-1) h).atTop_div_const two_pos
  refine ⟨N₀, j, fun n => C / a n, χ, χ', ψ, le_max_left _ _, tendsto_const_nhds.div_atTop hlim,
    fun n hn => ?_, fun K hK => ?_⟩
  · have h := max_eq_left hn
    have h3 := hj n
    have h4 := h1 n
    have h5 := h2 n
    rw [h] at h3 h4 h5
    exact ⟨hj0 n, h3, h4, h5, hsq n, hfar n⟩
  -- near a point the arclength stays bounded
  have hnear : ∀ x : endPiece hU, ∃ W ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ W, y ∈ (j n).source ∧
      ((y : M) ∈ U → 1 / 4 ≤ |τ y| ∨ endCoord (τ y) ≤ a n) := fun x => by
    by_cases hxU : (x : M) ∈ U
    · have h0 := hU.mem_endPiece.1 x.2 hxU
      have hτ : ContinuousAt (fun y : endPiece hU => τ y) x :=
        (hU.contMDiffOn.continuousOn.continuousAt (hU.isOpen.mem_nhds hxU)).comp
          continuous_subtype_val.continuousAt
      have hc : ContinuousAt (fun y : endPiece hU => endCoord (τ y)) x :=
        (hasDerivAt_endCoord h0).continuousAt.comp (f := fun y : endPiece hU => τ y) hτ
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (endCoord (τ x) + 1))
      refine ⟨_, inter_mem (inter_mem ((hU.isOpen.preimage continuous_subtype_val).mem_nhds hxU)
        (hτ.abs.eventually_const_le (half_lt_self (abs_pos.2 h0))))
        (hc.eventually_le_const (lt_add_one _)), ?_⟩
      filter_upwards [eventually_ge_atTop (max n₁ (3 / |τ x|))] with n hn
      rintro y ⟨⟨hyU, hyτ⟩, hy⟩
      simp only [mem_ofPred_eq] at hyτ hy
      refine ⟨?_, fun _ => Or.inr (hy.trans (hn₁ n ((le_max_left _ _).trans hn)))⟩
      rw [hsrc]
      show (y : M) ∉ U ∩ τ ⁻¹' Icc (-(1 / max n N₀)) (1 / max n N₀)
      intro hy'
      have h3 : 3 / |τ (x : M)| ≤ max n N₀ := ((le_max_right _ _).trans hn).trans (le_max_left _ _)
      rw [div_le_iff₀ (abs_pos.2 h0)] at h3
      have h4 : |τ (y : M)| * max n N₀ ≤ 1 := by
        rw [← le_div_iff₀ (by linarith [hN n])]
        exact abs_le.2 hy'.2
      nlinarith [hN n]
    · refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU.isClosed_core.isOpen_compl.mem_nhds fun h => hxU h.1), ?_⟩
      filter_upwards with n y hy
      refine ⟨?_, fun hyU => Or.inl ?_⟩
      · rw [hsrc]
        refine fun h => hy ⟨h.1, abs_le.1 ((abs_le.2 h.2).trans ?_)⟩
        exact one_div_le_one_div_of_le two_pos (hN n)
      · by_contra h4
        exact hy ⟨hyU, abs_le.1 (by linarith [not_le.1 h4])⟩
  choose W hW hWev using hnear
  obtain ⟨t, -, ht⟩ :=
    hK.elim_nhds_subcover (fun x => interior (W x)) fun x _ => interior_mem_nhds.2 (hW x)
  filter_upwards [(eventually_all_finset t).2 fun x _ => hWev x] with n hn x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
  filter_upwards [mem_interior_iff_mem_nhds.1 hxz] with y hy using
    hone n y (hn z hz y hy).1 (hn z hz y hy).2

end SeibergWitten.Cylinder
