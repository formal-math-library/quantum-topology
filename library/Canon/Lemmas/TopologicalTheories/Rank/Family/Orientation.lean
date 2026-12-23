/-
The orientation given by a locally generating cycle.
-/
import Canon.Lemmas.Duality.Oriented.ReverseOrientation
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# The orientation given by a locally generating cycle

A cycle which generates the local homology at every point of a manifold orients it: the chains
homologous to it near a point are those which represent one of the two orientations of a chart.

## Main results

* `FarTopology.Rank.isOrientation_of_isLocallyGenerating`.
* `FarTopology.Rank.isOrientedFundamentalChain_univ`.
-/

open AlgebraicTopology Set Filter TopologicalFour.LTwo
open scoped Topology

noncomputable section

namespace FarTopology.Rank

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {z : singularChain M n}

/-- **The orientation of a locally generating cycle.**  The chains homologous to it relative to
the complement of a point represent the orientation there. -/
theorem isOrientation_of_isLocallyGenerating (hn : n ≠ 0) (hz : IsLocallyGenerating z)
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) :
    IsOrientation fun c x => HomologousRel {x}ᶜ c z := by
  intro x
  obtain ⟨e, hx⟩ := hM x
  obtain ⟨N, hN, hNe, z₀, hz₀, hloc⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  have hxN := mem_of_mem_nhds hN
  -- at `x` the cycle is plus or minus the orientation of the chart
  obtain ⟨m, hm⟩ := hz.2 x z₀ (singularChainsIn_mono
    (compl_subset_compl.2 (singleton_subset_iff.2 hxN)) _ hz₀)
  obtain ⟨k, hk⟩ := (hloc x hxN).2.exists_homologousRel_zsmul hn z
    (by rw [hz.1]; exact Submodule.zero_mem _)
  have hmk : m * k = 1 := by
    have h := (hm.trans (hk.zsmul m)).sub_zero
    refine (sub_eq_zero (a := (m * k : ℤ))).1 ((hloc x hxN).2.eq_zero_of_homologousRel_zsmul hn ?_)
    rwa [sub_smul, one_smul, mul_smul]
  have hev : ∀ᶠ y in 𝓝 x, HomologousRel {y}ᶜ z (k • z₀) ∧ y ∈ N :=
    ((isOpen_setOf_homologousRel_compl_singleton z (k • z₀)).eventually_mem hk).and hN
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hev
  have key : ∀ y ∈ V, ∀ c, HomologousRel {y}ᶜ c z ↔ HomologousRel {y}ᶜ (k • c) z₀ := by
    intro y hy c
    have hkk : k * k = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    constructor
    · intro h
      have h' := (h.trans (hV y hy).1).zsmul k
      rwa [smul_smul, hkk, one_smul] at h'
    · intro h
      have h' := h.zsmul k
      rw [smul_smul, hkk, one_smul] at h'
      exact h'.trans (hV y hy).1.symm
  have chart : ∀ y ∈ V, ∀ c, HomologousRel {y}ᶜ c z₀ ↔ IsOrientationCycleAt (⇑e) c y :=
    fun y hy c => ⟨fun h => (hloc y (hV y hy).2).2.of_homologousRel h.symm,
      fun h => h.homologousRel (hloc y (hV y hy).2).2⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmk with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨e.restrOpen V hVo, ⟨hx, hxV⟩, fun y hy c => ?_⟩
    refine (key y hy.2 c).trans ?_
    rw [one_smul]
    exact chart y hy.2 c
  · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
    refine ⟨(e.restrOpen V hVo).transHomeomorph R.toHomeomorph, ⟨hx, hxV⟩, fun y hy c => ?_⟩
    refine (key y hy.2 c).trans ?_
    rw [neg_one_zsmul]
    refine (chart y hy.2 (-c)).trans ?_
    exact (isOrientationCycleAt_transHomeomorph_iff_neg (e := e.restrOpen V hVo) hRR hdet hy c).symm

omit [T2Space M] in
/-- The cycle is a fundamental chain of the whole manifold. -/
theorem isOrientedFundamentalChain_univ (hz : IsLocallyGenerating z) :
    IsOrientedFundamentalChain (fun c x => HomologousRel {x}ᶜ c z) univ z :=
  ⟨by rw [hz.1]; exact Submodule.zero_mem _, fun _ _ => HomologousRel.refl _ _⟩

end FarTopology.Rank

end
