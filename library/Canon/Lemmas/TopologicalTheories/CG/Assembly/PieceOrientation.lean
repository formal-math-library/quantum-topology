/-
The orientations of open parts of the interior given by a relative fundamental cycle.
-/
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.Oriented.ReverseOrientation
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.LocalClass

/-!
# Orientations of pieces

A relative fundamental cycle, with either sign, orients the complement of a closed set which
contains the boundary: the chains that agree with the cycle near a point represent the
orientation there.

## Main results

* `FarTopology.CG.exists_isOrientation_compl`: the orientation.
-/

open Set Filter Topology AlgebraicTopology TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.CG

/-- **The orientation of an open part of the interior given by a relative fundamental cycle and
a sign.** -/
theorem exists_isOrientation_compl {P : Type} [TopologicalSpace P]
    (hP : IsTopologicalManifold 4 P) {z : singularChain P 4} (hz : IsRelativeFundamentalCycle z)
    {s : ℤ} (hs : IsUnit s) {A : Set P} (hA : IsClosed A) (hAb : boundary 4 P ⊆ A) :
    ∃ O : singularChain ↥Aᶜ 4 → ↥Aᶜ → Prop, IsOrientation O ∧
      ∀ c w, O c w ↔
        HomologousRel {(w : P)}ᶜ (singularChainPush 4 (subsetInclusion Aᶜ) c) (s • z) := by
  have := hP.2.1
  have hz' := Rank.isRelativeFundamentalCycle_zsmul hz hs
  generalize s • z = ζ at hz' ⊢
  set f : C(↥Aᶜ, P) := subsetInclusion Aᶜ
  have hf : IsOpenEmbedding f := hA.isOpen_compl.isOpenEmbedding_subtypeVal
  refine ⟨_, fun x => ?_, fun c w => Iff.rfl⟩
  have hxb : (x : P) ∉ boundary 4 P := fun h => x.2 (hAb h)
  obtain ⟨Φ, hΦ⟩ := Rank.exists_chart_of_notMem_boundary hP hxb
  have : Nonempty ↥Aᶜ := ⟨x⟩
  let e := (hf.toOpenPartialHomeomorph f).trans Φ
  have hxe : x ∈ e.source := by simp [e, f, subsetInclusion, hΦ]
  obtain ⟨N, hN, hNe, z₀, hz₀, hloc⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hxe fun _ _ => rfl
  have hxN := mem_of_mem_nhds hN
  have himg : ∀ y : ↥Aᶜ, f '' {y} = {(y : P)} := fun _ => image_singleton
  have hpush : ∀ {c c' : singularChain ↥Aᶜ 4} {y : ↥Aᶜ}, HomologousRel {y}ᶜ c c' →
      HomologousRel {(y : P)}ᶜ (singularChainPush 4 f c) (singularChainPush 4 f c') :=
    fun {c c' y} h => himg y ▸ h.singularChainPush_compl hf.injective
  have hpull : ∀ {c c' : singularChain ↥Aᶜ 4} {y : ↥Aᶜ},
      HomologousRel {(y : P)}ᶜ (singularChainPush 4 f c) (singularChainPush 4 f c') →
      HomologousRel {y}ᶜ c c' := fun {c c' y} h => by
    refine HomologousRel.of_sub (homologousRel_compl_of_singularChainPush hf
      (by rw [himg]; exact isClosed_singleton) ?_)
    rw [map_sub, himg]
    exact h.sub_zero
  -- near `x` the cycle is the chain of the chart with a sign
  obtain ⟨m, w, u, hu, hw⟩ := hz'.2 x hxb (singularChainPush 4 f z₀) (by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 3 f (S := {x}ᶜ) (T := {(x : P)}ᶜ)
      (fun y hy h => hy (Subtype.ext h))
      (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hxN)) _ hz₀))
  have hm : HomologousRel {(x : P)}ᶜ (singularChainPush 4 f z₀) (m • ζ) :=
    HomologousRel.symm ⟨w, u, hu, hw⟩
  obtain ⟨c₁, hc₁, hζ⟩ := exists_homologousRel_singularChainPush hf (K := {x})
    (by rw [himg]; exact isClosed_singleton) ζ (by
      rw [himg]
      exact singularChainsIn_mono (subset_compl_singleton_iff.2 hxb) _ hz'.1)
  obtain ⟨k, hk⟩ := (hloc x hxN).2.exists_homologousRel_zsmul (by norm_num) c₁ hc₁
  rw [himg] at hζ
  have hk' : HomologousRel {(x : P)}ᶜ ζ (k • singularChainPush 4 f z₀) :=
    map_zsmul (singularChainPush 4 f) k z₀ ▸ hζ.trans (hpush hk)
  have hkm : k * m - 1 = 0 := by
    refine Rank.eq_zero_of_zsmul_homologousRel hP hz' hxb ?_
    rw [sub_smul, one_smul, mul_smul]
    exact (hk'.trans (hm.zsmul k)).sub_zero
  have hkk : k * k = 1 :=
    Int.isUnit_mul_self (IsUnit.of_mul_eq_one m (by linarith))
  have hev : ∀ᶠ y : ↥Aᶜ in 𝓝 x,
      HomologousRel {(y : P)}ᶜ ζ (k • singularChainPush 4 f z₀) ∧ y ∈ N :=
    (f.continuous.continuousAt.eventually
      ((isOpen_setOf_homologousRel_compl_singleton ζ _).eventually_mem hk')).and hN
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hev
  have key : ∀ y ∈ V, ∀ c, HomologousRel {(y : P)}ᶜ (singularChainPush 4 f c) ζ ↔
      IsOrientationCycleAt (⇑e) (k • c) y := fun y hy c => by
    obtain ⟨hyk, hyN⟩ := hV y hy
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
      ⟨fun h : HomologousRel {y}ᶜ (k • c) z₀ => (hloc y hyN).2.of_homologousRel h.symm,
        fun h => h.homologousRel (hloc y hyN).2⟩
    · refine hpull ?_
      have h' := (h.trans hyk).zsmul k
      rwa [smul_smul, hkk, one_smul, ← map_zsmul] at h'
    · have h' := (hpush h).zsmul k
      rw [map_zsmul, smul_smul, hkk, one_smul] at h'
      exact h'.trans hyk.symm
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k hkk) with rfl | rfl
  · refine ⟨e.restrOpen V hVo, ⟨hxe, hxV⟩, fun y hy c => (key y hy.2 c).trans ?_⟩
    rw [one_smul]
    rfl
  · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg (n := 4) (by norm_num)
    refine ⟨(e.restrOpen V hVo).transHomeomorph R.toHomeomorph, ⟨hxe, hxV⟩,
      fun y hy c => (key y hy.2 c).trans ?_⟩
    rw [neg_one_zsmul]
    exact (isOrientationCycleAt_transHomeomorph_iff_neg (e := e.restrOpen V hVo) hRR hdet hy
      c).symm

end FarTopology.CG

end
