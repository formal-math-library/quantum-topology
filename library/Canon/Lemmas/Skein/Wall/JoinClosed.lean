/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.JoinBands

/-!
# Joining two parametrisations of the same bands: the cores stay in the bands

Two families of bands which sweep out the same subset of a manifold are joined by the smooth
family of band germs `Skein.slideFamily` (`Canon/Lemmas/Skein/Fibred/JoinBands.lean`).  Here the
cores of the germs of this family are shown to lie in the bands at all times: in its first part
the family only changes the fibre coordinate of the first parametrisation, and in its last part
the core is a circle of constant height of the second one.

## Main results

* `Skein.IsBandFamily.slideFamily_core_mem_band`: the cores of the family lie in the bands.
* `Skein.Fibred.exists_isGermFamily_sameFraming_mem`: two families of bands which sweep out the
  same set are joined, up to the framing relation, by a family of band germs whose cores stay in
  this set.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {b b' : Fin n → ℝ × ℝ → M} {ψ : Fin n → ℝ × ℝ → ℝ} {lam : Fin n → ℝ → ℝ}

/-- **The cores of the joining family stay in the bands.** -/
theorem IsBandFamily.slideFamily_core_mem_band (hb' : IsBandFamily I b')
    (hband : ∀ i, band b i = band b' i) (habs : ∀ i s t, |ψ i (s, t)| ≤ 1)
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (u : ℝ) (i : Fin n) (s : ℝ) : slideFamily b b' ψ lam u i (s, 0) ∈ band b i := by
  rcases le_or_gt u (2 / 3) with h | h
  · rw [slideFamily_of_slideStepSnd_eq_zero b b' ψ lam (slideStepSnd_of_le h)]
    exact ⟨(s, _), ⟨mem_univ _, abs_le.1 (abs_slideStepFst_mul_le (habs i s 0) u)⟩, rfl⟩
  · obtain ⟨s', -, hs'⟩ :=
      hb'.exists_slideFamily_core hlam hlevel (slideStepFst_of_le (u := u) (by linarith)) i s
    rw [hs', hband i]
    exact ⟨(s', _), ⟨mem_univ _, abs_le.1 (abs_sub_slideStepSnd_mul_le (hlam i 0) u)⟩, rfl⟩

end Skein

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two families of bands which sweep out the same set are joined, up to the framing relation,
by a family of band germs whose cores stay in this set: the family starts at the first family
of bands, its last germ has the cores of the second family, with the same tangent planes along
them, and the cores of all its germs lie in the bands. -/
theorem exists_isGermFamily_sameFraming_mem [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ G 0 = b ∧ SameFraming I (G 1) b' ∧
      ∀ u i s, G u i (s, 0) ∈ bandSet b := by
  -- match the bands of the two families
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n', ∀ i, band b i = band b' (e i) := by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
    exact FinitePieces.exists_equiv hb.isConnected_band
      (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
      (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  have hb₁ : IsBandFamily I fun i => b' (e i) := hb'.reindex e.injective
  -- reflect the bands of the second family whose lower edge is the upper edge of the first
  have hε : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s, bandHeight (fun i => b' (e i)) i (b i (s, -1)) = -ε := by
    intro i
    rcases hb.bandHeight_edges hb₁ (he i) with h1 | h1
    · exact ⟨1, Or.inl rfl, fun s => (h1 s).1⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [(h1 s).1, neg_neg]⟩
  choose ε hε1 hε2 using hε
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by
    rcases hε1 i with h | h <;> rw [h] <;> norm_num
  have hb₂ : IsBandFamily I fun i p => b' (e i) (p.1, ε i * p.2) := hb₁.comp_sign hε1
  have hband : ∀ i, band b i = band (fun i p => b' (e i) (p.1, ε i * p.2)) i := fun i =>
    (he i).trans (band_comp_sign (fun i => b' (e i)) hε1 i).symm
  have hbot : ∀ i s,
      bandHeight (fun i p => b' (e i) (p.1, ε i * p.2)) i (b i (s, -1)) = -1 := by
    intro i s
    have hx : b i (s, -1) ∈ band (fun i => b' (e i)) i :=
      he i ▸ ⟨(s, -1), ⟨mem_univ _, by simp⟩, rfl⟩
    obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight hx
    rw [hε2 i s] at hs'
    have h1 : (fun i p => b' (e i) (p.1, ε i * p.2)) i (s', -1) = b i (s, -1) := by
      show b' (e i) (s', ε i * -1) = b i (s, -1)
      rw [mul_neg_one]
      exact hs'
    rw [← h1]
    exact hb₂.bandHeight_apply i (p := (s', -1)) (by simp)
  have hex := fun i => hb.exists_fibre_reparam hb₂ (hband i) (hbot i)
  choose ψ lam hψ hψper hψabs hψder hlamc hlamm hlamabs hlevel using hex
  have hsub : ∀ i, band b i ⊆ band (fun i p => b' (e i) (p.1, ε i * p.2)) i := fun i =>
    (hband i).subset
  refine ⟨slideFamily b (fun i p => b' (e i) (p.1, ε i * p.2)) ψ lam,
    ⟨fun i => hb.contMDiff_slideFamily hb₂ hsub hψ hψabs hψder hlamabs hlevel i,
      fun u _ => hb.isBandGerm_slideFamily hb₂ hsub hψ hψper hψabs hψder hlamabs hlevel u⟩,
    slideFamily_zero _ _ _ _, ?_, fun u i s => ?_⟩
  · have hρ := fun i =>
      hb.exists_reparam_slideFamily_one hb₂ hsub hψ hψper hψabs hψder hlamabs hlevel i
    choose ρ hρ1 hρ2 hρ3 hρ4 using hρ
    refine ⟨e, ρ, fun i => ⟨hρ1 i, hρ2 i, hρ3 i, fun s => ?_⟩⟩
    obtain ⟨h1, h2⟩ := hρ4 i s
    constructor
    · rw [← h1]
      show b' (e i) (ρ i s, 0) = b' (e i) (ρ i s, ε i * 0)
      rw [mul_zero]
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => ε i * p.2) (ε i • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (ρ i s, 0) := hasFDerivAt_snd.const_mul (ε i)
      have h3 : tangentRange I (fun p : ℝ × ℝ => b' (e i) (p.1, ε i * p.2)) (ρ i s, 0)
          = tangentRange I (b' (e i)) (ρ i s, ε i * 0) :=
        tangentRange_comp_of_injective (hb'.1 (e i))
          (g := fun p : ℝ × ℝ => (p.1, ε i * p.2)) (ρ i s, 0)
          (differentiableAt_fst.prodMk hd.differentiableAt)
          (injective_fderiv_prodMk_fst hd.differentiableAt
            (by rw [hd.fderiv]; simpa using hε0 i))
      rw [mul_zero] at h3
      exact h3.symm.trans h2
  · rw [bandSet_eq_iUnion]
    exact mem_iUnion.2 ⟨i, hb₂.slideFamily_core_mem_band hband hψabs hlamabs hlevel u i s⟩

end Skein.Fibred
