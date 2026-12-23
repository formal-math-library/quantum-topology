import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Position
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Prepared
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Radial

/-!
# A prepared sheet exists

A sheet of a piece with the sets of one with levels in a window is made radial there, its rim is
positioned at the levels, and witnesses of the signs of the slabs are made along the rim. The
children stay the same up to diffeomorphisms that fix the knot.

## Main results

* `Canon.Sutured.exists_prepared`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A sheet with taut children that have sutures is carried by a prepared one. -/
theorem exists_prepared (h : HasLevels W Q) (hPQ : P.HasSameSets Q) (htP : P.IsTaut)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hn : P.HasNormalRim φ) (hb : P.HasBandRim φ)
    (ht : ∀ P', P.IsChild φ P' → P'.IsTaut) (hsu : ∀ P', P.IsChild φ P' → P'.sutures.Nonempty)
    (hf : P.filled.Nonempty) :
    ∃ (Q₁ : Piece SphereThree) (ψ : SphereThree → ℂ) (n : ℕ) (t σ : ℕ → ℝ),
      Prepared W P Q₁ φ ψ n t σ := by
  have hc₀ := Carries.start h hPQ htP hφ hm hn ht hsu hf
  obtain ⟨Φ, hΦ, h0, hr₁⟩ := exists_radial hPQ h.inWindow hφ hb
  have hc₁ := hc₀.step_path hΦ h0
  obtain ⟨Ψ, n, t, hΨ, hchain, hr₂, hpos⟩ :=
    h.exists_position hc₁.isTaut hc₁.nonempty hc₁.isSheet hc₁.normalRim hr₁
  have hc₂ := hc₁.step_comap hΨ
  set R := Q.comap Ψ
  set χ := Φ 1 ∘ Ψ
  choose! s hs hslab using hchain.slab
  classical
  let σ : ℕ → ℝ := fun k =>
    if k = 0 then 1 else if k ≤ n then s (k - 1) else -1
  have hsq : ∀ k, σ k ^ 2 = 1 := fun k => by
    simp only [σ]; split_ifs with h0 h1 <;> first | exact hs _ (by omega) | norm_num
  have hσslab : ∀ k < n + 2, IsMonotoneSlab levelHeight R.height (σ k) (allLevels W n t k)
      (allLevels W n t (k + 1)) := fun k hk => by
    simp only [σ, allLevels]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hchain.slab_low
    rw [if_neg hk0.ne', if_neg hk0.ne', if_pos (by omega : k ≤ n + 1),
      if_neg (by omega : ¬ k + 1 = 0)]
    by_cases hk1 : k ≤ n
    · rw [if_pos hk1, if_pos (by omega : k + 1 ≤ n + 1)]
      have := hslab (k - 1) (by omega)
      rwa [show k - 1 + 1 = k + 1 - 1 from by omega] at this
    · rw [if_neg hk1, if_neg (by omega : ¬ k + 1 ≤ n + 1), show k - 1 = n from by omega]
      exact hchain.slab_high
  obtain ⟨A, hA, hrA, hAw⟩ := hr₂.exists_witness hc₂.isSheet
  have htwo : ∀ i j : Fin (n + 2), ∀ x ∈ R.rim χ,
      levelHeight x ∈ Icc (allLevels W n t i) (allLevels W n t (i + 1)) ∩
        Icc (allLevels W n t j) (allLevels W n t (j + 1)) → σ i = σ j ∨
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (R.height y, (χ y).im, levelHeight y)) x) := by
    intro i j x hx hz
    rcases eq_or_ne i j with rfl | hij
    · exact .inl rfl
    refine .inr ?_
    wlog hlt : (i : ℕ) < j generalizing i j
    · exact this j i ⟨hz.2, hz.1⟩ hij.symm
        (lt_of_le_of_ne (not_lt.1 hlt) fun h => hij (Fin.ext h.symm))
    have hj : (j : ℕ) = i + 1 := by
      by_contra hne
      have h1 := hchain.allLevels_lt (show (i : ℕ) + 1 < n + 2 by have := j.2; omega)
      have h2 := hchain.allLevels_mono (show (i : ℕ) + 1 + 1 ≤ j by omega) (by have := j.2; omega)
      linarith [hz.1.2, hz.2.1]
    have hzx : levelHeight x = t i := by
      have h1 : levelHeight x = allLevels W n t (i + 1) :=
        le_antisymm hz.1.2 (by rw [← hj]; exact hz.2.1)
      rw [h1, allLevels, if_neg (by omega), if_pos (by have := j.2; omega), Nat.add_sub_cancel]
    exact (hpos i (by have := j.2; omega)).rim x hx.1 hx.2 hzx
  have hAwin : ∀ i : Fin (n + 2), ∀ x ∈ R.rim χ ∩ A,
      levelHeight x ∈ Icc (allLevels W n t i) (allLevels W n t (i + 1)) →
      ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) levelHeight x w = 1 ∧
        mvfderiv (𝓡 3) (fun y => (χ y).im) x w = 0 ∧
          0 < σ i * mvfderiv (𝓡 3) R.height x w := by
    intro i x hx hz
    refine hAw x hx _ (hsq i) ?_
    simp only [σ, allLevels] at hz ⊢
    have hi := i.2
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · simp only [h0, if_true, Nat.zero_add] at hz ⊢
      simp only [one_ne_zero, if_false, le_add_iff_nonneg_left, zero_le, if_true,
        Nat.sub_self] at hz
      rcases le_or_gt (levelHeight x) W.bottom with hb | hb
      · exact .inr (.inl ⟨trivial, hz.1, hb⟩)
      · exact .inl ⟨hb.le, hz.2.trans (hchain.mem_Ioo (Nat.zero_le n)).2.le⟩
    rw [if_neg (by omega), if_pos (by omega : (i : ℕ) ≤ n + 1), if_neg (by omega)] at hz
    by_cases h1 : (i : ℕ) ≤ n
    · rw [if_pos (by omega : (i : ℕ) + 1 ≤ n + 1)] at hz
      exact .inl ⟨(hchain.mem_Ioo (by omega : (i : ℕ) - 1 ≤ n)).1.le.trans hz.1,
        hz.2.trans (hchain.mem_Ioo (by omega : (i : ℕ) + 1 - 1 ≤ n)).2.le⟩
    · rw [if_neg (by omega : ¬ (i : ℕ) + 1 ≤ n + 1)] at hz
      rw [if_neg (by omega : ¬ (i : ℕ) = 0), if_neg h1]
      rcases le_or_gt W.top (levelHeight x) with hb | hb
      · exact .inr (.inr ⟨rfl, hb, hz.2⟩)
      · exact .inl ⟨(hchain.mem_Ioo (by omega : (i : ℕ) - 1 ≤ n)).1.le.trans hz.1, hb.le⟩
  obtain ⟨Φ', hΦ', h0', hEq, hw⟩ := hc₂.isSheet.exists_straightened_slabs contMDiff_levelHeight
    (fun i : Fin (n + 2) => hσslab i i.2) htwo hA hAwin
  refine ⟨R, Φ' 1, n, t, σ, hc₂.step_path hΦ' h0', ?_, hchain,
    fun i hi => (hpos i hi).congr hc₂.isSheet (hΦ'.isSheet 1 ⟨zero_le_one, le_rfl⟩)
      ((hEq 1).mono subset_union_left), hsq, by simp [σ], by simp [σ], hσslab,
    fun k hk => hw ⟨k, hk⟩⟩
  exact hrA _ ((hEq 1).mono (union_comm A R.edge).subset)

end Canon.Sutured

end
