import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow

/-!
# Sliding along a collar

In the image of the product of a compact surface with the line a small function on the surface is
the height to which a diffeomorphism, the identity far up and down the collar, slides the middle
level, each line of the collar going to itself.

## Main results

* `Canon.exists_collarShift`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A diffeomorphism sliding the middle level of a collar to the height of a small function and
keeping each line of the collar. -/
theorem exists_collarShift {κ : X × ℝ → N}
    (hκ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ κ) (hi : Injective κ) {a : X → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hab : ∀ p, |a p| < 1) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x ∉ κ '' (univ ×ˢ Icc (-2) 2), Φ.symm x = x ∧ Φ x = x) ∧
      ∀ p s, ∃ t, Φ.symm (κ (p, s)) = κ (p, t) ∧ (0 < t ↔ a p < s) ∧ (t = 0 ↔ s = a p) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Diffeomorph.refl _ _ _, fun x _ => ⟨rfl, rfl⟩, fun p => isEmptyElim p⟩
  obtain ⟨ρ, hρ, hρ1, hρc, hρs⟩ := exists_contDiff_bump (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isOpen_Ioo (a := (-2 : ℝ)) (b := 2)) (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨g, hgs, hg0, hgadd, -, hgfix, hgline⟩ := exists_fieldFlow hρ hρc
  -- translation near the middle
  have htrans : ∀ T, 0 ≤ T → ∀ c ∈ Icc (-1 : ℝ) (1 - T), g T c = c + T := fun T hT c hc => by
    have key := hgline (fun s => c + s) T hT fun s hs => by
      simpa [hρ1.self_of_nhdsSet (c + s) ⟨by linarith [hc.1, hs.1], by linarith [hc.2, hs.2]⟩]
        using (hasDerivAt_id s).const_add c
    simpa using key
  have hzero : ∀ T, |T| < 1 → g T 0 = T := fun T hT => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hT
    rcases le_total 0 T with h | h
    · simpa using htrans T h 0 ⟨by norm_num, by linarith⟩
    · have h3 := htrans (-T) (by linarith) T ⟨h1.le, by linarith⟩
      calc g T 0 = g T (g (-T) T) := by rw [h3, add_neg_cancel]
        _ = T := by rw [← hgadd, add_neg_cancel, hg0]
  have hmono : ∀ T, StrictMono (g T) := fun T => by
    refine ((g T).continuous.strictMono_of_inj (g T).injective).resolve_right fun h => ?_
    have hfix : ∀ s : ℝ, 2 ≤ |s| → g T s = s := fun s hs => hgfix T s fun h' => by
      have := hρs h'
      rcases le_abs.1 hs with h'' | h'' <;> linarith [this.1, this.2]
    have := h (show (-2 : ℝ) < 2 by norm_num)
    rw [hfix 2 (by norm_num), hfix (-2) (by norm_num)] at this
    norm_num at this
  set K := κ '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hK : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image hκ.contMDiff.continuous).isClosed
  let L : ℝ → X × ℝ → X × ℝ := fun σ z => (z.1, g (σ * a z.1) z.2)
  let G : ℝ → N → N := fun σ x => if x ∈ range κ then κ (L σ (invFun κ x)) else x
  have hGκ : ∀ σ z, G σ (κ z) = κ (L σ z) := fun σ z => by
    simp only [G, if_pos (mem_range_self z), leftInverse_invFun hi z]
  have hGfix : ∀ σ, ∀ x ∉ K, G σ x = x := fun σ x hx => by
    by_cases hr : x ∈ range κ
    · obtain ⟨⟨p, s⟩, rfl⟩ := hr
      rw [hGκ]
      show κ (p, g (σ * a p) s) = κ (p, s)
      rw [hgfix _ s fun h => hx (mem_image_of_mem κ ⟨mem_univ p, Ioo_subset_Icc_self (hρs h)⟩)]
    · exact if_neg hr
  have hGs : ∀ σ, ContMDiff (𝓡 3) (𝓡 3) ∞ (G σ) := fun σ x => by
    by_cases hr : x ∈ range κ
    · have hL : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (L σ) :=
        contMDiff_fst.prodMk (hgs.contMDiff.comp
          ((contMDiff_const.mul (ha.comp contMDiff_fst)).prodMk_space contMDiff_snd))
      refine (((hκ.contMDiff.comp hL).comp_contMDiffOn
        (contMDiffOn_invFun_of_isLocalDiffeomorph hκ hi)).contMDiffAt
        (hκ.isOpen_range.mem_nhds hr)).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hκ.isOpen_range.mem_nhds hr) fun y hy => if_pos hy
    · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem (hK.isOpen_compl.mem_nhds
        fun h => hr (image_subset_range _ _ h)) fun y hy => hGfix σ y hy)
  have hinv : ∀ σ x, G σ (G (-σ) x) = x := fun σ x => by
    by_cases hr : x ∈ range κ
    · obtain ⟨⟨p, s⟩, rfl⟩ := hr
      rw [hGκ, hGκ]
      show κ (p, g (σ * a p) (g (-σ * a p) s)) = κ (p, s)
      rw [← hgadd, show σ * a p + -σ * a p = 0 by ring, hg0]
    · rw [show G (-σ) x = x from if_neg hr, show G σ x = x from if_neg hr]
  let Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := G 1
      invFun := G (-1)
      left_inv := fun x => by simpa using hinv (-1) x
      right_inv := fun x => hinv 1 x
      contMDiff_toFun := hGs 1
      contMDiff_invFun := hGs (-1) }
  refine ⟨Φ, fun x hx => ⟨hGfix (-1) x hx, hGfix 1 x hx⟩,
    fun p s => ⟨g (-1 * a p) s, hGκ (-1) (p, s), ?_, ?_⟩⟩
  all_goals
    have h0 : g (-1 * a p) (a p) = 0 := by
      calc g (-1 * a p) (a p) = g (-1 * a p) (g (a p) 0) := by rw [hzero (a p) (hab p)]
        _ = 0 := by rw [← hgadd, show -1 * a p + a p = 0 by ring, hg0]
  · conv_lhs => rw [← h0]
    exact (hmono _).lt_iff_lt
  · conv_lhs => rw [← h0]
    exact (g _).injective.eq_iff

end Canon

end
