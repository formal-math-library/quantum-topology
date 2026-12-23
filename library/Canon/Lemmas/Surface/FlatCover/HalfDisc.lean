/-
Gluing natural maps, and the half discs at the special points of a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.Segments
import Mathlib.Algebra.Ring.Parity

/-!
# Half discs at special points

Natural maps on two sets closed in their union and with crowded intersection glue. The two
quarters of indices `2 j` and `2 j + 1` glue to a natural map of a half disc without centre, in
which every horizontal edge of a quarter lies on the real axis and every point of a star appears.

* `Surface.FlatCover.isNatural_union`.
* `Surface.halfDisc`, `Surface.FlatCover.halfMap`, `isNatural_halfMap`, `exists_halfMap_eq`.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- The closed upper half disc of radius `r` without its centre. -/
def halfDisc (r : ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < r}

namespace FlatCover

variable (D : FlatCover G X)

/-- **Gluing.** A map natural on two sets, each closed in their union and with crowded
intersection, is natural on their union. -/
theorem isNatural_union {f : ℂ → X} {U V : Set ℂ} (hU : IsNatural D.charts f U)
    (hV : IsNatural D.charts f V) (hUc : ∀ z ∈ V \ U, z ∉ closure U)
    (hVc : ∀ z ∈ U \ V, z ∉ closure V) (hac : ∀ z ∈ U ∩ V, (𝓝[(U ∩ V) \ {z}] z).NeBot) :
    IsNatural D.charts f (U ∪ V) := by
  intro z hz
  by_cases hzU : z ∈ U
  · obtain ⟨e, he, σ, c, hs, hev⟩ := hU z hzU
    by_cases hzV : z ∈ V
    · obtain ⟨τ, d, hev'⟩ := D.exists_reading hV hzV he hs
      have h0 : ((σ : ℤ) : ℂ) * z + c = ((τ : ℤ) : ℂ) * z + d := by
        rw [← (hev.self_of_nhdsWithin hzU).2, ← (hev'.self_of_nhdsWithin hzV).2]
      have := hac z ⟨hzU, hzV⟩
      obtain ⟨w, ⟨⟨-, hw1⟩, ⟨-, hw2⟩⟩, hw⟩ :=
        (((hev.filter_mono (nhdsWithin_mono _ (sdiff_subset.trans inter_subset_left))).and
          (hev'.filter_mono (nhdsWithin_mono _ (sdiff_subset.trans inter_subset_right)))).and
          (eventually_mem_nhdsWithin (s := (U ∩ V) \ {z}))).exists
      rw [hw2] at hw1
      have e1 : (((σ : ℤ) : ℂ) - ((τ : ℤ) : ℂ)) * (w - z) = 0 := by
        linear_combination -hw1 - h0
      rcases mul_eq_zero.1 e1 with e1 | e1
      · rw [sub_eq_zero] at e1
        rw [e1] at h0
        have hd : c = d := add_left_cancel h0
        refine ⟨e, he, σ, c, hs, ?_⟩
        rw [nhdsWithin_union, eventually_sup]
        exact ⟨hev, by rw [e1, hd]; exact hev'⟩
      · exact absurd (sub_eq_zero.1 e1) hw.2
    · refine ⟨e, he, σ, c, hs, ?_⟩
      have hbot : 𝓝[V] z = ⊥ :=
        not_neBot.1 fun h => hVc z ⟨hzU, hzV⟩ (mem_closure_iff_nhdsWithin_neBot.2 h)
      rwa [nhdsWithin_union, hbot, sup_bot_eq]
  · have hzV : z ∈ V := hz.resolve_left hzU
    obtain ⟨e, he, σ, c, hs, hev⟩ := hV z hzV
    refine ⟨e, he, σ, c, hs, ?_⟩
    have hbot : 𝓝[U] z = ⊥ :=
      not_neBot.1 fun h => hUc z ⟨hzV, hzU⟩ (mem_closure_iff_nhdsWithin_neBot.2 h)
    rwa [nhdsWithin_union, hbot, bot_sup_eq]

/-- The quarters `2 j` and `2 j + 1` of a star as one map of a half disc. -/
noncomputable def halfMap (q : D.Special) (j : ℤ) (z : ℂ) : X :=
  if 0 ≤ z.re then D.quarter q (2 * j) z else D.quarter q (2 * j + 1) (z / I)

/-- The second quarter of a half disc. -/
theorem halfMap_of_re_nonpos {q : D.Special} {j : ℤ} {z : ℂ} (hz : z ∈ halfDisc D.radius)
    (hre : z.re ≤ 0) : D.halfMap q j z = D.quarter q (2 * j + 1) (z / I) := by
  rcases hre.lt_or_eq with h | h
  · simp [halfMap, not_le.2 h]
  · obtain ⟨him, hz0, hr⟩ := hz
    have hzI : z = (z.im : ℂ) * I := Complex.ext (by simp [h]) (by simp)
    have hne : z.im ≠ 0 := fun e => hz0 (Complex.ext h e)
    have hn : z.im < D.radius := (le_abs_self _).trans_lt ((abs_im_le_norm z).trans_lt hr)
    rw [halfMap, if_pos h.ge, hzI, mul_div_cancel_right₀ _ I_ne_zero]
    exact D.quarter_glue q (2 * j) z.im (lt_of_le_of_ne him hne.symm) hn

/-- An even power of the imaginary unit is a sign. -/
theorem exists_sign_zpow_two_mul (j : ℤ) : ∃ σ : ℤˣ, I ^ (2 * j) = ((σ : ℤ) : ℂ) := by
  rw [zpow_mul, zpow_two, I_mul_I]
  rcases Int.even_or_odd j with h | h
  · exact ⟨1, by simp [h.neg_one_zpow]⟩
  · exact ⟨-1, by simp [h.neg_one_zpow]⟩

/-- The map of a half disc is natural. -/
theorem isNatural_halfMap (q : D.Special) (j : ℤ) :
    IsNatural D.charts (D.halfMap q j) (halfDisc D.radius) := by
  obtain ⟨σ, hσ⟩ := exists_sign_zpow_two_mul j
  have hσ0 : ((σ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 σ.ne_zero
  set U := halfDisc D.radius ∩ {z | 0 ≤ z.re} with hUdef
  set V := halfDisc D.radius ∩ {z | z.re ≤ 0} with hVdef
  have hU : IsNatural D.charts (D.halfMap q j) U := by
    refine ((D.quarter_natural q (2 * j)).comp_affine σ 0 (U := U) fun z hz => ?_).congr
      fun z hz => ?_
    · exact ⟨z, ⟨hz.2, hz.1.1, hz.1.2.1, hz.1.2.2⟩, by simp [hσ]⟩
    · have hre : 0 ≤ z.re := hz.2
      rw [halfMap, if_pos hre]
      simp [hσ, hσ0]
  have h1 : I ^ (2 * j + 1) = ((σ : ℤ) : ℂ) * I := by rw [zpow_add_one₀ I_ne_zero, hσ]
  have hV : IsNatural D.charts (D.halfMap q j) V := by
    refine ((D.quarter_natural q (2 * j + 1)).comp_affine σ 0 (U := V) fun z hz => ?_).congr
      fun z hz => ?_
    · refine ⟨z / I, ⟨by simpa using hz.1.1, by simpa using hz.2, ?_, by simpa using hz.1.2.2⟩, ?_⟩
      · exact div_ne_zero hz.1.2.1 I_ne_zero
      · simp only [h1, add_zero, mul_assoc]
        rw [mul_div_cancel₀ _ I_ne_zero]
    · rw [D.halfMap_of_re_nonpos hz.1 hz.2]
      simp only [h1, add_zero]
      rw [mul_div_mul_left _ _ hσ0]
  have hsplit : halfDisc D.radius = U ∪ V := by
    ext z
    simp only [hUdef, hVdef, mem_union, mem_inter_iff, mem_ofPred_eq, ← and_or_left]
    exact ⟨fun h => ⟨h, le_total _ _⟩, And.left⟩
  rw [hsplit]
  refine D.isNatural_union hU hV (fun z hz hcl => hz.2 ⟨hz.1.1, ?_⟩)
    (fun z hz hcl => hz.2 ⟨hz.1.1, ?_⟩) fun z hz => ?_
  · exact closure_minimal inter_subset_right (isClosed_le continuous_const continuous_re) hcl
  · exact closure_minimal inter_subset_right (isClosed_le continuous_re continuous_const) hcl
  -- the common edge accumulates at each of its points
  obtain ⟨⟨⟨him, hz0, hr⟩, hre⟩, -, hre'⟩ := hz
  have hzre : z.re = 0 := le_antisymm hre' hre
  rw [← mem_closure_iff_nhdsWithin_neBot]
  refine mem_closure_of_tendsto (f := fun s : ℝ => (s : ℂ) * z) (b := 𝓝[<] 1) ?_ ?_
  · exact ((Continuous.tendsto' (by fun_prop) 1 z (by simp)).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
      with s (hs : s < 1) (hs0 : 0 < s)
    have hm : (s : ℂ) * z ∈ halfDisc D.radius := by
      refine ⟨by simpa using mul_nonneg hs0.le him, mul_ne_zero (ofReal_ne_zero.2 hs0.ne') hz0, ?_⟩
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans_lt hr
    refine ⟨⟨⟨hm, by simp [hzre]⟩, hm, by simp [hzre]⟩, fun e => ?_⟩
    have e' : (s : ℂ) * z = z := e
    have : ((s : ℂ) - 1) * z = 0 := by linear_combination e'
    rcases mul_eq_zero.1 this with e | e
    · exact hs.ne (by exact_mod_cast sub_eq_zero.1 e)
    · exact hz0 e

/-- Every point of a quarter lies in a half disc. -/
theorem exists_halfMap_eq (q : D.Special) (k : ℤ) {r : ℝ} (hr : r ≤ D.radius) {z : ℂ}
    (hz : z ∈ quarterDisc r) : ∃ j, ∃ w ∈ halfDisc r, D.halfMap q j w = D.quarter q k z := by
  obtain ⟨hre, him, hz0, hn⟩ := hz
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd k
  · exact ⟨j, z, ⟨him, hz0, hn⟩, by rw [halfMap, if_pos hre, ← two_mul]⟩
  · refine ⟨j, z * I, ⟨by simpa using hre, mul_ne_zero hz0 I_ne_zero, by simpa using hn⟩, ?_⟩
    rw [D.halfMap_of_re_nonpos ⟨by simpa using hre, mul_ne_zero hz0 I_ne_zero,
      by simpa using hn.trans_le hr⟩ (by simpa using him), mul_div_cancel_right₀ _ I_ne_zero]

/-- The positive axis of a half disc is a horizontal edge of a quarter. -/
theorem halfMap_ofReal (q : D.Special) (j : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    D.halfMap q j t = D.quarter q (2 * j) t := by
  simp [halfMap, ht]

/-- The negative axis of a half disc is a horizontal edge of a quarter. -/
theorem halfMap_neg_ofReal (q : D.Special) (j : ℤ) {t : ℝ} (ht : 0 < t) (htr : t < D.radius) :
    D.halfMap q j (-(t : ℂ)) = D.quarter q (2 * j + 2) t := by
  have h : -(t : ℂ) / I = (t : ℂ) * I := by
    rw [div_I]
    ring
  rw [halfMap, if_neg (by simpa using ht), h, D.quarter_glue q (2 * j + 1) t ht htr,
    show 2 * j + 1 + 1 = 2 * j + 2 by ring]

end FlatCover

end Surface
