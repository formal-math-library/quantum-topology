/-
An arc across a periodic strip with disjoint translates is straight after a periodic homeomorphism.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Strips
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Straightening the translates of an arc

An arc across the strip `0 ≤ re ≤ 1` from `0` to `1 + d I`, disjoint from its translates by the
periods, is carried to the segment by a homeomorphism of the plane that commutes with the periods
and fixes everything off the open strip: the arc and the next translate are straightened to
chords, and between them the parameters of the two chords are matched linearly.

## Main results

* `Manifold3.SeifertIsotopy.IsStripArc.exists_periodic_straighten`
-/

open Set Function Topology Filter Complex Jordan

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point with parameters `x` and `y` of the sheared unit square. -/
private def shearPt (d : ℤ) (x y : ℝ) : ℂ :=
  (x : ℂ) + ((d * x + y : ℝ) : ℂ) * I

@[simp] private theorem shearPt_re (d : ℤ) (x y : ℝ) : (shearPt d x y).re = x := by
  simp [shearPt]

@[simp] private theorem shearPt_im (d : ℤ) (x y : ℝ) : (shearPt d x y).im = d * x + y := by
  simp [shearPt]

private theorem shearPt_eq (d : ℤ) (z : ℂ) : shearPt d z.re (z.im - d * z.re) = z :=
  Complex.ext (by simp) (by simp)

private theorem shearPt_mem_segment (d : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    shearPt d x y ∈ segment ℝ (shearPt d 0 y) (shearPt d 1 y) :=
  ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by
    apply Complex.ext <;> simp
    ring⟩

private theorem segment_shearPt (d : ℤ) (y : ℝ) :
    segment ℝ (shearPt d 0 y) (shearPt d 1 y) = (fun x => shearPt d x y) '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_subset_iff.2 fun x hx => shearPt_mem_segment d hx y)
  rintro _ ⟨u, v, hu, hv, huv, rfl⟩
  refine ⟨v, ⟨hv, by linarith⟩, ?_⟩
  apply Complex.ext <;> simp
  linear_combination (-y) * huv

/-- A chord of a tall rectangle. -/
private theorem isChordArc_of_stripArc {a : ℝ → ℂ} (ha : IsStripArc a) {N : ℝ}
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, |(a t).im| < N) :
    IsChordArc (Icc (0 : ℝ) 1 ×ℂ Icc (-N) N) (a '' Icc 0 1) (a 0) (a 1) := by
  have hAi : interior (Icc (0 : ℝ) 1 ×ℂ Icc (-N) N) = Ioo (0 : ℝ) 1 ×ℂ Ioo (-N) N := by
    rw [interior_reProdIm, interior_Icc, interior_Icc]
  have b0 := abs_lt.1 (hN 0 (left_mem_Icc.2 zero_le_one))
  have b1 := abs_lt.1 (hN 1 (right_mem_Icc.2 zero_le_one))
  refine ⟨⟨a, ha.continuousOn, ha.injOn, rfl, rfl, rfl⟩,
    ⟨by simp [ha.left], b0.1.le, b0.2.le⟩, ⟨by simp [ha.right], b1.1.le, b1.2.le⟩, ?_, ?_, ?_, ?_⟩
  · rw [hAi]; exact fun h => by linarith [h.1.1, ha.left]
  · rw [hAi]; exact fun h => by linarith [h.1.2, ha.right]
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr (Or.inr rfl)
    exact Or.inl (hAi.symm ▸ ⟨ha.re_mem t ⟨h0, h1⟩, abs_lt.1 (hN t ht)⟩)
  · rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    rw [hAi]
    refine ⟨?_, ?_⟩
    · simp only [mem_preimage, add_re, smul_re, smul_eq_mul, ha.left, ha.right]
      constructor <;> nlinarith
    · simp only [mem_preimage, add_im, smul_im, smul_eq_mul]
      constructor <;> nlinarith [b0.1, b0.2, b1.1, b1.2]

/-- **The periodic straightening.** -/
theorem IsStripArc.exists_periodic_straighten {l : ℝ → ℂ} (hl : IsStripArc l) {d : ℤ}
    (h0 : l 0 = 0) (h1 : l 1 = 1 + (d : ℂ) * I)
    (hdis : ∀ n : ℤ, n ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, l t ≠ stripShift n l s) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, z.re ∉ Ioo (0 : ℝ) 1 → H z = z) ∧
      (∀ (z : ℂ) (n : ℤ), H (z + (n : ℂ) * I) = H z + (n : ℂ) * I) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (H (l t)).im = d * (H (l t)).re := by
  classical
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have he0 : ∀ m : ℤ, stripShift m l 0 = shearPt d 0 m := fun m => by
    apply Complex.ext <;> simp [stripShift, h0]
  have he1 : ∀ m : ℤ, stripShift m l 1 = shearPt d 1 m := fun m => by
    apply Complex.ext <;> simp [stripShift, h1]
  obtain ⟨N, hN2, hN⟩ : ∃ N : ℝ, |(d : ℝ)| + 2 < N ∧ ∀ t ∈ Icc (0 : ℝ) 1, |(l t).im| + 1 < N := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_im.comp_continuousOn hl.continuousOn)
    exact ⟨max (|(d : ℝ)| + 2) (C + 1) + 1, by linarith [le_max_left (|(d : ℝ)| + 2) (C + 1)],
      fun t ht => by
        have := hC t ht
        rw [Real.norm_eq_abs] at this
        simp only [comp_apply] at this
        linarith [le_max_right (|(d : ℝ)| + 2) (C + 1)]⟩
  set A : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-N) N with hA
  have hAi : interior A = Ioo (0 : ℝ) 1 ×ℂ Ioo (-N) N := by
    rw [hA, interior_reProdIm, interior_Icc, interior_Icc]
  have hAc : Convex ℝ A :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc (-N) N).linear_preimage imLm)
  -- straighten the arc and the next translate
  obtain ⟨g, hfix, hg⟩ := exists_homeomorph_straighten_chords (ι := Fin 2) Finset.univ
    (fun k => shearPt d 0 k.val) (fun k => shearPt d 1 k.val)
    (fun k => stripShift (k.val : ℤ) l '' Icc 0 1) hAc (isCompact_Icc.reProdIm isCompact_Icc)
    (fun k _ => by
      have hk := isChordArc_of_stripArc (hl.shift (k.val : ℤ)) (N := N) fun t ht => by
        have hk : |((k.val : ℤ) : ℝ)| ≤ 1 := by fin_cases k <;> simp
        rw [stripShift_im]
        linarith [abs_add_le (l t).im ((k.val : ℤ) : ℝ), hN t ht]
      simpa [he0, he1] using hk)
    (by
      rintro k - k' - hne z hz ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
      rw [hAi] at hz
      have hr := congrArg Complex.re he
      simp only [stripShift_re] at hr
      have hzr : (l t).re ∈ Ioo (0 : ℝ) 1 := by simpa using hz.1
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 fun e => by
        rw [← e, hl.left] at hzr; exact hzr.1.false, lt_of_le_of_ne ht.2 fun e => by
        rw [e, hl.right] at hzr; exact hzr.2.false⟩
      have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 fun e => by
        rw [← e, hl.left] at hr; linarith [hzr.1], lt_of_le_of_ne hs.2 fun e => by
        rw [e, hl.right] at hr; linarith [hzr.2]⟩
      refine hdis ((k.val : ℤ) - k'.val) (fun h => hne (Fin.ext (by omega))) s hs' t ht' ?_
      simp only [stripShift] at he ⊢
      push_cast at he ⊢
      linear_combination he)
    (by
      intro k _ k' _ hne he
      rcases pair_eq_pair_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
      · have := congrArg Complex.im h
        simp at this
        exact hne (Fin.ext this)
      · have := congrArg Complex.re h
        simp at this)
  have hgA : ∀ z ∈ interior A, g z ∈ interior A := fun z hz => by_contra fun h => by
    rw [g.injective (hfix _ h)] at h
    exact h hz
  have hpt : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → shearPt d x y ∈ interior A :=
    fun {x y} hx hy => by
      rw [hAi]
      refine ⟨by simpa using hx, ?_⟩
      show (shearPt d x y).im ∈ Ioo (-N) N
      rw [shearPt_im]
      have := abs_mul (d : ℝ) x
      rw [abs_of_pos hx.1] at this
      have h2 : |(d : ℝ)| * x ≤ |(d : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) hx.2.le
      constructor <;> linarith [abs_le.1 (this.le.trans h2), hy.1, hy.2]
  have hside : ∀ {x : ℝ} (y : ℝ), x = 0 ∨ x = 1 → g (shearPt d x y) = shearPt d x y :=
    fun {x} y hx => hfix _ (by
      rw [hAi]
      rintro ⟨h, -⟩
      rcases hx with rfl | rfl <;> simp at h)
  -- matching of the parameters of the two chords
  set φ : ℝ → ℝ := fun x => (g.symm (g (shearPt d x 0) + I)).re
  have hnext : ∀ x ∈ Icc (0 : ℝ) 1, φ x ∈ Icc (0 : ℝ) 1 ∧
      g (shearPt d (φ x) 1) = g (shearPt d x 0) + I := by
    intro x hx
    obtain ⟨t, ht, hlt⟩ := (hg 0 (Finset.mem_univ _)).le (mem_image_of_mem g
      (show shearPt d x 0 ∈ segment ℝ (shearPt d 0 ((0 : Fin 2).val : ℝ))
        (shearPt d 1 ((0 : Fin 2).val : ℝ)) by simpa using shearPt_mem_segment d hx 0))
    obtain ⟨w, hw, hwe⟩ := (hg 1 (Finset.mem_univ _)).ge ⟨t, ht, rfl⟩
    simp only [Fin.val_one, Nat.cast_one, segment_shearPt] at hw
    obtain ⟨x', hx', rfl⟩ := hw
    have e : g (shearPt d x' 1) = g (shearPt d x 0) + I := by
      rw [hwe, ← hlt]
      simp [stripShift]
    have hφ : φ x = x' := by
      show (g.symm _).re = x'
      rw [← e, g.symm_apply_apply, shearPt_re]
    exact hφ ▸ ⟨hx', e⟩
  have hφc : Continuous φ := continuous_re.comp (g.symm.continuous.comp
    ((g.continuous.comp (by unfold shearPt; fun_prop)).add continuous_const))
  have hφs : ∀ x, x = 0 ∨ x = 1 → φ x = x := fun x hx => by
    show (g.symm _).re = x
    rw [hside 0 hx, show shearPt d x 0 + I = shearPt d x 1 by apply Complex.ext <;> simp,
      ← hside 1 hx, g.symm_apply_apply, shearPt_re]
  have hφm : StrictMonoOn φ (Icc 0 1) :=
    hφc.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one
      (by rw [hφs 0 (Or.inl rfl), hφs 1 (Or.inr rfl)]; exact zero_le_one) fun x hx y hy h => by
        have := (hnext x hx).2.symm.trans ((congrArg (fun u => g (shearPt d u 1)) h).trans
          (hnext y hy).2)
        simpa using congrArg Complex.re (g.injective (add_right_cancel this))
  set ρ : ℝ → ℝ → ℝ := fun x y => (1 - y) * x + y * φ x
  have hρm : ∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x => ρ x y) (Icc 0 1) := by
    intro y hy x hx x' hx' hlt
    rcases hy.2.eq_or_lt with rfl | hy1
    · simpa [ρ] using hφm hx hx' hlt
    · have h1 := (hφm hx hx' hlt).le
      simp only [ρ]
      nlinarith [mul_le_mul_of_nonneg_left h1 hy.1, mul_lt_mul_of_pos_left hlt (sub_pos.2 hy1)]
  have hρs : ∀ x y, x = 0 ∨ x = 1 → ρ x y = x := fun x y hx => by
    simp only [ρ, hφs x hx]; ring
  have hρmem : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, ρ x y ∈ Ioo (0 : ℝ) 1 :=
    fun y hy x hx => by
      have a := hρm y hy h01 (Ioo_subset_Icc_self hx) hx.1
      have b := hρm y hy (Ioo_subset_Icc_self hx) h11 hx.2
      simp only [hρs 0 y (Or.inl rfl), hρs 1 y (Or.inr rfl)] at a b
      exact ⟨a, b⟩
  set K : ℝ → ℝ → ℂ := fun x y => g (shearPt d (ρ x y) y)
  have hKtop : ∀ x ∈ Icc (0 : ℝ) 1, K x 1 = K x 0 + I := fun x hx => by
    simpa [K, ρ] using (hnext x hx).2
  have hKre : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, (K x y).re ∈ Ioo (0 : ℝ) 1 :=
    fun x hx y hy => by
      have := hgA _ (hpt (hρmem y hy x hx) hy)
      rw [hAi] at this
      exact this.1
  -- the map
  set clamp : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hclamp : ∀ x, clamp x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_id : ∀ x ∈ Icc (0 : ℝ) 1, clamp x = x := fun x hx => by
    simp [clamp, hx.1, hx.2]
  set Δ : ℂ → ℝ → ℂ := fun z y => K (clamp z.re) y - shearPt d (clamp z.re) y
  set G : ℂ → ℂ := fun z => z + Δ z (Int.fract (z.im - d * z.re))
  have hΔc : Continuous (uncurry Δ) := by
    simp only [Δ, K, ρ, clamp, shearPt, uncurry_def]
    fun_prop
  have hGc : Continuous G :=
    continuous_id.add ((hΔc.continuousOn.comp_fract (s := fun z : ℂ => z.im - (d : ℝ) * z.re)
      (by fun_prop)) fun z => by
        simp only [Δ, hKtop _ (hclamp _), shearPt]
        push_cast
        ring)
  have hGout : ∀ z : ℂ, z.re ∉ Ioo (0 : ℝ) 1 → G z = z := fun z hz => by
    have hc : clamp z.re = 0 ∨ clamp z.re = 1 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hz
      rcases hz with h | h
      · exact Or.inl (by simp [clamp, h, h.trans zero_le_one])
      · exact Or.inr (by simp [clamp, h])
    simp [G, Δ, K, hρs _ _ hc, hside _ hc]
  have hGper : ∀ (z : ℂ) (n : ℤ), G (z + (n : ℂ) * I) = G z + (n : ℂ) * I := fun z n => by
    simp [G, Δ, show z.im + n - d * z.re = z.im - d * z.re + n by ring]
    ring
  have hGin : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → G z =
      K z.re (Int.fract (z.im - d * z.re)) + (⌊z.im - d * z.re⌋ : ℂ) * I := fun z hz => by
    simp only [G, Δ, hclamp_id _ (Ioo_subset_Icc_self hz)]
    conv_lhs => arg 1; rw [← shearPt_eq d z]
    have hf := Int.floor_add_fract (z.im - d * z.re)
    set y := Int.fract (z.im - d * z.re)
    set n := ⌊z.im - d * z.re⌋
    rw [← hf]
    apply Complex.ext <;> simp
    ring
  -- the open cell between the chords
  set O : Set ℂ := (fun z : ℂ => (z.re, z.im - d * z.re)) ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 1)
  set P : Set ℂ := (fun z : ℂ => (z.re, z.im - d * z.re)) ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
  have hPk : IsCompact P := by
    have : P = (fun q : ℝ × ℝ => shearPt d q.1 q.2) '' (Icc 0 1 ×ˢ Icc 0 1) :=
      Subset.antisymm (fun z hz => ⟨_, hz, shearPt_eq d z⟩) (image_subset_iff.2 fun q hq => by
        simpa [P] using hq)
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image (by unfold shearPt; fun_prop)
  have hOc : IsPreconnected O := by
    have : O = (fun q : ℝ × ℝ => shearPt d q.1 q.2) '' (Ioo 0 1 ×ˢ Ioo 0 1) :=
      Subset.antisymm (fun z hz => ⟨_, hz, shearPt_eq d z⟩) (image_subset_iff.2 fun q hq => by
        simpa [O] using hq)
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (by unfold shearPt; exact (by fun_prop : Continuous _).continuousOn)
  have hOP : O ⊆ P := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hrim : ∀ z ∈ P, z ∉ O → (g z).re ∉ Ioo (0 : ℝ) 1 ∨
      ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ g z ∈ stripShift j l '' Icc 0 1 := by
    intro z hz hzO
    by_cases hre : z.re ∈ Ioo (0 : ℝ) 1
    · have hy : z.im - d * z.re = 0 ∨ z.im - d * z.re = 1 := by
        by_contra hc
        push Not at hc
        exact hzO ⟨hre, lt_of_le_of_ne hz.2.1 (Ne.symm hc.1), lt_of_le_of_ne hz.2.2 hc.2⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin 2, z.im - d * z.re = (k.val : ℝ) :=
        hy.elim (fun h => ⟨0, by simpa using h⟩) fun h => ⟨1, by simpa using h⟩
      exact Or.inr ⟨k.val, by fin_cases k <;> simp, (hg k (Finset.mem_univ _)).le
        (mem_image_of_mem g (by
          rw [← shearPt_eq d z, hk]
          exact shearPt_mem_segment d hz.1 _))⟩
    · have hs : z.re = 0 ∨ z.re = 1 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hre
        exact hre.imp (fun h => le_antisymm h hz.1.1) fun h => le_antisymm hz.1.2 h
      refine Or.inl ?_
      rw [← shearPt_eq d z, hside _ hs, shearPt_re]
      exact hre
  have hsplit : ∀ C : Set ℂ, IsPreconnected C → Disjoint C (g '' (P \ O)) →
      (C ∩ g '' O).Nonempty → C ⊆ g '' O := fun C hC hd hne =>
    hC.subset_left_of_subset_union (g.isOpenMap _ hO)
      (hPk.image g.continuous).isClosed.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (image_mono hOP hx))
      (fun x hx => by
        by_cases h : x ∈ g '' P
        · obtain ⟨z, hz, rfl⟩ := h
          exact Or.inl ⟨z, by_contra fun hzO => disjoint_left.1 hd hx ⟨z, ⟨hz, hzO⟩, rfl⟩, rfl⟩
        · exact Or.inr h) hne
  -- translates of the arc miss the cell
  have hlO : ∀ m : ℤ, Disjoint (stripShift m l '' Icc 0 1) (g '' O) := by
    intro m
    rw [disjoint_left]
    intro x hx hxO
    obtain ⟨z, hz, rfl⟩ := hxO
    by_cases hm : m = 0 ∨ m = 1
    · obtain ⟨k, rfl⟩ : ∃ k : Fin 2, m = (k.val : ℤ) :=
        hm.elim (fun h => ⟨0, by simpa using h⟩) fun h => ⟨1, by simpa using h⟩
      obtain ⟨w, hw, hwz⟩ := (hg k (Finset.mem_univ _)).ge hx
      obtain rfl := g.injective hwz
      rw [segment_shearPt] at hw
      obtain ⟨u, -, rfl⟩ := hw
      have := hz.2
      fin_cases k <;> simp at this
    · push Not at hm
      have hd : Disjoint (stripShift m l '' Icc 0 1) (g '' (P \ O)) := by
        rw [disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ ⟨w, ⟨hw, hwO⟩, hwe⟩
        rcases hrim w hw hwO with h | ⟨j, hj, s, hs, hse⟩
        · -- on a side only the ends
          rw [hwe, stripShift_re] at h
          have : t = 0 ∨ t = 1 := by
            by_contra hc
            push Not at hc
            exact h (hl.re_mem t ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩)
          have hwS : w = stripShift m l t := by
            apply g.injective
            rw [hwe]
            rcases this with rfl | rfl
            · rw [he0, hside _ (Or.inl rfl)]
            · rw [he1, hside _ (Or.inr rfl)]
          subst hwS
          have := hw.2
          have hm01 : (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
            rcases ‹t = 0 ∨ t = 1› with rfl | rfl <;> simpa [he0, he1] using this
          obtain ⟨h1, h2⟩ := hm01
          norm_cast at h1 h2
          omega
        · have hjm : j ≠ m := by rcases hj with rfl | rfl; exacts [hm.1.symm, hm.2.symm]
          rw [hwe] at hse
          have hr := congrArg Complex.re hse
          simp only [stripShift_re] at hr
          by_cases ht' : t ∈ Ioo (0 : ℝ) 1
          · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 fun e => by
              rw [← e, hl.left] at hr; linarith [(hl.re_mem t ht').1], lt_of_le_of_ne hs.2 fun e => by
              rw [e, hl.right] at hr; linarith [(hl.re_mem t ht').2]⟩
            refine hdis (m - j) (sub_ne_zero.2 hjm.symm) s hs' t ht' ?_
            simp only [stripShift] at hse ⊢
            push_cast
            linear_combination hse
          · simp only [mem_Ioo, not_and_or, not_lt] at ht'
            refine hjm ?_
            rcases ht' with h | h
            · obtain rfl : t = 0 := le_antisymm h ht.1
              obtain rfl := hl.eq_zero_of_re_eq_zero hs (hr.trans hl.left)
              simpa [stripShift] using congrArg Complex.im hse
            · obtain rfl : t = 1 := le_antisymm ht.2 h
              obtain rfl := hl.eq_one_of_re_eq_one hs (hr.trans hl.right)
              simpa [stripShift] using congrArg Complex.im hse
      have := hsplit _ (isPreconnected_Icc.image _ (hl.shift m).continuousOn) hd ⟨_, hx, z, hz, rfl⟩
      obtain ⟨w, hw, hwe⟩ := this (mem_image_of_mem _ h01)
      rw [he0, ← hside (m : ℝ) (Or.inl rfl)] at hwe
      obtain rfl := g.injective hwe
      simp [O] at hw
  have hcell : ∀ z w, z ∈ O → w ∈ O → ∀ m : ℤ, g z + (m : ℂ) * I = g w → m = 0 := by
    intro z w hz hw m he
    set T : Set ℂ := (fun x => x + (m : ℂ) * I) '' (g '' O)
    have hT : T ⊆ g '' O := hsplit T ((hOc.image _ g.continuous.continuousOn).image _
      (continuous_add_const _).continuousOn) (by
      rw [disjoint_left]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨v, ⟨hv, hvO⟩, hve⟩
      rcases hrim v hv hvO with h | ⟨j, -, s, hs, hse⟩
      · rw [hve] at h
        have hu' := hgA u (by
          rw [← shearPt_eq d u]; exact hpt hu.1 (Ioo_subset_Icc_self hu.2))
        rw [hAi] at hu'
        exact h (by simpa using hu'.1)
      · refine disjoint_left.1 (hlO (j - m)) ⟨s, hs, ?_⟩ (mem_image_of_mem g hu)
        rw [hve] at hse
        simp only [stripShift] at hse ⊢
        push_cast
        linear_combination hse) ⟨g w, ⟨_, mem_image_of_mem g hz, he⟩, mem_image_of_mem g hw⟩
    have hiter : ∀ k : ℕ, g z + ((k * m : ℤ) : ℂ) * I ∈ g '' O := fun k => by
      induction k with
      | zero => simpa using mem_image_of_mem g hz
      | succ k ih =>
        refine hT ⟨_, ih, ?_⟩
        push_cast
        ring
    obtain ⟨C, hC⟩ := (hPk.image g.continuous).exists_bound_of_continuousOn continuous_im.continuousOn
    by_contra hm
    obtain ⟨k, hk⟩ := exists_nat_gt (C + |(g z).im|)
    have h := hC _ (image_mono hOP (hiter k))
    simp only [add_im, mul_im, intCast_re, intCast_im, I_im, I_re, mul_one, mul_zero, add_zero,
      Real.norm_eq_abs] at h
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h2 : |((k * m : ℤ) : ℝ)| = k * |(m : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
    have h3 := abs_add_le ((g z).im + ((k * m : ℤ) : ℝ)) (-(g z).im)
    rw [add_neg_cancel_comm, abs_neg] at h3
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hGinj : Injective G := by
    intro z w h
    have hin : ∀ u : ℂ, u.re ∈ Ioo (0 : ℝ) 1 → (G u).re ∈ Ioo (0 : ℝ) 1 := fun u hu => by
      rw [hGin u hu]
      simpa using hKre _ hu _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
    swap
    · by_cases hw : w.re ∈ Ioo (0 : ℝ) 1
      · rw [hGout z hz] at h
        exact absurd (h ▸ hin w hw) hz
      · rwa [hGout z hz, hGout w hw] at h
    by_cases hw : w.re ∈ Ioo (0 : ℝ) 1
    swap
    · rw [hGout w hw] at h
      exact absurd (h ▸ hin z hz) hw
    rw [hGin z hz, hGin w hw] at h
    set a := Int.fract (z.im - d * z.re)
    set b := Int.fract (w.im - d * w.re)
    set m := ⌊z.im - d * z.re⌋ - ⌊w.im - d * w.re⌋
    have ha : a ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hb : b ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hhit : ∀ x y, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → 0 < y →
        K x y ∈ g '' O := fun x y hx hy hy0 => mem_image_of_mem g
      (show shearPt d (ρ x y) y ∈ O from ⟨by simpa using hρmem y (Ico_subset_Icc_self hy) x hx,
        by simpa using ⟨hy0, hy.2⟩⟩)
    have hbot : ∀ x, x ∈ Ioo (0 : ℝ) 1 → ∃ t ∈ Ioo (0 : ℝ) 1, l t = K x 0 := fun x hx => by
      obtain ⟨t, ht, hte⟩ := (hg 0 (Finset.mem_univ _)).le (mem_image_of_mem g
        (show shearPt d (ρ x 0) 0 ∈ segment ℝ (shearPt d 0 ((0 : Fin 2).val : ℝ))
          (shearPt d 1 ((0 : Fin 2).val : ℝ)) by
            simpa [ρ] using shearPt_mem_segment d (Ioo_subset_Icc_self hx) 0))
      have hte' : l t = K x 0 := by simpa [stripShift] using hte
      have := hKre x hx 0 h01
      rw [← hte'] at this
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => by rw [← e, hl.left] at this; exact this.1.false,
        lt_of_le_of_ne ht.2 fun e => by rw [e, hl.right] at this; exact this.2.false⟩, hte'⟩
    have h' : K z.re a + (m : ℂ) * I = K w.re b := by
      simp only [m]
      push_cast
      linear_combination h
    obtain ⟨hm, hab⟩ : m = 0 ∧ a = b := by
      rcases ha.1.eq_or_lt with ha0 | ha0 <;> rcases hb.1.eq_or_lt with hb0 | hb0
      · obtain ⟨t, ht, hte⟩ := hbot z.re hz
        obtain ⟨s, hs, hse⟩ := hbot w.re hw
        refine ⟨by_contra fun hm => hdis m hm s hs t ht ?_, ha0.symm.trans hb0⟩
        rw [hse, stripShift, hte]
        rw [← ha0, ← hb0] at h'
        exact h'.symm
      · obtain ⟨t, ht, hte⟩ := hbot z.re hz
        refine absurd (hhit _ _ hw hb hb0) (disjoint_left.1 (hlO m) ⟨t, Ioo_subset_Icc_self ht, ?_⟩)
        rw [stripShift, hte, ← h', ← ha0]
      · obtain ⟨s, hs, hse⟩ := hbot w.re hw
        refine absurd (hhit _ _ hz ha ha0)
          (disjoint_left.1 (hlO (-m)) ⟨s, Ioo_subset_Icc_self hs, ?_⟩)
        rw [stripShift, hse, hb0, ← h']
        push_cast
        ring
      · obtain ⟨u, hu, hue⟩ := hhit _ _ hz ha ha0
        obtain ⟨v, hv, hve⟩ := hhit _ _ hw hb hb0
        have hm := hcell u v hu hv m (by rw [hue, hve, h'])
        refine ⟨hm, ?_⟩
        rw [hm, Int.cast_zero, zero_mul, add_zero] at h'
        have := congrArg (fun x : ℂ => x.im - d * x.re) (g.injective h')
        simpa using this
    rw [hm, Int.cast_zero, zero_mul, add_zero, hab] at h'
    have hρ := congrArg Complex.re (g.injective h')
    simp only [shearPt_re] at hρ
    have hre := (hρm b (Ico_subset_Icc_self hb)).injOn (Ioo_subset_Icc_self hz)
      (Ioo_subset_Icc_self hw) hρ
    refine Complex.ext hre ?_
    have hfl : ⌊z.im - d * z.re⌋ = ⌊w.im - d * w.re⌋ := sub_eq_zero.1 hm
    have := Int.floor_add_fract (z.im - d * z.re)
    rw [hfl, show Int.fract (z.im - d * z.re) = b from hab] at this
    have := this.symm.trans (Int.floor_add_fract (w.im - d * w.re))
    rw [hre] at this
    linarith
  have hopen : IsOpenMap G := fun U hU =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hGc.continuousOn hGinj.injOn
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖G z - z‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun q : ℝ × ℝ => K q.1 q.2 - shearPt d q.1 q.2)
      (by simp only [K, ρ, shearPt]; exact (by fun_prop : Continuous _).continuousOn)
    refine ⟨C, fun z => ?_⟩
    simpa [G, Δ] using hC (clamp z.re, Int.fract (z.im - d * z.re))
      ⟨hclamp _, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hsurj : Surjective G := range_eq_univ.1 <| by
    have hprop : IsProperMap G := isProperMap_iff_tendsto_cocompact.2
      ⟨hGc, by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun z => show ‖z‖ - C ≤ ‖G z‖ from ?_)
          (tendsto_atTop_add_const_right _ (-C) tendsto_norm_cobounded_atTop)
        have := norm_le_insert (G z) z
        linarith [hC z]⟩
    exact IsClopen.eq_univ ⟨hprop.isClosedMap.isClosed_range, hopen.isOpen_range⟩ (range_nonempty G)
  set e : ℂ ≃ₜ ℂ := (Equiv.ofBijective G ⟨hGinj, hsurj⟩).toHomeomorphOfContinuousOpen hGc hopen
  refine ⟨e.symm, fun z hz => e.symm_apply_eq.2 (hGout z hz).symm, fun z n => ?_, fun t ht => ?_⟩
  · rw [e.symm_apply_eq]
    exact ((hGper (e.symm z) n).trans (by rw [show G (e.symm z) = z from e.apply_symm_apply z])).symm
  · by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨w, hw, hwe⟩ := (hg 0 (Finset.mem_univ _)).ge ⟨t, ht, rfl⟩
      simp only [Fin.val_zero, Nat.cast_zero, segment_shearPt] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      have hx' : x ∈ Ioo (0 : ℝ) 1 := by
        have hre := congrArg Complex.re hwe
        simp only [stripShift_re] at hre
        refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
        · rw [← h, hside 0 (Or.inl rfl), shearPt_re] at hre
          linarith [(hl.re_mem t ht').1]
        · rw [h, hside 0 (Or.inr rfl), shearPt_re] at hre
          linarith [(hl.re_mem t ht').2]
      have hGl : G (shearPt d x 0) = l t := by
        rw [hGin _ (by simpa using hx')]
        simpa [K, ρ, stripShift] using hwe
      rw [e.symm_apply_eq.2 hGl.symm]
      simp
    · simp only [mem_Ioo, not_and_or, not_lt] at ht'
      rcases ht' with h | h
      · obtain rfl : t = 0 := le_antisymm h ht.1
        rw [e.symm_apply_eq.2 (hGout _ (by simp [hl.left])).symm, h0]
        simp
      · obtain rfl : t = 1 := le_antisymm ht.2 h
        rw [e.symm_apply_eq.2 (hGout _ (by simp [hl.right])).symm, h1]
        simp

end Manifold3.SeifertIsotopy

end
