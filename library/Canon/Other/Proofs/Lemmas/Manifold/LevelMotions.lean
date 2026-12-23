import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion

/-!
# Shears and motions inside levels

Over a compact part of a plane set inside a region, the plane `y = 0` is sheared into thin levels,
and a plane field that depends on the level gives a motion of the region that keeps every level.

## Main results

* `Canon.exists_shearMotion`, `Canon.exists_levelMotion`.
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit vector across the plane `y = 0`. -/
def sliceNormal : E3 := EuclideanSpace.single 1 1

@[simp] theorem sliceNormal_zero : sliceNormal 0 = 0 := by simp [sliceNormal]

@[simp] theorem sliceNormal_one : sliceNormal 1 = 1 := by simp [sliceNormal]

@[simp] theorem sliceNormal_two : sliceNormal 2 = 0 := by simp [sliceNormal]

@[simp] theorem sliceCoord_sliceNormal : sliceCoord sliceNormal = 0 :=
  Complex.ext (by simp) (by simp)

/-- The slab over a compact plane set, in a thin neighbourhood inside the region. -/
theorem exists_slab {D : Set E3} {U : Set ℂ}
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ η > 0, ∃ K' : Set E3, IsCompact K' ∧ K' ⊆ interior D ∩ {p | 0 < p 2} ∧
      ∀ p : E3, sliceCoord p ∈ K → |p 1| ≤ η → p ∈ K' := by
  have hW : IsOpen (interior D ∩ {p : E3 | 0 < p 2}) := isOpen_interior.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous)
  obtain ⟨η, hη, hηW⟩ := (hK.image slicePoint.continuous).exists_cthickening_subset_open hW
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨(hUD q (hKU hq)).1, by simpa using (hUD q (hKU hq)).2⟩)
  refine ⟨η, hη, cthickening η (slicePoint '' K),
    (hK.image slicePoint.continuous).cthickening, hηW, fun p hp hy ↦
      mem_cthickening_of_dist_le _ (slicePoint (sliceCoord p)) η _ ⟨_, hp, rfl⟩ ?_⟩
  refine le_of_eq_of_le ?_ hy
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.sqrt_sq_eq_abs]

/-- A function of compact support in the plane set shears the plane to its small values: a motion
of the region takes each point of the plane where it is below `η` to that level and keeps the
points where it vanishes. -/
theorem exists_shearMotion {D : Set E3} (hD : IsClosed D) {U : Set ℂ}
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ η > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → (∀ q ∉ K, h q = 0) →
      ∃ S : E3 → E3, IsHalfSpaceMotion D S ∧
        (∀ q, |h q| < η → S (slicePoint q) = slicePoint q + h q • sliceNormal) ∧
        ∀ q, h q = 0 → S (slicePoint q) = slicePoint q := by
  obtain ⟨η, hη, K', hK', hK'W, hmem⟩ := exists_slab hUD hK hKU
  refine ⟨η / 2, by linarith, fun h hh h0 ↦ ?_⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by linarith, by linarith⟩
  let θ : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let X : ℝ × E3 → E3 := fun p ↦ (θ p.1 * χ (p.2 1) * h (sliceCoord p.2)) • sliceNormal
  have hy : ContDiff ℝ ∞ fun p : ℝ × E3 ↦ p.2 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hX : ContDiff ℝ ∞ X :=
    (((θ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp hy)).mul
      (hh.comp (sliceCoord.contDiff.comp contDiff_snd))).smul contDiff_const
  have hsupp : ∀ p : ℝ × E3, p ∉ Icc (-2 : ℝ) 3 ×ˢ K' → X p = 0 := fun p hp ↦ by
    have h3 : θ p.1 * χ (p.2 1) * h (sliceCoord p.2) = 0 := by
      by_contra hne
      simp only [mul_eq_zero, not_or] at hne
      obtain ⟨⟨h1, h2⟩, h3⟩ := hne
      refine hp ⟨?_, hmem _ (not_not.1 fun hq ↦ h3 (h0 _ hq)) ?_⟩
      · have : dist p.1 (1 / 2) < 2 := not_le.1 fun hd ↦ h1 (θ.zero_of_le_dist hd)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith [this.1, this.2]
      · have : dist (p.2 1) 0 < η := not_le.1 fun hd ↦ h2 (χ.zero_of_le_dist hd)
        simpa using this.le
    simp [X, h3]
  obtain ⟨S, hS, hfix, htr⟩ := exists_halfSpaceMotion_of_field hD hX hK'
    (hK'W.trans inter_subset_right) hsupp
    fun s x hx ↦ hsupp _ fun hm ↦ hx.2 (hK'W hm.2).1
  refine ⟨S, hS, fun q hq ↦ ?_, fun q hq ↦ hfix _ fun s ↦ by simp [X, hq]⟩
  -- the trajectory runs straight up at a bounded speed
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ → ℝ, c 0 = 0 ∧ c 1 = h q ∧
      ∀ s, HasDerivAt c (θ s * χ (c s) * h q) s := by
    have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ θ p.1 * χ p.2 * h q :=
      ((θ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)).mul contDiff_const
    have hVs : ∀ p : ℝ × ℝ, p ∉ Icc (-2 : ℝ) 3 ×ˢ closedBall (0 : ℝ) η →
        θ p.1 * χ p.2 * h q = 0 := fun p hp ↦ by
      by_contra hne
      simp only [mul_eq_zero, not_or] at hne
      refine hp ⟨?_, ?_⟩
      · have : dist p.1 (1 / 2) < 2 := not_le.1 fun hd ↦ hne.1.1 (θ.zero_of_le_dist hd)
        rw [Real.dist_eq, abs_lt] at this
        constructor <;> linarith [this.1, this.2]
      · exact mem_closedBall.2 (not_le.1 fun hd ↦ hne.1.2 (χ.zero_of_le_dist hd)).le
    obtain ⟨Φ, -, -, hΦ0, -, hΦd, -⟩ :=
      exists_timeField_motion hV (isCompact_closedBall (0 : ℝ) η) hVs
    refine ⟨fun s ↦ Φ s 0, hΦ0 0, ?_, fun s ↦ hΦd 0 s⟩
    -- below `η / 2` the speed is constant
    set f : ℝ → ℝ := fun s ↦ Φ s 0 with hf
    have hbound : ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ s * |h q| := fun s hs ↦ by
      have hle := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
        (f' := fun u ↦ θ u * χ (f u) * h q) (a := 0) (b := 1) (C := |h q|)
        (fun u _ ↦ (hΦd 0 u).hasDerivWithinAt) (fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg θ.nonneg,
            abs_of_nonneg χ.nonneg]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (mul_le_one₀ θ.le_one χ.nonneg χ.le_one)) s hs
      simpa [hf, hΦ0, mul_comm] using hle
    have hconst : ∀ u ∈ Icc (0 : ℝ) 1, θ u * χ (f u) * h q = h q := fun u hu ↦ by
      rw [θ.one_of_mem_closedBall (by
          rw [mem_closedBall, Real.dist_eq, abs_le]
          constructor <;> linarith [hu.1, hu.2]),
        χ.one_of_mem_closedBall ?_, one_mul, one_mul]
      have := (hbound u hu).trans (mul_le_of_le_one_left (abs_nonneg _) hu.2)
      simpa using this.trans hq.le
    have hlin : ∀ s ∈ Icc (0 : ℝ) 1, f s = s * h q := fun s hs ↦
      eq_of_has_deriv_right_eq (f' := fun _ ↦ h q) (a := 0) (b := 1)
        (fun u hu ↦ by
          have := (hΦd 0 u).hasDerivWithinAt (s := Ici u)
          rwa [hconst u (Ico_subset_Icc_self hu)] at this)
        (fun u _ ↦ by simpa using ((hasDerivAt_id u).mul_const (h q)).hasDerivWithinAt)
        (fun u _ ↦ (hΦd 0 u).continuousAt.continuousWithinAt)
        (by fun_prop) (by simp [hΦ0]) s hs
    simpa using hlin 1 (right_mem_Icc.2 zero_le_one)
  have := htr (fun s ↦ slicePoint q + c s • sliceNormal) fun s ↦ by
    refine (((hc s).smul_const sliceNormal).const_add (slicePoint q)).congr_deriv ?_
    simp [X]
  simpa [hc0, hc1] using this

/-- A plane field that depends on the level and vanishes off `[a, b] × K × [-η, η]` gives a motion
of the region that keeps every level and moves the points of a level along the field there. -/
theorem exists_levelMotion {D : Set E3} (hD : IsClosed D) {U : Set ℂ}
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ η > 0, ∀ Y : ℝ → ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ ↦ Y p.1 p.2.1 p.2.2) →
      ∀ a b : ℝ, (∀ s y q, ¬(s ∈ Icc a b ∧ |y| ≤ η ∧ q ∈ K) → Y s y q = 0) →
      ∃ M : ℝ → (E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3),
        ContDiff ℝ ∞ (fun p : ℝ × E3 ↦ M p.1 p.2) ∧ (∀ p, M 0 p = p) ∧
        IsHalfSpaceMotion D (M 1) ∧ (∀ t p, M t p 1 = p 1) ∧
        (∀ p, (∀ s, Y s (p 1) (sliceCoord p) = 0) → ∀ t, M t p = p) ∧
        ∀ (y : ℝ) (c : ℝ → ℂ), (∀ s, HasDerivAt c (Y s y (c s)) s) →
          M 1 (slicePoint (c 0) + y • sliceNormal) = slicePoint (c 1) + y • sliceNormal := by
  obtain ⟨η, hη, K', hK', hK'W, hmem⟩ := exists_slab hUD hK hKU
  refine ⟨η, hη, fun Y hY a b hY0 ↦ ?_⟩
  let X : ℝ × E3 → E3 := fun p ↦ slicePoint (Y p.1 (p.2 1) (sliceCoord p.2))
  have hy : ContDiff ℝ ∞ fun p : ℝ × E3 ↦ p.2 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hX : ContDiff ℝ ∞ X := slicePoint.contDiff.comp
    (hY.comp (contDiff_fst.prodMk (hy.prodMk (sliceCoord.contDiff.comp contDiff_snd))))
  have hsupp : ∀ p : ℝ × E3, p ∉ Icc a b ×ˢ K' → X p = 0 := fun p hp ↦ by
    show slicePoint _ = 0
    rw [hY0 _ _ _ fun h ↦ hp ⟨h.1, hmem _ h.2.2 h.2.1⟩, map_zero]
  obtain ⟨Φ, hΦ, hΦ', h0, hfix, hd, htr⟩ := exists_timeField_motion hX hK' hsupp
  have hkeep : ∀ p t, Φ t p 1 = p 1 := fun p t ↦ by
    have hd' : ∀ s, HasDerivAt (fun s ↦ Φ s p 1) 0 s := fun s ↦
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (hd p s)).congr_deriv (by simp [X])
    have := is_const_of_deriv_eq_zero (fun s ↦ (hd' s).differentiableAt) (fun s ↦ (hd' s).deriv) t 0
    rwa [h0] at this
  have hiso : IsIsotopicToIdIn 𝓘(ℝ, E3) {p : E3 | 0 < p 2} (Φ 1) := by
    refine ⟨Φ, ?_, ?_, h0, rfl, K', hK', hK'W.trans inter_subset_right,
      fun t x hx ↦ hfix x (fun s ↦ hsupp _ fun h ↦ hx h.2) t⟩ <;>
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exacts [hΦ.contMDiff, hΦ'.contMDiff]
  have hfr : ∀ t, ∀ x ∈ frontier D, Φ t x = x := fun t x hx ↦
    hfix x (fun s ↦ hsupp _ fun h ↦ hx.2 (hK'W h.2).1) t
  refine ⟨Φ, hΦ, h0, ⟨hiso, image_eq_of_family_fix_frontier hΦ.continuous (fun t ↦ (Φ t).bijective)
    h0 hD hfr 1, hfr 1⟩, fun t p ↦ hkeep p t,
    fun p hp t ↦ hfix p (fun s ↦ by simp [X, hp s]) t,
    fun y c hc ↦ htr (fun s ↦ slicePoint (c s) + y • sliceNormal) (fun s ↦ ?_) 1⟩
  refine ((slicePoint.hasFDerivAt.comp_hasDerivAt s (hc s)).add_const _).congr_deriv ?_
  simp [X]

end Canon

end
