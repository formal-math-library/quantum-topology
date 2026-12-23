/-
The upright line of the switch in turned blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Line
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Sides
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageAbsorb

/-!
# The upright line

Let the bottom end and the top end `i` be absorbable. Where the lower side consists of the collar
`i` and half of the fibre, the level meets the real axis of the pants between the outer end and
the hole of the other top end in a circle. Moved to the middle level, with the collar `i` absorbed
and the collar `0` given out, this circle lies over a line of the chart that is upright over the
half of the fibre about `π` and follows the wall of the outer collar over the other half.

## Main definitions

* `Manifold3.SeifertBlocks.OuterInterval`: the interval of the real axis.

## Main results

* `Manifold3.SeifertBlocks.exists_upright`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

/-- The real points between the outer end and the hole that is not that of the end `i`. -/
def OuterInterval (i : Fin 3) (z : ℂ) : Prop :=
  z.im = 0 ∧ if i = 1 then 3 / 4 < z.re else z.re < 0

/-- Two collars have no common point. -/
theorem eq_of_collarEnd {u v : ℝ} (hu : u ≤ -2) (hv : v ≤ -2) {z : ℂ} (hz : z ∈ domain)
    {j k : Fin 3} (hj : collarEnd u j z) (hk : collarEnd v k z) : j = k := by
  obtain ⟨w, hw, χ, rfl⟩ := exists_ring_of_collarEnd hv hz hk
  exact ((collarEnd_ring_iff hu (hw.trans hv) j k χ).1 hj).1

/-- The interval keeps off the collar of the end `i`. -/
theorem OuterInterval.not_collarEnd {i : Fin 3} (hi : i ≠ 0) {u : ℝ} (hu : u ≤ -2) {z : ℂ}
    (h : OuterInterval i z) : ¬collarEnd u i z := by
  obtain ⟨hr, -⟩ := radii_of_le hu
  obtain ⟨-, hre⟩ := h
  intro hc
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  · rw [collarEnd_one] at hc
    simp only [if_true] at hre
    linarith [(abs_le.1 (Complex.abs_re_le_norm z)).2]
  · rw [collarEnd_two] at hc
    simp only [show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false] at hre
    have h := (abs_le.1 (Complex.abs_re_le_norm (z - Sweep.hole))).1
    simp only [Complex.sub_re, Sweep.hole, Complex.ofReal_re] at h hc
    linarith

/-- The abscissa over the real points of the interval. -/
def uprightX (i : Fin 3) : ℝ :=
  if i = 1 then -(1 / 4) else 1 / 4

variable {ε : ℝ} (hg : IsSaddleProfile (Sweep.profile ε))

/-- **The sheet over the interval** at the abscissa `uprightX i`, and conversely. -/
theorem outerInterval_fullSheet (i : Fin 3) (ψ : ℝ) :
    OuterInterval i (Sweep.saddlePoint (hg.fullSheet (uprightX i, ψ))) ∧
      ∀ s, (Circle.exp (2 * π * ψ), s) ∈ saddleSurface (Sweep.profile ε) →
        OuterInterval i (Sweep.saddlePoint s) → s = hg.fullSheet (uprightX i, ψ) := by
  set q : ℝ × ℝ := (uprightX i, ψ) with hq
  have him : ∀ s, (Sweep.saddlePoint s).im = 3 / 8 * s.im := fun s => by
    simp [Sweep.saddlePoint, Sweep.saddle]
  have hcos : Real.cos (2 * π * q.1) = 0 := by
    simp only [q, uprightX]
    split_ifs
    · rw [show 2 * π * (-(1 / 4)) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    · rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]
  have hsin : Real.sin (2 * π * q.1) = if i = 1 then -1 else 1 := by
    simp only [q, uprightX]
    split_ifs
    · rw [show 2 * π * (-(1 / 4)) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    · rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two]
  obtain ⟨l, hre, himr, -⟩ := hg.radicand_re_im q
  obtain ⟨hs4, hc4, -⟩ := IsSaddleProfile.four_pi q.1
  have hc4' : Real.cos (4 * π * q.1) = -1 := by rw [hc4, hcos]; ring
  have hs4' : Real.sin (4 * π * q.1) = 0 := by rw [hs4, hcos]; ring
  have hrad : hg.radicand q = ((1 + Real.exp l : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [hre, hc4', Complex.ofReal_re]
      ring
    · rw [himr, hs4', Complex.ofReal_im]
      ring
  have hnorm : ‖hg.radicand q‖ = 1 + Real.exp l := by
    rw [hrad, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hP : hg.rootRe q ^ 2 = 1 + Real.exp l := by
    rw [hg.rootRe_sq, hnorm, hrad, Complex.ofReal_re]
    ring
  have hPpos : 1 < hg.rootRe q := by
    have h0 : 0 ≤ hg.rootRe q := Real.sqrt_nonneg _
    nlinarith [Real.exp_pos l]
  have hQ : hg.rootIm q = 0 := hg.rootIm_eq_zero hcos
  have hre' : (hg.fullSheet q).re = if i = 1 then hg.rootRe q else -hg.rootRe q := by
    simp only [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, hsin]
    split_ifs <;> simp [Real.sign_of_neg, Real.sign_of_pos]
  have him' : (hg.fullSheet q).im = 0 := by
    simp [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet, hQ]
  refine ⟨⟨by rw [him, him', mul_zero], ?_⟩, fun s hs hI => ?_⟩
  · rw [saddlePoint_re, hre']
    split_ifs <;> linarith
  obtain ⟨hsi, hsr⟩ := hI
  rw [him, mul_eq_zero] at hsi
  replace hsi := hsi.resolve_left (by norm_num)
  rw [saddlePoint_re] at hsr
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : ℂ) = s := ⟨s.re, Complex.ext rfl (by simp [hsi])⟩
  simp only [Complex.ofReal_re] at hsr
  have ha : 1 < a ^ 2 := by split_ifs at hsr <;> nlinarith
  have hdir : (1 : ℂ) - (a : ℂ) ^ 2 =
      (‖(1 : ℂ) - (a : ℂ) ^ 2‖ : ℂ) * Complex.exp ((4 * π * q.1 : ℝ) * Complex.I) := by
    rw [one_sub_sq_real, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hc4', Complex.ofReal_re]
      ring
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hs4', Complex.ofReal_im]
      ring
  have he := hg.eq_value hs hdir
  have hsq : a ^ 2 = 1 + Real.exp l := by
    have h1 : hg.radicand q = ((a ^ 2 : ℝ) : ℂ) := by
      rw [IsSaddleProfile.radicand, ← he, sub_sub_cancel, Complex.ofReal_pow]
    exact_mod_cast h1.symm.trans hrad
  refine Complex.ext ?_ (by rw [him', Complex.ofReal_im])
  rw [Complex.ofReal_re, hre']
  split_ifs at hsr ⊢ <;> nlinarith [hP, hPpos]

/-- The point of the outer circle in the interval. -/
theorem outerInterval_ring {i : Fin 3} (hi : i ≠ 0) {u : ℝ} (hu : u ≤ -2) :
    OuterInterval i (ring 0 u (if i = 1 then 0 else π)) := by
  obtain ⟨-, hR⟩ := radii_of_le hu
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  · refine ⟨by simp [ring], ?_⟩
    simp [ring]
    linarith
  · refine ⟨by simp [ring], ?_⟩
    simp [ring]
    linarith

/-- A point of the interval on the outer circle is that point. -/
theorem OuterInterval.eq_ring {i : Fin 3} (hi : i ≠ 0) {u : ℝ} (hu : u ≤ -2) {z : ℂ}
    (h : OuterInterval i z) (hn : ‖z‖ = outerRadius u) :
    z = ring 0 u (if i = 1 then 0 else π) := by
  obtain ⟨him, hre⟩ := h
  rw [← (Complex.abs_re_eq_norm).2 him] at hn
  obtain ⟨-, hR⟩ := radii_of_le hu
  obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
  · simp only [if_true] at hre ⊢
    rw [abs_of_pos (by linarith)] at hn
    exact Complex.ext (by simp [ring, hn]) (by simp [ring, him])
  · simp only [show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false] at hre ⊢
    rw [abs_of_neg hre] at hn
    exact Complex.ext (by simp [ring, ← hn]) (by simp [ring, him])

theorem sqrt_two_mul_cos_le_one {ψ : ℝ} (h : ψ ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    √2 * Real.cos (2 * π * ψ) ≤ 1 := by
  have hc : Real.cos (2 * π * ψ) ≤ Real.cos (π / 4) := by
    rcases le_or_gt ψ (1 / 2) with h' | h'
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, h.1])
    · rw [show 2 * π * ψ = 2 * π - 2 * π * (1 - ψ) by ring, Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, h.2])
  rw [Real.cos_pi_div_four] at hc
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

theorem one_lt_sqrt_two_mul_cos {ψ : ℝ} (h : |ψ| < 1 / 8) :
    1 < √2 * Real.cos (2 * π * ψ) := by
  have hc : Real.cos (π / 4) < Real.cos (2 * π * ψ) := by
    rw [← Real.cos_abs (2 * π * ψ), abs_mul, abs_of_pos Real.two_pi_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at hc
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_pos.2 (two_pos (α := ℝ))]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- A common point of two opposite standard sides lies over the middle. -/
theorem pants_mem_level_iff {u : ℝ} (hu : u ≤ -2) (S : Set (Fin 3)) {φ : ℝ} {z : ℂ}
    (hz : z ∈ domain) :
    B.pants (φ, z) ∈ B.stdSide u S 1 ∩ B.stdSide u Sᶜ (-1) ↔ z ∈ middleRegion u ∧
      (Real.cos φ = 0 ∨ (Real.cos φ ≤ 0 ∧ ∃ j ∉ S, collarEnd u j z) ∨
        (0 ≤ Real.cos φ ∧ ∃ j ∈ S, collarEnd u j z)) := by
  rw [mem_inter_iff, B.pants_mem_stdSide_iff hz, B.pants_mem_stdSide_iff hz, one_mul,
    neg_mul, one_mul, neg_nonpos]
  constructor
  · rintro ⟨⟨j, hj, hjc⟩ | ⟨hm, hc⟩, ⟨k, hk, hkc⟩ | ⟨hm', hc'⟩⟩
    · exact absurd (eq_of_collarEnd hu hu hz hjc hkc ▸ hj) hk
    · exact ⟨hm', Or.inr (Or.inr ⟨hc', j, hj, hjc⟩)⟩
    · exact ⟨hm, Or.inr (Or.inl ⟨hc, k, hk, hkc⟩)⟩
    · exact ⟨hm, Or.inl (le_antisymm hc hc')⟩
  · rintro ⟨hm, h | ⟨h, k, hk, hkc⟩ | ⟨h, j, hj, hjc⟩⟩
    · exact ⟨Or.inr ⟨hm, h.le⟩, Or.inr ⟨hm, h.ge⟩⟩
    · exact ⟨Or.inr ⟨hm, h⟩, Or.inl ⟨k, hk, hkc⟩⟩
    · exact ⟨Or.inl ⟨j, hj, hjc⟩, Or.inr ⟨hm, h⟩⟩

variable [T2Space M]

/-- **The upright line.** With `p = α 0 β 0` an abscissa `X` of period `p`, off the strips of
part `i` over the half about `π`, such that isotopies of the turned blocks carry the line over
`X` on the middle level onto the real circle of the other standard level. -/
theorem exists_upright (hε : 0 < ε) (hε' : ε ≤ 1 / 8) {i : Fin 3} (hi : i ≠ 0)
    (h0 : α 0 = 1 ∨ α 0 = -1) (hαi : α i = 1 ∨ α i = -1) {u : ℝ} (hu : u ≤ -4) :
    ∃ X : ℝ → ℝ, Continuous X ∧ (∀ ψ, ∀ n : ℤ, X (ψ + n) = X ψ + (n * (α 0 * β 0) : ℤ)) ∧
      (∀ ψ, (X ψ, ψ) ∉ slits) ∧
      (∀ ψ, ∀ k : ℤ, Real.cos (2 * π * ψ) ≤ 0 → stripPart k = i →
        X ψ ∉ Icc ((k : ℝ) / 2) ((k + 1) / 2)) ∧
      ∃ K : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ K 1 ∧
        K '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u {i} 1 ∧
        K '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u ({i}ᶜ) (-1) ∧
        K '' range (fun ψ => B.middlePoint ψ (hg.fullSheet (X ψ, ψ))) =
          (B.stdSide u {i} 1 ∩ B.stdSide u ({i}ᶜ) (-1)) ∩
            {x | ∃ φ, ∃ z ∈ domain, OuterInterval i z ∧ B.pants (φ, z) = x} := by
  classical
  have hu2 : u ≤ -2 := by linarith
  obtain ⟨k, hk, -, hlo, hhi, htrack, Xf, hXc, hXs, hX0, hXπ, harc⟩ :=
    B.exists_stage_track hε hε' hg hu
  obtain ⟨k₀, hk₀, habs₀, hfix₀, hwall₀⟩ :=
    B.exists_stage_absorb h0 hu (h := 1) (Or.inl rfl)
  obtain ⟨kᵢ, hkᵢ, habsᵢ, hfixᵢ, -⟩ :=
    B.exists_stage_absorb hαi hu (h := 1) (Or.inl rfl)
  set p : ℤ := α 0 * β 0 with hp
  set χI : ℝ := if i = 1 then 0 else π with hχI
  have hXI : Xf χI = uprightX i := by
    simp only [χI, uprightX]
    split_ifs
    exacts [hX0, hXπ]
  set X : ℝ → ℝ := fun ψ => Xf (χI + 2 * π * p * lineStair ψ) with hX
  have hXcont : Continuous X :=
    hXc.comp (continuous_const.add (continuous_const.mul continuous_lineStair))
  have hXp : ∀ ψ : ℝ, ∀ n : ℤ, X (ψ + n) = X ψ + (n * p : ℤ) := fun ψ n => by
    simp only [X, lineStair_add_int]
    rw [show χI + 2 * π * p * (lineStair ψ + n) =
      χI + 2 * π * p * lineStair ψ + (n * p : ℤ) * (2 * π) by push_cast; ring, hXs]
  have hstraight : ∀ ψ : ℝ, ∀ n : ℤ, ψ - n ∈ Icc (1 / 8 : ℝ) (7 / 8) →
      X ψ = uprightX i + (n * p : ℤ) := fun ψ n h => by
    simp only [X, lineStair_of_straight h]
    rw [show χI + 2 * π * p * (n : ℝ) = χI + (n * p : ℤ) * (2 * π) by push_cast; ring, hXs, hXI]
  have hcase : ∀ ψ : ℝ, (∃ n : ℤ, ψ - n ∈ Icc (1 / 8 : ℝ) (7 / 8)) ∨ 0 < Real.cos (2 * π * ψ) :=
    fun ψ => by
      obtain ⟨n, h | h⟩ := exists_straight_or_arc ψ
      · right
        obtain ⟨h1, h2⟩ := abs_le.1 h
        rw [show 2 * π * ψ = 2 * π * (ψ - n) + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      · exact Or.inl ⟨n, h⟩
  have hslit : ∀ ψ, (X ψ, ψ) ∉ slits := fun ψ hm => by
    rcases hcase ψ with ⟨n, hn⟩ | hc
    · have h := hm.1
      simp only [hstraight ψ n hn, mul_add, show 2 * π * ((n * p : ℤ) : ℝ) =
        ((n * p : ℤ) : ℝ) * (2 * π) by ring, Real.sin_add_int_mul_two_pi, uprightX] at h
      split_ifs at h
      · rw [show 2 * π * (-(1 / 4)) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at h
        norm_num at h
      · rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two] at h
        norm_num at h
    · exact hm.2.not_gt hc
  have hoff : ∀ ψ, ∀ k' : ℤ, Real.cos (2 * π * ψ) ≤ 0 → stripPart k' = i →
      X ψ ∉ Icc ((k' : ℝ) / 2) ((k' + 1) / 2) := fun ψ k' hc hk' hmem => by
    obtain ⟨n, hn⟩ := (hcase ψ).resolve_right hc.not_gt
    obtain ⟨l, rfl⟩ := (BandCoord.stripPart_eq_iff hi k').1 hk'
    rw [hstraight ψ n hn] at hmem
    push_cast at hmem
    set N : ℤ := 2 * (n * p) - 2 * l with hN
    have hcastN : (N : ℝ) = 2 * (n * p) - 2 * l := by simp [hN]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
    · simp only [uprightX, BandCoord.parity, if_true, Int.cast_zero, add_zero] at hmem
      have h1 : (1 / 2 : ℝ) ≤ N ∧ (N : ℝ) ≤ 3 / 2 :=
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have h2 : 1 ≤ N ∧ N ≤ 1 := ⟨by
        by_contra hlt
        have : (N : ℝ) ≤ 0 := by exact_mod_cast (by omega : N ≤ 0)
        linarith, by
        by_contra hlt
        have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        linarith⟩
      omega
    · simp only [uprightX, BandCoord.parity, show ((2 : Fin 3) = 1) = False from eq_false
        (by decide), if_false, Int.cast_one] at hmem
      have h1 : (1 / 2 : ℝ) ≤ N ∧ (N : ℝ) ≤ 3 / 2 :=
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have h2 : 1 ≤ N ∧ N ≤ 1 := ⟨by
        by_contra hlt
        have : (N : ℝ) ≤ 0 := by exact_mod_cast (by omega : N ≤ 0)
        linarith, by
        by_contra hlt
        have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        linarith⟩
      omega
  -- the isotopy, and its sides
  set K : M ≃ₜ M := kᵢ⁻¹ * k₀ * k with hK
  have hKap : ∀ x, K x = kᵢ.symm (k₀ (k x)) := fun _ => rfl
  have hKim : ∀ S T, k₀ '' (k '' S) = kᵢ '' T → K '' S = T := fun S T h => by
    have h' := congrArg (kᵢ.symm '' ·) h
    simp only [image_image, Homeomorph.symm_apply_apply, image_id'] at h'
    simpa only [hKap] using h'
  have hempty : ({i} : Set (Fin 3)) = insert i ∅ := by simp
  have hbot : K '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u {i} 1 := hKim _ _ <| by
    rw [hlo, show ({0} : Set (Fin 3)) = insert 0 ∅ by simp, (habs₀ ∅ (notMem_empty 0)).1, hempty,
      (habsᵢ ∅ (notMem_empty i)).1]
  have htop : K '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u ({i}ᶜ) (-1) := hKim _ _ <| by
    have e : insert (0 : Fin 3) ({1, 2} : Set (Fin 3)) = insert i ({i}ᶜ) := by
      ext l
      simp only [mem_insert_iff, mem_singleton_iff, mem_compl_iff]
      exact iff_of_true (by fin_cases l <;> simp) (em _)
    rw [hhi, (habs₀ {1, 2} (by simp)).2, e, (habsᵢ _ (by simp)).2]
  refine ⟨X, hXcont, hXp, hslit, hoff, K, (hkᵢ.inv_one.mul_one hk₀).mul_one hk, hbot, htop, ?_⟩
  -- the collar `i` moves no point over the interval
  have hsymm : ∀ φ, ∀ z ∈ domain, OuterInterval i z →
      kᵢ.symm (B.pants (φ, z)) = B.pants (φ, z) := fun φ z hz hI => by
    conv_lhs => rw [← hfixᵢ φ z hz (Or.inl (hI.not_collarEnd hi le_rfl))]
    exact kᵢ.symm_apply_apply _
  have hRmid : ring 0 u χI ∈ middleRegion u :=
    (ring_mem_middleRegion_iff hu2 hu2 0 χI).2 le_rfl
  have hRcol : collarEnd u 0 (ring 0 u χI) :=
    (collarEnd_ring_iff hu2 hu2 0 0 χI).2 ⟨rfl, le_rfl⟩
  have hlev : ∀ ψ, B.height ε (B.middlePoint ψ (hg.fullSheet (X ψ, ψ))) = midValue := fun ψ => by
    have hmem := hg.fullSheet_mem (hslit ψ)
    exact (B.height_middlePoint_eq_iff hε hε' (inPants_of_mem_surface hε hε' hmem)).2 hmem
  -- points of the level off the wall of the collar `0`
  have hkeep : ∀ φ, ∀ z ∈ domain, z ∈ middleRegion u → Real.cos φ ≤ 0 →
      (Real.cos φ = 0 ∨ ∃ j ≠ 0, collarEnd u j z) → k₀ (B.pants (φ, z)) = B.pants (φ, z) :=
    fun φ z hz hm _ h => hfix₀ φ z hz (h.elim (fun h => Or.inr ⟨hm, h⟩) fun ⟨j, hj, hjc⟩ =>
      Or.inl fun hc => hj (eq_of_collarEnd hu2 le_rfl hz hjc hc))
  ext y
  constructor
  · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
    obtain ⟨n, hn | hn⟩ := exists_straight_or_arc ψ
    · -- over the half about `0`
      set t := ψ - n
      have hψn : ψ = t + n := by simp [t]
      have hXt : X t = Xf (χI + 2 * π * p * (4 * t - 1 / 2)) := by
        simp only [X, lineStair_of_arc (show |t - ((0 : ℤ) : ℝ)| ≤ 1 / 8 by simpa using hn)]
        push_cast
        ring_nf
      have hpt : B.middlePoint ψ (hg.fullSheet (X ψ, ψ)) =
          B.middlePoint t (hg.fullSheet (X t, t)) := by
        rw [hψn, hXp, hg.fullSheet_add_int (X t, t) (n * p) n, B.middlePoint_add_int _
          (inPants_of_mem_surface hε hε' (hg.fullSheet_mem (hslit t)))]
      set φ := 2 * π * t
      have hφ : |φ| ≤ π / 4 := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have ht : φ / (2 * π) = t := by simp only [φ]; field_simp
      have he := harc (χI + 2 * π * p * (4 * t - 1 / 2)) φ hφ
      rw [ht, ← hXt] at he
      obtain ⟨f1, f2⟩ := abs_le.1 hφ
      have hcos : 0 ≤ Real.cos (2 * φ) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hcos' : Real.cos (π - 2 * φ) ≤ 0 := by rw [Real.cos_pi_sub]; linarith
      have hwall := hwall₀ (2 * φ) (χI + 2 * π * p * (4 * t - 1 / 2)) (by rwa [one_mul])
      rw [show χI + 2 * π * p * (4 * t - 1 / 2) + ((α 0 * β 0 : ℤ) : ℝ) * (π - 2 * (2 * φ)) = χI by
        rw [← hp]; simp only [φ]; ring] at hwall
      have hI : OuterInterval i (ring 0 u χI) := outerInterval_ring hi hu2
      have hKy : K (B.middlePoint ψ (hg.fullSheet (X ψ, ψ))) =
          B.pants (π - 2 * φ, ring 0 u χI) := by
        rw [hKap, hpt, he, hwall, hsymm _ _ (ring_mem_domain _ _ _) hI]
      rw [hKy]
      exact ⟨(B.pants_mem_level_iff hu2 {i} (ring_mem_domain _ _ _)).2
        ⟨hRmid, Or.inr (Or.inl ⟨hcos', 0, by simpa using hi.symm, hRcol⟩)⟩,
        _, _, ring_mem_domain _ _ _, hI, rfl⟩
    · -- over the half about `π`
      set x0 := uprightX i with hx0
      have hXψ : X ψ = x0 + (n * p : ℤ) := hstraight ψ n hn
      have hs : hg.fullSheet (X ψ, ψ) = hg.fullSheet (x0, ψ) := by
        have h := hg.fullSheet_add_int (x0, ψ) (n * p) 0
        rw [Int.cast_zero, add_zero] at h
        rw [hXψ, h]
      obtain ⟨hI₁, -⟩ := outerInterval_fullSheet hg i ψ
      have hd := inPants_of_mem_surface hε hε' (hg.fullSheet_mem (hslit ψ))
      rw [← hx0, ← hs] at hI₁
      obtain ⟨φ', z', hz', he, haxis, hint, hcos, -⟩ := htrack (2 * π * ψ) _ hd (hlev ψ)
      have hc' : Real.cos φ' ≤ 0 := hcos.2 (by
        have h := sqrt_two_mul_cos_le_one hn
        rwa [mul_sub, show 2 * π * (n : ℝ) = n * (2 * π) by ring, Real.cos_sub_int_mul_two_pi] at h)
      have hI : OuterInterval i z' := by
        obtain ⟨j1, j2⟩ := hint hI₁.1
        refine ⟨haxis.1 hI₁.1, ?_⟩
        have h := hI₁.2
        split_ifs at h ⊢
        exacts [j2.1 h, j1.1 h]
      have hin : B.pants (φ', z') ∈ B.stdSide u {0} 1 ∩ B.stdSide u ({0}ᶜ) (-1) := by
        have e : ({0}ᶜ : Set (Fin 3)) = {1, 2} := by
          ext l
          fin_cases l <;> simp
        rw [e, ← hlo, ← hhi, ← he]
        exact ⟨mem_image_of_mem k (hlev ψ).le, mem_image_of_mem k (hlev ψ).ge⟩
      obtain ⟨hm, hor⟩ := (B.pants_mem_level_iff hu2 {0} hz').1 hin
      have hor' : Real.cos φ' = 0 ∨ ∃ j ≠ 0, collarEnd u j z' := by
        rcases hor with h | ⟨-, j, hj, hjc⟩ | ⟨h, -⟩
        exacts [Or.inl h, Or.inr ⟨j, hj, hjc⟩, Or.inl (le_antisymm hc' h)]
      have hKy : K (B.middlePoint ψ (hg.fullSheet (X ψ, ψ))) = B.pants (φ', z') := by
        rw [hKap, middlePoint, he, hkeep φ' z' hz' hm hc' hor', hsymm _ _ hz' hI]
      rw [hKy]
      refine ⟨(B.pants_mem_level_iff hu2 {i} hz').2 ⟨hm, ?_⟩, φ', z', hz', hI, rfl⟩
      refine hor'.imp id fun ⟨j, _, hjc⟩ => Or.inl ⟨hc', j, ?_, hjc⟩
      rintro (rfl : j = i)
      exact hI.not_collarEnd hi hu2 hjc
  · rintro ⟨hy, φ, z, hz, hI, rfl⟩
    obtain ⟨hm, hor⟩ := (B.pants_mem_level_iff hu2 {i} hz).1 hy
    have hcos : Real.cos φ ≤ 0 := by
      rcases hor with h | ⟨h, -⟩ | ⟨-, j, rfl, hjc⟩
      exacts [h.le, h, absurd hjc (hI.not_collarEnd hi hu2)]
    by_cases hwall : collarEnd u 0 z
    · -- on the wall of the outer collar
      have hzR : z = ring 0 u χI :=
        hI.eq_ring hi hu2 (le_antisymm hm.1 hwall)
      subst hzR
      obtain ⟨n, hn⟩ : ∃ n : ℤ, |φ - n * (2 * π) - π| ≤ π / 2 := by
        have h := (cos_nonpos_iff (φ / (2 * π))).1 (by
          rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne'])
        refine ⟨⌊φ / (2 * π)⌋, ?_⟩
        rw [show φ - (⌊φ / (2 * π)⌋ : ℝ) * (2 * π) - π =
          2 * π * (Int.fract (φ / (2 * π)) - 1 / 2) by rw [Int.fract]; field_simp,
          abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      obtain ⟨n1, n2⟩ := abs_le.1 hn
      set t : ℝ := (π - (φ - n * (2 * π))) / (4 * π) with ht'
      have htabs : |t| ≤ 1 / 8 := by
        rw [ht', abs_div, abs_of_pos (show 0 < 4 * π by positivity),
          div_le_iff₀ (by positivity), abs_le]
        constructor <;> nlinarith [Real.pi_pos]
      refine ⟨_, ⟨t, rfl⟩, ?_⟩
      have hXt : X t = Xf (χI + 2 * π * p * (4 * t - 1 / 2)) := by
        simp only [X, lineStair_of_arc (show |t - ((0 : ℤ) : ℝ)| ≤ 1 / 8 by simpa using htabs)]
        push_cast
        ring_nf
      obtain ⟨t1, t2⟩ := abs_le.1 htabs
      have he := harc (χI + 2 * π * p * (4 * t - 1 / 2)) (2 * π * t) (by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos])
      rw [show 2 * π * t / (2 * π) = t by field_simp, ← hXt] at he
      have hw := hwall₀ (2 * (2 * π * t)) (χI + 2 * π * p * (4 * t - 1 / 2)) (by
        rw [one_mul]
        exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      rw [show χI + 2 * π * p * (4 * t - 1 / 2) +
        ((α 0 * β 0 : ℤ) : ℝ) * (π - 2 * (2 * (2 * π * t))) = χI by rw [← hp]; ring] at hw
      rw [hKap, he, hw, hsymm _ _ (ring_mem_domain _ _ _) (outerInterval_ring hi hu2)]
      exact (B.pants_eq_iff _ _ _ _ (ring_mem_domain _ _ _) (ring_mem_domain _ _ _)).2
        ⟨rfl, -n, by push_cast; rw [ht']; field_simp; ring⟩
    · -- off it
      have hor' : Real.cos φ = 0 ∨ ∃ j ≠ 0, collarEnd u j z := by
        rcases hor with h | ⟨-, j, -, hjc⟩ | ⟨-, j, rfl, hjc⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, fun e => hwall (e ▸ hjc), hjc⟩
        · exact absurd hjc (hI.not_collarEnd hi hu2)
      have hin : B.pants (φ, z) ∈ B.stdSide u {0} 1 ∩ B.stdSide u ({0}ᶜ) (-1) :=
        (B.pants_mem_level_iff hu2 {0} hz).2 ⟨hm,
          hor'.imp id fun ⟨j, hj, hjc⟩ => Or.inl ⟨hcos, j, hj, hjc⟩⟩
      have e : ({0}ᶜ : Set (Fin 3)) = {1, 2} := by
        ext l
        fin_cases l <;> simp
      rw [e, ← hlo, ← hhi, ← image_inter k.injective] at hin
      obtain ⟨x, ⟨hx1, hx2⟩, hkx⟩ := hin
      have hxlev : B.height ε x = midValue := le_antisymm hx1 hx2
      obtain ⟨ψ, s, hs, rfl⟩ := B.exists_middlePoint_of_mem_level hε hε' hxlev
      have hd := inPants_of_mem_surface hε hε' hs
      obtain ⟨φ', z', hz', he, haxis, hint, hcos', -⟩ := htrack (2 * π * ψ) _ hd hxlev
      rw [middlePoint, he] at hkx
      obtain ⟨rfl, l, hl⟩ := (B.pants_eq_iff _ _ _ _ hz' hz).1 hkx
      have hcφ : Real.cos φ' ≤ 0 := by
        rwa [show φ' = φ + l * (2 * π) by linarith, Real.cos_add_int_mul_two_pi]
      have hIs : OuterInterval i (Sweep.saddlePoint s) := by
        obtain ⟨j1, j2⟩ := hint (haxis.2 hI.1)
        refine ⟨haxis.2 hI.1, ?_⟩
        have h := hI.2
        split_ifs at h ⊢
        exacts [j2.2 h, j1.2 h]
      have hs' := (outerInterval_fullSheet hg i ψ).2 s hs hIs
      obtain ⟨n, hn⟩ : ∃ n : ℤ, ψ - n ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
        obtain ⟨n, hn | hn⟩ := exists_straight_or_arc ψ
        · rcases hn.eq_or_lt with he' | hlt
          · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)).1 he' with h | h
            · exact ⟨n, by rw [h]; norm_num⟩
            · exact ⟨n - 1, by push_cast; constructor <;> linarith⟩
          · exfalso
            have h := one_lt_sqrt_two_mul_cos hlt
            rw [mul_sub, show 2 * π * (n : ℝ) = n * (2 * π) by ring,
              Real.cos_sub_int_mul_two_pi] at h
            exact h.not_ge (hcos'.1 hcφ)
        · exact ⟨n, hn⟩
      have hXψ : hg.fullSheet (X ψ, ψ) = s := by
        have h := hg.fullSheet_add_int (uprightX i, ψ) (n * p) 0
        rw [Int.cast_zero, add_zero] at h
        rw [hstraight ψ n hn, h, ← hs']
      refine ⟨_, ⟨ψ, rfl⟩, ?_⟩
      have hpt : B.pants (φ, z') = B.pants (φ', z') :=
        (B.pants_eq_iff _ _ _ _ hz hz').2 ⟨rfl, -l, by push_cast; linarith⟩
      show K (B.middlePoint ψ (hg.fullSheet (X ψ, ψ))) = _
      rw [hXψ, hKap, middlePoint, he, ← hpt, hkeep φ z' hz hm hcos hor', hsymm _ _ hz hI]

end Manifold3.SeifertBlocks

end
