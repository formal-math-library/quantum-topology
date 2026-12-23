/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Gated
import Canon.Lemmas.Skein.RelKauffman.Gaps
import Canon.Lemmas.Skein.BandAnnulus

/-!
# The parametrisation of the cut of a gated family

The part of a gated family of bands inside the cylinder is parametrised by formulas in the
window data alone.  The annuli are the bands without window.  On a band with windows the middle
part of every window is a gap outside the cylinder; the rectangles are the arcs between the
gaps: the `j`-th rectangle is the lengthwise piece of the band `iW j` from the parameter
`entryAt tW cW j`, at which the band comes back into the cylinder through the strip `σ j`, to
the beginning of the next gap of the band.

## Main definitions

* `Skein.RelKauffmanCylinder.entryAt`, `Skein.RelKauffmanCylinder.exitAt`: the parameters at
  which a band enters and leaves the cylinder through a strip.
* `Skein.RelKauffmanCylinder.cutBands`, `Skein.RelKauffmanCylinder.cutArcs`: the annuli and the
  rectangles of the cut.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.isGapFamily`: the middle parts of the windows are gaps.
* `Skein.RelKauffmanCylinder.IsGated.isRelLinkParam_cut`: the cut is a relative link.
* `Skein.RelKauffmanCylinder.IsGated.inter_cyl_eq`: it is the part of the family in the cylinder.
* `Skein.RelKauffmanCylinder.IsGated.exists_cutArcs_piece`: lengthwise pieces of the bands
  inside the cylinder are lengthwise pieces of the annuli and of the rectangles.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### The cylinder -/

/-- The first coordinate of a point of a radial collar. -/
@[simp]
theorem collar_apply_zero (θ w r t : ℝ) : collar θ w r t 0 = r * Real.cos (θ + w * t) := by
  simp [collar]

/-- The second coordinate of a point of a radial collar. -/
@[simp]
theorem collar_apply_one (θ w r t : ℝ) : collar θ w r t 1 = r * Real.sin (θ + w * t) := by
  simp [collar]

/-- The radial collars lie at the height `1/2`. -/
@[simp]
theorem collar_apply_two (θ w r t : ℝ) : collar θ w r t 2 = 1 / 2 := by
  simp [collar]

/-- The points over the open unit disc at heights in `(0, 1)` are interior points of the
cylinder. -/
theorem mem_interior_cyl {p : E3} (h0 : p 0 ^ 2 + p 1 ^ 2 < 1) (h1 : 0 < p 2) (h2 : p 2 < 1) :
    p ∈ interior cyl := by
  have c : ∀ i : Fin 3, Continuous fun p : E3 => p i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  have hopen : IsOpen {p : E3 | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 2 ∧ p 2 < 1} :=
    (isOpen_lt (((c 0).pow 2).add ((c 1).pow 2)) continuous_const).and
      ((isOpen_lt continuous_const (c 2)).and (isOpen_lt (c 2) continuous_const))
  have hsub : {p : E3 | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 2 ∧ p 2 < 1} ⊆ cyl := fun q hq =>
    ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  exact interior_maximal hsub hopen ⟨h0, h1, h2⟩

/-- The points over the unit circle, and outside it, are not interior points of the cylinder. -/
theorem notMem_interior_cyl {p : E3} (h : 1 ≤ p 0 ^ 2 + p 1 ^ 2) : p ∉ interior cyl := by
  have hcl : p ∈ closure (cylᶜ : Set E3) := by
    have hc : Tendsto (fun c : ℝ => c • p) (𝓝[>] (1 : ℝ)) (𝓝 p) := by
      have h1 : Continuous fun c : ℝ => c • p := continuous_id.smul continuous_const
      have h2 := h1.tendsto 1
      rw [one_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with c hc1 hmem
    have h3 := hmem.1
    simp only [PiLp.smul_apply, smul_eq_mul] at h3
    have hc2 : (1 : ℝ) < c := hc1
    have h4 : (c * p 0) ^ 2 + (c * p 1) ^ 2 = c ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
    have h5 : 1 < c ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg c)]
  rw [closure_compl] at hcl
  exact hcl

/-- The arena lies in the interior of the cylinder. -/
theorem arena_subset_interior_cyl : arena ⊆ interior cyl := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_lt] at h2
  exact mem_interior_cyl (lt_trans h1 (by norm_num)) (by linarith) (by linarith)

/-- A point of the cylinder lies on its boundary if and only if it is not an interior point. -/
theorem mem_regionBoundary_cyl_iff {p : E3} (hp : p ∈ cyl) :
    p ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔ p ∉ interior cyl := by
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty,
    frontier, Set.mem_sdiff]
  exact and_iff_right (subset_closure hp)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The standard framed points lie in the cylinder. -/
theorem stdPts_mem_cyl (θ : Fin (2 * n) → ℝ) (w : ℝ) (i : Fin (2 * n)) (t : ℝ) :
    stdPts θ w i t ∈ cyl := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stdPts, collar_sq_add_sq]
    norm_num
  · rw [stdPts, collar_apply_two]
    norm_num
  · rw [stdPts, collar_apply_two]
    norm_num

/-- The standard framed points are not interior points of the cylinder. -/
theorem stdPts_notMem_interior_cyl (θ : Fin (2 * n) → ℝ) (w : ℝ) (i : Fin (2 * n)) (t : ℝ) :
    stdPts θ w i t ∉ interior cyl :=
  notMem_interior_cyl (by rw [stdPts, collar_sq_add_sq]; norm_num)

/-- Every framed point is the first or the second framed point of a strip. -/
theorem exists_eq_gateA_or_gateB (i : Fin (2 * n)) : ∃ l : Fin n, i = gateA l ∨ i = gateB l := by
  refine ⟨⟨i / 2, by omega⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · left
    ext
    simp only [gateA]
    omega
  · right
    ext
    simp only [gateB]
    omega

/-! ### The outer strips and the cylinder -/

namespace IsOuterStrips

/-- The two ends of a strip lie in the interior of the cylinder. -/
theorem mem_interior_cyl (hσ : IsOuterStrips θ w σ) (l : Fin n) {x : ℝ} (t : ℝ) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) (h : x < 1 / 4 ∨ 3 / 4 < x) : σ l (x, t) ∈ interior cyl := by
  have h2 : σ l (x, t) 2 = 1 / 2 := hσ.planar l x t
  refine RelKauffmanCylinder.mem_interior_cyl ?_ (by rw [h2]; norm_num) (by rw [h2]; norm_num)
  rcases h with h | h
  · rw [hσ.start l x t h.le, collar_sq_add_sq]
    nlinarith
  · rw [hσ.finish l x t h.le, collar_sq_add_sq]
    nlinarith

/-- The middle of a strip lies outside the cylinder. -/
theorem notMem_cyl (hσ : IsOuterStrips θ w σ) (l : Fin n) {x t : ℝ} (h1 : 1 / 4 < x)
    (h2 : x < 3 / 4) (ht : |t| ≤ 1) : σ l (x, t) ∉ cyl := fun h =>
  absurd h.1 (not_le.mpr (hσ.outside l x t h1 h2 ht))

/-- The strip leaves the cylinder through its first framed point, along its direction. -/
theorem apply_quarter (hσ : IsOuterStrips θ w σ) (l : Fin n) (t : ℝ) :
    σ l (1 / 4, t) = stdPts θ w (gateA l) t := by
  rw [hσ.start l (1 / 4) t le_rfl, stdPts, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num]

/-- The strip enters the cylinder through its second framed point, against its direction. -/
theorem apply_three_quarters (hσ : IsOuterStrips θ w σ) (l : Fin n) (t : ℝ) :
    σ l (3 / 4, t) = stdPts θ w (gateB l) (-t) := by
  rw [hσ.finish l (3 / 4) t le_rfl, stdPts, show (7 / 4 : ℝ) - 3 / 4 = 1 by norm_num]

end IsOuterStrips

/-! ### Entries and exits -/

/-- The parameter at which the band `iW j` enters the cylinder through the strip `σ j`: the
strip parameter `3/4` if the band runs along the strip, `1/4` if it runs against it. -/
def entryAt (tW cW : Fin n → ℝ) (j : Fin n) : ℝ :=
  tW j + cW j * (if 0 < cW j then 3 / 4 else 1 / 4)

/-- The parameter at which the band `iW j` leaves the cylinder through the strip `σ j`: the
strip parameter `1/4` if the band runs along the strip, `3/4` if it runs against it. -/
def exitAt (tW cW : Fin n → ℝ) (j : Fin n) : ℝ :=
  tW j + cW j * (if 0 < cW j then 1 / 4 else 3 / 4)

/-- The framed point through which the band enters the cylinder from the strip `σ j`. -/
def entryGate (cW : Fin n → ℝ) (j : Fin n) : Fin (2 * n) :=
  if 0 < cW j then gateB j else gateA j

/-- The framed point through which the band leaves the cylinder into the strip `σ j`. -/
def exitGate (cW : Fin n → ℝ) (j : Fin n) : Fin (2 * n) :=
  if 0 < cW j then gateA j else gateB j

/-- The two framed points of a strip are the one of the entry and the one of the exit. -/
theorem entryGate_exitGate_cases (cW : Fin n → ℝ) (l : Fin n) :
    (entryGate cW l = gateB l ∧ exitGate cW l = gateA l) ∨
      (entryGate cW l = gateA l ∧ exitGate cW l = gateB l) := by
  by_cases h : 0 < cW l
  · exact Or.inl ⟨if_pos h, if_pos h⟩
  · exact Or.inr ⟨if_neg h, if_neg h⟩

namespace IsGated

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}

/-- A window runs along the band with the width coordinate of the band, or against it with the
opposite width coordinate. -/
theorem sign_cases (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) :
    (0 < cW l ∧ eW l = 1) ∨ (cW l < 0 ∧ eW l = -1) := by
  obtain ⟨h1, h2⟩ := hg.sign l
  rcases (abs_eq zero_le_one).mp h2 with h | h
  · left
    rw [h, mul_one] at h1
    exact ⟨h1, h⟩
  · right
    rw [h] at h1
    exact ⟨by linarith, h⟩

/-- The band along a window, in the width coordinate of the band. -/
theorem apply_window (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) (m : ℤ) {x t : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) (ht : |t| ≤ 1) : Ψ (iW l) (tW l + cW l * x + m, t) = σ l (x, eW l * t) := by
  have he : eW l * (eW l * t) = t := by
    rcases hg.sign_cases l with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> ring
  have habs : |eW l * t| ≤ 1 := by
    rw [abs_mul, (hg.sign l).2, one_mul]
    exact ht
  rw [hg.band.apply_add_int, ← hg.window l x (eW l * t) h0 h1 habs, he]

/-- A parameter of a band lies, modulo `1`, in at most one window, at one place. -/
theorem window_unique (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) {l l' : Fin n}
    (hl : iW l = iW l') (m : ℤ) {x x' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h0' : 0 ≤ x') (h1' : x' ≤ 1)
    (h : tW l + cW l * x + m = tW l' + cW l' * x') : l = l' ∧ x = x' := by
  have e1 := hg.apply_window l m h0 h1 (t := 0) (by simp)
  have e2 := hg.apply_window l' 0 h0' h1' (t := 0) (by simp)
  rw [Int.cast_zero, add_zero, mul_zero] at e2
  rw [h, hl, e2, mul_zero] at e1
  obtain ⟨h3, h4, -⟩ := hσ.inj l l' x x' 0 0 h0 h1 h0' h1' (by simp) (by simp) e1.symm
  exact ⟨h3, h4⟩

/-- The speed of a window does not vanish. -/
theorem cW_ne_zero (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) : cW l ≠ 0 := by
  rcases hg.sign_cases l with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ne'
  · exact h.ne

/-- The parameters between the exit and the entry of a window are those of the middle part of
the window. -/
theorem exitAt_le_iff (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) (x : ℝ) :
    (exitAt tW cW l ≤ tW l + cW l * x ∧ tW l + cW l * x ≤ entryAt tW cW l) ↔
      (1 / 4 ≤ x ∧ x ≤ 3 / 4) := by
  rcases hg.sign_cases l with ⟨h, -⟩ | ⟨h, -⟩
  · simp only [entryAt, exitAt, if_pos h, add_le_add_iff_left, mul_le_mul_iff_right₀ h]
  · simp only [entryAt, exitAt, if_neg h.not_gt, add_le_add_iff_left, mul_le_mul_left_of_neg h]
    exact and_comm

/-- The parameters strictly between the exit and the entry of a window are those of the open
middle part of the window. -/
theorem exitAt_lt_iff (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) (x : ℝ) :
    (exitAt tW cW l < tW l + cW l * x ∧ tW l + cW l * x < entryAt tW cW l) ↔
      (1 / 4 < x ∧ x < 3 / 4) := by
  rcases hg.sign_cases l with ⟨h, -⟩ | ⟨h, -⟩
  · simp only [entryAt, exitAt, if_pos h, add_lt_add_iff_left, mul_lt_mul_iff_right₀ h]
  · simp only [entryAt, exitAt, if_neg h.not_gt, add_lt_add_iff_left, mul_lt_mul_left_of_neg h]
    exact and_comm

/-- Every parameter is a strip parameter of a given window. -/
theorem exists_param (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) (v : ℝ) :
    ∃ x, tW l + cW l * x = v :=
  ⟨(v - tW l) / cW l, by rw [mul_div_cancel₀ _ (hg.cW_ne_zero l)]; ring⟩

/-- The entry of a window is a strip parameter of the window. -/
theorem exists_entryAt_eq (tW cW : Fin n → ℝ) (j : Fin n) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ entryAt tW cW j = tW j + cW j * x := by
  by_cases h : 0 < cW j
  · exact ⟨3 / 4, by norm_num, by norm_num, by rw [entryAt, if_pos h]⟩
  · exact ⟨1 / 4, by norm_num, by norm_num, by rw [entryAt, if_neg h]⟩

/-- **The middle parts of the windows are gaps of the bands.** -/
theorem isGapFamily (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) :
    IsGapFamily iW (entryAt tW cW) (exitAt tW cW) := by
  refine ⟨fun l => ?_, fun l j m hl h1 h2 => ?_⟩
  · rcases hg.sign_cases l with ⟨h, -⟩ | ⟨h, -⟩
    · simp only [entryAt, exitAt, if_pos h]
      linarith
    · simp only [entryAt, exitAt, if_neg h.not_gt]
      linarith
  · obtain ⟨x₀, hx₀⟩ := hg.exists_param l (entryAt tW cW j - m)
    obtain ⟨x₁, h0, h1', hx₁⟩ := exists_entryAt_eq tW cW j
    have hx := (hg.exitAt_le_iff l x₀).mp ⟨by rw [hx₀]; linarith, by rw [hx₀]; linarith⟩
    obtain ⟨rfl, rfl⟩ := hg.window_unique hσ hl m (x := x₀) (x' := x₁) (by linarith [hx.1])
      (by linarith [hx.2]) h0 h1' (by rw [hx₀, ← hx₁]; ring)
    refine ⟨rfl, ?_⟩
    have hm : (m : ℝ) = 0 := by linarith
    exact_mod_cast hm

/-- The points of a band with parameter inside a gap lie outside the cylinder. -/
theorem notMem_cyl_of_gap (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (l : Fin n)
    (m : ℤ) {s t : ℝ} (h1 : exitAt tW cW l + m < s) (h2 : s < entryAt tW cW l + m) (ht : |t| ≤ 1) :
    Ψ (iW l) (s, t) ∉ cyl := by
  obtain ⟨x, hx⟩ := hg.exists_param l (s - m)
  have hx' := (hg.exitAt_lt_iff l x).mp ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
  have e := hg.apply_window l m (x := x) (by linarith [hx'.1]) (by linarith [hx'.2]) ht
  rw [hx, sub_add_cancel] at e
  rw [e]
  refine hσ.notMem_cyl l hx'.1 hx'.2 ?_
  rw [abs_mul, (hg.sign l).2, one_mul]
  exact ht

/-- The points of a band with parameter inside an arc are interior points of the cylinder. -/
theorem mem_interior_cyl_of_arc (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (j : Fin n) {d t : ℝ} (h1 : 0 < d) (h2 : d < arcLen iW (entryAt tW cW) (exitAt tW cW) j)
    (ht : |t| ≤ 1) : Ψ (iW j) (entryAt tW cW j + d, t) ∈ interior cyl := by
  by_cases hw : InWindow iW tW cW 0 1 (iW j) (entryAt tW cW j + d)
  · obtain ⟨l, m, x, hl, hx0, hx1, hs⟩ := hw
    rw [hs, ← hl, hg.apply_window l m hx0 hx1 ht]
    refine hσ.mem_interior_cyl l _ hx0 hx1 ?_
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have hx := (hg.exitAt_le_iff l x).mpr hc
    exact (hg.isGapFamily hσ).not_gap_lt hl m (by linarith [hx.1]) (by linarith [hx.2])
  · exact arena_subset_interior_cyl (hg.inner _ _ t ht hw)

/-- At the entry of a window the band crosses a framed point, against its direction. -/
theorem apply_entryAt (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    {t : ℝ} (ht : |t| ≤ 1) :
    Ψ (iW j) (entryAt tW cW j, t) = stdPts θ w (entryGate cW j) (-t) := by
  rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
  · have e := hg.apply_window j 0 (x := 3 / 4) (by norm_num) (by norm_num) ht
    rw [Int.cast_zero, add_zero, he, one_mul, hσ.apply_three_quarters] at e
    rw [entryAt, entryGate, if_pos h, if_pos h, e]
  · have e := hg.apply_window j 0 (x := 1 / 4) (by norm_num) (by norm_num) ht
    rw [Int.cast_zero, add_zero, he, neg_one_mul, hσ.apply_quarter] at e
    rw [entryAt, entryGate, if_neg h.not_gt, if_neg h.not_gt, e]

/-- At the exit of a window the band crosses a framed point, along its direction. -/
theorem apply_exitAt (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    (m : ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    Ψ (iW j) (exitAt tW cW j + m, t) = stdPts θ w (exitGate cW j) t := by
  rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
  · have e := hg.apply_window j m (x := 1 / 4) (by norm_num) (by norm_num) ht
    rw [he, one_mul, hσ.apply_quarter] at e
    rw [exitAt, exitGate, if_pos h, if_pos h, e]
  · have e := hg.apply_window j m (x := 3 / 4) (by norm_num) (by norm_num) ht
    rw [he, neg_one_mul, hσ.apply_three_quarters, neg_neg] at e
    rw [exitAt, exitGate, if_neg h.not_gt, if_neg h.not_gt, e]

end IsGated

/-! ### The annuli and the rectangles of the cut -/

section Cut

variable {k : ℕ} (iW : Fin n → Fin k) (tW cW : Fin n → ℝ)

/-- The number of bands without window. -/
def cutCard : ℕ :=
  Fintype.card {i : Fin k // ∀ l, iW l ≠ i}

/-- The index of the `i'`-th band without window. -/
def cutIdx (i' : Fin (cutCard iW)) : Fin k :=
  ((Fintype.equivFin {i : Fin k // ∀ l, iW l ≠ i}).symm i').1

/-- The annuli of the cut of the family `Ψ`: the bands without window. -/
def cutBands (Ψ : Fin k → ℝ × ℝ → E3) (i' : Fin (cutCard iW)) : ℝ × ℝ → E3 :=
  Ψ (cutIdx iW i')

/-- The rectangles of the cut of the family `Ψ`: the `j`-th one is the lengthwise piece of the
band `iW j` from the entry of the window `j` to the next exit of the band. -/
def cutArcs (Ψ : Fin k → ℝ × ℝ → E3) (j : Fin n) (p : ℝ × ℝ) : E3 :=
  Ψ (iW j) (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * p.1, p.2)

/-- Different indices of the cut are indices of different bands without window. -/
theorem cutIdx_injective : Function.Injective (cutIdx iW) := fun _ _ h =>
  (Fintype.equivFin _).symm.injective (Subtype.ext h)

/-- The bands of the cut have no window. -/
theorem cutIdx_ne (i' : Fin (cutCard iW)) (l : Fin n) : iW l ≠ cutIdx iW i' :=
  ((Fintype.equivFin {i : Fin k // ∀ l, iW l ≠ i}).symm i').2 l

variable {iW} in
/-- Every band without window is a band of the cut. -/
theorem exists_cutIdx_eq {i : Fin k} (h : ∀ l, iW l ≠ i) : ∃ i', cutIdx iW i' = i :=
  ⟨Fintype.equivFin _ ⟨i, h⟩, by unfold cutIdx; rw [Equiv.symm_apply_apply]⟩

end Cut

/-- The differential of the map `(s, t) ↦ (e + c s, t)` of the plane is injective for
`c ≠ 0`. -/
theorem injective_mfderiv_affine (e : ℝ) {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (e + c * q.1, q.2)) p) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (e + c * q.1, q.2)) (signMap c) p :=
    ((hasFDerivAt_fst.const_mul c).const_add e).prodMk hasFDerivAt_snd
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact signMap_injective hc

namespace IsGated

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}

/-- The annuli of the cut lie in the interior of the cylinder. -/
theorem cutBands_mem_interior (hg : IsGated σ Ψ iW tW cW eW) (i' : Fin (cutCard iW)) (s : ℝ)
    {t : ℝ} (ht : |t| ≤ 1) : cutBands iW Ψ i' (s, t) ∈ interior cyl := by
  refine arena_subset_interior_cyl (hg.inner _ s t ht ?_)
  rintro ⟨l, -, -, hl, -⟩
  exact cutIdx_ne iW i' l hl

/-- The inside of a rectangle of the cut lies in the interior of the cylinder. -/
theorem cutArcs_mem_interior (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (j : Fin n) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : |t| ≤ 1) :
    cutArcs iW tW cW Ψ j (s, t) ∈ interior cyl := by
  have hpos := (hg.isGapFamily hσ).arcLen_pos j
  exact hg.mem_interior_cyl_of_arc hσ j (mul_pos hpos hs0) (mul_lt_of_lt_one_right hpos hs1) ht

/-- A rectangle of the cut begins at a framed point, run through against its direction. -/
theorem cutArcs_zero (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    {t : ℝ} (ht : |t| ≤ 1) : cutArcs iW tW cW Ψ j (0, t) = stdPts θ w (entryGate cW j) (-t) := by
  rw [cutArcs, mul_zero, add_zero, hg.apply_entryAt hσ j ht]

/-- A rectangle of the cut which ends at the exit of the window `l` ends at a framed point, run
through along its direction. -/
theorem cutArcs_one (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) {j l : Fin n}
    {m : ℤ} (hl : iW l = iW j)
    (he : entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j = exitAt tW cW l + m)
    {t : ℝ} (ht : |t| ≤ 1) : cutArcs iW tW cW Ψ j (1, t) = stdPts θ w (exitGate cW l) t := by
  rw [cutArcs, mul_one, he, ← hl, hg.apply_exitAt hσ l m ht]

/-- The rectangles of the cut lie in the cylinder. -/
theorem cutArcs_mem_cyl (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : |t| ≤ 1) : cutArcs iW tW cW Ψ j (s, t) ∈ cyl := by
  rcases hs0.eq_or_lt with rfl | hs0
  · rw [hg.cutArcs_zero hσ j ht]
    exact stdPts_mem_cyl _ _ _ _
  rcases hs1.eq_or_lt with rfl | hs1
  · obtain ⟨l, m, hl, he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
    rw [hg.cutArcs_one hσ hl he ht]
    exact stdPts_mem_cyl _ _ _ _
  · exact interior_subset (hg.cutArcs_mem_interior hσ j hs0 hs1 ht)

/-- The rectangles of the cut are embedded and pairwise disjoint. -/
theorem cutArcs_inj (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) {j j' : Fin n}
    {s t s' t' : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : |t| ≤ 1) (hs0' : 0 ≤ s') (hs1' : s' ≤ 1)
    (ht' : |t'| ≤ 1) (h : cutArcs iW tW cW Ψ j (s, t) = cutArcs iW tW cW Ψ j' (s', t')) :
    j = j' ∧ s = s' ∧ t = t' := by
  have hgap := hg.isGapFamily hσ
  obtain ⟨hi, htt, m, hm⟩ := hg.band.2.2.2.1 (iW j) (iW j') _ t _ t' ht ht' h
  have hpos := hgap.arcLen_pos j
  have hpos' := hgap.arcLen_pos j'
  obtain ⟨rfl, hm0⟩ := hgap.arc_disjoint hi (m := m)
    (u := entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * s)
    (by nlinarith) (by nlinarith) (by rw [← hm]; nlinarith) (by rw [← hm]; nlinarith)
  rw [hm0, Int.cast_zero, add_zero] at hm
  exact ⟨rfl, (mul_left_cancel₀ hpos.ne' (add_left_cancel hm)).symm, htt⟩

/-- A point of a rectangle of the cut with parameter `(s + m - e) / L`, where `e` is the entry
of the window and `L` the length of the arc, is the point of the band with parameter `s`. -/
theorem cutArcs_div (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    (m : ℤ) (s t : ℝ) :
    cutArcs iW tW cW Ψ j
      ((s + m - entryAt tW cW j) / arcLen iW (entryAt tW cW) (exitAt tW cW) j, t) =
        Ψ (iW j) (s, t) := by
  have hpos := (hg.isGapFamily hσ).arcLen_pos j
  rw [cutArcs, mul_div_cancel₀ _ hpos.ne', ← hg.band.apply_add_int (iW j) s t m]
  congr 2
  ring

/-- A parameter of a band with windows at which the band is in the cylinder lies, modulo `1`,
in an arc of the band. -/
theorem exists_mem_arc_of_mem_cyl (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    {l₀ : Fin n} {s t : ℝ} (ht : |t| ≤ 1) (h : Ψ (iW l₀) (s, t) ∈ cyl) :
    ∃ (j : Fin n) (m : ℤ), iW j = iW l₀ ∧ entryAt tW cW j ≤ s + m ∧
      s + m ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
  refine (hg.isGapFamily hσ).exists_mem_arc ⟨l₀, rfl⟩ fun l m hl h1 h2 => ?_
  rw [← hl] at h
  exact hg.notMem_cyl_of_gap hσ l m h1 h2 ht h

/-- **The cut of a gated family is a relative link**, parametrised by the bands without window
and the arcs between the gaps of the other bands. -/
theorem isRelLinkParam_cut (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) (cutBands iW Ψ) (cutArcs iW tW cW Ψ) := by
  have hgap := hg.isGapFamily hσ
  have hA : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * q.1, q.2) := fun j => by
    fun_prop
  have hcomp : ∀ j, cutArcs iW tW cW Ψ j = Ψ (iW j) ∘ fun q : ℝ × ℝ =>
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * q.1, q.2) := fun j => rfl
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ (cutArcs iW tW cW Ψ j) := fun j => by
    rw [hcomp j]
    exact (hg.band.1 (iW j)).comp (hA j).contMDiff
  have hrect : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn
  refine ⟨hg.band.reindex (cutIdx_injective iW), fun i s t ht => hg.cutBands_mem_interior i s ht,
    fun j => (hsm j).contMDiffOn, fun j p hp => ?_, fun j j' p hp p' hp' h => ?_,
    fun i j s t ht p hp h => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · rw [mfderivWithin_eq_mfderiv (hrect p hp) ((hsm j).mdifferentiableAt (by simp)), hcomp j,
      mfderiv_comp p ((hg.band.1 (iW j)).mdifferentiableAt (by simp))
        ((hA j).contMDiff.mdifferentiableAt (by simp))]
    exact (hg.band.2.2.1 (iW j) _ _ (abs_le.mpr hp.2)).comp
      (injective_mfderiv_affine _ (hgap.arcLen_pos j).ne' p)
  · obtain ⟨h1, h2, h3⟩ := hg.cutArcs_inj hσ hp.1.1 hp.1.2 (abs_le.mpr hp.2) hp'.1.1 hp'.1.2
      (abs_le.mpr hp'.2) h
    exact ⟨h1, Prod.ext h2 h3⟩
  · exact cutIdx_ne iW i j (hg.band.2.2.2.1 _ _ _ _ _ _ ht (abs_le.mpr hp.2) h).1.symm
  · obtain ⟨s, t⟩ := p
    have hmem := hg.cutArcs_mem_cyl hσ j hp.1.1 hp.1.2 (abs_le.mpr hp.2)
    refine ⟨hmem, ?_⟩
    rw [mem_regionBoundary_cyl_iff hmem]
    constructor
    · intro hni
      by_contra hc
      rw [not_or] at hc
      exact hni (hg.cutArcs_mem_interior hσ j (lt_of_le_of_ne hp.1.1 (Ne.symm hc.1))
        (lt_of_le_of_ne hp.1.2 hc.2) (abs_le.mpr hp.2))
    · rintro (h0 | h1)
      · simp only at h0
        subst h0
        rw [hg.cutArcs_zero hσ j (abs_le.mpr hp.2)]
        exact stdPts_notMem_interior_cyl _ _ _ _
      · simp only at h1
        subst h1
        obtain ⟨l, m, hl, he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
        rw [hg.cutArcs_one hσ hl he (abs_le.mpr hp.2)]
        exact stdPts_notMem_interior_cyl _ _ _ _
  · obtain ⟨l, m, hl, he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
    exact ⟨entryGate cW j, exitGate cW l, fun t ht =>
      ⟨hg.cutArcs_zero hσ j (abs_le.mpr ht), hg.cutArcs_one hσ hl he (abs_le.mpr ht)⟩⟩
  · obtain ⟨l, hl⟩ := exists_eq_gateA_or_gateB i
    have hentry : cutArcs iW tW cW Ψ l (0, 0) = stdPts θ w (entryGate cW l) 0 := by
      rw [hg.cutArcs_zero hσ l (by simp), neg_zero]
    obtain ⟨j, m, hj, he⟩ := hgap.exists_add_arcLen_eq_exit l
    have hexit : cutArcs iW tW cW Ψ j (1, 0) = stdPts θ w (exitGate cW l) 0 :=
      hg.cutArcs_one hσ hj.symm he (by simp)
    rcases entryGate_exitGate_cases cW l with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hl with rfl | rfl
      · exact ⟨j, Or.inr (by rw [hexit, h2])⟩
      · exact ⟨l, Or.inl (by rw [hentry, h1])⟩
    · rcases hl with rfl | rfl
      · exact ⟨l, Or.inl (by rw [hentry, h1])⟩
      · exact ⟨j, Or.inr (by rw [hexit, h2])⟩

/-- The cut of a gated family is its part inside the cylinder. -/
theorem inter_cyl_eq (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) :
    bandSet Ψ ∩ cyl = bandSet (cutBands iW Ψ) ∪ arcSet (cutArcs iW tW cW Ψ) := by
  ext x
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    by_cases hi : ∀ l, iW l ≠ i
    · obtain ⟨i', rfl⟩ := exists_cutIdx_eq hi
      exact Or.inl ⟨i', s, t, ht, rfl⟩
    · rw [not_forall] at hi
      obtain ⟨l₀, hl₀⟩ := hi
      obtain rfl := not_not.mp hl₀
      obtain ⟨j, m, hj, h1, h2⟩ := hg.exists_mem_arc_of_mem_cyl hσ ht hx
      have hpos := (hg.isGapFamily hσ).arcLen_pos j
      exact Or.inr ⟨j, (s + m - entryAt tW cW j) / arcLen iW (entryAt tW cW) (exitAt tW cW) j, t,
        div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith), ht,
        by rw [hg.cutArcs_div hσ j m s t, hj]⟩
  · rintro (⟨i', s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact ⟨⟨cutIdx iW i', s, t, ht, rfl⟩, interior_subset (hg.cutBands_mem_interior i' s ht)⟩
    · exact ⟨⟨iW j, _, t, ht, rfl⟩, hg.cutArcs_mem_cyl hσ j hs0 hs1 ht⟩

/-- Every lengthwise piece of a band of a gated family which lies in the interior of the
cylinder is a lengthwise piece of an annulus or of a rectangle of the cut. -/
theorem exists_cutArcs_piece (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (i : Fin k) {α β : ℝ} (hαβ : α ≤ β)
    (h : ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ i (s, t) ∈ interior cyl) :
    (∃ i', cutBands iW Ψ i' = Ψ i) ∨ ∃ (j : Fin n) (t₀ c : ℝ), 0 < c ∧ ∀ s ∈ Icc α β,
      0 ≤ t₀ + c * s ∧ t₀ + c * s ≤ 1 ∧
        ∀ t, cutArcs iW tW cW Ψ j (t₀ + c * s, t) = Ψ i (s, t) := by
  by_cases hi : ∀ l, iW l ≠ i
  · obtain ⟨i', rfl⟩ := exists_cutIdx_eq hi
    exact Or.inl ⟨i', rfl⟩
  rw [not_forall] at hi
  obtain ⟨l₀, hl₀⟩ := hi
  obtain rfl := not_not.mp hl₀
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, m, hj, h1, h2⟩ := hg.exists_mem_arc_of_mem_cyl hσ (t := 0) (by simp)
    (interior_subset (h α ⟨le_rfl, hαβ⟩ 0 h00))
  have hpos := (hg.isGapFamily hσ).arcLen_pos j
  have hβ : β + m ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
    by_contra hc
    rw [not_le] at hc
    have h3 := h (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - m)
      ⟨by linarith, by linarith⟩ 0 h00
    obtain ⟨l, m', hl, he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
    have h4 := hg.cutArcs_one hσ hl he (t := 0) (by simp)
    rw [cutArcs, mul_one] at h4
    rw [← hj, ← hg.band.apply_add_int (iW j) _ 0 m, sub_add_cancel, h4] at h3
    exact stdPts_notMem_interior_cyl _ _ _ _ h3
  refine Or.inr ⟨j, (m - entryAt tW cW j) / arcLen iW (entryAt tW cW) (exitAt tW cW) j,
    1 / arcLen iW (entryAt tW cW) (exitAt tW cW) j, one_div_pos.mpr hpos, fun s hs => ?_⟩
  have e : (m - entryAt tW cW j) / arcLen iW (entryAt tW cW) (exitAt tW cW) j +
      1 / arcLen iW (entryAt tW cW) (exitAt tW cW) j * s =
        (s + m - entryAt tW cW j) / arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
    field_simp
    ring
  rw [e]
  exact ⟨div_nonneg (by linarith [hs.1]) hpos.le, (div_le_one hpos).mpr (by linarith [hs.2]),
    fun t => by rw [hg.cutArcs_div hσ j m s t, hj]⟩

end IsGated

end RelKauffmanCylinder

end Skein
