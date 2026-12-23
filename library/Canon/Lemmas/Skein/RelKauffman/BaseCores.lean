/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Layering
import Canon.Lemmas.Skein.RelKauffman.PlateauGerm

/-!
# The base of the induction: the standard cores

A gated family whose cores have the heights of a layering is moved, through gated families, to
one whose arcs have the cores of the standard bands.

The cores are moved horizontally: along the inner part of an arc the point of the core at the
height `h` goes straight to the point of the core of the standard band of the arc at the same
height.  The heights of one arc are strictly monotone and the arcs lie in pairwise disjoint
slabs, so the cores stay embedded and pairwise disjoint all the way; the bands follow by a
family of germs which shears the band horizontally, and the thin bands along the last germs
are given by `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_germ_family`.

## Main definitions

* `Skein.RelKauffmanCylinder.coreShift`: the horizontal vector from a point to a point of the
  core of a standard band.
* `Skein.RelKauffmanCylinder.InInner`: the parameters of the inner parts of the arcs.
* `Skein.RelKauffmanCylinder.canonShift`, `Skein.RelKauffmanCylinder.canonSlope`: the horizontal
  shift of the cores of a gated family onto the standard cores, and its rate in the height.
* `Skein.RelKauffmanCylinder.shiftGerm`: the germs of bands along the shifted cores.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.eq_of_mem_inner_of_window`: the inner part of an arc meets
  the extended windows only in its two end points.
* `Skein.RelKauffmanCylinder.IsLayering.inner_height`,
  `Skein.RelKauffmanCylinder.IsLayering.eq_of_height_eq`: the heights of a layering along the
  inner parts of the arcs.
* `Skein.RelKauffmanCylinder.IsGated.add_canonShift`: the shifted cores are the standard cores.
* `Skein.RelKauffmanCylinder.injective_fderiv_shiftGerm`: the sheared germs are immersed at
  their cores.
* `Skein.RelKauffmanCylinder.exists_isGated_canonCore`: the standard cores.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The slabs -/

/-- Two open slabs which share a height are one. -/
theorem eq_of_mem_slab {n g g' : ℕ} {h : ℝ} (h1 : slabLevel n g < h)
    (h2 : h < slabLevel n g + slabStep n) (h1' : slabLevel n g' < h)
    (h2' : h < slabLevel n g' + slabStep n) : g = g' := by
  rcases lt_trichotomy g g' with hlt | heq | hgt
  · have := slabLevel_add_slabStep_lt n hlt
    linarith
  · exact heq
  · have := slabLevel_add_slabStep_lt n hgt
    linarith

/-! ### The shift to the core of a standard band -/

/-- The horizontal vector from the point `p` to the point of the core of the standard band from
the angle `θa` to the angle `θb` with the coordinate `τ`. -/
def coreShift (θa θb τ : ℝ) (p : E3) : E3 :=
  !₂[radLow τ * Real.cos θa + radLow (1 - τ) * Real.cos θb - p 0,
    radLow τ * Real.sin θa + radLow (1 - τ) * Real.sin θb - p 1, 0]

/-- The shift to the core of a standard band is horizontal. -/
theorem coreShift_apply_two (θa θb τ : ℝ) (p : E3) : coreShift θa θb τ p 2 = 0 := by
  simp [coreShift]

/-- A point at the height of the standard band is shifted to the point of its core. -/
theorem add_coreShift (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) {τ : ℝ} {p : E3}
    (h : p 2 = canonHeight n g τ) :
    p + coreShift θa θb τ p = canonBand θa θb w n g γ (τ, 0) := by
  rw [canonBand_core]
  refine KauffmanSphere.ext3 ?_ ?_ ?_ <;> simp [coreShift, h]

/-- The shift vanishes at the points of the core. -/
theorem coreShift_eq_zero {θa θb τ : ℝ} {p : E3}
    (h0 : p 0 = radLow τ * Real.cos θa + radLow (1 - τ) * Real.cos θb)
    (h1 : p 1 = radLow τ * Real.sin θa + radLow (1 - τ) * Real.sin θb) :
    coreShift θa θb τ p = 0 := by
  refine KauffmanSphere.ext3 ?_ ?_ ?_
  · simp [coreShift, h0]
  · simp [coreShift, h1]
  · simp [coreShift]

/-- The shift to the core of a standard band is smooth in the coordinate and the point. -/
theorem contDiff_coreShift (θa θb : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ → E3}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun s => coreShift θa θb (f s) (c s) := by
  have h0 : ContDiff ℝ ∞ fun s => radLow (f s) := contDiff_radLow.comp hf
  have h1 : ContDiff ℝ ∞ fun s => radLow (1 - f s) :=
    contDiff_radLow.comp (contDiff_const.sub hf)
  have hc' : ∀ i : Fin 3, ContDiff ℝ ∞ fun s => c s i := fun i => (contDiff_euclidean.1 hc) i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [coreShift] using ((h0.mul contDiff_const).add (h1.mul contDiff_const)).sub (hc' 0)
  · simpa [coreShift] using ((h0.mul contDiff_const).add (h1.mul contDiff_const)).sub (hc' 1)
  · simpa [coreShift] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))

/-- The shift vanishes at the point of a ray of the cylinder, at the distance `d` from the
lateral surface, when the coordinate is the coordinate of the standard band at the height of
that point: the core of the standard band runs along the rays of its two framed points. -/
theorem coreShift_eq_zero_of_ray {θa θb : ℝ} (n g : ℕ) (lo : Prop) [Decidable lo] {d h : ℝ}
    {p : E3} (hd : 3 / 8 - 1 / 32 ≤ d) (hd' : d ≤ 3 / 8)
    (hh : h = canonHeight n g (endCoord lo d))
    (h0 : p 0 = (1 - d) * Real.cos (if lo then θa else θb))
    (h1 : p 1 = (1 - d) * Real.sin (if lo then θa else θb)) :
    coreShift θa θb ((h - slabLevel n g) / slabStep n) p = 0 := by
  have hη := (slabStep_pos n).ne'
  by_cases hlo : lo
  · rw [endCoord, if_pos hlo, canonHeight_of_mem n g (by linarith) (by linarith)] at hh
    have hτ : (h - slabLevel n g) / slabStep n = d - 3 / 8 := by
      rw [hh]
      field_simp
      ring
    rw [if_pos hlo] at h0 h1
    rw [hτ]
    refine coreShift_eq_zero ?_ ?_
    · rw [radLow_of_le (by linarith), radLow_of_ge (by linarith), h0]
      ring
    · rw [radLow_of_le (by linarith), radLow_of_ge (by linarith), h1]
      ring
  · rw [endCoord, if_neg hlo, canonHeight_of_mem n g (by linarith) (by linarith)] at hh
    have hτ : (h - slabLevel n g) / slabStep n = 11 / 8 - d := by
      rw [hh]
      field_simp
      ring
    rw [if_neg hlo] at h0 h1
    rw [hτ]
    refine coreShift_eq_zero ?_ ?_
    · rw [radLow_of_ge (by linarith), radLow_of_le (by linarith), h0]
      ring
    · rw [radLow_of_ge (by linarith), radLow_of_le (by linarith), h1]
      ring

/-! ### The arcs of a gated family -/

section Arcs

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}

/-- A function of period `1` is invariant under the integer translations. -/
theorem apply_add_intCast_of_periodic {α : Type*} {f : ℝ → α} (h : ∀ s, f (s + 1) = f s)
    (s : ℝ) (z : ℤ) : f (s + z) = f s := by
  have hp : Function.Periodic f 1 := h
  simpa using hp.int_mul z s

/-- Two points of space with the same vertical projection have the same horizontal
coordinates. -/
theorem horizontal_eq_of_vertProj_eq {p q : E3} (h : vertProj p = vertProj q) :
    p 0 = q 0 ∧ p 1 = q 1 := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [vertProj, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1
  exact ⟨e0, e1⟩

/-- Every window begins an arc. -/
theorem exists_isArc (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (j : Fin n) :
    ∃ (j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m :=
  exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j

/-- The inner part of an arc lies inside the arc. -/
theorem mem_arc_of_mem_inner {iW : Fin n → Fin k} {tW cW : Fin n → ℝ} {j j' : Fin n} {u : ℝ}
    (hu : u ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :
    entryAt tW cW j ≤ u ∧ u ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
  have h1 := abs_nonneg (cW j)
  have h2 := abs_nonneg (cW j')
  simp only [innerStart, innerEnd, mem_Icc] at hu
  constructor <;> linarith [hu.1, hu.2]

namespace IsGated

/-- The parameter of a band at the distance `d` from the lateral surface after an entry, as a
strip parameter of the window. -/
theorem entryAt_add (hg : IsGated σ Ψ iW tW cW eW) (j : Fin n) (d : ℝ) :
    entryAt tW cW j + |cW j| * d =
      tW j + cW j * (if 0 < cW j then 3 / 4 + d else 1 / 4 - d) := by
  rcases hg.sign_cases j with ⟨h, -⟩ | ⟨h, -⟩
  · rw [entryAt, if_pos h, if_pos h, abs_of_pos h]
    ring
  · rw [entryAt, if_neg h.not_gt, if_neg h.not_gt, abs_of_neg h]
    ring

/-- The parameter of a band at the distance `d` from the lateral surface before an exit, as a
strip parameter of the window. -/
theorem exitAt_sub (hg : IsGated σ Ψ iW tW cW eW) (j : Fin n) (d : ℝ) :
    exitAt tW cW j - |cW j| * d =
      tW j + cW j * (if 0 < cW j then 1 / 4 - d else 3 / 4 + d) := by
  rcases hg.sign_cases j with ⟨h, -⟩ | ⟨h, -⟩
  · rw [exitAt, if_pos h, if_pos h, abs_of_pos h]
    ring
  · rw [exitAt, if_neg h.not_gt, if_neg h.not_gt, abs_of_neg h]
    ring

/-- After an entry the core of the band runs over the ray of the framed point of the entry, as
far as the radius `5/8`. -/
theorem core_entry (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 3 / 8) :
    Ψ (iW j) (entryAt tW cW j + |cW j| * d, 0) 0 = (1 - d) * Real.cos (θ (entryGate cW j)) ∧
      Ψ (iW j) (entryAt tW cW j + |cW j| * d, 0) 1 =
        (1 - d) * Real.sin (θ (entryGate cW j)) := by
  rw [hg.entryAt_add j d]
  rcases hg.sign_cases j with ⟨h, -⟩ | ⟨h, -⟩
  · rw [if_pos h, entryGate, if_pos h]
    have hv := hg.vertProj_core j (x := 3 / 4 + d) (by linarith) (by linarith)
    rw [hσ.finish j _ 0 (by linarith)] at hv
    obtain ⟨e0, e1⟩ := horizontal_eq_of_vertProj_eq hv
    rw [e0, e1, collar_apply_zero, collar_apply_one, neg_zero, mul_zero, add_zero]
    constructor <;> ring
  · rw [if_neg h.not_gt, entryGate, if_neg h.not_gt]
    have hv := hg.vertProj_core j (x := 1 / 4 - d) (by linarith) (by linarith)
    rw [hσ.start j _ 0 (by linarith)] at hv
    obtain ⟨e0, e1⟩ := horizontal_eq_of_vertProj_eq hv
    rw [e0, e1, collar_apply_zero, collar_apply_one, mul_zero, add_zero]
    constructor <;> ring

/-- Before an exit the core of the band runs over the ray of the framed point of the exit, from
the radius `5/8` on. -/
theorem core_exit (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    (m : ℤ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 3 / 8) :
    Ψ (iW j) (exitAt tW cW j + m - |cW j| * d, 0) 0 =
        (1 - d) * Real.cos (θ (exitGate cW j)) ∧
      Ψ (iW j) (exitAt tW cW j + m - |cW j| * d, 0) 1 =
        (1 - d) * Real.sin (θ (exitGate cW j)) := by
  have e : exitAt tW cW j + m - |cW j| * d = exitAt tW cW j - |cW j| * d + m := by ring
  rw [e, hg.band.apply_add_int, hg.exitAt_sub j d]
  rcases hg.sign_cases j with ⟨h, -⟩ | ⟨h, -⟩
  · rw [if_pos h, exitGate, if_pos h]
    have hv := hg.vertProj_core j (x := 1 / 4 - d) (by linarith) (by linarith)
    rw [hσ.start j _ 0 (by linarith)] at hv
    obtain ⟨e0, e1⟩ := horizontal_eq_of_vertProj_eq hv
    rw [e0, e1, collar_apply_zero, collar_apply_one, mul_zero, add_zero]
    constructor <;> ring
  · rw [if_neg h.not_gt, exitGate, if_neg h.not_gt]
    have hv := hg.vertProj_core j (x := 3 / 4 + d) (by linarith) (by linarith)
    rw [hσ.finish j _ 0 (by linarith)] at hv
    obtain ⟨e0, e1⟩ := horizontal_eq_of_vertProj_eq hv
    rw [e0, e1, collar_apply_zero, collar_apply_one, neg_zero, mul_zero, add_zero]
    constructor <;> ring

/-- The window at which an arc ends is determined by the window at which it begins. -/
theorem isArc_unique_right (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    {j j₁ j₂ : Fin n} {m₁ m₂ : ℤ} (h₁ : IsArc iW tW cW j j₁ m₁)
    (h₂ : IsArc iW tW cW j j₂ m₂) : j₁ = j₂ := by
  have e : exitAt tW cW j₁ + m₁ = exitAt tW cW j₂ + m₂ := h₁.2.symm.trans h₂.2
  have hx : ∀ l, ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ exitAt tW cW l = tW l + cW l * x := by
    intro l
    by_cases h : 0 < cW l
    · exact ⟨1 / 4, by norm_num, by norm_num, by rw [exitAt, if_pos h]⟩
    · exact ⟨3 / 4, by norm_num, by norm_num, by rw [exitAt, if_neg h]⟩
  obtain ⟨x₁, h0, h1, e₁⟩ := hx j₁
  obtain ⟨x₂, h0', h1', e₂⟩ := hx j₂
  refine (hg.window_unique hσ (h₁.1.trans h₂.1.symm) (m₁ - m₂) h0 h1 h0' h1' ?_).1
  push_cast
  linarith

/-- Two arcs with the same smaller framed point are one. -/
theorem isArc_eq_of_arcLo_eq (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    {j₁ j₁' j₂ j₂' : Fin n} {m₁ m₂ : ℤ} (h₁ : IsArc iW tW cW j₁ j₁' m₁)
    (h₂ : IsArc iW tW cW j₂ j₂' m₂) (h : arcLo cW j₁ j₁' = arcLo cW j₂ j₂') :
    j₁ = j₂ ∧ j₁' = j₂' := by
  obtain rfl := hg.arcLo_injective hσ h₁ h₂ h
  exact ⟨rfl, hg.isArc_unique_right hσ h₁ h₂⟩

/-- No parameter of the inner part of an arc lies in the middle part of a window. -/
theorem inner_gap_aux (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    {j j' l : Fin n} (hl : iW l = iW j) {u : ℝ} {z : ℤ}
    (hu : u ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'))
    (h1 : exitAt tW cW l + z < u) (h2 : u < entryAt tW cW l + z) : False := by
  have h3 := mem_arc_of_mem_inner hu
  exact (hg.isGapFamily hσ).not_gap_lt hl z (by linarith [h3.2]) (by linarith [h3.1])

/-- A parameter of the inner part of an arc which lies after an entry, over the radii from `1`
to `5/8`, is the beginning of the inner part. -/
theorem inner_entry_aux (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {j j' l : Fin n} (hl : iW l = iW j) {d u : ℝ} {z : ℤ}
    (hd : 0 ≤ d) (hd' : d ≤ 3 / 8)
    (hu : u ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'))
    (hs : u = entryAt tW cW l + |cW l| * d + z) : d = 3 / 8 ∧ u = innerStart tW cW j := by
  have hG := hg.isGapFamily hσ
  obtain ⟨l', m', hl'⟩ := exists_isArc iW tW cW l
  have h1 := hg.innerStart_lt_innerEnd hθ hσ hl'
  simp only [innerStart, innerEnd] at h1
  have hcl := abs_pos.2 (hg.cW_ne_zero l)
  have hcl' := abs_nonneg (cW l')
  have h3 := mem_arc_of_mem_inner hu
  have h4 : |cW l| * d ≤ |cW l| * (3 / 8) := mul_le_mul_of_nonneg_left hd' hcl.le
  have h5 : 0 ≤ |cW l| * d := mul_nonneg hcl.le hd
  obtain ⟨rfl, hz⟩ := hG.arc_disjoint (u := entryAt tW cW l + |cW l| * d) (m := z) hl
    (by linarith) (by linarith) (by linarith [h3.1]) (by linarith [h3.2])
  have hz' : (z : ℝ) = 0 := by exact_mod_cast hz
  have h6 := hu.1
  simp only [innerStart] at h6 ⊢
  have h7 : d = 3 / 8 := by
    refine le_antisymm hd' ?_
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left hc hcl
    linarith
  refine ⟨h7, ?_⟩
  rw [hs, h7, hz']
  ring

/-- A parameter of the inner part of an arc which lies before an exit, over the radii from
`5/8` to `1`, is the end of the inner part. -/
theorem inner_exit_aux (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {j j' l : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m)
    (hl : iW l = iW j) {d u : ℝ} {z : ℤ} (hd : 0 ≤ d) (hd' : d ≤ 3 / 8)
    (hu : u ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'))
    (hs : u = exitAt tW cW l - |cW l| * d + z) :
    d = 3 / 8 ∧ u = innerEnd iW tW cW j j' := by
  have hG := hg.isGapFamily hσ
  obtain ⟨j₀, m₀, hj₀, he⟩ := hG.exists_add_arcLen_eq_exit l
  have h₀ : IsArc iW tW cW j₀ l m₀ := ⟨hj₀.symm, he⟩
  have h1 := hg.innerStart_lt_innerEnd hθ hσ h₀
  simp only [innerStart, innerEnd] at h1
  have hcl := abs_pos.2 (hg.cW_ne_zero l)
  have hcj₀ := abs_nonneg (cW j₀)
  have h3 := mem_arc_of_mem_inner hu
  have h4 : |cW l| * d ≤ |cW l| * (3 / 8) := mul_le_mul_of_nonneg_left hd' hcl.le
  have h5 : 0 ≤ |cW l| * d := mul_nonneg hcl.le hd
  obtain ⟨rfl, hz⟩ := hG.arc_disjoint (u := exitAt tW cW l - |cW l| * d + m₀) (m := z - m₀)
    (hj₀.trans hl) (by linarith) (by linarith) (by push_cast; linarith [h3.1])
    (by push_cast; linarith [h3.2])
  have hz' : (z : ℝ) = m₀ := by
    have : ((z - m₀ : ℤ) : ℝ) = 0 := by exact_mod_cast hz
    push_cast at this
    linarith
  obtain rfl := hg.isArc_unique_right hσ h₀ h
  have h6 := hu.2
  simp only [innerEnd] at h6 ⊢
  have h7 : d = 3 / 8 := by
    refine le_antisymm hd' ?_
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left hc hcl
    linarith
  refine ⟨h7, ?_⟩
  rw [hs, h7, hz']
  linarith

/-- **The inner part of an arc meets the extended windows of its band only in its two end
points**, which are the ends of the extended windows. -/
theorem eq_of_mem_inner_of_window (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {j j' l : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m)
    (hl : iW l = iW j) {x u : ℝ} {z : ℤ} (hx : -(1 / 8) ≤ x) (hx' : x ≤ 9 / 8)
    (hu : u ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'))
    (hs : u = tW l + cW l * x + z) :
    (x = -(1 / 8) ∨ x = 9 / 8) ∧ (u = innerStart tW cW j ∨ u = innerEnd iW tW cW j j') := by
  by_cases hmid : 1 / 4 < x ∧ x < 3 / 4
  · have h1 := (hg.exitAt_lt_iff l x).mpr hmid
    exact (hg.inner_gap_aux hσ hl hu (by linarith [h1.1]) (by linarith [h1.2])).elim
  rw [not_and_or, not_lt, not_lt] at hmid
  have hen := hg.entryAt_add l
  have hex := hg.exitAt_sub l
  rcases hg.sign_cases l with ⟨hc, -⟩ | ⟨hc, -⟩
  · simp only [if_pos hc] at hen hex
    rcases hmid with hx4 | hx4
    · obtain ⟨h1, h2⟩ := hg.inner_exit_aux hθ hσ h hl (d := 1 / 4 - x) (z := z) (by linarith)
        (by linarith) hu (by rw [hex, hs]; ring)
      exact ⟨Or.inl (by linarith), Or.inr h2⟩
    · obtain ⟨h1, h2⟩ := hg.inner_entry_aux hθ hσ hl (d := x - 3 / 4) (z := z) (by linarith)
        (by linarith) hu (by rw [hen, hs]; ring)
      exact ⟨Or.inr (by linarith), Or.inl h2⟩
  · simp only [if_neg hc.not_gt] at hen hex
    rcases hmid with hx4 | hx4
    · obtain ⟨h1, h2⟩ := hg.inner_entry_aux hθ hσ hl (d := 1 / 4 - x) (z := z) (by linarith)
        (by linarith) hu (by rw [hen, hs]; ring)
      exact ⟨Or.inl (by linarith), Or.inl h2⟩
    · obtain ⟨h1, h2⟩ := hg.inner_exit_aux hθ hσ h hl (d := x - 3 / 4) (z := z) (by linarith)
        (by linarith) hu (by rw [hex, hs]; ring)
      exact ⟨Or.inr (by linarith), Or.inr h2⟩

end IsGated

end Arcs

/-! ### The heights of a layering along the arcs -/

section Heights

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
  {H : Fin k → ℝ → ℝ}

/-- **The heights of a layering along the inner part of an arc** lie in the slab of the arc,
strictly inside it away from the two ends, and are different at different parameters. -/
theorem IsLayering.inner_height (hH : IsLayering iW tW cW H) (hθ : IsStdAngles θ w)
    (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW) {j j' : Fin n} {m : ℤ}
    (h : IsArc iW tW cW j j' m) :
    (∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
      slabLevel n (arcLo cW j j') ≤ H (iW j) s ∧
        H (iW j) s ≤ slabLevel n (arcLo cW j j') + slabStep n) ∧
    (∀ s ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j'),
      slabLevel n (arcLo cW j j') < H (iW j) s ∧
        H (iW j) s < slabLevel n (arcLo cW j j') + slabStep n) ∧
    ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
      ∀ s' ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
        H (iW j) s = H (iW j) s' → s = s' := by
  obtain ⟨hHs, -, -, -, hHarc⟩ := hH
  obtain ⟨hent, hext, hder⟩ := hHarc j j' m h
  have hab := hg.innerStart_lt_innerEnd hθ hσ h
  have hd : Differentiable ℝ (H (iW j)) := (hHs (iW j)).differentiable (by simp)
  -- the heights at the two ends of the inner part
  have ha := hent (3 / 8) ⟨by norm_num, le_rfl⟩
  have hb := hext (3 / 8) ⟨by norm_num, le_rfl⟩
  rw [show entryAt tW cW j + |cW j| * (3 / 8) = innerStart tW cW j by
    rw [innerStart]; ring] at ha
  rw [show entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * (3 / 8) =
    innerEnd iW tW cW j j' by rw [innerEnd]; ring] at hb
  -- the signed height is strictly increasing
  have hmono : StrictMonoOn (fun s => arcSign cW j j' * H (iW j) s)
      (Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_const.mul hd.continuous).continuousOn) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [deriv_const_mul _ (hd x)]
    exact hder x ⟨hx.1.le, hx.2.le⟩
  have hA : innerStart tW cW j ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') :=
    left_mem_Icc.2 hab.le
  have hB : innerEnd iW tW cW j j' ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') :=
    right_mem_Icc.2 hab.le
  have hinj : ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
      ∀ s' ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
        H (iW j) s = H (iW j) s' → s = s' := fun s hs s' hs' e =>
    hmono.injOn hs hs' (by simp only [e])
  have hne := entryGate_ne_exitGate cW j j'
  by_cases hlt : entryGate cW j < exitGate cW j'
  · -- a forward arc
    have hs1 : arcSign cW j j' = 1 := by rw [arcSign, if_pos hlt]
    rw [endCoord, if_pos hlt, canonHeight_of_mem n _ (by norm_num) (by norm_num)] at ha
    rw [endCoord, if_neg hlt.not_gt, canonHeight_of_mem n _ (by norm_num) (by norm_num)] at hb
    simp only [hs1, one_mul] at hmono
    refine ⟨fun s hs => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, hinj⟩
    · have := hmono.monotoneOn hA hs hs.1
      linarith
    · have := hmono.monotoneOn hs hB hs.2
      linarith
    · have := hmono hA ⟨hs.1.le, hs.2.le⟩ hs.1
      simp only at this
      linarith
    · have := hmono ⟨hs.1.le, hs.2.le⟩ hB hs.2
      simp only at this
      linarith
  · -- a backward arc
    have hgt : exitGate cW j' < entryGate cW j := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    have hs1 : arcSign cW j j' = -1 := by rw [arcSign, if_neg hlt]
    rw [endCoord, if_neg hlt, canonHeight_of_mem n _ (by norm_num) (by norm_num)] at ha
    rw [endCoord, if_pos hgt, canonHeight_of_mem n _ (by norm_num) (by norm_num)] at hb
    simp only [hs1, neg_one_mul] at hmono
    refine ⟨fun s hs => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, hinj⟩
    · have := hmono.monotoneOn hs hB hs.2
      linarith
    · have := hmono.monotoneOn hA hs hs.1
      linarith
    · have := hmono ⟨hs.1.le, hs.2.le⟩ hB hs.2
      simp only at this
      linarith
    · have := hmono hA ⟨hs.1.le, hs.2.le⟩ hs.1
      simp only at this
      linarith

/-- **Points of the inner parts of arcs at the same height** have the same parameter, modulo
`1`, on the same band: the inner parts of different arcs lie in disjoint slabs. -/
theorem IsLayering.eq_of_height_eq (hH : IsLayering iW tW cW H) (hθ : IsStdAngles θ w)
    (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW) {j₁ j₁' j₂ j₂' : Fin n}
    {m₁ m₂ z₁ z₂ : ℤ} (h₁ : IsArc iW tW cW j₁ j₁' m₁) (h₂ : IsArc iW tW cW j₂ j₂' m₂)
    {s s' : ℝ} (hs : s + z₁ ∈ Ioo (innerStart tW cW j₁) (innerEnd iW tW cW j₁ j₁'))
    (hs' : s' + z₂ ∈ Ioo (innerStart tW cW j₂) (innerEnd iW tW cW j₂ j₂'))
    (hh : H (iW j₁) s = H (iW j₂) s') : iW j₁ = iW j₂ ∧ ∃ m : ℤ, s' = s + m := by
  have hper := hH.2.1
  obtain ⟨-, hi1, -⟩ := hH.inner_height hθ hσ hg h₁
  obtain ⟨-, hi2, hinj⟩ := hH.inner_height hθ hσ hg h₂
  have e1 := hi1 _ hs
  have e2 := hi2 _ hs'
  rw [apply_add_intCast_of_periodic (hper _)] at e1 e2
  rw [hh] at e1
  have hlo : arcLo cW j₁ j₁' = arcLo cW j₂ j₂' :=
    Fin.ext (eq_of_mem_slab e1.1 e1.2 e2.1 e2.2)
  obtain ⟨rfl, rfl⟩ := hg.isArc_eq_of_arcLo_eq hσ h₁ h₂ hlo
  refine ⟨rfl, z₁ - z₂, ?_⟩
  have e3 := hinj _ ⟨hs.1.le, hs.2.le⟩ _ ⟨hs'.1.le, hs'.2.le⟩ (by
    rw [apply_add_intCast_of_periodic (hper _), apply_add_intCast_of_periodic (hper _), hh])
  push_cast
  linarith

end Heights

/-! ### The shift of the cores onto the standard cores -/

section Shift

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
  {H : Fin k → ℝ → ℝ}

/-- The parameter `s` of the band `i` lies, modulo `1`, in the inner part of an arc of the
band: between the two ends of the arc over the radii from `1` to `5/8`. -/
def InInner (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (i : Fin k) (s : ℝ) : Prop :=
  ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
    s + z ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j')

/-- The horizontal vector from the point of the curve `c` with the parameter `s` to the point
of the core of the standard band of the arc from the window `j` to the window `j'` whose
coordinate is given by the height `h s`. -/
def arcShift (θ : Fin (2 * n) → ℝ) (cW : Fin n → ℝ) (h : ℝ → ℝ) (c : ℝ → E3) (j j' : Fin n)
    (s : ℝ) : E3 :=
  coreShift (θ (arcLo cW j j')) (θ (arcHi cW j j'))
    ((h s - slabLevel n (arcLo cW j j')) / slabStep n) (c s)

/-- The shift onto the standard core of an arc is smooth. -/
theorem contDiff_arcShift (θ : Fin (2 * n) → ℝ) (cW : Fin n → ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (j j' : Fin n) :
    ContDiff ℝ ∞ (arcShift θ cW h c j j') :=
  contDiff_coreShift _ _ ((hh.sub contDiff_const).div_const _) hc

/-- The shift onto the standard core of an arc is horizontal. -/
theorem arcShift_apply_two (θ : Fin (2 * n) → ℝ) (cW : Fin n → ℝ) (h : ℝ → ℝ) (c : ℝ → E3)
    (j j' : Fin n) (s : ℝ) : arcShift θ cW h c j j' s 2 = 0 :=
  coreShift_apply_two _ _ _ _

/-- The shift onto the standard core of an arc has the period of the height and the curve. -/
theorem arcShift_add_one (θ : Fin (2 * n) → ℝ) (cW : Fin n → ℝ) {h : ℝ → ℝ}
    (hh : ∀ s, h (s + 1) = h s) {c : ℝ → E3} (hc : ∀ s, c (s + 1) = c s) (j j' : Fin n)
    (s : ℝ) : arcShift θ cW h c j j' (s + 1) = arcShift θ cW h c j j' s := by
  simp only [arcShift, hh, hc]

/-- The derivative of a function of period `1` is invariant under the integer translations. -/
theorem deriv_add_intCast_of_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ∀ s, f (s + 1) = f s) (s : ℝ) (z : ℤ) : deriv f (s + z) = deriv f s := by
  have e : (fun x => f (x + z)) = f := funext fun x => apply_add_intCast_of_periodic h x z
  rw [← deriv_comp_add_const, e]

/-- The derivative of a function of period `1` has period `1`. -/
theorem deriv_add_one_of_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ∀ s, f (s + 1) = f s) (s : ℝ) : deriv f (s + 1) = deriv f s := by
  have e := deriv_add_intCast_of_periodic h s 1
  rwa [Int.cast_one] at e

/-- The angle of the framed point of the entry of an arc. -/
theorem theta_entryGate (θ : Fin (2 * n) → ℝ) (cW : Fin n → ℝ) (j j' : Fin n) :
    (if entryGate cW j < exitGate cW j' then θ (arcLo cW j j') else θ (arcHi cW j j')) =
      θ (entryGate cW j) := by
  unfold arcLo arcHi
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [max_eq_left (not_lt.1 h)]

/-- The angle of the framed point of the exit of an arc. -/
theorem theta_exitGate (θ : Fin (2 * n) → ℝ) (cW : Fin n → ℝ) (j j' : Fin n) :
    (if exitGate cW j' < entryGate cW j then θ (arcLo cW j j') else θ (arcHi cW j j')) =
      θ (exitGate cW j') := by
  unfold arcLo arcHi
  split_ifs with h
  · rw [min_eq_right h.le]
  · rw [max_eq_right (not_lt.1 h)]

/-- The parameters of a band which lie, modulo `1`, in the inner parts of its arcs form a
closed set. -/
theorem isClosed_setOf_inInner (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (i : Fin k) :
    IsClosed {s | InInner iW tW cW i s} := by
  have h : {s | InInner iW tW cW i s} =
      ⋃ (j : Fin n) (j' : Fin n) (_ : iW j = i ∧ ∃ m : ℤ, IsArc iW tW cW j j' m),
        (fun s : ℝ => (s : AddCircle (1 : ℝ))) ⁻¹' ((fun x : ℝ => (x : AddCircle (1 : ℝ))) ''
          Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image, exists_prop]
    constructor
    · rintro ⟨j, j', m, z, hA, hi, hs⟩
      refine ⟨j, j', ⟨hi, m, hA⟩, s + z, hs, ?_⟩
      have hm : ((z : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨z, by simp⟩
      rw [AddCircle.coe_add, hm, add_zero]
    · rintro ⟨j, j', ⟨hi, m, hA⟩, x, hx, hxs⟩
      have h' : ((x - s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, hxs, sub_self]
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
      rw [zsmul_eq_mul, mul_one] at hz
      refine ⟨j, j', m, z, hA, hi, ?_⟩
      rw [show s + z = x by linarith]
      exact hx
  rw [h]
  refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun j' =>
    isClosed_iUnion_of_finite fun _ => ?_
  exact ((isCompact_Icc.image (AddCircle.continuous_mk' _)).isClosed).preimage
    (AddCircle.continuous_mk' _)

open Classical in
/-- **The horizontal shift of the cores of a family onto the standard cores**: along the inner
part of an arc the vector from the point of the core of the band to the point of the core of
the standard band of the arc at the height of the layering; zero elsewhere. -/
def canonShift (θ : Fin (2 * n) → ℝ) (iW : Fin n → Fin k) (tW cW : Fin n → ℝ)
    (H : Fin k → ℝ → ℝ) (Ψ : Fin k → ℝ × ℝ → E3) (i : Fin k) (s : ℝ) : E3 :=
  if h : InInner iW tW cW i s then
    arcShift θ cW (H i) (fun x => Ψ i (x, 0)) h.choose h.choose_spec.choose s
  else 0

open Classical in
/-- **The rate of the shift in the height**: along the inner part of an arc the derivative of
the shift divided by the derivative of the height of the layering; zero elsewhere. -/
def canonSlope (θ : Fin (2 * n) → ℝ) (iW : Fin n → Fin k) (tW cW : Fin n → ℝ)
    (H : Fin k → ℝ → ℝ) (Ψ : Fin k → ℝ × ℝ → E3) (i : Fin k) (s : ℝ) : E3 :=
  if h : InInner iW tW cW i s then
    (deriv (H i) s)⁻¹ •
      deriv (arcShift θ cW (H i) (fun x => Ψ i (x, 0)) h.choose h.choose_spec.choose) s
  else 0

/-- The shift vanishes outside the inner parts of the arcs. -/
theorem canonShift_of_not_inInner (θ : Fin (2 * n) → ℝ) (H : Fin k → ℝ → ℝ)
    (Ψ : Fin k → ℝ × ℝ → E3) {i : Fin k} {s : ℝ} (h : ¬ InInner iW tW cW i s) :
    canonShift θ iW tW cW H Ψ i s = 0 :=
  dif_neg h

/-- The rate of the shift vanishes outside the inner parts of the arcs. -/
theorem canonSlope_of_not_inInner (θ : Fin (2 * n) → ℝ) (H : Fin k → ℝ → ℝ)
    (Ψ : Fin k → ℝ × ℝ → E3) {i : Fin k} {s : ℝ} (h : ¬ InInner iW tW cW i s) :
    canonSlope θ iW tW cW H Ψ i s = 0 :=
  dif_neg h

/-- The shift is horizontal. -/
theorem canonShift_apply_two (θ : Fin (2 * n) → ℝ) (iW : Fin n → Fin k) (tW cW : Fin n → ℝ)
    (H : Fin k → ℝ → ℝ) (Ψ : Fin k → ℝ × ℝ → E3) (i : Fin k) (s : ℝ) :
    canonShift θ iW tW cW H Ψ i s 2 = 0 := by
  unfold canonShift
  split_ifs
  · exact arcShift_apply_two _ _ _ _ _ _ _
  · simp

namespace IsGated

/-- A parameter of an arc lies in the inner part of no other arc of its band. -/
theorem eq_of_mem_arc_of_mem_inner (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    {j j' j₂ j₂' : Fin n} {m m₂ : ℤ} (h : IsArc iW tW cW j j' m)
    (h₂ : IsArc iW tW cW j₂ j₂' m₂) (hi : iW j₂ = iW j) {s : ℝ} {z z₂ : ℤ}
    (hs : entryAt tW cW j ≤ s + z ∧
      s + z ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j)
    (hs₂ : s + z₂ ∈ Icc (innerStart tW cW j₂) (innerEnd iW tW cW j₂ j₂')) :
    j₂ = j ∧ j₂' = j' ∧ z₂ = z := by
  have h3 := mem_arc_of_mem_inner hs₂
  obtain ⟨rfl, hz⟩ := (hg.isGapFamily hσ).arc_disjoint (u := s + z₂) (m := z - z₂) hi h3.1 h3.2
    (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])
  exact ⟨rfl, hg.isArc_unique_right hσ h₂ h, by omega⟩

/-- The shift onto the standard core of an arc vanishes near the end of the entry of the arc:
there the core of the band runs over the ray of the framed point, like the standard core. -/
theorem arcShift_eq_zero_of_entry (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) {j j' : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m) {s : ℝ}
    {z : ℤ} (hs : s + z ∈ Ioc (innerStart tW cW j - |cW j| / 32) (innerStart tW cW j)) :
    arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' s = 0 := by
  obtain ⟨-, hper, -, -, hHarc⟩ := hH
  obtain ⟨hent, -, -⟩ := hHarc j j' m h
  have hcj := abs_pos.2 (hg.cW_ne_zero j)
  simp only [innerStart, mem_Ioc] at hs
  have e1 : s + z = entryAt tW cW j + |cW j| * ((s + z - entryAt tW cW j) / |cW j|) := by
    rw [mul_div_cancel₀ _ hcj.ne']
    ring
  have hd : 3 / 8 - 1 / 32 ≤ (s + z - entryAt tW cW j) / |cW j| := by
    rw [le_div_iff₀ hcj]
    linarith [hs.1]
  have hd' : (s + z - entryAt tW cW j) / |cW j| ≤ 3 / 8 := by
    rw [div_le_iff₀ hcj]
    linarith [hs.2]
  have hh := hent _ ⟨by linarith, hd'⟩
  obtain ⟨e0, e0'⟩ := hg.core_entry hσ j (by linarith) hd'
  rw [← e1, apply_add_intCast_of_periodic (hper _)] at hh
  rw [← e1, hg.band.apply_add_int] at e0 e0'
  refine coreShift_eq_zero_of_ray n _ (entryGate cW j < exitGate cW j') hd hd' hh ?_ ?_
  · rw [theta_entryGate]
    exact e0
  · rw [theta_entryGate]
    exact e0'

/-- The shift onto the standard core of an arc vanishes near the end of the exit of the arc. -/
theorem arcShift_eq_zero_of_exit (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) {j j' : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m) {s : ℝ}
    {z : ℤ}
    (hs : s + z ∈ Ico (innerEnd iW tW cW j j') (innerEnd iW tW cW j j' + |cW j'| / 32)) :
    arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' s = 0 := by
  obtain ⟨-, hper, -, -, hHarc⟩ := hH
  obtain ⟨-, hext, -⟩ := hHarc j j' m h
  have hcj := abs_pos.2 (hg.cW_ne_zero j')
  simp only [innerEnd, mem_Ico] at hs
  have e1 : s + z = entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| *
      ((entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - (s + z)) / |cW j'|) := by
    rw [mul_div_cancel₀ _ hcj.ne']
    ring
  have hd : 3 / 8 - 1 / 32 ≤
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - (s + z)) / |cW j'| := by
    rw [le_div_iff₀ hcj]
    linarith [hs.2]
  have hd' : (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - (s + z)) /
      |cW j'| ≤ 3 / 8 := by
    rw [div_le_iff₀ hcj]
    linarith [hs.1]
  have hh := hext _ ⟨by linarith, hd'⟩
  obtain ⟨e0, e0'⟩ := hg.core_exit hσ j' m (by linarith) hd'
  rw [← e1, apply_add_intCast_of_periodic (hper _)] at hh
  rw [h.1, ← h.2, ← e1, hg.band.apply_add_int] at e0 e0'
  refine coreShift_eq_zero_of_ray n _ (exitGate cW j' < entryGate cW j) hd hd' hh ?_ ?_
  · rw [theta_exitGate]
    exact e0
  · rw [theta_exitGate]
    exact e0'

/-- **The shift along an arc.**  On the inner part of an arc, and a little beyond its two ends,
the shift is the shift onto the standard core of the arc. -/
theorem canonShift_eq (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) {j j' : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m) {s : ℝ}
    {z : ℤ} (hs : s + z ∈ Ioo (innerStart tW cW j - |cW j| / 32)
      (innerEnd iW tW cW j j' + |cW j'| / 32)) :
    canonShift θ iW tW cW H Ψ (iW j) s =
      arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' s := by
  have hcj := abs_pos.2 (hg.cW_ne_zero j)
  have hcj' := abs_pos.2 (hg.cW_ne_zero j')
  by_cases hin : InInner iW tW cW (iW j) s
  · have hsp := hin.choose_spec.choose_spec.choose_spec.choose_spec
    have harc : entryAt tW cW j ≤ s + z ∧
        s + z ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
      simp only [innerStart, innerEnd, mem_Ioo] at hs
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨k1, k2, -⟩ := hg.eq_of_mem_arc_of_mem_inner hσ h hsp.1 hsp.2.1 harc hsp.2.2
    rw [canonShift, dif_pos hin]
    exact congrArg₂ (fun a b => arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) a b s) k1 k2
  · rw [canonShift_of_not_inInner θ H Ψ hin]
    rcases lt_or_ge (s + z) (innerStart tW cW j) with h1 | h1
    · exact (hg.arcShift_eq_zero_of_entry hσ hH h ⟨hs.1, h1.le⟩).symm
    rcases le_or_gt (s + z) (innerEnd iW tW cW j j') with h2 | h2
    · exact absurd ⟨j, j', m, z, h, rfl, h1, h2⟩ hin
    · exact (hg.arcShift_eq_zero_of_exit hσ hH h ⟨h2.le, hs.2⟩).symm

/-- **The rate of the shift along an arc.** -/
theorem canonSlope_eq (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) {j j' : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m) {s : ℝ}
    {z : ℤ} (hs : s + z ∈ Ioo (innerStart tW cW j - |cW j| / 32)
      (innerEnd iW tW cW j j' + |cW j'| / 32)) :
    canonSlope θ iW tW cW H Ψ (iW j) s = (deriv (H (iW j)) s)⁻¹ •
      deriv (arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j') s := by
  have hcj := abs_pos.2 (hg.cW_ne_zero j)
  have hcj' := abs_pos.2 (hg.cW_ne_zero j')
  by_cases hin : InInner iW tW cW (iW j) s
  · have hsp := hin.choose_spec.choose_spec.choose_spec.choose_spec
    have harc : entryAt tW cW j ≤ s + z ∧
        s + z ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
      simp only [innerStart, innerEnd, mem_Ioo] at hs
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨k1, k2, -⟩ := hg.eq_of_mem_arc_of_mem_inner hσ h hsp.1 hsp.2.1 harc hsp.2.2
    rw [canonSlope, dif_pos hin]
    exact congrArg₂ (fun a b => (deriv (H (iW j)) s)⁻¹ •
      deriv (arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) a b) s) k1 k2
  · rw [canonSlope_of_not_inInner θ H Ψ hin]
    have hcont : ContinuousAt (fun x : ℝ => x + z) s := by fun_prop
    have h0 : arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' =ᶠ[𝓝 s] fun _ => 0 := by
      rcases lt_or_ge (s + z) (innerStart tW cW j) with h1 | h1
      · filter_upwards [hcont.eventually (Ioo_mem_nhds hs.1 h1)] with x hx
        exact hg.arcShift_eq_zero_of_entry hσ hH h ⟨hx.1, hx.2.le⟩
      rcases le_or_gt (s + z) (innerEnd iW tW cW j j') with h2 | h2
      · exact absurd ⟨j, j', m, z, h, rfl, h1, h2⟩ hin
      · filter_upwards [hcont.eventually (Ioo_mem_nhds h2 hs.2)] with x hx
        exact hg.arcShift_eq_zero_of_exit hσ hH h ⟨hx.1.le, hx.2⟩
    rw [h0.deriv_eq, deriv_const, smul_zero]

end IsGated

end Shift

/-! ### The properties of the shift -/

section ShiftProperties

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
  {H : Fin k → ℝ → ℝ}

/-- The derivative of the height of a layering does not vanish on the inner parts of the
arcs. -/
theorem IsLayering.deriv_ne_zero (hH : IsLayering iW tW cW H) {j j' : Fin n} {m : ℤ}
    (h : IsArc iW tW cW j j' m) {s : ℝ} {z : ℤ}
    (hs : s + z ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :
    deriv (H (iW j)) s ≠ 0 := by
  have h1 := (hH.2.2.2.2 j j' m h).2.2 _ hs
  rw [deriv_add_intCast_of_periodic (hH.2.1 _)] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact lt_irrefl _ h1

namespace IsGated

/-- The cores of a gated family are smooth curves. -/
theorem contDiff_core (hg : IsGated σ Ψ iW tW cW eW) (i : Fin k) :
    ContDiff ℝ ∞ fun x : ℝ => Ψ i (x, 0) :=
  (contMDiff_iff_contDiff.1 (hg.band.1 i)).comp (contDiff_id.prodMk contDiff_const)

/-- The inner part of an arc lies inside the open interval which reaches a little beyond its
two ends. -/
theorem mem_Ioo_of_mem_inner (hg : IsGated σ Ψ iW tW cW eW) {j j' : Fin n} {u : ℝ}
    (hu : u ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :
    u ∈ Ioo (innerStart tW cW j - |cW j| / 32) (innerEnd iW tW cW j j' + |cW j'| / 32) :=
  ⟨by linarith [hu.1, abs_pos.2 (hg.cW_ne_zero j)],
    by linarith [hu.2, abs_pos.2 (hg.cW_ne_zero j')]⟩

/-- The parameters near a parameter of the inner part of an arc lie in the open interval which
reaches a little beyond the two ends of the inner part. -/
theorem eventually_mem_Ioo_of_mem_inner (hg : IsGated σ Ψ iW tW cW eW) {j j' : Fin n} {s₀ : ℝ}
    {z : ℤ} (hs : s₀ + z ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :
    ∀ᶠ s : ℝ in 𝓝 s₀, s + (z : ℝ) ∈ Ioo (innerStart tW cW j - |cW j| / 32)
      (innerEnd iW tW cW j j' + |cW j'| / 32) := by
  have hc : ContinuousAt (fun s : ℝ => s + z) s₀ := by fun_prop
  exact hc.eventually (isOpen_Ioo.mem_nhds (hg.mem_Ioo_of_mem_inner hs))

/-- The shift is smooth. -/
theorem contDiff_canonShift (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) (i : Fin k) :
    ContDiff ℝ ∞ (canonShift θ iW tW cW H Ψ i) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hin : InInner iW tW cW i s₀
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    have hev : canonShift θ iW tW cW H Ψ (iW j) =ᶠ[𝓝 s₀]
        arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' := by
      filter_upwards [hg.eventually_mem_Ioo_of_mem_inner hs] with s hs'
      exact hg.canonShift_eq hσ hH hA hs'
    have hsm := contDiff_arcShift θ cW (hH.1 (iW j)) (hg.contDiff_core (iW j)) j j'
    exact hsm.contDiffAt.congr_of_eventuallyEq hev
  · have h0 : canonShift θ iW tW cW H Ψ i =ᶠ[𝓝 s₀] fun _ => 0 := by
      filter_upwards [(isClosed_setOf_inInner iW tW cW i).isOpen_compl.mem_nhds hin] with s hs
      exact canonShift_of_not_inInner θ H Ψ hs
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The rate of the shift is smooth. -/
theorem contDiff_canonSlope (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) (i : Fin k) :
    ContDiff ℝ ∞ (canonSlope θ iW tW cW H Ψ i) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hin : InInner iW tW cW i s₀
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    have hev : canonSlope θ iW tW cW H Ψ (iW j) =ᶠ[𝓝 s₀] fun s => (deriv (H (iW j)) s)⁻¹ •
        deriv (arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j') s := by
      filter_upwards [hg.eventually_mem_Ioo_of_mem_inner hs] with s hs'
      exact hg.canonSlope_eq hσ hH hA hs'
    have h1 : ContDiff ℝ ∞ (deriv (H (iW j))) := (contDiff_infty_iff_deriv.1 (hH.1 _)).2
    have h2 : ContDiff ℝ ∞
        (deriv (arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j')) :=
      (contDiff_infty_iff_deriv.1
        (contDiff_arcShift θ cW (hH.1 _) (hg.contDiff_core _) j j')).2
    exact ((h1.contDiffAt.inv (hH.deriv_ne_zero hA hs)).smul
      h2.contDiffAt).congr_of_eventuallyEq hev
  · have h0 : canonSlope θ iW tW cW H Ψ i =ᶠ[𝓝 s₀] fun _ => 0 := by
      filter_upwards [(isClosed_setOf_inInner iW tW cW i).isOpen_compl.mem_nhds hin] with s hs
      exact canonSlope_of_not_inInner θ H Ψ hs
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The inner parts of the arcs are invariant under the translation by the period. -/
theorem not_inInner_add_one {i : Fin k} {s : ℝ} (h : ¬ InInner iW tW cW i s) :
    ¬ InInner iW tW cW i (s + 1) := by
  rintro ⟨j, j', m, z, hA, hi, hs⟩
  refine h ⟨j, j', m, z + 1, hA, hi, ?_⟩
  push_cast
  rwa [show s + ((z : ℝ) + 1) = s + 1 + z by ring]

/-- The shift has period `1`. -/
theorem canonShift_add_one (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) (i : Fin k) (s : ℝ) :
    canonShift θ iW tW cW H Ψ i (s + 1) = canonShift θ iW tW cW H Ψ i s := by
  by_cases hin : InInner iW tW cW i s
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    have h1 := hg.mem_Ioo_of_mem_inner hs
    have h2 : s + 1 + ((z - 1 : ℤ) : ℝ) ∈ Ioo (innerStart tW cW j - |cW j| / 32)
        (innerEnd iW tW cW j j' + |cW j'| / 32) := by
      push_cast
      rwa [show s + 1 + ((z : ℝ) - 1) = s + z by ring]
    rw [hg.canonShift_eq hσ hH hA h2, hg.canonShift_eq hσ hH hA h1,
      arcShift_add_one θ cW (hH.2.1 _) (fun x => hg.band.2.1 _ x 0)]
  · rw [canonShift_of_not_inInner θ H Ψ hin,
      canonShift_of_not_inInner θ H Ψ (not_inInner_add_one hin)]

/-- The rate of the shift has period `1`. -/
theorem canonSlope_add_one (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) (i : Fin k) (s : ℝ) :
    canonSlope θ iW tW cW H Ψ i (s + 1) = canonSlope θ iW tW cW H Ψ i s := by
  by_cases hin : InInner iW tW cW i s
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    have h1 := hg.mem_Ioo_of_mem_inner hs
    have h2 : s + 1 + ((z - 1 : ℤ) : ℝ) ∈ Ioo (innerStart tW cW j - |cW j| / 32)
        (innerEnd iW tW cW j j' + |cW j'| / 32) := by
      push_cast
      rwa [show s + 1 + ((z : ℝ) - 1) = s + z by ring]
    rw [hg.canonSlope_eq hσ hH hA h2, hg.canonSlope_eq hσ hH hA h1,
      deriv_add_one_of_periodic (hH.2.1 _),
      deriv_add_one_of_periodic
        (arcShift_add_one θ cW (hH.2.1 _) (fun x => hg.band.2.1 _ x 0) j j')]
  · rw [canonSlope_of_not_inInner θ H Ψ hin,
      canonSlope_of_not_inInner θ H Ψ (not_inInner_add_one hin)]

/-- **The derivative of the shift** is the derivative of the height times the rate of the
shift. -/
theorem deriv_canonShift (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) (i : Fin k) (s : ℝ) :
    deriv (canonShift θ iW tW cW H Ψ i) s = deriv (H i) s • canonSlope θ iW tW cW H Ψ i s := by
  by_cases hin : InInner iW tW cW i s
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    have hev : canonShift θ iW tW cW H Ψ (iW j) =ᶠ[𝓝 s]
        arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' := by
      filter_upwards [hg.eventually_mem_Ioo_of_mem_inner hs] with x hx
      exact hg.canonShift_eq hσ hH hA hx
    rw [hev.deriv_eq, hg.canonSlope_eq hσ hH hA (hg.mem_Ioo_of_mem_inner hs),
      smul_inv_smul₀ (hH.deriv_ne_zero hA hs)]
  · have h0 : canonShift θ iW tW cW H Ψ i =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(isClosed_setOf_inInner iW tW cW i).isOpen_compl.mem_nhds hin] with x hx
      exact canonShift_of_not_inInner θ H Ψ hx
    rw [h0.deriv_eq, deriv_const, canonSlope_of_not_inInner θ H Ψ hin, smul_zero]

/-- The rate of the shift is horizontal. -/
theorem canonSlope_apply_two (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) (i : Fin k) (s : ℝ) :
    canonSlope θ iW tW cW H Ψ i s 2 = 0 := by
  by_cases hin : InInner iW tW cW i s
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    rw [hg.canonSlope_eq hσ hH hA (hg.mem_Ioo_of_mem_inner hs)]
    have hd : DifferentiableAt ℝ (arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j') s :=
      ((contDiff_arcShift θ cW (hH.1 _) (hg.contDiff_core _) j j').differentiable (by simp)) s
    have h1 : HasDerivAt (fun x => arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' x 2)
        (deriv (arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j') s 2) s := by
      have := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt
        (fun x => arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' x 2) 0 s := by
      have e : (fun x => arcShift θ cW (H (iW j)) (fun x => Ψ (iW j) (x, 0)) j j' x 2) =
          fun _ => (0 : ℝ) := funext fun x => arcShift_apply_two _ _ _ _ _ _ _
      rw [e]
      exact hasDerivAt_const s 0
    have h3 := h1.unique h2
    simp [h3]
  · rw [canonSlope_of_not_inInner θ H Ψ hin]
    simp

/-- No parameter of the windows and of the collar pieces lies in the inner part of an arc. -/
theorem not_inInner_of_inWindow (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {i : Fin k} {s : ℝ}
    (h : InWindow iW tW cW (-(1 / 16)) (17 / 16) i s) : ¬ InInner iW tW cW i s := by
  rintro ⟨j, j', m, z, hA, hi, hs⟩
  obtain ⟨l, m', x, hl, hx, hx', hsx⟩ := h
  obtain ⟨h1, -⟩ := hg.eq_of_mem_inner_of_window hθ hσ hA (hl.trans hi.symm) (x := x)
    (z := m' + z) (by linarith) (by linarith) hs (by push_cast; rw [hsx]; ring)
  rcases h1 with h1 | h1 <;> linarith

/-- No parameter of an extended window lies strictly inside the inner part of an arc. -/
theorem not_mem_Ioo_of_inWindow (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {i : Fin k} {s : ℝ}
    (h : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s) :
    ¬ ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
      s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j') := by
  rintro ⟨j, j', m, z, hA, hi, hs⟩
  obtain ⟨l, m', x, hl, hx, hx', hsx⟩ := h
  obtain ⟨-, h1⟩ := hg.eq_of_mem_inner_of_window hθ hσ hA (hl.trans hi.symm) (x := x)
    (z := m' + z) hx hx' ⟨hs.1.le, hs.2.le⟩ (by push_cast; rw [hsx]; ring)
  rcases h1 with h1 | h1
  · exact absurd h1 hs.1.ne'
  · exact absurd h1 hs.2.ne

/-- The shift vanishes at the parameters which do not lie strictly inside the inner part of an
arc. -/
theorem canonShift_of_not_mem_Ioo (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (hH : IsLayering iW tW cW H) {i : Fin k} {s : ℝ}
    (h : ¬ ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
      s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')) :
    canonShift θ iW tW cW H Ψ i s = 0 := by
  by_cases hin : InInner iW tW cW i s
  · obtain ⟨j, j', m, z, hA, rfl, hs⟩ := hin
    rw [hg.canonShift_eq hσ hH hA (hg.mem_Ioo_of_mem_inner hs)]
    rcases hs.1.eq_or_lt with h1 | h1
    · refine hg.arcShift_eq_zero_of_entry hσ hH hA ⟨?_, h1.ge⟩
      rw [← h1]
      linarith [abs_pos.2 (hg.cW_ne_zero j)]
    rcases hs.2.eq_or_lt with h2 | h2
    · refine hg.arcShift_eq_zero_of_exit hσ hH hA ⟨h2.ge, ?_⟩
      rw [h2]
      linarith [abs_pos.2 (hg.cW_ne_zero j')]
    · exact absurd ⟨j, j', m, z, hA, rfl, h1, h2⟩ h
  · exact canonShift_of_not_inInner θ H Ψ hin

/-- **The shifted cores are the standard cores** along the inner parts of the arcs. -/
theorem add_canonShift (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) (hH : IsLayering iW tW cW H)
    (hz : ∀ i s, Ψ i (s, 0) 2 = H i s) {j j' : Fin n} {m : ℤ} (hA : IsArc iW tW cW j j' m)
    {s : ℝ} {z : ℤ} (hs : s + z ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :
    Ψ (iW j) (s, 0) + canonShift θ iW tW cW H Ψ (iW j) s =
      canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j') (fun _ => 0)
        ((H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n, 0) := by
  rw [hg.canonShift_eq hσ hH hA (hg.mem_Ioo_of_mem_inner hs), arcShift]
  refine add_coreShift _ _ w n _ _ ?_
  obtain ⟨h1, -, -⟩ := hH.inner_height hθ hσ hg hA
  have h2 := h1 _ hs
  rw [apply_add_intCast_of_periodic (hH.2.1 _)] at h2
  have hη := slabStep_pos n
  rw [hz, canonHeight_of_mem n _ (by rw [le_div_iff₀ hη]; linarith [h2.1])
    (by rw [div_le_iff₀ hη]; linarith [h2.2]), mul_div_cancel₀ _ hη.ne']
  ring

/-- Along the extended windows the cores of a gated family lie at the radii at least `5/8`. -/
theorem sq_radius_ge_of_inWindow (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    {i : Fin k} {s : ℝ} (h : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s) :
    (5 / 8) ^ 2 ≤ Ψ i (s, 0) 0 ^ 2 + Ψ i (s, 0) 1 ^ 2 := by
  obtain ⟨l, m, x, rfl, hx, hx', rfl⟩ := h
  rw [hg.band.apply_add_int]
  obtain ⟨e0, e1⟩ := horizontal_eq_of_vertProj_eq (hg.vertProj_core l hx hx')
  rw [e0, e1]
  rcases hσ.core_cases l hx hx' with ⟨-, -, hout⟩ | ⟨i, r, hr, hr1, hc, hs, -⟩
  · linarith
  · rw [hc, hs]
    have h1 := Real.cos_sq_add_sin_sq (θ i)
    have h2 : (r * Real.cos (θ i)) ^ 2 + (r * Real.sin (θ i)) ^ 2 = r ^ 2 := by
      linear_combination (r ^ 2) * h1
    rw [h2]
    nlinarith

/-- **The shifted cores stay over the open disc of radius `5/8`** strictly inside the inner
parts of the arcs, all the way: the disc is convex. -/
theorem sq_radius_lt_of_mem_inner (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) (hH : IsLayering iW tW cW H)
    (hz : ∀ i s, Ψ i (s, 0) 2 = H i s) {j j' : Fin n} {m : ℤ} (hA : IsArc iW tW cW j j' m)
    {s : ℝ} {z : ℤ} (hs : s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (Ψ (iW j) (s, 0) + u • canonShift θ iW tW cW H Ψ (iW j) s) 0 ^ 2 +
      (Ψ (iW j) (s, 0) + u • canonShift θ iW tW cW H Ψ (iW j) s) 1 ^ 2 < (5 / 8) ^ 2 := by
  have hs' : s + z ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') := ⟨hs.1.le, hs.2.le⟩
  have hQ := hg.add_canonShift hθ hσ hH hz hA hs'
  -- the point of the core of the band
  have hP : Ψ (iW j) (s, 0) 0 ^ 2 + Ψ (iW j) (s, 0) 1 ^ 2 < (5 / 8) ^ 2 :=
    hg.core (iW j) s fun hW =>
      hg.not_mem_Ioo_of_inWindow hθ hσ hW ⟨j, j', m, z, hA, rfl, hs⟩
  -- the point of the standard core
  obtain ⟨-, h1, -⟩ := hH.inner_height hθ hσ hg hA
  have h2 := h1 _ hs
  rw [apply_add_intCast_of_periodic (hH.2.1 _)] at h2
  have hη := slabStep_pos n
  have hB := canonBand_core_sq_add_sq_lt (θa := θ (arcLo cW j j')) (θb := θ (arcHi cW j j'))
    (w := w) (n := n) (g := arcLo cW j j') (γ := fun _ => 0)
    (τ := (H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n)
    (div_pos (by linarith [h2.1]) hη) (by rw [div_lt_one hη]; linarith [h2.2])
  rw [← hQ] at hB
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hB ⊢
  generalize Ψ (iW j) (s, 0) 0 = a0 at hP hB ⊢
  generalize Ψ (iW j) (s, 0) 1 = a1 at hP hB ⊢
  generalize canonShift θ iW tW cW H Ψ (iW j) s 0 = d0 at hB ⊢
  generalize canonShift θ iW tW cW H Ψ (iW j) s 1 = d1 at hB ⊢
  obtain ⟨hu0, hu1⟩ := hu
  have e : (a0 + u * d0) ^ 2 + (a1 + u * d1) ^ 2 = (1 - u) * (a0 ^ 2 + a1 ^ 2) +
      u * ((a0 + d0) ^ 2 + (a1 + d1) ^ 2) - u * (1 - u) * (d0 ^ 2 + d1 ^ 2) := by ring
  have h3 : 0 ≤ u * (1 - u) * (d0 ^ 2 + d1 ^ 2) :=
    mul_nonneg (mul_nonneg hu0 (by linarith)) (by positivity)
  rcases hu0.eq_or_lt with rfl | hpos
  · linarith
  · have h4 := mul_lt_mul_of_pos_left hB hpos
    have h5 := mul_le_mul_of_nonneg_left hP.le (sub_nonneg.2 hu1)
    linarith

end IsGated

end ShiftProperties

/-! ### The germs of bands along the shifted cores -/

/-- **The germ of band sheared horizontally.**  The point of the germ `F` with the parameters
`(s, t)`, at the height `z`, is moved by `u` times the vector `D s + (z - h s) K s`, where `h s`
is the height of the core. -/
def shiftGerm (F : ℝ × ℝ → E3) (h : ℝ → ℝ) (D K : ℝ → E3) (u : ℝ) (p : ℝ × ℝ) : E3 :=
  F p + u • (D p.1 + (F p 2 - h p.1) • K p.1)

/-- The core of the sheared germ is the core of the germ moved by the vectors `u D`. -/
theorem shiftGerm_core {F : ℝ × ℝ → E3} {h : ℝ → ℝ} (D K : ℝ → E3) (u : ℝ) {s : ℝ}
    (hz : F (s, 0) 2 = h s) : shiftGerm F h D K u (s, 0) = F (s, 0) + u • D s := by
  simp [shiftGerm, hz]

/-- The sheared germs are smooth, jointly in the time and the point. -/
theorem contDiff_shiftGerm {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) {D K : ℝ → E3} (hD : ContDiff ℝ ∞ D) (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => shiftGerm F h D K q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.2 := hF.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.2 2 := contDiff_euclidean.1 h1 2
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  exact h1.add (contDiff_fst.smul ((hD.comp h3).add ((h2.sub (hh.comp h3)).smul (hK.comp h3))))

/-- **The sheared germ is immersed at its core**, when the germ is, the core of the germ has
the heights `h`, the vectors `K` are horizontal and the derivative of `D` is the derivative of
the height times `K`: the shear is then, to first order at the core, the linear map
`v ↦ v + u (height of v) K`. -/
theorem injective_fderiv_shiftGerm {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) {h : ℝ → ℝ}
    {D K : ℝ → E3} {u s : ℝ} (hP : DifferentiableAt ℝ (shiftGerm F h D K u) (s, 0))
    (hz : ∀ x, F (x, 0) 2 = h x) (hD : DifferentiableAt ℝ D s)
    (hDK : deriv D s = deriv h s • K s) (hK : K s 2 = 0)
    (himm : Function.Injective (fderiv ℝ F (s, 0))) :
    Function.Injective (fderiv ℝ (shiftGerm F h D K u) (s, 0)) := by
  have hX : HasDerivAt (fun x => shiftGerm F h D K u (x, 0)) (coreVel F s + u • deriv D s) s := by
    have e : (fun x => shiftGerm F h D K u (x, 0)) = fun x => F (x, 0) + u • D x :=
      funext fun x => shiftGerm_core D K u (hz x)
    rw [e]
    exact (hasDerivAt_coreVel hF s).add (hD.hasDerivAt.const_smul u)
  have hV : HasDerivAt (fun t => shiftGerm F h D K u (s, t))
      (coreField F s + u • (coreField F s 2 • K s)) 0 := by
    have h1 := hasDerivAt_coreField hF s
    have h2 : HasDerivAt (fun t => F (s, t) 2) (coreField F s 2) 0 := by
      have := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 h1
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun t => (F (s, t) 2 - h s) • K s) (coreField F s 2 • K s) 0 :=
      (h2.sub_const (h s)).smul_const (K s)
    exact h1.add ((h3.const_add (D s)).const_smul u)
  refine injective_fderiv_of_partials_indep hP hX hV fun x y hxy => ?_
  -- the height of the velocity of the core
  have hT : coreVel F s 2 = deriv h s := by
    have h1 : HasDerivAt (fun x => F (x, 0) 2) (coreVel F s 2) s := by
      have := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_coreVel hF s)
      simpa [Function.comp_def] using this
    have e : (fun x => F (x, 0) 2) = h := funext hz
    rw [e] at h1
    exact h1.deriv.symm
  -- the height of the relation
  have h3 : x * coreVel F s 2 + y * coreField F s 2 = 0 := by
    have := congrArg (fun v : E3 => v 2) hxy
    simp only [hDK, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hK, mul_zero, add_zero,
      PiLp.zero_apply] at this
    exact this
  have h4 : x • coreVel F s + y • coreField F s = 0 := by
    have e : x • (coreVel F s + u • deriv D s) +
        y • (coreField F s + u • (coreField F s 2 • K s)) =
        x • coreVel F s + y • coreField F s +
          (u * (x * coreVel F s 2 + y * coreField F s 2)) • K s := by
      rw [hDK, hT]
      module
    rw [e, h3, mul_zero, zero_smul, add_zero] at hxy
    exact hxy
  have e : fderiv ℝ F (s, 0) (x, y) = 0 := by
    have e1 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e1, map_add, map_smul, map_smul]
    exact h4
  have e2 := himm (e.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩

/-! ### The standard cores -/

/-- **The standard cores.**  A gated family whose cores have the heights of a layering can
be moved, through gated families, to one whose arcs have the cores of the standard bands.

The cores are moved by the horizontal shift `Skein.RelKauffmanCylinder.canonShift`, the bands
by the germs `Skein.RelKauffmanCylinder.shiftGerm`.  At every time the heights of the cores are
those of the layering, so two points of the cores at the same height lie on the inner part of
the same arc, at the same parameter, or outside the inner parts of all arcs, where the cores do
not move; a point strictly inside the inner part of an arc stays over the open disc of radius
`5/8`, and the points of the extended windows lie at the radii at least `5/8`. -/
theorem exists_isGated_canonCore (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H)
    (hz : ∀ i s, Ψ i (s, 0) 2 = H i s) (hbox : IsBoxed iW Ψ) :
    ∃ (Ψ₃ : Fin k → ℝ × ℝ → E3) (hg₃ : IsGated σ Ψ₃ iW tW cW eW),
      hg.cutClass hσ = hg₃.cutClass hσ ∧ (∀ i s, Ψ₃ i (s, 0) 2 = H i s) ∧
      IsBoxed iW Ψ₃ ∧ IsCanonCore θ w iW tW cW H Ψ₃ := by
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => (hΨsm i).differentiable (by simp)
  have hΨper : ∀ i s τ, Ψ i (s + 1, τ) = Ψ i (s, τ) := hband.2.1
  have hΨimm : ∀ i s, Function.Injective (fderiv ℝ (Ψ i) (s, 0)) := by
    intro i s
    have h1 := hband.2.2.1 i s 0 (by simp)
    rwa [mfderiv_eq_fderiv] at h1
  -- the shift of the cores and its rate
  obtain ⟨DQ, hDQ⟩ : ∃ DQ : Fin k → ℝ → E3, DQ = canonShift θ iW tW cW H Ψ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin k → ℝ → E3, κ = canonSlope θ iW tW cW H Ψ := ⟨_, rfl⟩
  have hDQs : ∀ i, ContDiff ℝ ∞ (DQ i) := by
    rw [hDQ]
    exact fun i => hg.contDiff_canonShift hσ hH i
  have hκs : ∀ i, ContDiff ℝ ∞ (κ i) := by
    rw [hκ]
    exact fun i => hg.contDiff_canonSlope hσ hH i
  have hDQper : ∀ i s, DQ i (s + 1) = DQ i s := by
    rw [hDQ]
    exact fun i s => hg.canonShift_add_one hσ hH i s
  have hκper : ∀ i s, κ i (s + 1) = κ i s := by
    rw [hκ]
    exact fun i s => hg.canonSlope_add_one hσ hH i s
  have hDQ2 : ∀ i s, DQ i s 2 = 0 := by
    rw [hDQ]
    exact fun i s => canonShift_apply_two θ iW tW cW H Ψ i s
  have hκ2 : ∀ i s, κ i s 2 = 0 := by
    rw [hκ]
    exact fun i s => hg.canonSlope_apply_two hσ hH i s
  have hderiv : ∀ i s, deriv (DQ i) s = deriv (H i) s • κ i s := by
    rw [hDQ, hκ]
    exact fun i s => hg.deriv_canonShift hσ hH i s
  have hout : ∀ i s, ¬ InInner iW tW cW i s → DQ i s = 0 ∧ κ i s = 0 := by
    rw [hDQ, hκ]
    exact fun i s h => ⟨canonShift_of_not_inInner θ H Ψ h, canonSlope_of_not_inInner θ H Ψ h⟩
  have hstay : ∀ (i : Fin k) (s : ℝ), (¬ ∃ (j j' : Fin n) (m z : ℤ),
      IsArc iW tW cW j j' m ∧ iW j = i ∧
      s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')) → DQ i s = 0 := by
    rw [hDQ]
    exact fun i s h => hg.canonShift_of_not_mem_Ioo hσ hH h
  have hstd : ∀ (j j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m → ∀ (s : ℝ) (z : ℤ),
      s + z ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') →
      Ψ (iW j) (s, 0) + DQ (iW j) s =
        canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j') (fun _ => 0)
          ((H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n, 0) := by
    rw [hDQ]
    exact fun j j' m hA s z hs => hg.add_canonShift hθ hσ hH hz hA hs
  have hrad : ∀ (j j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m → ∀ (s : ℝ) (z : ℤ),
      s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j') → ∀ u ∈ Icc (0 : ℝ) 1,
      (Ψ (iW j) (s, 0) + u • DQ (iW j) s) 0 ^ 2 + (Ψ (iW j) (s, 0) + u • DQ (iW j) s) 1 ^ 2 <
        (5 / 8) ^ 2 := by
    rw [hDQ]
    exact fun j j' m hA s z hs u hu => hg.sq_radius_lt_of_mem_inner hθ hσ hH hz hA hs hu
  -- the family of germs
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → Fin k → ℝ × ℝ → E3,
      ∀ u i p, Φ u i p = shiftGerm (Ψ i) (H i) (DQ i) (κ i) u p :=
    ⟨fun u i p => shiftGerm (Ψ i) (H i) (DQ i) (κ i) u p, fun _ _ _ => rfl⟩
  have hΦfun : ∀ u i, Φ u i = shiftGerm (Ψ i) (H i) (DQ i) (κ i) u := fun u i =>
    funext (hΦdef u i)
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2 := by
    intro i
    have e : (fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2) =
        fun q : ℝ × ℝ × ℝ => shiftGerm (Ψ i) (H i) (DQ i) (κ i) q.1 q.2 :=
      funext fun q => hΦdef _ _ _
    rw [e]
    exact contDiff_shiftGerm (hΨsm i) (hH.1 i) (hDQs i) (hκs i)
  have hΦd : ∀ u i, Differentiable ℝ (Φ u i) := by
    intro u i
    have h2 : Differentiable ℝ fun p : ℝ × ℝ => (u, p) :=
      (differentiable_const u).prodMk differentiable_id
    exact ((hΦ i).differentiable (by simp)).comp h2
  have hcoreΦ : ∀ u i s, Φ u i (s, 0) = Ψ i (s, 0) + u • DQ i s := fun u i s => by
    rw [hΦdef, shiftGerm_core _ _ _ (hz i s)]
  have hperΦ : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a) := fun u i s a => by
    rw [hΦdef, hΦdef]
    simp only [shiftGerm, hΨper, hH.2.1, hDQper, hκper]
  have hfix : ∀ u i s a, ¬ InInner iW tW cW i s → Φ u i (s, a) = Ψ i (s, a) := by
    intro u i s a hno
    rw [hΦdef, shiftGerm, (hout i s hno).1, (hout i s hno).2]
    simp
  have hwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a) := by
    intro u _ l x a hx hx' _
    exact hfix u _ _ a (hg.not_inInner_of_inWindow hθ hσ ⟨l, 0, x, rfl, hx, hx', by simp⟩)
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)) := by
    intro u _ i s
    have hP := hΦd u i (s, 0)
    rw [hΦfun] at hP ⊢
    exact injective_fderiv_shiftGerm (hΨd i) hP (hz i)
      (((hDQs i).differentiable (by simp)) s) (hderiv i s) (hκ2 i s) (hΨimm i s)
  have hheight : ∀ u i s, Φ u i (s, 0) 2 = H i s := by
    intro u i s
    rw [hcoreΦ]
    simp [hDQ2 i s, hz i s]
  -- a point strictly inside the inner part of an arc meets no point of another kind
  have hfar : ∀ (j j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m → ∀ (s : ℝ) (z : ℤ),
      s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j') → ∀ (i' : Fin k) (s' : ℝ),
      (¬ ∃ (j₂ j₂' : Fin n) (m₂ z₂ : ℤ), IsArc iW tW cW j₂ j₂' m₂ ∧ iW j₂ = i' ∧
        s' + z₂ ∈ Ioo (innerStart tW cW j₂) (innerEnd iW tW cW j₂ j₂')) →
      H i' s' = H (iW j) s →
      Ψ i' (s', 0) 0 ^ 2 + Ψ i' (s', 0) 1 ^ 2 < (5 / 8) ^ 2 → False := by
    intro j j' m hA s z hs i' s' hno hh hr
    by_cases hwin' : ∃ l, iW l = i'
    · by_cases hW : InWindow iW tW cW (-(1 / 8)) (9 / 8) i' s'
      · exact absurd (hg.sq_radius_ge_of_inWindow hσ hW) (not_le.2 hr)
      · exact hno (hg.exists_isArc_inner hσ hwin' hW)
    · have h1 := hH.2.2.2.1 i' (fun l hl => hwin' ⟨l, hl⟩) s'
      obtain ⟨-, h2, -⟩ := hH.inner_height hθ hσ hg hA
      have h3 := h2 _ hs
      rw [apply_add_intCast_of_periodic (hH.2.1 _)] at h3
      have h4 := half_lt_slabLevel n (arcLo cW j j')
      linarith [h1.2, h3.1]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m := by
    intro u hu i i' s s' heq
    have hh : H i s = H i' s' := by
      rw [← hheight u i s, ← hheight u i' s', heq]
    rw [hcoreΦ, hcoreΦ] at heq
    by_cases h1 : ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
        s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')
    · obtain ⟨j₁, j₁', m₁, z₁, hA₁, rfl, hs₁⟩ := h1
      by_cases h2 : ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i' ∧
          s' + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')
      · obtain ⟨j₂, j₂', m₂, z₂, hA₂, rfl, hs₂⟩ := h2
        exact hH.eq_of_height_eq hθ hσ hg hA₁ hA₂ hs₁ hs₂ hh
      · exfalso
        have hr := hrad j₁ j₁' m₁ hA₁ s z₁ hs₁ u hu
        rw [heq, hstay i' s' h2, smul_zero, add_zero] at hr
        exact hfar j₁ j₁' m₁ hA₁ s z₁ hs₁ i' s' h2 hh.symm hr
    · by_cases h2 : ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i' ∧
          s' + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')
      · exfalso
        obtain ⟨j₂, j₂', m₂, z₂, hA₂, rfl, hs₂⟩ := h2
        have hr := hrad j₂ j₂' m₂ hA₂ s' z₂ hs₂ u hu
        rw [← heq, hstay i s h1, smul_zero, add_zero] at hr
        exact hfar j₂ j₂' m₂ hA₂ s' z₂ hs₂ i s h1 hh hr
      · rw [hstay i s h1, hstay i' s' h2, smul_zero, add_zero, add_zero] at heq
        obtain ⟨hi, -, hm⟩ := hband.2.2.2.1 i i' s 0 s' 0 (by simp) (by simp) heq
        exact ⟨hi, hm⟩
  have htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)) := by
    intro u _ l x hx
    have hW : InWindow iW tW cW (-(1 / 8)) (9 / 8) (iW l) (tW l + cW l * x) :=
      ⟨l, 0, x, rfl, by rcases hx with h | h <;> linarith [h.1, h.2],
        by rcases hx with h | h <;> linarith [h.1, h.2], by simp⟩
    rw [hcoreΦ, hstay _ _ (hg.not_mem_Ioo_of_inWindow hθ hσ hW), smul_zero, add_zero]
    exact hg.transit l x hx
  have harena : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s →
      Φ u i (s, 0) ∈ arena := by
    intro u hu i s hs
    have h1 := hg.inner i s 0 (by simp) hs
    refine ⟨?_, ?_⟩
    · rw [hcoreΦ]
      by_cases h2 : ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
          s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')
      · obtain ⟨j, j', m, z, hA, rfl, hs'⟩ := h2
        exact lt_trans (hrad j j' m hA s z hs' u hu) (by norm_num)
      · rw [hstay i s h2, smul_zero, add_zero]
        exact h1.1
    · rw [hheight, ← hz]
      exact h1.2
  have hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2 := by
    intro u hu i s hs
    rw [hcoreΦ]
    by_cases h2 : ∃ (j j' : Fin n) (m z : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
        s + z ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j')
    · obtain ⟨j, j', m, z, hA, rfl, hs'⟩ := h2
      exact hrad j j' m hA s z hs' u hu
    · rw [hstay i s h2, smul_zero, add_zero]
      exact hg.core i s hs
  have h0 : ∀ i s a, |a| ≤ 1 → Φ 0 i (s, a) = Ψ i (s, a) := by
    intro i s a _
    rw [hΦdef, shiftGerm, zero_smul, add_zero]
  -- the thin bands along the last germs
  obtain ⟨w₀, hw₀, Hw⟩ := hg.exists_cutClass_eq_of_germ_family hθ hσ hΦ hperΦ hwin himm hinj
    htr harena hcore h0
  obtain ⟨π, -, -, hπb, -, -, hg₁, hcut⟩ := Hw w₀ hw₀ le_rfl
  refine ⟨fun i p => Φ 1 i (p.1, π i p.1 * p.2), hg₁, hcut, fun i s => ?_, fun i hi s t ht => ?_,
    fun j j' m hA s hs => ?_⟩
  · show Φ 1 i (s, π i s * 0) 2 = H i s
    rw [mul_zero, hheight]
  · show 1 / 16 < Φ 1 i (s, π i s * t) 2 ∧ Φ 1 i (s, π i s * t) 2 < 7 / 16
    have hno : ¬ InInner iW tW cW i s := fun ⟨j, _, _, _, _, hj, _⟩ => hi j hj
    rw [hfix 1 i s _ hno]
    refine hbox i hi s _ ?_
    rw [abs_mul, abs_of_pos (hw₀.trans_le (hπb i s).1)]
    exact mul_le_one₀ (hπb i s).2 (abs_nonneg t) ht
  · show Φ 1 (iW j) (s, π (iW j) s * 0) = _
    rw [mul_zero, hcoreΦ, one_smul]
    exact hstd j j' m hA s 0 (by rwa [Int.cast_zero, add_zero])


end RelKauffmanCylinder

end Skein
