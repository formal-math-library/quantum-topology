/-
The boundary circle of an embedded closed disc has no crossing.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# The boundary circle of a disc has no crossing

Let `B` be a closed disc with boundary circle `C` in a topological space `S`, in the sense of
`MarkedSurface.IsDisk`.  In no planar chart at a point of `S` is `C` two crossing lines:
`MarkedSurface.IsDisk.not_planarAt_cross`.  No hypothesis is made on `S`.

The proof is intrinsic to the circle.  Near one of its points `x = f z₀` the circle `C` is an
open arc, on which the imaginary part of `z / z₀` is an injective continuous coordinate.  The
open half-axes of a cross at `x` would give pairwise disjoint connected subsets of that arc that
avoid `x` and accumulate at `x`; in the coordinate they are intervals of real numbers that avoid
`0` and accumulate at `0`, and among three such intervals two lie on the same side of `0` and
therefore meet.

* `MarkedSurface.IsDisk.not_planarAt_cross`: the boundary circle of a disc has no crossing.
* `MarkedSurface.IsDisk.not_isCrossing_of_inter_eq`: a set that agrees near `x` with the boundary
  circle of a disc has no crossing at `x`; this applies to the loop of a loop removal and to the
  loop of a monogon away from its marked point.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- Three pairwise disjoint order-connected sets of real numbers that do not contain `0` cannot
all contain numbers arbitrarily close to `0`: two of them lie on the same side of `0`, and two
intervals that both accumulate at `0` from the same side meet. -/
private theorem false_of_three_ordConnected {T : Fin 3 → Set ℝ} (hT : ∀ k, (T k).OrdConnected)
    (h0 : ∀ k, (0 : ℝ) ∉ T k) (hacc : ∀ k, ∀ ε > 0, ∃ t ∈ T k, |t| < ε)
    (hdisj : ∀ k l, k ≠ l → Disjoint (T k) (T l)) : False := by
  have side : ∀ k, T k ⊆ Ioi 0 ∨ T k ⊆ Iio 0 := by
    intro k
    by_cases h : ∃ a ∈ T k, a < 0
    · obtain ⟨a, ha, ha0⟩ := h
      refine Or.inr fun b hb => ?_
      by_contra hb0
      exact h0 k ((hT k).out ha hb ⟨ha0.le, not_lt.1 hb0⟩)
    · refine Or.inl fun a ha => ?_
      rcases lt_trichotomy a 0 with h1 | h1 | h1
      · exact absurd ⟨a, ha, h1⟩ h
      · exact absurd (h1 ▸ ha) (h0 k)
      · exact h1
  have pos : ∀ k l, k ≠ l → T k ⊆ Ioi 0 → T l ⊆ Ioi 0 → False := by
    intro k l hkl hk hl
    obtain ⟨t, ht, -⟩ := hacc k 1 one_pos
    have ht0 : 0 < t := hk ht
    obtain ⟨s, hs, hst⟩ := hacc l t ht0
    have hs0 : 0 < s := hl hs
    rw [abs_of_pos hs0] at hst
    obtain ⟨t', ht', ht's⟩ := hacc k s hs0
    rw [abs_of_pos (hk ht')] at ht's
    exact disjoint_left.1 (hdisj k l hkl) ((hT k).out ht' ht ⟨ht's.le, hst.le⟩) hs
  have neg : ∀ k l, k ≠ l → T k ⊆ Iio 0 → T l ⊆ Iio 0 → False := by
    intro k l hkl hk hl
    obtain ⟨t, ht, -⟩ := hacc k 1 one_pos
    have ht0 : t < 0 := hk ht
    obtain ⟨s, hs, hst⟩ := hacc l (-t) (neg_pos.2 ht0)
    have hs0 : s < 0 := hl hs
    rw [abs_of_neg hs0] at hst
    obtain ⟨t', ht', ht's⟩ := hacc k (-s) (neg_pos.2 hs0)
    rw [abs_of_neg (hk ht')] at ht's
    exact disjoint_left.1 (hdisj k l hkl)
      ((hT k).out ht ht' ⟨by linarith, by linarith⟩) hs
  rcases side 0 with h0' | h0' <;> rcases side 1 with h1' | h1' <;> rcases side 2 with h2' | h2'
  · exact pos 0 1 (by decide) h0' h1'
  · exact pos 0 1 (by decide) h0' h1'
  · exact pos 0 2 (by decide) h0' h2'
  · exact neg 1 2 (by decide) h1' h2'
  · exact pos 1 2 (by decide) h1' h2'
  · exact neg 0 2 (by decide) h0' h2'
  · exact neg 0 1 (by decide) h0' h1'
  · exact neg 0 1 (by decide) h0' h1'

/-- The three directions `1`, `i`, `-1` of half-axes of the cross. -/
private noncomputable def armDir : Fin 3 → ℂ := ![1, Complex.I, -1]

/-- A positive multiple of one of the directions `1`, `i`, `-1` lies on the cross. -/
private theorem ofReal_mul_armDir_mem_cross (s : ℝ) (k : Fin 3) : (s : ℂ) * armDir k ∈ cross := by
  fin_cases k
  · exact Or.inr (by simp [armDir])
  · exact Or.inl (by simp [armDir])
  · exact Or.inr (by simp [armDir])

/-- The norm of a positive multiple `s * u` of one of the directions `1`, `i`, `-1` is `s`. -/
private theorem norm_ofReal_mul_armDir {s : ℝ} (hs : 0 < s) (k : Fin 3) :
    ‖(s : ℂ) * armDir k‖ = s := by
  have h1 : ‖armDir k‖ = 1 := by
    fin_cases k <;> simp [armDir]
  rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

/-- Positive multiples of two different ones of the directions `1`, `i`, `-1` are different. -/
private theorem armDir_injective {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {k l : Fin 3}
    (h : (s : ℂ) * armDir k = (s' : ℂ) * armDir l) : k = l := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases k <;> fin_cases l <;> simp [armDir] at hre him ⊢ <;> linarith

/-- A complex number of norm `1` with positive real part is determined by its imaginary part. -/
private theorem eq_of_im_eq_of_norm_eq_one {ζ ζ' : ℂ} (h : ‖ζ‖ = 1) (h' : ‖ζ'‖ = 1)
    (hre : 0 < ζ.re) (hre' : 0 < ζ'.re) (him : ζ.im = ζ'.im) : ζ = ζ' := by
  have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  have h2 : ζ'.re * ζ'.re + ζ'.im * ζ'.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h', one_pow]
  have h3 : (ζ.re - ζ'.re) * (ζ.re + ζ'.re) = 0 := by
    rw [him] at h1
    linarith
  have h4 : ζ.re = ζ'.re := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · linarith
    · linarith
  exact Complex.ext h4 him

/-- **The boundary circle of a closed disc has no crossing**: in no planar chart at a point `x`
is the boundary circle `C` of a closed disc `B` of a topological space the union of the two
coordinate axes. -/
theorem IsDisk.not_planarAt_cross {B C : Set S} (h : IsDisk B C) (x : S) :
    ¬ PlanarAt C x cross := by
  rintro ⟨e, hxe, hx0, hCe⟩
  obtain ⟨f, hf, -, rfl⟩ := h
  rw [image_inter_source_eq_iff] at hCe
  have h0t : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hxe
  have hx0' : e.symm 0 = x := by rw [← hx0, e.left_inv hxe]
  have hxC : x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := (hCe x hxe).2 (by rw [hx0]; exact Or.inl rfl)
  obtain ⟨z₀, hz₀, rfl⟩ := hxC
  have hz₀' : ‖(z₀ : ℂ)‖ = 1 := hz₀
  -- the coordinate `z ↦ z * conj z₀` on the disc
  set φ : Metric.closedBall (0 : ℂ) 1 → ℂ := fun w => (w : ℂ) * (starRingEnd ℂ) (z₀ : ℂ) with hφ
  have hφc : Continuous φ := continuous_subtype_val.mul continuous_const
  have hφ0 : φ z₀ = 1 := by
    rw [hφ]
    simp only
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀']
    norm_num
  have hφnorm : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → ‖φ w‖ = 1 := by
    intro w hw
    rw [hφ]
    simp only
    rw [norm_mul, hw, RCLike.norm_conj, hz₀', mul_one]
  have hφinj : ∀ w w' : Metric.closedBall (0 : ℂ) 1, φ w = φ w' → w = w' := by
    intro w w' hww
    have h1 : (starRingEnd ℂ) (z₀ : ℂ) ≠ 0 := by
      intro h0
      rw [map_eq_zero] at h0
      rw [h0, norm_zero] at hz₀'
      exact zero_ne_one hz₀'
    exact Subtype.ext (mul_right_cancel₀ h1 hww)
  -- the open half of the circle around `z₀`, as the preimage of an open set of `S`
  have hHopen : IsOpen {w : Metric.closedBall (0 : ℂ) 1 | 0 < (φ w).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφc)
  obtain ⟨O, hO, hOH⟩ := hf.isInducing.isOpen_iff.1 hHopen
  have hxO : f z₀ ∈ O := by
    have : z₀ ∈ f ⁻¹' O := by
      rw [hOH]
      show 0 < (φ z₀).re
      rw [hφ0]
      norm_num
    exact this
  -- a small disc in the chart whose points of the cross lie on that half of the circle
  have hG : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.isOpen_inter_preimage_symm hO
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG 0 ⟨h0t, by rw [mem_preimage, hx0']; exact hxO⟩
  -- the three arms
  set arm : Fin 3 → Set S := fun k =>
    (fun s : ℝ => e.symm ((s : ℂ) * armDir k)) '' Ioo 0 δ with harm
  have hmem : ∀ (k : Fin 3) (s : ℝ), s ∈ Ioo 0 δ → (s : ℂ) * armDir k ∈ e.target ∩ e.symm ⁻¹' O :=
    fun k s hs => hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul_armDir hs.1]
      exact hs.2)
  have harmC : ∀ k, ∀ y ∈ arm k, y ∈ f '' {z | ‖(z : ℂ)‖ = 1} ∧ y ∈ O := by
    rintro k _ ⟨s, hs, rfl⟩
    have h1 := hmem k s hs
    refine ⟨(hCe _ (e.map_target h1.1)).2 ?_, h1.2⟩
    rw [e.right_inv h1.1]
    exact ofReal_mul_armDir_mem_cross s k
  have harmconn : ∀ k, IsPreconnected (arm k) := by
    intro k
    refine isPreconnected_Ioo.image _ ?_
    refine e.continuousOn_symm.comp (by fun_prop) fun s hs => (hmem k s hs).1
  have harmdisj : ∀ k l, ∀ y, y ∈ arm k → y ∈ arm l → k = l := by
    rintro k l _ ⟨s, hs, rfl⟩ ⟨s', hs', hss⟩
    have h1 := e.symm.injOn (by simpa using (hmem l s' hs').1) (by simpa using (hmem k s hs).1) hss
    exact (armDir_injective hs'.1 hs.1 h1).symm
  have hxarm : ∀ k, f z₀ ∉ arm k := by
    rintro k ⟨s, hs, hsx⟩
    have h1 : (s : ℂ) * armDir k = 0 := by
      have := congrArg e hsx
      rwa [e.right_inv (hmem k s hs).1, hx0] at this
    have h2 := norm_ofReal_mul_armDir hs.1 k
    rw [h1, norm_zero] at h2
    exact hs.1.ne h2
  -- the arms in the disc and in the coordinate
  set P : Fin 3 → Set (Metric.closedBall (0 : ℂ) 1) := fun k => f ⁻¹' arm k with hP
  have hfP : ∀ k, f '' P k = arm k := by
    intro k
    refine image_preimage_eq_of_subset fun y hy => ?_
    obtain ⟨w, -, rfl⟩ := (harmC k y hy).1
    exact mem_range_self w
  have hPconn : ∀ k, IsPreconnected (P k) := fun k =>
    hf.isInducing.isPreconnected_image.1 ((hfP k).symm ▸ harmconn k)
  have hPnorm : ∀ k, ∀ w ∈ P k, ‖(w : ℂ)‖ = 1 ∧ 0 < (φ w).re := by
    intro k w hw
    obtain ⟨⟨w', hw', hww⟩, hwO⟩ := harmC k (f w) hw
    have h1 : w' = w := hf.injective hww
    have h2 : w ∈ f ⁻¹' O := hwO
    rw [hOH] at h2
    exact ⟨h1 ▸ hw', h2⟩
  set T : Fin 3 → Set ℝ := fun k => (fun w => (φ w).im) '' P k with hT
  refine false_of_three_ordConnected (T := T) (fun k => ?_) (fun k => ?_) (fun k ε hε => ?_)
    (fun k l hkl => ?_)
  · exact ((hPconn k).image _ (Complex.continuous_im.comp hφc).continuousOn).ordConnected
  · rintro ⟨w, hw, hw0⟩
    obtain ⟨hwn, hwre⟩ := hPnorm k w hw
    have h1 : φ w = φ z₀ := by
      refine eq_of_im_eq_of_norm_eq_one (hφnorm w hwn) (hφnorm z₀ hz₀') hwre ?_ ?_
      · rw [hφ0]
        norm_num
      · rw [hφ0]
        simpa using hw0
    exact hxarm k (hφinj w z₀ h1 ▸ hw)
  · -- points of the arm close to `x` have a small coordinate
    have hUopen : IsOpen {w : Metric.closedBall (0 : ℂ) 1 | |(φ w).im| < ε} :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hφc)) continuous_const
    obtain ⟨Oε, hOε, hOU⟩ := hf.isInducing.isOpen_iff.1 hUopen
    have hxOε : f z₀ ∈ Oε := by
      have : z₀ ∈ f ⁻¹' Oε := by
        rw [hOU]
        show |(φ z₀).im| < ε
        rw [hφ0]
        simpa using hε
      exact this
    have hGε : IsOpen (e.target ∩ e.symm ⁻¹' Oε) := e.isOpen_inter_preimage_symm hOε
    obtain ⟨δ', hδ', hball'⟩ :=
      Metric.isOpen_iff.1 hGε 0 ⟨h0t, by rw [mem_preimage, hx0']; exact hxOε⟩
    have hs : min δ δ' / 2 ∈ Ioo 0 δ :=
      ⟨by positivity, lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_left _ _)⟩
    have hs' : ((min δ δ' / 2 : ℝ) : ℂ) * armDir k ∈ e.target ∩ e.symm ⁻¹' Oε := hball' (by
      rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul_armDir hs.1]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_right _ _))
    have hy : e.symm (((min δ δ' / 2 : ℝ) : ℂ) * armDir k) ∈ arm k := ⟨_, hs, rfl⟩
    obtain ⟨w, -, hw⟩ := (harmC k _ hy).1
    have hwP : w ∈ P k := by
      show f w ∈ arm k
      rw [hw]
      exact hy
    have hwU : w ∈ f ⁻¹' Oε := by
      show f w ∈ Oε
      rw [hw]
      exact hs'.2
    rw [hOU] at hwU
    exact ⟨(φ w).im, ⟨w, hwP, rfl⟩, hwU⟩
  · rw [disjoint_left]
    rintro t ⟨w, hw, rfl⟩ ⟨w', hw', hww⟩
    obtain ⟨hwn, hwre⟩ := hPnorm k w hw
    obtain ⟨hwn', hwre'⟩ := hPnorm l w' hw'
    have h1 : w' = w :=
      hφinj w' w (eq_of_im_eq_of_norm_eq_one (hφnorm w' hwn') (hφnorm w hwn) hwre' hwre hww)
    exact hkl (harmdisj k l (f w) hw (h1 ▸ hw'))

/-- Looking like `A` near `p` depends only on the part of the set in an open neighbourhood of
`p`. -/
private theorem planarAt_of_inter_eq {K K' U : Set S} {p : S} {A : Set ℂ}
    (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- A set that agrees, on an open neighbourhood of a point `x`, with the boundary circle of a
closed disc has no crossing at `x`, whatever the marked points are.  For instance the loop of a
loop removal carries no crossing of the diagram, and neither does the loop of a monogon away
from its marked point. -/
theorem IsDisk.not_isCrossing_of_inter_eq {B C K U : Set S} (h : IsDisk B C) (hU : IsOpen U)
    {x : S} (hx : x ∈ U) (hKC : K ∩ U = C ∩ U) (M : Set S) : ¬ IsCrossing M K x :=
  fun hc => h.not_planarAt_cross x (planarAt_of_inter_eq hc.2.2 hU hx hKC)

end MarkedSurface
