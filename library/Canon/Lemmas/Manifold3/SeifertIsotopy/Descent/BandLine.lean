/-
Band lines: periodic lines in frame coordinates that are level in one part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Frame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LatticeLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Blowup

/-!
# Band lines

In the coordinates of a frame the segments of winding `d` across the strips of one part, with
both ends at spots, are the barriers. A band line is a periodic simple line off the barriers.
Collapsing each barrier of the part to a point carries the plane less the barriers to the plane
less a lattice.

## Main definitions

* `Manifold3.SeifertIsotopy.barriers`, `Manifold3.SeifertIsotopy.IsBandLine`

## Main results

* `Manifold3.SeifertIsotopy.spots_subset_barriers`
* `Manifold3.SeifertIsotopy.BandCoord.release_squeeze`, `squeeze_release`: the collapse.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The segments from `(k/2, n)` to `((k+1)/2, n + d)` across the strips in part `i`. -/
def barriers (i : Fin 3) (d : ℤ) : Set ℂ :=
  {z | ∃ k n : ℤ, stripPart k = i ∧ z ∈ spotStrip k ∧ z.im = n + d * (2 * z.re - k)}

/-- A simple line with the period `v` off the barriers. -/
structure IsBandLine (i : Fin 3) (d : ℤ) (v : ℂ) (g : ℝ → ℂ) : Prop where
  /-- The line is continuous. -/
  continuous : Continuous g
  /-- The line has the period `v`. -/
  add_one : ∀ t, g (t + 1) = g t + v
  /-- The line avoids the barriers. -/
  notMem : ∀ t, g t ∉ barriers i d
  /-- Its translates by the periods of the frame are disjoint from it. -/
  eq_of_eq : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j

namespace BandCoord

/-- The parity of the strips of part `i`. -/
def parity (i : Fin 3) : ℤ :=
  if i = 1 then 0 else 1

theorem stripPart_eq_iff {i : Fin 3} (hi : i ≠ 0) (k : ℤ) :
    stripPart k = i ↔ ∃ m : ℤ, k = 2 * m + parity i := by
  unfold stripPart parity
  fin_cases i <;> simp at hi ⊢
  · exact ⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩
  · exact ⟨fun ⟨m, hm⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨m, hm⟩⟩

/-- The rise of the barriers: `2 * d` on the strips of part `i` and level on the others. -/
def rise (i : Fin 3) (d : ℤ) (x : ℝ) : ℝ :=
  d * (⌊x - parity i / 2⌋ + min 1 (2 * Int.fract (x - parity i / 2)))

theorem continuous_rise (i : Fin 3) (d : ℤ) : Continuous (rise i d) := by
  have h : ContinuousOn (uncurry fun (_ : ℝ) (u : ℝ) => min 1 (2 * u) - u) (univ ×ˢ Icc 0 1) := by
    fun_prop
  have hc := h.comp_fract (s := fun x : ℝ => x - (parity i : ℝ) / 2) (by fun_prop)
    (fun x => by norm_num)
  have e : rise i d = fun x =>
      (d : ℝ) * (x - (parity i : ℝ) / 2 + (min 1 (2 * Int.fract (x - (parity i : ℝ) / 2)) -
        Int.fract (x - (parity i : ℝ) / 2))) := by
    funext x
    have := Int.floor_add_fract (x - (parity i : ℝ) / 2)
    simp only [rise]
    congr 1
    linarith
  rw [e]
  exact continuous_const.mul ((continuous_id.sub continuous_const).add hc)

theorem rise_add_int (i : Fin 3) (d m : ℤ) (x : ℝ) : rise i d (x + m) = rise i d x + d * m := by
  simp only [rise, show x + m - (parity i : ℝ) / 2 = x - parity i / 2 + m by ring,
    Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

theorem rise_of_mem (i : Fin 3) (d : ℤ) {m : ℤ} {x : ℝ}
    (hx : x - (parity i : ℝ) / 2 - m ∈ Icc (0 : ℝ) (1 / 2)) :
    rise i d x = d * (m + 2 * (x - parity i / 2 - m)) := by
  have hf : ⌊x - (parity i : ℝ) / 2⌋ = m :=
    Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [rise, Int.fract, hf, min_eq_right (by linarith [hx.2])]

/-- The coordinates in which the barriers are the slits of the blow-up. -/
def slitCoord (i : Fin 3) (d : ℤ) (z : ℂ) : ℝ × ℝ :=
  ((z.im - rise i d z.re) / 2, z.re - parity i / 2 + 1 / 4)

theorem slitCoord_mem_iff {i : Fin 3} (hi : i ≠ 0) (d : ℤ) (z : ℂ) :
    slitCoord i d z ∈ Blowup.slits ↔ z ∈ barriers i d := by
  set c : ℝ := (parity i : ℝ) / 2 with hc
  have hsin : ∀ y : ℝ, Real.sin (2 * π * (y / 2)) = 0 ↔ ∃ n : ℤ, y = n := by
    intro y
    rw [show 2 * π * (y / 2) = y * π by ring, Real.sin_eq_zero_iff]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, mul_right_cancel₀ Real.pi_ne_zero hn.symm⟩,
      fun ⟨n, hn⟩ => ⟨n, by rw [hn]⟩⟩
  simp only [Blowup.slits, slitCoord, mem_setOf_eq, hsin, Blowup.cos_nonpos_iff, ← hc]
  constructor
  · rintro ⟨⟨n, hn⟩, hf⟩
    rw [abs_le] at hf
    set m := ⌊z.re - c + 1 / 4⌋ with hm
    have hfm : Int.fract (z.re - c + 1 / 4) = z.re - c + 1 / 4 - m := rfl
    have hmem : z.re - c - m ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hf.1], by linarith [hf.2]⟩
    refine ⟨2 * m + parity i, n + d * m, (stripPart_eq_iff hi _).2 ⟨m, rfl⟩, ?_, ?_⟩
    · simp only [spotStrip, mem_setOf_eq, mem_Icc, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      constructor <;> linarith [hmem.1, hmem.2]
    · rw [rise_of_mem i d hmem, ← hc] at hn
      push_cast
      rw [hc] at hn
      linear_combination hn
  · rintro ⟨k, n, hk, hs, him⟩
    obtain ⟨m, rfl⟩ := (stripPart_eq_iff hi _).1 hk
    simp only [spotStrip, mem_setOf_eq, mem_Icc, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat] at hs him
    have hmem : z.re - c - m ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    refine ⟨⟨n - d * m, ?_⟩, ?_⟩
    · rw [rise_of_mem i d hmem, him, ← hc]
      push_cast
      rw [hc]
      ring
    · have hfl : ⌊z.re - c + 1 / 4⌋ = m :=
        Int.floor_eq_iff.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [Int.fract, hfl, abs_le]
      constructor <;> linarith [hmem.1, hmem.2]

/-- The plane less the barriers onto the plane less the lattice. -/
def squeeze (i : Fin 3) (d : ℤ) (z : ℂ) : ℂ :=
  ⟨2 * (slitCoord i d z).1, Blowup.collapse (slitCoord i d z).1 (slitCoord i d z).2⟩

/-- Back from the plane less the lattice. -/
def release (i : Fin 3) (d : ℤ) (w : ℂ) : ℂ :=
  ⟨(Blowup.liftPoint ⟨w.re / 2, w.im⟩).2 - 1 / 4 + parity i / 2,
    2 * (Blowup.liftPoint ⟨w.re / 2, w.im⟩).1 +
      rise i d ((Blowup.liftPoint ⟨w.re / 2, w.im⟩).2 - 1 / 4 + parity i / 2)⟩

theorem continuous_squeeze (i : Fin 3) (d : ℤ) : Continuous (squeeze i d) := by
  have hs : Continuous (slitCoord i d) :=
    ((continuous_im.sub ((continuous_rise i d).comp continuous_re)).div_const 2).prodMk
      ((continuous_re.sub continuous_const).add continuous_const)
  have h2 : Continuous fun z => Blowup.collapse (slitCoord i d z).1 (slitCoord i d z).2 :=
    Blowup.continuous_collapse.comp hs
  exact equivRealProdCLM.symm.continuous.comp ((continuous_const.mul hs.fst).prodMk h2)

theorem half_mem_spots_iff (w : ℂ) : (⟨w.re / 2, w.im⟩ : ℂ) ∈ spots ↔ w ∈ latticePts := by
  constructor
  · rintro ⟨m, n, hm, hn⟩
    simp only at hm hn
    exact ⟨m, n, Complex.ext (by simp; linarith) (by simp [hn])⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp, by simp⟩

theorem squeeze_mem_iff {i : Fin 3} (hi : i ≠ 0) (d : ℤ) (z : ℂ) :
    squeeze i d z ∈ latticePts ↔ z ∈ barriers i d := by
  rw [← half_mem_spots_iff, ← slitCoord_mem_iff hi, ← Blowup.collapse_mem_spots_iff]
  simp [squeeze]

theorem release_squeeze {i : Fin 3} (hi : i ≠ 0) (d : ℤ) {z : ℂ} (hz : z ∉ barriers i d) :
    release i d (squeeze i d z) = z := by
  have h : ((slitCoord i d z).1, (slitCoord i d z).2) ∉ Blowup.slits := by
    rwa [Prod.mk.eta, slitCoord_mem_iff hi]
  have e : (⟨(squeeze i d z).re / 2, (squeeze i d z).im⟩ : ℂ) =
      ⟨(slitCoord i d z).1, Blowup.collapse (slitCoord i d z).1 (slitCoord i d z).2⟩ := by
    simp [squeeze]
  rw [release, e, Blowup.liftPoint_collapse h]
  apply Complex.ext <;> simp [slitCoord]
  ring_nf

theorem squeeze_release (i : Fin 3) (d : ℤ) (w : ℂ) : squeeze i d (release i d w) = w := by
  set q := Blowup.liftPoint ⟨w.re / 2, w.im⟩ with hq
  have e : slitCoord i d (release i d w) = q := by
    rw [release, ← hq]
    ext <;> simp [slitCoord]
  rw [squeeze, e]
  refine Complex.ext ?_ ?_
  · show 2 * q.1 = w.re
    simp [hq, Blowup.liftPoint]
    ring
  · show Blowup.collapse q.1 q.2 = w.im
    exact Blowup.collapse_liftPoint ⟨w.re / 2, w.im⟩

theorem release_notMem {i : Fin 3} (hi : i ≠ 0) (d : ℤ) {w : ℂ} (hw : w ∉ latticePts) :
    release i d w ∉ barriers i d := by
  rwa [← squeeze_mem_iff hi, squeeze_release]

theorem continuousAt_release (i : Fin 3) (d : ℤ) {w : ℂ} (hw : w ∉ latticePts) :
    ContinuousAt (release i d) w := by
  have hhalf : Continuous fun w : ℂ => (⟨w.re / 2, w.im⟩ : ℂ) :=
    equivRealProdCLM.symm.continuous.comp ((continuous_re.div_const 2).prodMk continuous_im)
  have hl : ContinuousAt (fun w : ℂ => Blowup.liftPoint ⟨w.re / 2, w.im⟩) w :=
    ContinuousAt.comp (f := fun w : ℂ => (⟨w.re / 2, w.im⟩ : ℂ))
      (Blowup.continuousAt_liftPoint (by rwa [half_mem_spots_iff])) hhalf.continuousAt
  have hx := (hl.snd.sub (continuousAt_const (y := (1 / 4 : ℝ)))).add
    (continuousAt_const (y := (parity i : ℝ) / 2))
  exact equivRealProdCLM.symm.continuous.continuousAt.comp
    (hx.prodMk ((hl.fst.const_mul 2).add ((continuous_rise i d).continuousAt.comp hx)))

theorem squeeze_add (i : Fin 3) (d m n : ℤ) (z : ℂ) :
    squeeze i d (z + (m + n * I)) = squeeze i d z + ((n - d * m : ℤ) + m * I) := by
  have e : slitCoord i d (z + (m + n * I)) =
      ((slitCoord i d z).1 + ((n - d * m : ℤ) : ℝ) / 2, (slitCoord i d z).2 + m) := by
    ext <;> simp [slitCoord, rise_add_int] <;> ring
  apply Complex.ext
  · simp [squeeze, e]; ring
  · show Blowup.collapse (slitCoord i d _).1 (slitCoord i d _).2 = _
    rw [e, Blowup.collapse_add_half, Blowup.collapse_add_int]
    simp [squeeze]

theorem release_add {i : Fin 3} (hi : i ≠ 0) (d m n : ℤ) {w : ℂ} (hw : w ∉ latticePts) :
    release i d (w + ((n - d * m : ℤ) + m * I)) = release i d w + (m + n * I) := by
  conv_lhs => rw [← squeeze_release i d w, ← squeeze_add]
  refine release_squeeze hi d ?_
  rw [← squeeze_mem_iff hi, squeeze_add, squeeze_release]
  exact fun h => hw ((add_mem_latticePts_iff _ _).1 h)

end BandCoord

open BandCoord

/-- The spots are ends of barriers. -/
theorem spots_subset_barriers {i : Fin 3} (hi : i ≠ 0) (d : ℤ) : spots ⊆ barriers i d := by
  rintro z ⟨m, n, hm, hn⟩
  rcases Int.even_or_odd' (m - parity i) with ⟨j, hj | hj⟩
  · exact ⟨m, n, (stripPart_eq_iff hi m).2 ⟨j, by omega⟩,
      by simp only [spotStrip, mem_setOf_eq, mem_Icc, hm]; constructor <;> linarith,
      by rw [hn, hm]; push_cast; ring⟩
  · refine ⟨m - 1, n - d, (stripPart_eq_iff hi _).2 ⟨j, by omega⟩, ?_, ?_⟩
    · simp only [spotStrip, mem_setOf_eq, mem_Icc, hm]
      push_cast
      constructor <;> linarith
    · rw [hn, hm]; push_cast; ring

end Manifold3.SeifertIsotopy

end
