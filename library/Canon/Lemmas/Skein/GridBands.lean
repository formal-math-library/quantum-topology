import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.GridAnalysis

/-!
# Bands along the square grid in `ℝ³`

This file writes, in the coordinates of `ℝ³`, the bands which cover the links of the one-crossing
relation on a torus: bands along the two coordinate directions, flat or vertical, passing over
and under each other at the integer points, and the staircase bands of slopes `(1, 1)` and
`(-1, 1)` obtained by smoothing the crossings.  The deck group is the lattice `ℤ² × 0`.

## Main definitions and results

* `Skein.gridLattice`: the lattice `ℤ² × 0`.
* `Skein.overBand`, `Skein.underBand`: bands along the first and the second coordinate axis.
* `Skein.isBandFamilyMod_crossBands`: they form a family of bands modulo the lattice.
* `Skein.stairBand`: the staircase band, with a smoothed triangle wave as centre line.
* `Skein.isBandFamilyMod_stairBand`: it is a band modulo the lattice.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-- A map `f` of the plane into a normed space has injective differential at a point if a
continuous linear map `R` turns it into a triangular map `(s, t) ↦ (a s, c t + g s)` with
`a ≠ 0`, `c ≠ 0` and `g` differentiable. -/
theorem injective_fderiv_of_triangular {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) (R : V →L[ℝ] ℝ × ℝ) {g : ℝ → ℝ}
    {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hg : DifferentiableAt ℝ g x.1)
    (hR : ∀ p : ℝ × ℝ, R (f p) = (a * p.1, c * p.2 + g p.1)) :
    Function.Injective (fderiv ℝ f x) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (a * p.1, c * p.2 + g p.1))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ g x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) x := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact (hasFDerivAt_fst.const_mul a)
    · exact (hasFDerivAt_snd.const_mul c).add (hg.hasFDerivAt.comp x hasFDerivAt_fst)
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => R (f p)) (R.comp (fderiv ℝ f x)) x :=
    R.hasFDerivAt.comp x hf.hasFDerivAt
  have h4 : R.comp (fderiv ℝ f x) = (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (fderiv ℝ g x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
    refine h3.unique ?_
    have : (fun p : ℝ × ℝ => R (f p)) = fun p : ℝ × ℝ => (a * p.1, c * p.2 + g p.1) :=
      funext hR
    rw [this]
    exact h1
  intro v v' hv
  have h5 : (R.comp (fderiv ℝ f x)) (v - v') = 0 := by
    rw [ContinuousLinearMap.comp_apply, map_sub, hv, sub_self, map_zero]
  rw [h4] at h5
  have h6 : a * (v - v').1 = 0 := congrArg Prod.fst h5
  have h7 : c * (v - v').2 + fderiv ℝ g x.1 (v - v').1 = 0 := congrArg Prod.snd h5
  have h8 : (v - v').1 = 0 := by
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd h ha
    · exact h
  rw [h8, map_zero, add_zero] at h7
  have h9 : (v - v').2 = 0 := by
    rcases mul_eq_zero.1 h7 with h | h
    · exact absurd h hc
    · exact h
  exact sub_eq_zero.1 (Prod.ext h8 h9)

/-- The lattice `ℤ² × 0` of `ℝ³`: the points whose first two coordinates are integers and whose
third coordinate vanishes.  It is the deck group of the covering of a thickened torus by `ℝ³` in
the coordinates of a basis of the lattice of the torus. -/
def gridLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) where
  carrier := {γ | (∃ a : ℤ, γ 0 = a) ∧ (∃ b : ℤ, γ 1 = b) ∧ γ 2 = 0}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp⟩
  add_mem' := by
    rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, h2'⟩
    exact ⟨⟨a + a', by simp [ha, ha']⟩, ⟨b + b', by simp [hb, hb']⟩, by simp [h2, h2']⟩
  neg_mem' := by
    rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩
    exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩, by simp [h2]⟩

/-- Membership in the lattice `ℤ² × 0`. -/
theorem mem_gridLattice {γ : EuclideanSpace ℝ (Fin 3)} :
    γ ∈ gridLattice ↔ (∃ a : ℤ, γ 0 = a) ∧ (∃ b : ℤ, γ 1 = b) ∧ γ 2 = 0 :=
  Iff.rfl

/-- A nonzero vector of the lattice `ℤ² × 0` has a coordinate of absolute value at least `1`,
so a cube of side less than `1` embeds in the quotient. -/
theorem exists_lt_abs_of_mem_gridLattice {l : ℝ} (hl : 6 * l < 1) {γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ gridLattice) (h0 : γ ≠ 0) : ∃ k, 6 * l < |γ k| := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := hγ
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exfalso
      apply h0
      ext i
      fin_cases i
      · simp [ha, ha0]
      · simp [hb, hb0]
      · simp [h2]
    · refine ⟨1, ?_⟩
      rw [hb]
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb0
      linarith
  · refine ⟨0, ?_⟩
    rw [ha]
    have : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
    linarith

/-- A map into `ℝ³` with smooth coordinates is smooth. -/
theorem contDiff_vec3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g h : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p => (!₂[f p, g p, h p] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simpa

/-- The train of hills has period `1`. -/
theorem hillWave_add_one (l x : ℝ) : hillWave l (x + 1) = hillWave l x := by
  have := hillWave_add_int l x 1
  simpa using this

/-- The band along the first coordinate axis of `ℝ³`: the point `(s, t)` goes to
`(s, t w, m + t r + z l hillWave l s)`.  Its cross-sections are the segments of direction
`(w, r)` in the plane of the last two coordinates, centred at height `m`, and for `z > 0` the
band rises by `z l` times a hill of width `l` at every integer value of `s`.  For `w = 0` the band
is vertical over the axis, for `r = 0` it is flat. -/
def overBand (l w r m z : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2 * w, m + p.2 * r + z * (l * hillWave l p.1)]

/-- The band along the second coordinate axis of `ℝ³`: the point `(s, t)` goes to
`(t w, s, m + t r - z l hillWave l s)`; for `z > 0` it dips by `z l` times a hill of width `l`
at every integer value of `s`. -/
def underBand (l w r m z : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2 * w, p.1, m + p.2 * r - z * (l * hillWave l p.1)]

/-- The band along the first axis is smooth, jointly in its parameters `w`, `r`, `m`, `z` when
these depend smoothly on a further variable. -/
theorem contDiff_overBand_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : ℝ}
    (hl : 0 < l) (hl' : l < 1 / 2) {w r m z : X → ℝ} {q : X → ℝ × ℝ} (hw : ContDiff ℝ ∞ w)
    (hr : ContDiff ℝ ∞ r) (hm : ContDiff ℝ ∞ m) (hz : ContDiff ℝ ∞ z) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => overBand l (w x) (r x) (m x) (z x) (q x) := by
  have h1 : ContDiff ℝ ∞ fun x => (q x).1 := contDiff_fst.comp hq
  have h2 : ContDiff ℝ ∞ fun x => (q x).2 := contDiff_snd.comp hq
  exact contDiff_vec3 h1 (h2.mul hw) ((hm.add (h2.mul hr)).add
    (hz.mul (contDiff_const.mul ((contDiff_hillWave hl hl').comp h1))))

/-- The band along the second axis is smooth, jointly in its parameters. -/
theorem contDiff_underBand_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : ℝ}
    (hl : 0 < l) (hl' : l < 1 / 2) {w r m z : X → ℝ} {q : X → ℝ × ℝ} (hw : ContDiff ℝ ∞ w)
    (hr : ContDiff ℝ ∞ r) (hm : ContDiff ℝ ∞ m) (hz : ContDiff ℝ ∞ z) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => underBand l (w x) (r x) (m x) (z x) (q x) := by
  have h1 : ContDiff ℝ ∞ fun x => (q x).1 := contDiff_fst.comp hq
  have h2 : ContDiff ℝ ∞ fun x => (q x).2 := contDiff_snd.comp hq
  exact contDiff_vec3 (h2.mul hw) h1 ((hm.add (h2.mul hr)).sub
    (hz.mul (contDiff_const.mul ((contDiff_hillWave hl hl').comp h1))))

/-- The band along the first axis is smooth. -/
theorem contDiff_overBand {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) (w r m z : ℝ) :
    ContDiff ℝ ∞ (overBand l w r m z) :=
  contDiff_overBand_family hl hl' contDiff_const contDiff_const contDiff_const contDiff_const
    contDiff_id

/-- The band along the second axis is smooth. -/
theorem contDiff_underBand {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) (w r m z : ℝ) :
    ContDiff ℝ ∞ (underBand l w r m z) :=
  contDiff_underBand_family hl hl' contDiff_const contDiff_const contDiff_const contDiff_const
    contDiff_id

/-- The differential of the band along the first axis is injective when its cross-sections are
not reduced to points. -/
theorem injective_fderiv_overBand {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) {w r : ℝ}
    (hwr : w ≠ 0 ∨ r ≠ 0) (m z : ℝ) (x : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (overBand l w r m z) x) := by
  have hc : w * w + r * r ≠ 0 := by
    rcases hwr with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg r]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg w]
  refine injective_fderiv_of_triangular
    ((contDiff_overBand hl hl' w r m z).differentiable (by simp)).differentiableAt
    ((EuclideanSpace.proj (0 : Fin 3)).prod
      (w • EuclideanSpace.proj (1 : Fin 3) + r • EuclideanSpace.proj (2 : Fin 3)))
    (a := 1) (c := w * w + r * r) (g := fun s => r * m + r * (z * (l * hillWave l s)))
    one_ne_zero hc ?_ ?_
  · exact ((contDiff_const.add (contDiff_const.mul (contDiff_const.mul
      (contDiff_const.mul (contDiff_hillWave hl hl'))))).differentiable (by simp)).differentiableAt
  · intro p
    refine Prod.ext ?_ ?_
    · show p.1 = 1 * p.1
      ring
    · show w * (p.2 * w) + r * (m + p.2 * r + z * (l * hillWave l p.1)) = _
      ring

/-- The differential of the band along the second axis is injective when its cross-sections are
not reduced to points. -/
theorem injective_fderiv_underBand {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) {w r : ℝ}
    (hwr : w ≠ 0 ∨ r ≠ 0) (m z : ℝ) (x : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (underBand l w r m z) x) := by
  have hc : w * w + r * r ≠ 0 := by
    rcases hwr with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg r]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg w]
  refine injective_fderiv_of_triangular
    ((contDiff_underBand hl hl' w r m z).differentiable (by simp)).differentiableAt
    ((EuclideanSpace.proj (1 : Fin 3)).prod
      (w • EuclideanSpace.proj (0 : Fin 3) + r • EuclideanSpace.proj (2 : Fin 3)))
    (a := 1) (c := w * w + r * r) (g := fun s => r * m - r * (z * (l * hillWave l s)))
    one_ne_zero hc ?_ ?_
  · exact ((contDiff_const.sub (contDiff_const.mul (contDiff_const.mul
      (contDiff_const.mul (contDiff_hillWave hl hl'))))).differentiable (by simp)).differentiableAt
  · intro p
    refine Prod.ext ?_ ?_
    · show p.1 = 1 * p.1
      ring
    · show w * (p.2 * w) + r * (m + p.2 * r - z * (l * hillWave l p.1)) = _
      ring

/-- Two points of the band along the first axis which differ by a lattice vector have the same
transverse coordinate and lengthwise coordinates differing by an integer. -/
theorem eq_of_overBand_sub_mem {l w r m z : ℝ} (hw : |w| < 1 / 2) (hwr : w ≠ 0 ∨ r ≠ 0)
    {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : overBand l w r m z (s, t) - overBand l w r m z (s', t') ∈ gridLattice) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := h
  have ha' : s - s' = a := by simpa [overBand] using ha
  have hb' : t * w - t' * w = b := by simpa [overBand] using hb
  have h2' : m + t * r + z * (l * hillWave l s) - (m + t' * r + z * (l * hillWave l s')) = 0 := by
    simpa [overBand] using h2
  have hs : hillWave l s = hillWave l s' := by
    rw [show s = s' + a by linarith, hillWave_add_int]
  have hr : (t - t') * r = 0 := by
    rw [hs] at h2'
    linarith
  have hb0 : b = 0 := by
    have h1 : |(b : ℝ)| < 1 := by
      rw [← hb', ← sub_mul, abs_mul]
      have h3 : |t - t'| ≤ 2 := by
        rw [abs_le] at ht ht' ⊢
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      nlinarith [abs_nonneg w, abs_nonneg (t - t')]
    have h4 : |b| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h4
  have hw0 : (t - t') * w = 0 := by
    rw [hb0] at hb'
    push_cast at hb'
    linarith
  have htt : t - t' = 0 := by
    rcases hwr with h | h
    · exact (mul_eq_zero.1 hw0).resolve_right h
    · exact (mul_eq_zero.1 hr).resolve_right h
  exact ⟨sub_eq_zero.1 htt, -a, by push_cast; linarith⟩

/-- Two points of the band along the second axis which differ by a lattice vector have the same
transverse coordinate and lengthwise coordinates differing by an integer. -/
theorem eq_of_underBand_sub_mem {l w r m z : ℝ} (hw : |w| < 1 / 2) (hwr : w ≠ 0 ∨ r ≠ 0)
    {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : underBand l w r m z (s, t) - underBand l w r m z (s', t') ∈ gridLattice) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := h
  have ha' : t * w - t' * w = a := by simpa [underBand] using ha
  have hb' : s - s' = b := by simpa [underBand] using hb
  have h2' : m + t * r - z * (l * hillWave l s) - (m + t' * r - z * (l * hillWave l s')) = 0 := by
    simpa [underBand] using h2
  have hs : hillWave l s = hillWave l s' := by
    rw [show s = s' + b by linarith, hillWave_add_int]
  have hr : (t - t') * r = 0 := by
    rw [hs] at h2'
    linarith
  have ha0 : a = 0 := by
    have h1 : |(a : ℝ)| < 1 := by
      rw [← ha', ← sub_mul, abs_mul]
      have h3 : |t - t'| ≤ 2 := by
        rw [abs_le] at ht ht' ⊢
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      nlinarith [abs_nonneg w, abs_nonneg (t - t')]
    have h4 : |a| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h4
  have hw0 : (t - t') * w = 0 := by
    rw [ha0] at ha'
    push_cast at ha'
    linarith
  have htt : t - t' = 0 := by
    rcases hwr with h | h
    · exact (mul_eq_zero.1 hw0).resolve_right h
    · exact (mul_eq_zero.1 hr).resolve_right h
  exact ⟨sub_eq_zero.1 htt, -b, by push_cast; linarith⟩

/-- A point of the band along the first axis and a point of the band along the second axis never
differ by a lattice vector, when the first band lies above the second and, where their heights
meet, one of them carries hills wider than the other band. -/
theorem not_overBand_sub_underBand_mem {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2)
    {w₁ r₁ m₁ z₁ w₂ r₂ m₂ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hgap : m₂ + |r₂| ≤ m₁ - |r₁|)
    (hsep : m₂ + |r₂| < m₁ - |r₁| ∨ (0 < z₁ ∧ |w₂| < l) ∨ (0 < z₂ ∧ |w₁| < l))
    {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    overBand l w₁ r₁ m₁ z₁ (s, t) - underBand l w₂ r₂ m₂ z₂ (s', t') ∉ gridLattice := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩
  have ha' : s - t' * w₂ = a := by simpa [overBand, underBand] using ha
  have hb' : t * w₁ - s' = b := by simpa [overBand, underBand] using hb
  have h2' : m₁ + t * r₁ + z₁ * (l * hillWave l s) -
      (m₂ + t' * r₂ - z₂ * (l * hillWave l s')) = 0 := by
    simpa [overBand, underBand] using h2
  have h3 : -|r₁| ≤ t * r₁ := by
    have : |t * r₁| ≤ |r₁| := by
      rw [abs_mul]
      nlinarith [abs_nonneg r₁]
    linarith [neg_abs_le (t * r₁)]
  have h4 : t' * r₂ ≤ |r₂| := by
    have : |t' * r₂| ≤ |r₂| := by
      rw [abs_mul]
      nlinarith [abs_nonneg r₂]
    linarith [le_abs_self (t' * r₂)]
  have h5 : 0 ≤ z₁ * (l * hillWave l s) :=
    mul_nonneg hz₁ (mul_nonneg hl.le (hillWave_nonneg l s))
  have h6 : 0 ≤ z₂ * (l * hillWave l s') :=
    mul_nonneg hz₂ (mul_nonneg hl.le (hillWave_nonneg l s'))
  rcases hsep with h | ⟨hz, hw⟩ | ⟨hz, hw⟩
  · linarith
  · have h7 : 0 < hillWave l s := by
      refine hillWave_pos hl hl'.le a ?_
      rw [show s - a = t' * w₂ by linarith, abs_mul]
      nlinarith [abs_nonneg w₂]
    have h8 : 0 < z₁ * (l * hillWave l s) := mul_pos hz (mul_pos hl h7)
    linarith
  · have h7 : 0 < hillWave l s' := by
      refine hillWave_pos hl hl'.le (-b) ?_
      rw [show s' - ((-b : ℤ) : ℝ) = t * w₁ by push_cast; linarith, abs_mul]
      nlinarith [abs_nonneg w₁]
    have h8 : 0 < z₂ * (l * hillWave l s') := mul_pos hz (mul_pos hl h7)
    linarith

/-- A band along the first axis lying above a band along the second axis, as in
`Skein.not_overBand_sub_underBand_mem`, form a family of bands modulo the lattice `ℤ² × 0`. -/
theorem isBandFamilyMod_crossBands {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2)
    {w₁ r₁ m₁ z₁ w₂ r₂ m₂ z₂ : ℝ} (hw₁ : |w₁| < 1 / 2) (hw₂ : |w₂| < 1 / 2)
    (h₁ : w₁ ≠ 0 ∨ r₁ ≠ 0) (h₂ : w₂ ≠ 0 ∨ r₂ ≠ 0) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hgap : m₂ + |r₂| ≤ m₁ - |r₁|)
    (hsep : m₂ + |r₂| < m₁ - |r₁| ∨ (0 < z₁ ∧ |w₂| < l) ∨ (0 < z₂ ∧ |w₁| < l)) :
    IsBandFamilyMod gridLattice ![overBand l w₁ r₁ m₁ z₁, underBand l w₂ r₂ m₂ z₂] := by
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · fin_cases i
    · exact contDiff_overBand hl hl' _ _ _ _
    · exact contDiff_underBand hl hl' _ _ _ _
  · fin_cases i
    · refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ?_⟩ <;> simp [overBand, hillWave_add_one]
    · refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ?_⟩ <;> simp [underBand, hillWave_add_one]
  · fin_cases i
    · exact injective_fderiv_overBand hl hl' h₁ _ _ _
    · exact injective_fderiv_underBand hl hl' h₂ _ _ _
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, eq_of_overBand_sub_mem hw₁ h₁ ht ht' h⟩
    · exact absurd h (not_overBand_sub_underBand_mem hl hl' hz₁ hz₂ hgap hsep ht ht')
    · refine absurd ?_ (not_overBand_sub_underBand_mem hl hl' hz₁ hz₂ hgap hsep ht' ht
        (s := s') (s' := s))
      have := gridLattice.neg_mem h
      rwa [neg_sub] at this
    · exact ⟨rfl, eq_of_underBand_sub_mem hw₂ h₂ ht ht' h⟩

/-- The staircase band of slope `(ε, 1)` in `ℝ³`, for `ε = 1` or `ε = -1`: the point `(s, t)`
goes to the point `q` with `q 1 + ε q 0 = 2 s`, `q 1 - ε q 0 = κ triWave l (2 s) + t w` and
height `q 2 = m + t r`.  For `κ = 1`, `r = 0` it is the flat band whose centre line is the
staircase through the integer points obtained by rounding the corners of a broken line at scale
`l`; for `κ = 0`, `w = 0` it is the vertical band over the straight line `q 1 = ε q 0`. -/
def stairBand (ε l κ w r m : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ε * ((2 * p.1 - (κ * triWave l (2 * p.1) + p.2 * w)) / 2),
    (2 * p.1 + (κ * triWave l (2 * p.1) + p.2 * w)) / 2, m + p.2 * r]

/-- The staircase band is smooth, jointly in its parameters `κ`, `w`, `r`, `m` when these depend
smoothly on a further variable. -/
theorem contDiff_stairBand_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : ℝ}
    (hl : 0 < l) (hl' : l < 2 / 3) (ε : ℝ) {κ w r m : X → ℝ} {q : X → ℝ × ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hw : ContDiff ℝ ∞ w) (hr : ContDiff ℝ ∞ r) (hm : ContDiff ℝ ∞ m)
    (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => stairBand ε l (κ x) (w x) (r x) (m x) (q x) := by
  have h1 : ContDiff ℝ ∞ fun x => (q x).1 := contDiff_fst.comp hq
  have h2 : ContDiff ℝ ∞ fun x => (q x).2 := contDiff_snd.comp hq
  have h3 : ContDiff ℝ ∞ fun x => 2 * (q x).1 := contDiff_const.mul h1
  have h4 : ContDiff ℝ ∞ fun x => κ x * triWave l (2 * (q x).1) + (q x).2 * w x :=
    (hκ.mul ((contDiff_triWave hl hl').comp h3)).add (h2.mul hw)
  exact contDiff_vec3 (contDiff_const.mul ((h3.sub h4).div_const 2)) ((h3.add h4).div_const 2)
    (hm.add (h2.mul hr))

/-- The staircase band is smooth. -/
theorem contDiff_stairBand {l : ℝ} (hl : 0 < l) (hl' : l < 2 / 3) (ε κ w r m : ℝ) :
    ContDiff ℝ ∞ (stairBand ε l κ w r m) :=
  contDiff_stairBand_family hl hl' ε contDiff_const contDiff_const contDiff_const contDiff_const
    contDiff_id

/-- The differential of the staircase band is injective when its cross-sections are not reduced
to points. -/
theorem injective_fderiv_stairBand {ε l : ℝ} (hε : ε = 1 ∨ ε = -1) (hl : 0 < l) (hl' : l < 2 / 3)
    {w r : ℝ} (hwr : w ≠ 0 ∨ r ≠ 0) (κ m : ℝ) (x : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (stairBand ε l κ w r m) x) := by
  have hc : w * w + r * r ≠ 0 := by
    rcases hwr with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg r]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg w]
  have hεε : ε * ε = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  refine injective_fderiv_of_triangular
    ((contDiff_stairBand hl hl' ε κ w r m).differentiable (by simp)).differentiableAt
    (ContinuousLinearMap.prod
      (ε • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        EuclideanSpace.proj (1 : Fin 3))
      (w • ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        ε • EuclideanSpace.proj (0 : Fin 3)) + r • EuclideanSpace.proj (2 : Fin 3)))
    (a := 2) (c := w * w + r * r) (g := fun s => w * (κ * triWave l (2 * s)) + r * m)
    two_ne_zero hc ?_ ?_
  · exact (((contDiff_const.mul (contDiff_const.mul ((contDiff_triWave hl hl').comp
      (contDiff_const.mul contDiff_id)))).add contDiff_const).differentiable
        (by simp)).differentiableAt
  · intro p
    refine Prod.ext ?_ ?_
    · show ε * (ε * ((2 * p.1 - (κ * triWave l (2 * p.1) + p.2 * w)) / 2)) +
        (2 * p.1 + (κ * triWave l (2 * p.1) + p.2 * w)) / 2 = 2 * p.1
      rw [← mul_assoc, hεε]
      ring
    · show w * ((2 * p.1 + (κ * triWave l (2 * p.1) + p.2 * w)) / 2 -
        ε * (ε * ((2 * p.1 - (κ * triWave l (2 * p.1) + p.2 * w)) / 2))) +
          r * (m + p.2 * r) = _
      rw [← mul_assoc, hεε]
      ring

/-- The arithmetic behind the embeddedness of the staircase band: if two points of the band have
lengthwise coordinates with `2 (s - s')` an integer `n₁` and transverse offsets differing by an
integer `n₂` of the same parity, then the offsets agree and `s - s'` is an integer. -/
theorem stairBand_core {l κ w : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) (hκ : |κ| ≤ 1)
    (hw : |w| ≤ l / 2) {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {n₁ n₂ b : ℤ}
    (h1 : 2 * (s - s') = n₁)
    (h2 : κ * (triWave l (2 * s) - triWave l (2 * s')) + (t - t') * w = n₂)
    (hb : n₁ + n₂ = 2 * b) : (t - t') * w = 0 ∧ ∃ k : ℤ, s' = s + k := by
  have htt : |(t - t') * w| ≤ l := by
    rw [abs_mul]
    have h3 : |t - t'| ≤ 2 := by
      rw [abs_le] at ht ht' ⊢
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    nlinarith [abs_nonneg w, abs_nonneg (t - t')]
  rcases Int.even_or_odd' n₁ with ⟨k, hk | hk⟩
  · have hs : 2 * s = 2 * s' + 2 * (k : ℝ) := by
      rw [hk] at h1
      push_cast at h1
      linarith
    have hT : triWave l (2 * s) = triWave l (2 * s') := by
      rw [hs, triWave_add_two_mul_int]
    rw [hT, sub_self, mul_zero, zero_add] at h2
    have hn : n₂ = 0 := by
      have h4 : |(n₂ : ℝ)| < 1 := by
        rw [← h2]
        linarith
      have h5 : |n₂| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 h5
    refine ⟨?_, -k, ?_⟩
    · rw [h2, hn]
      simp
    · push_cast
      linarith
  · exfalso
    have hs : 2 * s = 2 * s' + 1 + 2 * (k : ℝ) := by
      rw [hk] at h1
      push_cast at h1
      linarith
    have hT : triWave l (2 * s) = 1 - triWave l (2 * s') := by
      rw [hs, triWave_add_two_mul_int, triWave_add_one hl hl']
    have hm := triWave_mem hl hl' (2 * s')
    rw [hT] at h2
    have h6 : |κ * (1 - triWave l (2 * s') - triWave l (2 * s'))| ≤ 1 - 2 * l := by
      rw [abs_mul]
      have h7 : |1 - triWave l (2 * s') - triWave l (2 * s')| ≤ 1 - 2 * l := by
        rw [abs_le]
        constructor <;> linarith [hm.1, hm.2]
      nlinarith [abs_nonneg κ, abs_nonneg (1 - triWave l (2 * s') - triWave l (2 * s'))]
    have hn : n₂ = 0 := by
      have h4 : |(n₂ : ℝ)| < 1 := by
        rw [← h2]
        have := abs_add_le (κ * (1 - triWave l (2 * s') - triWave l (2 * s'))) ((t - t') * w)
        linarith
      have h5 : |n₂| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 h5
    omega

/-- Two points of the staircase band which differ by a lattice vector have the same transverse
coordinate and lengthwise coordinates differing by an integer. -/
theorem eq_of_stairBand_sub_mem {ε l κ w r m : ℝ} (hε : ε = 1 ∨ ε = -1) (hl : 0 < l)
    (hl' : l ≤ 1 / 4) (hκ : |κ| ≤ 1) (hw : |w| ≤ l / 2) (hwr : w ≠ 0 ∨ r ≠ 0) {s t s' t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : stairBand ε l κ w r m (s, t) - stairBand ε l κ w r m (s', t') ∈ gridLattice) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := h
  have ha' : ε * ((2 * s - (κ * triWave l (2 * s) + t * w)) / 2) -
      ε * ((2 * s' - (κ * triWave l (2 * s') + t' * w)) / 2) = a := by
    simpa [stairBand] using ha
  have hb' : (2 * s + (κ * triWave l (2 * s) + t * w)) / 2 -
      (2 * s' + (κ * triWave l (2 * s') + t' * w)) / 2 = b := by
    simpa [stairBand] using hb
  have h2' : m + t * r - (m + t' * r) = 0 := by
    simpa [stairBand] using h2
  have hr : (t - t') * r = 0 := by linarith
  have key : (t - t') * w = 0 ∧ ∃ k : ℤ, s' = s + k := by
    rcases hε with h | h
    · rw [h] at ha'
      refine stairBand_core hl hl' hκ hw ht ht' (n₁ := b + a) (n₂ := b - a) (b := b) ?_ ?_ ?_
      · push_cast
        linarith
      · push_cast
        linarith
      · ring
    · rw [h] at ha'
      refine stairBand_core hl hl' hκ hw ht ht' (n₁ := b - a) (n₂ := b + a) (b := b) ?_ ?_ ?_
      · push_cast
        linarith
      · push_cast
        linarith
      · ring
  have htt : t - t' = 0 := by
    rcases hwr with h | h
    · exact (mul_eq_zero.1 key.1).resolve_right h
    · exact (mul_eq_zero.1 hr).resolve_right h
  exact ⟨sub_eq_zero.1 htt, key.2⟩

/-- Advancing by one period translates the staircase band by the lattice vector `(ε, 1, 0)`. -/
theorem stairBand_add_one (ε l κ w r m s t : ℝ) :
    stairBand ε l κ w r m (s + 1, t) - stairBand ε l κ w r m (s, t) = !₂[ε, 1, 0] := by
  have hT : triWave l (2 * (s + 1)) = triWave l (2 * s) := by
    rw [show 2 * (s + 1) = 2 * s + 2 by ring, triWave_add_two]
  unfold stairBand
  rw [hT]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp

/-- The staircase band is a band modulo the lattice `ℤ² × 0`, for all values of the parameters
occurring between the flat staircase and the vertical band over the diagonal. -/
theorem isBandFamilyMod_stairBand {ε l κ w r m : ℝ} (hε : ε = 1 ∨ ε = -1) (hl : 0 < l)
    (hl' : l ≤ 1 / 4) (hκ : |κ| ≤ 1) (hw : |w| ≤ l / 2) (hwr : w ≠ 0 ∨ r ≠ 0) :
    IsBandFamilyMod gridLattice ![stairBand ε l κ w r m] := by
  have hl2 : l < 2 / 3 := by linarith
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · fin_cases i
    exact contDiff_stairBand hl hl2 _ _ _ _ _
  · fin_cases i
    show stairBand ε l κ w r m (s + 1, t) - stairBand ε l κ w r m (s, t) ∈ gridLattice
    rw [stairBand_add_one]
    rcases hε with h | h
    · exact ⟨⟨1, by simp [h]⟩, ⟨1, by simp⟩, by simp⟩
    · exact ⟨⟨-1, by simp [h]⟩, ⟨1, by simp⟩, by simp⟩
  · fin_cases i
    exact injective_fderiv_stairBand hε hl hl2 hwr _ _ _
  · fin_cases i
    fin_cases j
    exact ⟨rfl, eq_of_stairBand_sub_mem hε hl hl' hκ hw hwr ht ht' h⟩

end Skein
