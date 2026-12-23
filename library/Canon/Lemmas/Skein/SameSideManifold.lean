/-
The same side of a band is up on both strands of a crossing of the band with itself.
-/
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.CrossingFlip
import Canon.Lemmas.Skein.TwistedStrip
import Canon.Lemmas.Skein.Mirror

/-!
# The same side is up at a crossing of a band with itself

Let a framed link of a manifold, swept out by a band family `b`, meet a coordinate cube
`φ '' standardBall` in the image of the standard crossing, both bands of the crossing being
lengthwise pieces of the same band of `b`.  If the two smoothings of the crossing are framed links
as well, then the same side of the band is up on both strands: otherwise one of the smoothings
would contain a Möbius band as a connected component, and a connected component of a framed link
is an annulus.

The `∞`-smoothing is treated through the reflection `(x, y, z) ↦ (-x, y, z)` of the standard
ball, which preserves the standard crossing and exchanges its two smoothings.

## Main results

* `Skein.overStrip_end_mem`, `Skein.underStrip_end_mem`: the short sides of the two bands of the
  standard crossing lie on the crossing and on both smoothings.
* `Skein.crossing_comp_crossingMirror`, `Skein.inter_image_comp_crossingMirror`: a crossing and
  its smoothings seen through the mirrored chart.
* `Skein.mul_eq_neg_one_of_crossing_of_eq`: for strands run through in the same direction whose
  `0`-smoothing is a framed link, the transverse signs are opposite.
* `Skein.mul_mul_mul_neg_of_crossing_of_eq`: at a crossing of a band with itself whose two
  smoothings are framed links, the same side of the band is up on both strands.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### The short sides of the strips lie on all three pictures -/

/-- The two ends of the upper band of the standard crossing in the standard ball lie on the
crossing and on both of its smoothings. -/
theorem overStrip_end_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) {x : ℝ} (hx : x = 3 ∨ x = -3) :
    overStrip (x, s) ∈ crossingTangle ∩ standardBall ∧
      overStrip (x, s) ∈ zeroSmoothing ∩ standardBall ∧
      overStrip (x, s) ∈ inftySmoothing ∩ standardBall := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have e : (3 : ℝ) * -1 = -3 := by norm_num
  rw [crossingTangle_inter_standardBall, zeroSmoothing_inter_standardBall,
    inftySmoothing_inter_standardBall]
  rcases hx with rfl | rfl
  · have hz := overStrip_mem_smoothingArc (α := 1) (β := -1) h1 h1' hs
    have hi := overStrip_mem_smoothingArc (α := 1) (β := 1) h1 h1 hs
    rw [mul_one] at hz hi
    exact ⟨Or.inl ⟨(3, s), ⟨⟨by norm_num, le_rfl⟩, hs⟩, rfl⟩, Or.inr hz, Or.inl hi⟩
  · have hz := overStrip_mem_smoothingArc (α := -1) (β := 1) h1' h1 hs
    have hi := overStrip_mem_smoothingArc (α := -1) (β := -1) h1' h1' hs
    rw [e] at hz hi
    exact ⟨Or.inl ⟨(-3, s), ⟨⟨le_rfl, by norm_num⟩, hs⟩, rfl⟩, Or.inl hz, Or.inr hi⟩

/-- The two ends of the lower band of the standard crossing in the standard ball lie on the
crossing and on both of its smoothings. -/
theorem underStrip_end_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) {x : ℝ} (hx : x = 3 ∨ x = -3) :
    underStrip (x, s) ∈ crossingTangle ∩ standardBall ∧
      underStrip (x, s) ∈ zeroSmoothing ∩ standardBall ∧
      underStrip (x, s) ∈ inftySmoothing ∩ standardBall := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have e : (3 : ℝ) * -1 = -3 := by norm_num
  rw [crossingTangle_inter_standardBall, zeroSmoothing_inter_standardBall,
    inftySmoothing_inter_standardBall]
  rcases hx with rfl | rfl
  · have hz := underStrip_mem_smoothingArc (α := -1) (β := 1) h1' h1 hs
    have hi := underStrip_mem_smoothingArc (α := 1) (β := 1) h1 h1 hs
    rw [mul_one] at hz hi
    exact ⟨Or.inr ⟨(3, s), ⟨⟨by norm_num, le_rfl⟩, hs⟩, rfl⟩, Or.inl hz, Or.inl hi⟩
  · have hz := underStrip_mem_smoothingArc (α := 1) (β := -1) h1 h1' hs
    have hi := underStrip_mem_smoothingArc (α := -1) (β := -1) h1' h1' hs
    rw [e] at hz hi
    exact ⟨Or.inr ⟨(-3, s), ⟨⟨le_rfl, by norm_num⟩, hs⟩, rfl⟩, Or.inr hz, Or.inr hi⟩

/-- A sign times a number of `[-1, 1]` lies in `[-1, 1]`. -/
theorem sign_mul_mem_Icc {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    σ * t ∈ Icc (-1 : ℝ) 1 := by
  rcases hσ with rfl | rfl
  · rwa [one_mul]
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-! ### The mirror image of a chart -/

section Mirror

variable {V : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → V} {φ : EuclideanSpace ℝ (Fin 3) → V}

/-- A chart which is injective on the standard ball stays so when composed with the reflection
`(x, y, z) ↦ (-x, y, z)`. -/
theorem injOn_comp_crossingMirror (hinj : InjOn φ standardBall) :
    InjOn (φ ∘ crossingMirror) standardBall := fun _ hp _ hq hpq =>
  crossingMirror.injective
    (hinj (crossingMirror_mem_standardBall hp) (crossingMirror_mem_standardBall hq) hpq)

/-- **The crossing seen through the mirrored chart.**  If the upper and the lower band of the
standard crossing are, through `φ`, lengthwise pieces of bands of `b`, they are so through the
chart composed with the reflection `(x, y, z) ↦ (-x, y, z)`: the upper band is run through in
the opposite direction, and the lower band with the opposite transverse sign. -/
theorem crossing_comp_crossingMirror {io iu : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) :
    (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + -c₁ * x, e₁ * s) = (φ ∘ crossingMirror) (overStrip (x, s))) ∧
    ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, -e₂ * s) = (φ ∘ crossingMirror) (underStrip (y, s)) := by
  constructor
  · intro x hx s hs
    show _ = φ (crossingMirror (overStrip (x, s)))
    rw [crossingMirror_overStrip, ← hover (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s hs]
    congr 2
    ring
  · intro y hy s hs
    show _ = φ (crossingMirror (underStrip (y, s)))
    rw [crossingMirror_underStrip,
      ← hunder y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    congr 2
    ring

/-- A set which is, inside the cube, the image of a picture under the chart is the image of the
reflected picture under the chart composed with the reflection `(x, y, z) ↦ (-x, y, z)`. -/
theorem inter_image_comp_crossingMirror {X : Set V} {T T' : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : crossingMirror '' T = T')
    (h : X ∩ φ '' standardBall = φ '' (T' ∩ standardBall)) :
    X ∩ (φ ∘ crossingMirror) '' standardBall = (φ ∘ crossingMirror) '' (T ∩ standardBall) := by
  rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror, hT]
  exact h

end Mirror

/-! ### The same side is up -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The same side is up, for strands run through in the same direction.**  Let `b` be a band
family of a manifold which meets the cube `φ '' standardBall` in the image of the standard
crossing, the upper band and the lower band of the crossing being lengthwise pieces of the same
band of `b`, run through in the same direction, with transverse signs `e₁` and `e₂`.  If some
band family sweeps out the set which agrees with `bandSet b` outside the cube and is the image of
the standard `0`-smoothing inside, then `e₁ * e₂ = -1`: otherwise this set would contain a Möbius
band as a connected component. -/
theorem mul_eq_neg_one_of_crossing_of_eq (hb : IsBandFamily I b)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hinj : InjOn φ standardBall)
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {n₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → M} (hb₀ : IsBandFamily I b₀)
    (h0 : bandSet b₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hout0 : bandSet b \ φ '' standardBall = bandSet b₀ \ φ '' standardBall) :
    e₁ * e₂ = -1 := by
  obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
    exists_bandFamily_crossing_of_eq hb hcc he₁ he₂ hover hunder
  have hσ : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1 := by
    have h : |e₁ * e₂| = 1 := by rw [abs_mul, he₁, he₂, one_mul]
    rcases abs_eq_abs.1 (h.trans abs_one.symm) with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨m, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_eq hb' hφ hinj hc₁' hc₂' hσ hover'
    hunder' (by rw [hset]; exact hP)
  have hU₀ := hS.eq_union (X := bandSet b₀) h0 (by rw [← hout0, ← hset]; exact hSout)
    (fun j t ht => by
      fin_cases j
      · exact (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).2.1
      · exact (overStrip_end_mem ht (Or.inl rfl)).2.1)
    (fun j t ht => by
      fin_cases j
      · exact (overStrip_end_mem ht (Or.inr rfl)).2.1
      · exact (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).2.1)
  rcases hσ with hσ | hσ
  · exfalso
    exact hS.not_twisted
      (fun t => by
        show underStrip (3, e₁ * e₂ * t) = underStrip (3, t)
        rw [hσ, one_mul])
      (fun t => rfl) (fun t => rfl)
      (fun t => by
        show underStrip (-3, e₁ * e₂ * t) = underStrip (-3, t)
        rw [hσ, one_mul])
      hb₀ hU₀
  · exact hσ

/-- **The same side is up.**  Let `b` be a band family of a manifold which meets the cube
`φ '' standardBall` in the image of the standard crossing, the upper band and the lower band of
the crossing being lengthwise pieces of the same band of `b`, run through with speeds `c₁`, `c₂`
and transverse signs `e₁`, `e₂`.  If band families sweep out the sets which agree with
`bandSet b` outside the cube and are the images of the standard `0`-smoothing, respectively
`∞`-smoothing, inside, then `c₁ e₁ c₂ e₂ < 0`: at the crossing the same side of the band is up on
both strands. -/
theorem mul_mul_mul_neg_of_crossing_of_eq (hb : IsBandFamily I b)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hinj : InjOn φ standardBall)
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1)
    (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → M} {b₁ : Fin n₁ → ℝ × ℝ → M}
    (hb₀ : IsBandFamily I b₀) (hb₁ : IsBandFamily I b₁)
    (h0 : bandSet b₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (h1 : bandSet b₁ ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hout0 : bandSet b \ φ '' standardBall = bandSet b₀ \ φ '' standardBall)
    (hout1 : bandSet b \ φ '' standardBall = bandSet b₁ \ φ '' standardBall) :
    c₁ * e₁ * (c₂ * e₂) < 0 := by
  by_cases hcc : 0 < c₁ * c₂
  · have h := mul_eq_neg_one_of_crossing_of_eq hb hφ hinj hcc he₁ he₂ hover hunder hP hb₀ h0
      hout0
    have e : c₁ * e₁ * (c₂ * e₂) = c₁ * c₂ * (e₁ * e₂) := by ring
    rw [e, h]
    linarith
  · have hcc' : 0 < -c₁ * c₂ := by
      have h1 := lt_of_le_of_ne (not_lt.1 hcc) (mul_ne_zero hc₁ hc₂)
      linarith
    obtain ⟨hψover, hψunder⟩ := crossing_comp_crossingMirror hover hunder
    have h := mul_eq_neg_one_of_crossing_of_eq hb (hφ.comp crossingMirror.contDiff.contMDiff)
      (injOn_comp_crossingMirror hinj) hcc' he₁ (by rwa [abs_neg]) hψover hψunder
      (inter_image_comp_crossingMirror image_crossingMirror_crossingTangle hP) hb₁
      (inter_image_comp_crossingMirror image_crossingMirror_zeroSmoothing h1)
      (by rw [image_comp_crossingMirror_standardBall]; exact hout1)
    have e : c₁ * e₁ * (c₂ * e₂) = -c₁ * c₂ * (e₁ * -e₂) := by ring
    rw [e, h]
    linarith

end Skein
