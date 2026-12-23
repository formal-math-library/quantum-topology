/-
Strip systems around a coordinate cube which a band link meets in two rectangles.
-/
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.CrossingFlip
import Canon.Lemmas.Skein.TwistedStrip

/-!
# The strip system of two rectangles

Let a framed link of a manifold, swept out by a band family `b`, meet a coordinate cube
`φ '' standardBall` in the images of two rectangles `τ₁`, `τ₂ : [-3, 3] × [-1, 1] → ℝ³` of the
standard ball, which are pieces of bands of `b` run through lengthwise.  This file normalises
the band family and describes the part of the link outside the cube as a strip system
(`Skein.IsStripSystem`), for any two such rectangles: the two bands of the standard crossing of
flat bands, or the two ribbons of the standard crossing of vertical ribbons laid flat at their
ends.

## Main results

* `Skein.exists_bandFamily_rectangles_of_ne`, `Skein.exists_bandFamily_rectangles_of_eq`:
  normalising the directions and the transverse signs of the bands through the two rectangles.
* `Skein.exists_isStripSystem_of_ne_of_rectangles`,
  `Skein.exists_isStripSystem_of_eq_of_rectangles`: the strip system, when the rectangles lie on
  two different bands and on the same band.
* `Skein.IsStripSystem.flip`: the second strip of a strip system may be run through backwards.
* `Skein.IsStripSystem.not_twisted_of_rectangle`: a strip system whose second strip is closed up
  with a half twist by a rectangle of the cube carries no framed link.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-! ### Normalising the bands through two rectangles -/

/-- **Normalising two rectangles on two different bands.**  If the rectangle `τ₁` is, through
`φ`, a piece of the band `b io` of a band family and the rectangle `τ₂` a piece of another band
`b iu`, run through lengthwise with any speeds `c₁`, `c₂ ≠ 0` and transverse signs `e₁`, `e₂`,
then after running these two bands backwards and turning them over as needed one gets a band
family sweeping out the same set in which both pieces are run through forwards, the first with
its transverse coordinate and the second with its transverse coordinate multiplied by a given
sign `σ`. -/
theorem exists_bandFamily_rectangles_of_ne (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {τ₁ τ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {io iu : Fin n} (hne : io ≠ iu)
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = φ (τ₁ (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = φ (τ₂ (y, s))) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (t₁' c₁' t₂' c₂' : ℝ),
      IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      0 < c₁' ∧ 0 < c₂' ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' io (t₁' + c₁' * x, s) = φ (τ₁ (x, s))) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' iu (t₂' + c₂' * y, σ * s) = φ (τ₂ (y, s)) := by
  have he₁' : e₁ = 1 ∨ e₁ = -1 := (abs_eq zero_le_one).1 he₁
  have he₂' : e₂ = 1 ∨ e₂ = -1 := (abs_eq zero_le_one).1 he₂
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set ε : Fin n → ℝ := fun i => if i = io then speedSign c₁ else if i = iu then speedSign c₂ else 1
    with hεdef
  set δ : Fin n → ℝ := fun i => if i = io then e₁ else if i = iu then σ * e₂ else 1 with hδdef
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    simp only [hεdef]
    split_ifs
    · exact speedSign_eq_or c₁
    · exact speedSign_eq_or c₂
    · exact Or.inl rfl
  have hδ : ∀ i, δ i = 1 ∨ δ i = -1 := fun i => by
    simp only [hδdef]
    split_ifs
    · exact he₁'
    · rcases hσ with h | h <;> rcases he₂' with h' | h' <;> rw [h, h'] <;> norm_num
    · exact Or.inl rfl
  have hεo : ε io = speedSign c₁ := by simp [hεdef]
  have hδo : δ io = e₁ := by simp [hδdef]
  have hεu : ε iu = speedSign c₂ := by simp [hεdef, hne.symm]
  have hδu : δ iu = σ * e₂ := by simp [hδdef, hne.symm]
  refine ⟨fun i p => b i (ε i * p.1, δ i * p.2), speedSign c₁ * t₁, |c₁|, speedSign c₂ * t₂, |c₂|,
    hb.mulSigns hε hδ, bandSet_mulSigns b hε hδ, abs_pos.2 hc₁, abs_pos.2 hc₂,
    fun x hx s hs => ?_, fun y hy s hs => ?_⟩
  · beta_reduce
    rw [hεo, hδo, ← hover x hx s hs]
    congr 2
    rw [mul_add, ← mul_assoc, ← mul_assoc, speedSign_mul_self, one_mul, speedSign_mul_abs]
  · beta_reduce
    rw [hεu, hδu, ← hunder y hy s hs]
    congr 2
    · rw [mul_add, ← mul_assoc, ← mul_assoc, speedSign_mul_self, one_mul, speedSign_mul_abs]
    · linear_combination (e₂ * s) * hσσ

/-- **Normalising two rectangles on the same band.**  If the rectangles `τ₁` and `τ₂` are,
through `φ`, pieces of the same band `b i` of a band family, run through lengthwise in the same
direction (the speeds `c₁`, `c₂` have the same sign) with transverse signs `e₁`, `e₂`, then
after running this band backwards and turning it over as needed one gets a band family sweeping
out the same set in which both pieces are run through forwards, the first with its transverse
coordinate and the second with its transverse coordinate multiplied by the sign `e₁ * e₂`. -/
theorem exists_bandFamily_rectangles_of_eq (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {τ₁ τ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (τ₁ (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (τ₂ (y, s))) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (t₁' c₁' t₂' c₂' : ℝ),
      IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      0 < c₁' ∧ 0 < c₂' ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i (t₁' + c₁' * x, s) = φ (τ₁ (x, s))) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i (t₂' + c₂' * y, e₁ * e₂ * s) = φ (τ₂ (y, s)) := by
  have he₁' : e₁ = 1 ∨ e₁ = -1 := (abs_eq zero_le_one).1 he₁
  have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hcc.ne'
  have hc₂ : c₂ ≠ 0 := right_ne_zero_of_mul hcc.ne'
  have hsign : speedSign c₁ = speedSign c₂ := speedSign_eq_of_mul_pos hcc
  have hee : e₁ * e₁ = 1 := by rcases he₁' with h | h <;> rw [h] <;> norm_num
  have hε : ∀ j : Fin n, (fun _ => speedSign c₁) j = 1 ∨ (fun _ => speedSign c₁) j = -1 :=
    fun _ => speedSign_eq_or c₁
  have hδ : ∀ j : Fin n, (fun _ => e₁) j = 1 ∨ (fun _ => e₁) j = -1 := fun _ => he₁'
  refine ⟨fun j p => b j (speedSign c₁ * p.1, e₁ * p.2), speedSign c₁ * t₁, |c₁|,
    speedSign c₂ * t₂, |c₂|, hb.mulSigns hε hδ, bandSet_mulSigns b hε hδ, abs_pos.2 hc₁,
    abs_pos.2 hc₂, fun x hx s hs => ?_, fun y hy s hs => ?_⟩
  · beta_reduce
    rw [← hover x hx s hs]
    congr 2
    rw [mul_add, ← mul_assoc, ← mul_assoc, speedSign_mul_self, one_mul, speedSign_mul_abs]
  · beta_reduce
    rw [← hunder y hy s hs]
    congr 2
    · rw [hsign, mul_add, ← mul_assoc, ← mul_assoc, speedSign_mul_self, one_mul,
        speedSign_mul_abs]
    · rw [← mul_assoc, ← mul_assoc, hee, one_mul]

/-! ### The strip systems -/

/-- **The strip system of two rectangles on two different bands.**  Let `b` be a band family of
a manifold and `φ` a smooth map, injective on the standard ball, such that the link `bandSet b`
meets the cube `φ '' standardBall` in the images of two rectangles `τ₁`, `τ₂` of the standard
ball, the first being a piece of the band `b io` run through forwards (`b io (t₁ + c₁ * x, s)`
is `φ (τ₁ (x, s))` with `c₁ > 0`) and the second a piece of another band `b iu`
(`b iu (t₂ + c₂ * y, σ * s)` is `φ (τ₂ (y, s))` with `c₂ > 0` and a sign `σ`).  Then the part of
the link outside the cube is a strip system: the bands other than `b io` and `b iu`, the rest of
the band `b io`, a strip from the end `x = 3` of the first rectangle to its end `x = -3`, and
the rest of the band `b iu`, a strip from the end `y = 3` of the second rectangle to its end
`y = -3`. -/
theorem exists_isStripSystem_of_ne_of_rectangles (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hinj : InjOn φ standardBall) {τ₁ τ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hτ₁ : Injective τ₁) (hτ₂ : Injective τ₂)
    (hτ₁C : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, τ₁ q ∈ standardBall)
    (hτ₂C : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, τ₂ q ∈ standardBall)
    {io iu : Fin n} {t₁ c₁ t₂ c₂ σ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hσ : σ = 1 ∨ σ = -1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, s) = φ (τ₁ (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, σ * s) = φ (τ₂ (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (τ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      τ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hne : io ≠ iu) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M),
      IsStripSystem I φ bZ S ![fun t => τ₁ (3, t), fun t => τ₂ (3, σ * t)]
        ![fun t => τ₁ (-3, t), fun t => τ₂ (-3, σ * t)] ∧
      bandSet b \ φ '' standardBall =
        (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall := by
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, 1 * s) = φ (τ₁ (x, s)) := fun x hx s hs => by
    rw [one_mul]
    exact hover x hx s hs
  have h6₁ : 6 * c₁ < 1 := hb.six_mul_lt_one hinj hτ₁ hτ₁C hc₁ hover'
  have h6₂ : 6 * c₂ < 1 := hb.six_mul_lt_one hinj hτ₂ hτ₂C hc₂ hunder
  have hI₁ := image_image_eq_strip hc₁ (Or.inl rfl) hover'
  have hI₂ := image_image_eq_strip hc₂ hσ hunder
  have hP' : bandSet b ∩ φ '' standardBall =
      strip b io (t₁ - 3 * c₁) (t₁ + 3 * c₁) ∪ strip b iu (t₂ - 3 * c₂) (t₂ + 3 * c₂) := by
    rw [hP, image_union, hI₁, hI₂]
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion _ j
  have hσt : ∀ t ∈ Icc (-1 : ℝ) 1, σ * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    rcases hσ with rfl | rfl
    · rw [one_mul]
      exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hσσ : ∀ t : ℝ, σ * (σ * t) = t := by
    intro t
    rcases hσ with rfl | rfl <;> ring
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  -- the part of a band inside the cube and the rest
  have hcov : ∀ (j : Fin n) (t₀ c₀ : ℝ), 0 < c₀ → 6 * c₀ < 1 →
      strip b j (t₀ - 3 * c₀) (t₀ + 3 * c₀) ⊆ φ '' standardBall →
      band b j \ φ '' standardBall ⊆ strip b j (t₀ + 3 * c₀) (t₀ + 3 * c₀ + (1 - 6 * c₀)) := by
    rintro j t₀ c₀ h0 h1 hin x ⟨hx, hxB⟩
    rw [hb.band_eq_strip j (t₀ - 3 * c₀), ← strip_union_strip b j (v := t₀ + 3 * c₀)
      (by linarith) (by linarith)] at hx
    rcases hx with hx | hx
    · exact absurd (hin hx) hxB
    · rw [show t₀ + 3 * c₀ + (1 - 6 * c₀) = t₀ - 3 * c₀ + 1 by ring]
      exact hx
  have hin₁ : strip b io (t₁ - 3 * c₁) (t₁ + 3 * c₁) ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inl hx : x ∈ strip b io (t₁ - 3 * c₁) (t₁ + 3 * c₁) ∪
      strip b iu (t₂ - 3 * c₂) (t₂ + 3 * c₂)) : x ∈ bandSet b ∩ φ '' standardBall).2
  have hin₂ : strip b iu (t₂ - 3 * c₂) (t₂ + 3 * c₂) ⊆ φ '' standardBall := fun x hx =>
    (hP'.symm ▸ (Or.inr hx : x ∈ strip b io (t₁ - 3 * c₁) (t₁ + 3 * c₁) ∪
      strip b iu (t₂ - 3 * c₂) (t₂ + 3 * c₂)) : x ∈ bandSet b ∩ φ '' standardBall).2
  have hband : ∀ (j : Fin n) (s t : ℝ), t ∈ Icc (-1 : ℝ) 1 → b j (s, t) ∈ band b j :=
    fun j s t ht => ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
  refine hb.exists_isStripSystem_of_outside hφ hinj ![io, iu] ![t₁ + 3 * c₁, t₂ + 3 * c₂]
    ![1 - 6 * c₁, 1 - 6 * c₂] _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) ?_ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) ?_
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show 0 < 1 - 6 * c₁
    linarith
  · show 0 < 1 - 6 * c₂
    linarith
  · show 1 - 6 * c₁ < 1
    linarith
  · show 1 - 6 * c₂ < 1
    linarith
  · intro j hj0 hj1
    exact disjoint_band_ball hb hP' hj0 hj1
  · exact (hcov io t₁ c₁ hc₁ h6₁ hin₁).trans subset_union_left
  · exact (hcov iu t₂ c₂ hc₂ h6₂ hin₂).trans subset_union_right
  · exact hb.disjoint_strip_of_ne hne _ _ _ _
  · intro u hu t ht hx
    have hxP : b io (t₁ + 3 * c₁ + (1 - 6 * c₁) * u, t) ∈ bandSet b ∩ φ '' standardBall :=
      ⟨hsub io (hband io _ t ht), hx⟩
    rw [hP'] at hxP
    rcases hxP with h | h
    · exact hb.eq_zero_or_eq_one_of_mem_strip io (m := 0) (by linarith) (by simp)
        (by simp; linarith) hu ht h
    · exact absurd (strip_subset_band _ _ _ _ h)
        (Set.disjoint_left.mp (hb.pairwise_disjoint_band hne) (hband io _ t ht))
  · intro u hu t ht hx
    have hxP : b iu (t₂ + 3 * c₂ + (1 - 6 * c₂) * u, t) ∈ bandSet b ∩ φ '' standardBall :=
      ⟨hsub iu (hband iu _ t ht), hx⟩
    rw [hP'] at hxP
    rcases hxP with h | h
    · exact absurd (strip_subset_band _ _ _ _ h)
        (Set.disjoint_left.mp (hb.pairwise_disjoint_band hne.symm) (hband iu _ t ht))
    · exact hb.eq_zero_or_eq_one_of_mem_strip iu (m := 0) (by linarith) (by simp)
        (by simp; linarith) hu ht h
  · intro t ht
    show b io (t₁ + 3 * c₁, t) = φ (τ₁ (3, t))
    rw [← hover 3 h3 t ht, mul_comm c₁ 3]
  · intro t ht
    show b iu (t₂ + 3 * c₂, t) = φ (τ₂ (3, σ * t))
    rw [← hunder 3 h3 (σ * t) (hσt t ht), hσσ, mul_comm c₂ 3]
  · intro t ht
    show b io (t₁ + 3 * c₁ + (1 - 6 * c₁), t) = φ (τ₁ (-3, t))
    rw [← hover (-3) hm3 t ht, ← hb.2.1 io (t₁ + c₁ * -3) t]
    congr 2
    ring
  · intro t ht
    show b iu (t₂ + 3 * c₂ + (1 - 6 * c₂), t) = φ (τ₂ (-3, σ * t))
    rw [← hunder (-3) hm3 (σ * t) (hσt t ht), hσσ, ← hb.2.1 iu (t₂ + c₂ * -3) t]
    congr 2
    ring

/-- **The strip system of two rectangles on the same band.**  Let `b` be a band family of a
manifold and `φ` a smooth map, injective on the standard ball, such that the link `bandSet b`
meets the cube `φ '' standardBall` in the images of two disjoint rectangles `τ₁`, `τ₂` of the
standard ball, both being pieces of the same band `b i` run through forwards
(`b i (t₁ + c₁ * x, s)` is `φ (τ₁ (x, s))` with `c₁ > 0`, and `b i (t₂ + c₂ * y, σ * s)` is
`φ (τ₂ (y, s))` with `c₂ > 0` and a sign `σ`).  Then the part of the link outside the cube is a
strip system: the other bands, and the two pieces of the band `b i` outside the cube, of which
the first is a strip from the end `y = 3` of the second rectangle to the end `x = -3` of the
first, and the second a strip from the end `x = 3` of the first rectangle to the end `y = -3` of
the second. -/
theorem exists_isStripSystem_of_eq_of_rectangles (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hinj : InjOn φ standardBall) {τ₁ τ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hτ₁C : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, τ₁ q ∈ standardBall)
    (hτ₂C : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, τ₂ q ∈ standardBall)
    (hτne : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      τ₁ q ≠ τ₂ q')
    {i : Fin n} {t₁ c₁ t₂ c₂ σ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hσ : σ = 1 ∨ σ = -1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, s) = φ (τ₁ (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, σ * s) = φ (τ₂ (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (τ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      τ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M),
      IsStripSystem I φ bZ S ![fun t => τ₂ (3, σ * t), fun t => τ₁ (3, t)]
        ![fun t => τ₁ (-3, t), fun t => τ₂ (-3, σ * t)] ∧
      bandSet b \ φ '' standardBall =
        (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall := by
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, 1 * s) = φ (τ₁ (x, s)) := fun x hx s hs => by
    rw [one_mul]
    exact hover x hx s hs
  have hI₁ := image_image_eq_strip hc₁ (Or.inl rfl) hover'
  have hI₂ := image_image_eq_strip hc₂ hσ hunder
  -- the two pieces inside the cube are disjoint
  have hd : Disjoint (strip b i (t₁ - 3 * c₁) (t₁ + 3 * c₁))
      (strip b i (t₂ - 3 * c₂) (t₂ + 3 * c₂)) := by
    rw [← hI₁, ← hI₂, Set.disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, h⟩
    exact hτne q hq q' hq' (hinj (hτ₁C q hq) (hτ₂C q' hq') h.symm)
  obtain ⟨k, hk1, hk2⟩ := hb.exists_int_shift_of_disjoint i (by linarith) (by linarith) hd
  have hP' : bandSet b ∩ φ '' standardBall = strip b i (t₁ - 3 * c₁) (t₁ + 3 * c₁) ∪
      strip b i (t₂ - 3 * c₂ + k) (t₂ + 3 * c₂ + k) := by
    rw [hP, image_union, hI₁, hI₂, hb.strip_add_int]
  have hσt : ∀ t ∈ Icc (-1 : ℝ) 1, σ * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    rcases hσ with rfl | rfl
    · rw [one_mul]
      exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hσσ : ∀ t : ℝ, σ * (σ * t) = t := by
    intro t
    rcases hσ with rfl | rfl <;> ring
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  refine hb.exists_isStripSystem_of_gaps hφ hinj (by linarith) hk1 (by linarith) hk2 hP' _ _
    ?_ ?_ ?_ ?_
  · intro t ht
    show b i (t₂ + 3 * c₂ + k, t) = φ (τ₂ (3, σ * t))
    rw [← hunder 3 h3 (σ * t) (hσt t ht), hσσ, ← hb.apply_add_int i (t₂ + c₂ * 3) t k]
    congr 2
    ring
  · intro t ht
    show b i (t₁ + 3 * c₁, t) = φ (τ₁ (3, t))
    rw [← hover 3 h3 t ht, mul_comm c₁ 3]
  · intro t ht
    show b i (t₁ - 3 * c₁ + 1, t) = φ (τ₁ (-3, t))
    rw [← hover (-3) hm3 t ht, ← hb.2.1 i (t₁ + c₁ * -3) t]
    congr 2
    ring
  · intro t ht
    show b i (t₂ - 3 * c₂ + k, t) = φ (τ₂ (-3, σ * t))
    rw [← hunder (-3) hm3 (σ * t) (hσt t ht), hσσ, ← hb.apply_add_int i (t₂ + c₂ * -3) t k]
    congr 2
    ring

/-! ### Running the second strip backwards -/

namespace IsStripSystem

variable {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {bZ : Fin m → ℝ × ℝ → M} {S : Fin 2 → ℝ × ℝ → M} {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Running the second strip backwards.**  In a strip system the second strip may be run
through backwards, with the same transverse direction: `(u, t) ↦ S 1 (1 - u, t)`.  Its two short
sides are exchanged. -/
theorem flip (h : IsStripSystem I φ bZ S a c) :
    IsStripSystem I φ bZ ![S 0, fun p => S 1 (1 - p.1, p.2)] ![a 0, c 1] ![c 0, a 1] := by
  have hmem : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      ((1 - p.1, p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hall : ∀ {P : Fin 2 → Prop}, P 0 → P 1 → ∀ i, P i := fun h0 h1 i => by
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨h.contMDiff, h.injOn, h.isBandFamily, h.disjoint_ball, hall (h.continuousOn 0) ?_,
    hall (h.injOn_strip 0) ?_, ?_, hall (h.disjoint_bandSet 0) ?_, hall (h.eq_of_mem_ball 0) ?_,
    hall (h.contMDiff_pos 0) ?_, hall (h.contMDiff_neg 0) ?_, hall (h.start 0) ?_,
    hall (h.stop 0) ?_⟩
  · show ContinuousOn (fun p : ℝ × ℝ => S 1 (1 - p.1, p.2)) _
    exact (h.continuousOn 1).comp (by fun_prop) hmem
  · show InjOn (fun p : ℝ × ℝ => S 1 (1 - p.1, p.2)) _
    intro p hp q hq hpq
    have h1 := h.injOn_strip 1 (hmem p hp) (hmem q hq) hpq
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (by linarith [h1.1]) h1.2
  · show Disjoint (S 0 '' _) ((fun p : ℝ × ℝ => S 1 (1 - p.1, p.2)) '' _)
    rw [twistedStrip_image_flip]
    exact h.disjoint_strip
  · show Disjoint ((fun p : ℝ × ℝ => S 1 (1 - p.1, p.2)) '' _) _
    rw [twistedStrip_image_flip]
    exact h.disjoint_bandSet 1
  · intro u hu t ht hx
    have h1 := h.eq_of_mem_ball 1 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ t ht hx
    rcases h1 with h1 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · show ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => S 1 (1 - v, 1)
    exact (h.contMDiff_pos 1).comp (contDiff_const.sub contDiff_id).contMDiff
  · show ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => S 1 (1 - v, -1)
    exact (h.contMDiff_neg 1).comp (contDiff_const.sub contDiff_id).contMDiff
  · intro t ht
    show S 1 (1 - 0, t) = φ (c 1 t)
    rw [sub_zero]
    exact h.stop 1 t ht
  · intro t ht
    show S 1 (1 - 1, t) = φ (a 1 t)
    rw [sub_self]
    exact h.start 1 t ht

/-- **A strip closed up with a half twist is not part of a framed link.**  Consider a strip
system around the cube, and inside the standard ball a compact set `T₀` containing the two short
sides of the first strip and an embedded rectangle `K`, disjoint from `T₀`, which runs from the
end of the second strip to its start, where the transverse coordinates of the strip and of the
rectangle are opposite.  Then the union of the bands, the strips and the images of `T₀` and of
the rectangle is not swept out by any band family: the second strip and the rectangle form a
Möbius band, which is a connected component of this union, whereas the components of a set swept
out by a band family are annuli. -/
theorem not_twisted_of_rectangle [T2Space M] (h : IsStripSystem I φ bZ S a c)
    {T₀ : Set (EuclideanSpace ℝ (Fin 3))} (hT₀ : IsCompact T₀) (hT₀B : T₀ ⊆ standardBall)
    {K : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hKc : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hKi : InjOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hKB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, K p ∈ standardBall)
    (hd : Disjoint T₀ (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t ∈ T₀) (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t ∈ T₀)
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, K (0, t) = c 1 t)
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, K (1, t) = a 1 (-t))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (T₀ ∪ K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :
    False := by
  have hφc : Continuous φ := h.contMDiff.continuous
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hRc : IsConnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isConnected_Icc (by norm_num)).prod (isConnected_Icc (by norm_num))
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hKsub : K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ standardBall := by
    rintro _ ⟨p, hp, rfl⟩
    exact hKB p hp
  -- inside the cube, each strip lies on its part of the picture
  have hs1 : ∀ x ∈ S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), x ∈ φ '' standardBall →
      x ∈ φ '' (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ hx
    rcases h.eq_of_mem_ball 1 u hu t ht hx with rfl | rfl
    · rw [h.start 1 t ht]
      refine mem_image_of_mem _ ⟨(1, -t), ⟨h1I, hneg t ht⟩, ?_⟩
      rw [ha1 (-t) (hneg t ht), neg_neg]
    · rw [h.stop 1 t ht]
      exact mem_image_of_mem _ ⟨(0, t), ⟨h0I, ht⟩, hc1 t ht⟩
  have hs0 : ∀ x ∈ S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), x ∈ φ '' standardBall →
      x ∈ φ '' T₀ := by
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ hx
    rcases h.eq_of_mem_ball 0 u hu t ht hx with rfl | rfl
    · rw [h.start 0 t ht]
      exact mem_image_of_mem _ (ha0 t ht)
    · rw [h.stop 0 t ht]
      exact mem_image_of_mem _ (hc0 t ht)
  have hdB : Disjoint (φ '' (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) (φ '' T₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have e := h.injOn (hT₀B hq) (hKsub hp) hpq
    exact Set.disjoint_left.mp hd hq (e ▸ hp)
  have hsubK : φ '' (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ⊆ φ '' standardBall :=
    image_mono hKsub
  have hsubT : φ '' T₀ ⊆ φ '' standardBall := image_mono hT₀B
  have hKcpt : IsCompact (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    hR.image_of_continuousOn hKc
  -- the Möbius band `N` and the rest `N'` of the picture
  obtain ⟨N, hN⟩ : ∃ N, N = S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      φ '' (K '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = bandSet bZ ∪ S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      φ '' T₀ := ⟨_, rfl⟩
  have hUN : bandSet b' = N ∪ N' := by
    rw [hU, image_union, hN, hN']
    ext x
    simp only [mem_union]
    tauto
  have hNcl : IsClosed N := by
    rw [hN]
    exact (hR.image_of_continuousOn (h.continuousOn 1)).isClosed.union
      (hKcpt.image hφc).isClosed
  have hN'cl : IsClosed N' := by
    rw [hN', bandSet_eq_iUnion]
    exact ((isClosed_iUnion_of_finite fun i => (h.isBandFamily.isCompact_band i).isClosed).union
      (hR.image_of_continuousOn (h.continuousOn 0)).isClosed).union (hT₀.image hφc).isClosed
  have hdisj : Disjoint N N' := by
    rw [hN, hN', Set.disjoint_left]
    rintro x (hx | hx) ((hy | hy) | hy)
    · exact Set.disjoint_left.mp (h.disjoint_bandSet 1) hx hy
    · exact Set.disjoint_left.mp h.disjoint_strip hy hx
    · exact Set.disjoint_left.mp hdB (hs1 x hx (hsubT hy)) hy
    · exact Set.disjoint_left.mp h.disjoint_ball hy (hsubK hx)
    · exact Set.disjoint_left.mp hdB hx (hs0 x hy (hsubK hx))
    · exact Set.disjoint_left.mp hdB hx hy
  have hNconn : IsConnected N := by
    rw [hN]
    have h11 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨h1I, ⟨by norm_num, by norm_num⟩⟩
    have hmem : S 1 (1, 0) ∈ S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := mem_image_of_mem _ h11
    refine IsConnected.union ⟨S 1 (1, 0), hmem, hs1 _ hmem ?_⟩
      (hRc.image _ (h.continuousOn 1)) ((hRc.image _ hKc).image _ hφc.continuousOn)
    rw [h.stop 1 0 h11.2, ← hc1 0 h11.2]
    exact mem_image_of_mem _ (hKB _ ⟨h0I, h11.2⟩)
  -- the Möbius band is one band of the family
  obtain ⟨j, hj⟩ := FinitePieces.exists_subset (fun i => (hb'.isCompact_band i).isClosed)
    hb'.pairwise_disjoint_band hNconn
    (by rw [← bandSet_eq_iUnion, hUN]; exact subset_union_left)
  have hjN : band b' j ⊆ N := by
    have hsub : band b' j ⊆ N ∪ N' := by
      rw [← hUN, bandSet_eq_iUnion]
      exact subset_iUnion _ j
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (hb'.isConnected_band j).isPreconnected N N' hNcl hN'cl hsub
      (by rw [hdisj.inter_eq, inter_empty]) with h' | h'
    · exact h'
    · obtain ⟨x, hx⟩ := hNconn.nonempty
      exact absurd (h' (hj hx)) (Set.disjoint_left.mp hdisj hx)
  have hNeq : N = range (hb'.annulus j) := by
    rw [hb'.range_annulus]
    exact subset_antisymm hj hjN
  -- and a Möbius band is not an annulus
  refine Necklace.not_twisted (hb'.annulus j) (hb'.annulus_injective j) (S 1)
    (fun p => φ (K p)) (h.continuousOn 1) (hφc.comp_continuousOn hKc) (h.injOn_strip 1)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp q hq hpq
    exact hKi hp hq (h.injOn (hKB p hp) (hKB q hq) hpq)
  · intro t ht
    show S 1 (1, t) = φ (K (0, t))
    rw [h.stop 1 t ht, hc1 t ht]
  · intro t ht
    show φ (K (1, t)) = S 1 (0, -t)
    rw [ha1 t ht, h.start 1 (-t) (hneg t ht)]
  · intro u hu t ht u' hu' t' ht' heq
    apply h.eq_of_mem_ball 1 u hu t ht
    rw [heq]
    exact mem_image_of_mem _ (hKB _ ⟨hu', ht'⟩)
  · rw [← hNeq, hN, image_image]

end IsStripSystem

end Skein
