import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.RelatorFunctional
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The augmentation of the Kauffman bracket skein module

For every Hausdorff oriented manifold `M`, every commutative ring `R` and every unit `A` of `R`
with `A ^ 3 = -1`, the function sending a framed link with `k` components to `(A + A⁻¹) ^ k`
respects isotopy and both skein relations, so it induces a linear map
`Skein.SkeinModule.augmentation : SkeinModule o R A →ₗ[R] R`.  For `A = -1` its value on a link
with `k` components is `(-2) ^ k`.  Consequently the class of the empty link is not zero, over
any ring of coefficients which maps to a nontrivial ring where `A ^ 3 = -1`, for instance over
Laurent polynomials at `A = T`, and links with different numbers of components have different
classes there.

The proof is a count of components.  Isotopic links have equally many components, and a trivial
framed knot adds one.  For a skein triple `(L₊, L₀, L∞)` the two strands of the crossing are
lengthwise pieces of bands of `L₊` (`Skein.IsStripPiece`).  If they lie on two different bands,
both smoothings merge these two bands into one component.  If they lie on the same band, the
rest of this band consists of two strips, and one of the smoothings joins each strip to itself
(two components) while the other joins them to each other (one component); which is which
depends on the directions in which the two strands run along the band.  So the three numbers of
components are `(k, k - 1, k - 1)`, `(k, k + 1, k)` or `(k, k, k + 1)`
(`Skein.IsSkeinTriple.numComponents_cases`), and in each case
`δ ^ #L₊ = A δ ^ #L₀ + A⁻¹ δ ^ #L∞` for `δ = A + A⁻¹ = -(A² + A⁻²)`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The band `σ` of a standard picture is, through `φ`, the strip of the `i`-th band of the
family `b` over the interval `[a, a']`, which is shorter than a full turn; the end of `σ` at
`t = 3 ε` is the cross-section at `a'`, and its end at `t = -3 ε` is the cross-section at `a`.
The sign `ε` tells whether `σ` runs along the band in the direction of its parameter or against
it. -/
def IsStripPiece {n : ℕ} (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (a a' ε : ℝ) : Prop :=
  |ε| = 1 ∧ a < a' ∧ a' < a + 1 ∧
    φ '' (σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) = strip b i a a' ∧
    φ '' (σ '' ({3 * ε} ×ˢ Icc (-1 : ℝ) 1)) = crossSection b i a' ∧
    φ '' (σ '' ({-(3 * ε)} ×ˢ Icc (-1 : ℝ) 1)) = crossSection b i a

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A cross-strip of a band family is a strip piece, in the sense of `Skein.IsStripPiece`. -/
theorem IsCrossStrip.exists_isStripPiece (hb : IsBandFamily I b) (hφ : InjOn φ standardBall)
    (hσ : Injective σ) (hσC : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall)
    (h : IsCrossStrip b φ σ) : ∃ (i : Fin n) (a a' ε : ℝ), IsStripPiece b φ σ i a a' ε := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, mul_one]
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have : |e * s| ≤ 1 := by rw [abs_mul, he, one_mul]; exact abs_le.mpr hs
    exact abs_le.mp this
  have hcε : c * (|c| / c) = |c| := mul_div_cancel₀ _ hc
  have hε : |(|c| / c)| = 1 := by rw [abs_div, abs_abs, div_self hcpos.ne']
  have hε3 : 3 * (|c| / c) ∈ Icc (-3 : ℝ) 3 := by
    have : |3 * (|c| / c)| ≤ 3 := by rw [abs_mul, hε]; norm_num
    exact abs_le.mp this
  have hε3' : -(3 * (|c| / c)) ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hε3.2], by linarith [hε3.1]⟩
  have hct : ∀ t ∈ Icc (-3 : ℝ) 3, t₀ + c * t ∈ Icc (t₀ - 3 * |c|) (t₀ + 3 * |c|) := by
    intro t ht
    have : |c * t| ≤ 3 * |c| := by
      rw [abs_mul]
      have : |t| ≤ 3 := abs_le.mpr ht
      nlinarith
    have := abs_le.mp this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hee' : ∀ y : ℝ, e * (e * y) = y := fun y => by rw [← mul_assoc, hee, one_mul]
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + 3 * |c|, e * s) = φ (σ (3 * (|c| / c), s)) := by
    intro s hs
    rw [← h _ hε3 s hs, show t₀ + c * (3 * (|c| / c)) = t₀ + 3 * |c| by linear_combination 3 * hcε]
  have hend' : ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₀ - 3 * |c|, e * s) = φ (σ (-(3 * (|c| / c)), s)) := by
    intro s hs
    rw [← h _ hε3' s hs,
      show t₀ + c * -(3 * (|c| / c)) = t₀ - 3 * |c| by linear_combination (-3) * hcε]
  refine ⟨i, t₀ - 3 * |c|, t₀ + 3 * |c|, |c| / c, hε, by linarith, ?_, ?_, ?_, ?_⟩
  · -- the strip is shorter than a full turn
    by_contra hcon
    have h6 : 1 ≤ 6 * |c| := by linarith
    have hinv : 1 / |c| ≤ 6 := by rw [div_le_iff₀ hcpos]; linarith
    have hinvpos : 0 < 1 / |c| := by positivity
    have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have ht' : -3 + 1 / |c| ∈ Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have key : b i (t₀ + c * (-3 + 1 / |c|), e * 0) = b i (t₀ + c * (-3), e * 0) := by
      rcases abs_cases c with ⟨h1, -⟩ | ⟨h1, -⟩
      · have := hb.apply_add_int i (t₀ + c * (-3)) (e * 0) 1
        rw [← this]
        congr 2
        rw [h1]
        push_cast
        field_simp
        ring
      · have := hb.apply_add_int i (t₀ + c * (-3 + 1 / |c|)) (e * 0) 1
        rw [← this]
        congr 2
        rw [h1]
        push_cast
        field_simp
        ring
    rw [h _ ht' 0 h0, h _ hm3 0 h0] at key
    have := hσ (hφ (hσC _ ⟨ht', h0⟩) (hσC _ ⟨hm3, h0⟩) key)
    have := congrArg Prod.fst this
    simp only at this
    linarith
  · -- the image of the rectangle
    ext x
    constructor
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      exact ⟨(t₀ + c * t, e * s), ⟨hct t ht, hes s hs⟩, h t ht s hs⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, rfl⟩
      have ht : (x - t₀) / c ∈ Icc (-3 : ℝ) 3 := by
        have : |(x - t₀) / c| ≤ 3 := by
          rw [abs_div, div_le_iff₀ hcpos, abs_le]
          constructor <;> linarith
        exact abs_le.mp this
      refine ⟨σ ((x - t₀) / c, e * y), ⟨_, ⟨ht, hes y hy⟩, rfl⟩, ?_⟩
      rw [← h _ ht _ (hes y hy), hee', mul_div_cancel₀ _ hc]
      congr 2
      ring
  · -- the end at `3 ε`
    ext x
    constructor
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      simp only at ht hs
      subst ht
      exact ⟨(t₀ + 3 * |c|, e * s), ⟨rfl, hes s hs⟩, hend s hs⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      rw [mem_singleton_iff] at hx
      simp only at hx hy
      subst hx
      refine ⟨σ (3 * (|c| / c), e * y), ⟨_, ⟨mem_singleton _, hes y hy⟩, rfl⟩, ?_⟩
      rw [← hend _ (hes y hy), hee']
  · -- the end at `-3 ε`
    ext x
    constructor
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      simp only at ht hs
      subst ht
      exact ⟨(t₀ - 3 * |c|, e * s), ⟨rfl, hes s hs⟩, hend' s hs⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      rw [mem_singleton_iff] at hx
      simp only at hx hy
      subst hx
      refine ⟨σ (-(3 * (|c| / c)), e * y), ⟨_, ⟨mem_singleton _, hes y hy⟩, rfl⟩, ?_⟩
      rw [← hend' _ (hes y hy), hee']


namespace IsStripPiece

variable {i : Fin n} {a a' ε : ℝ}

/-- The interval of a strip piece may be translated by an integer. -/
theorem add_int (hb : IsBandFamily I b) (h : IsStripPiece b φ σ i a a' ε) (k : ℤ) :
    IsStripPiece b φ σ i (a + k) (a' + k) ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [h4, hb.strip_add_int]
  · rw [h5, hb.crossSection_add_int]
  · rw [h6, hb.crossSection_add_int]

omit [TopologicalSpace M] in
/-- The end at `a'` of the upper band of the crossing lies on the band `smoothingArc ε β` of a
smoothing, for every sign `β`. -/
theorem over_right_subset (h : IsStripPiece b φ overStrip i a a' ε) {β : ℝ} (hβ : |β| = 1) :
    crossSection b i a' ⊆ φ '' smoothingArc ε β := by
  rw [← h.2.2.2.2.1]
  apply image_mono
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
  rw [mem_singleton_iff] at ht
  simp only at ht hs
  subst ht
  exact overStrip_mem_smoothingArc h.1 hβ hs

omit [TopologicalSpace M] in
/-- The end at `a` of the upper band of the crossing lies on the band `smoothingArc (-ε) β` of a
smoothing, for every sign `β`. -/
theorem over_left_subset (h : IsStripPiece b φ overStrip i a a' ε) {β : ℝ} (hβ : |β| = 1) :
    crossSection b i a ⊆ φ '' smoothingArc (-ε) β := by
  rw [← h.2.2.2.2.2]
  apply image_mono
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
  rw [mem_singleton_iff] at ht
  simp only at ht hs
  subst ht
  have := overStrip_mem_smoothingArc (α := -ε) (β := β) (by rw [abs_neg]; exact h.1) hβ hs
  rwa [mul_neg] at this

omit [TopologicalSpace M] in
/-- The end at `a'` of the lower band of the crossing lies on the band `smoothingArc α ε` of a
smoothing, for every sign `α`. -/
theorem under_right_subset (h : IsStripPiece b φ underStrip i a a' ε) {α : ℝ} (hα : |α| = 1) :
    crossSection b i a' ⊆ φ '' smoothingArc α ε := by
  rw [← h.2.2.2.2.1]
  apply image_mono
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
  rw [mem_singleton_iff] at ht
  simp only at ht hs
  subst ht
  exact underStrip_mem_smoothingArc hα h.1 hs

omit [TopologicalSpace M] in
/-- The end at `a` of the lower band of the crossing lies on the band `smoothingArc α (-ε)` of a
smoothing, for every sign `α`. -/
theorem under_left_subset (h : IsStripPiece b φ underStrip i a a' ε) {α : ℝ} (hα : |α| = 1) :
    crossSection b i a ⊆ φ '' smoothingArc α (-ε) := by
  rw [← h.2.2.2.2.2]
  apply image_mono
  rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
  rw [mem_singleton_iff] at ht
  simp only at ht hs
  subst ht
  have := underStrip_mem_smoothingArc (α := α) (β := -ε) hα (by rw [abs_neg]; exact h.1) hs
  rwa [mul_neg] at this

end IsStripPiece

variable {i₁ i₂ : Fin n} {a₁ a₁' ε₁ a₂ a₂' ε₂ : ℝ}

omit [TopologicalSpace M] in
/-- Inside the ball of a crossing, the link consists of the two strips of the crossing. -/
theorem bandSet_inter_ball
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hu : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) :
    bandSet b ∩ φ '' standardBall = strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂' := by
  rw [hP, crossingTangle_inter_standardBall, image_union, ho.2.2.2.1, hu.2.2.2.1]

omit [TopologicalSpace M] in
/-- The two strips of a crossing are disjoint. -/
theorem disjoint_strip_of_isStripPiece (hφ : InjOn φ standardBall)
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hu : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) :
    Disjoint (strip b i₁ a₁ a₁') (strip b i₂ a₂ a₂') := by
  rw [← ho.2.2.2.1, ← hu.2.2.2.1, Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, h⟩
  exact overStrip_ne_underStrip hp.2
    (hφ (overStrip_mem_standardBall hp) (underStrip_mem_standardBall hq) h.symm)

omit [TopologicalSpace M] in
/-- The images of the two bands of a smoothing are disjoint. -/
theorem disjoint_image_smoothingArc (hφ : InjOn φ standardBall) (α β : ℝ) :
    Disjoint (φ '' smoothingArc α β) (φ '' smoothingArc (-α) (-β)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have := hφ (smoothingArc_subset_standardBall _ _ hq) (smoothingArc_subset_standardBall _ _ hp) h
  subst this
  exact Set.disjoint_left.mp (disjoint_smoothingArc α β) hp hq

/-- The image of a band of a smoothing is a connected subset of the image of the ball. -/
theorem isConnected_image_smoothingArc (hφc : Continuous φ) {α β : ℝ} (hα : |α| = 1)
    (hβ : |β| = 1) : IsConnected (φ '' smoothingArc α β) :=
  (isConnected_smoothingArc hα hβ).image _ hφc.continuousOn

/-- The image of a band of a smoothing is closed. -/
theorem isClosed_image_smoothingArc [T2Space M] (hφc : Continuous φ) {α β : ℝ} (hα : |α| = 1)
    (hβ : |β| = 1) : IsClosed (φ '' smoothingArc α β) :=
  ((isCompact_smoothingArc hα hβ).image hφc).isClosed

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A set which agrees with `P` outside `B` and is `ρ` inside `B` is the union of `ρ` and of any
part `K ∪ T` of `P` which contains `P \ B` and meets `B` inside `ρ`. -/
theorem eq_union_of_outside {P L' B K T ρ : Set M} (hin : L' ∩ B = ρ) (hout : P \ B = L' \ B)
    (hKT : K ∪ T ⊆ P) (hcov : P \ B ⊆ K ∪ T) (hB : (K ∪ T) ∩ B ⊆ ρ) : L' = K ∪ T ∪ ρ := by
  apply subset_antisymm
  · intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr (hin ▸ (⟨hx, hxB⟩ : x ∈ L' ∩ B))
    · exact Or.inl (hcov (hout ▸ (⟨hx, hxB⟩ : x ∈ L' \ B)))
  · rintro x (hx | hx)
    · by_cases hxB : x ∈ B
      · have : x ∈ L' ∩ B := hin ▸ hB ⟨hx, hxB⟩
        exact this.1
      · have : x ∈ L' \ B := hout ▸ (⟨hKT hx, hxB⟩ : x ∈ P \ B)
        exact this.1
    · have : x ∈ L' ∩ B := hin ▸ hx
      exact this.1

/-- Bands other than the two bands through a crossing miss the ball of the crossing. -/
theorem disjoint_band_ball (hb : IsBandFamily I b)
    (hP : bandSet b ∩ φ '' standardBall = strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') {j : Fin n}
    (h1 : j ≠ i₁) (h2 : j ≠ i₂) : Disjoint (band b j) (φ '' standardBall) := by
  rw [Set.disjoint_left]
  intro x hx hxB
  have hxP : x ∈ bandSet b ∩ φ '' standardBall :=
    ⟨by rw [bandSet_eq_iUnion]; exact mem_iUnion.mpr ⟨j, hx⟩, hxB⟩
  rw [hP] at hxP
  rcases hxP with h | h
  · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band h1) hx (strip_subset_band _ _ _ _ h)
  · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band h2) hx (strip_subset_band _ _ _ _ h)

/-- **Smoothing a crossing of two different components.**  If the two strands of a crossing lie
on two different bands of a family of `n` bands, a set which agrees with the link outside the
ball and consists of the two bands of a smoothing inside has `n - 1` connected components. -/
theorem card_connectedComponents_smoothing_of_ne_aux [T2Space M] (hb : IsBandFamily I b)
    (hφc : Continuous φ)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hu : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) (hne : i₁ ≠ i₂) {β : ℝ} (hβ : |β| = 1)
    {L' : Set M}
    (hin : L' ∩ φ '' standardBall = φ '' smoothingArc ε₁ β ∪ φ '' smoothingArc (-ε₁) (-β))
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    Nat.card (ConnectedComponents L') + 1 = n := by
  have hP' := bandSet_inter_ball hP ho hu
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hu.1
  have hβ' : |-β| = 1 := by rw [abs_neg]; exact hβ
  set B := φ '' standardBall with hBdef
  set τ₁ := strip b i₁ a₁' (a₁ + 1) with hτ₁
  set τ₂ := strip b i₂ a₂' (a₂ + 1) with hτ₂
  set ρ₁ := φ '' smoothingArc ε₁ β with hρ₁
  set ρ₂ := φ '' smoothingArc (-ε₁) (-β) with hρ₂
  -- the ends of the outside strips
  have hτ₁l : crossSection b i₁ a₁' ⊆ τ₁ :=
    crossSection_subset_strip_left b i₁ (by linarith [ho.2.2.1])
  have hτ₁r : crossSection b i₁ a₁ ⊆ τ₁ := by
    have := hb.crossSection_add_int i₁ a₁ 1
    rw [Int.cast_one] at this
    rw [← this]
    exact crossSection_subset_strip_right b i₁ (by linarith [ho.2.2.1])
  have hτ₂l : crossSection b i₂ a₂' ⊆ τ₂ :=
    crossSection_subset_strip_left b i₂ (by linarith [hu.2.2.1])
  have hτ₂r : crossSection b i₂ a₂ ⊆ τ₂ := by
    have := hb.crossSection_add_int i₂ a₂ 1
    rw [Int.cast_one] at this
    rw [← this]
    exact crossSection_subset_strip_right b i₂ (by linarith [hu.2.2.1])
  -- the ends of the bands of the smoothing
  have e1 : crossSection b i₁ a₁' ⊆ ρ₁ := ho.over_right_subset hβ
  have e2 : crossSection b i₁ a₁ ⊆ ρ₂ := ho.over_left_subset hβ'
  have hends : crossSection b i₂ a₂ ∪ crossSection b i₂ a₂' ⊆ ρ₁ ∪ ρ₂ ∧ (ρ₁ ∩ τ₂).Nonempty ∧
      (τ₂ ∩ ρ₂).Nonempty := by
    rcases (abs_eq_abs.mp (hβ.trans hε₂.symm)) with h | h
    · have e3 : crossSection b i₂ a₂' ⊆ ρ₁ := by
        rw [hρ₁, h]; exact hu.under_right_subset hε₁
      have e4 : crossSection b i₂ a₂ ⊆ ρ₂ := by
        rw [hρ₂, h]; exact hu.under_left_subset hε₁'
      refine ⟨union_subset (e4.trans subset_union_right) (e3.trans subset_union_left), ?_, ?_⟩
      · obtain ⟨x, hx⟩ := crossSection_nonempty b i₂ a₂'
        exact ⟨x, e3 hx, hτ₂l hx⟩
      · obtain ⟨x, hx⟩ := crossSection_nonempty b i₂ a₂
        exact ⟨x, hτ₂r hx, e4 hx⟩
    · have e3 : crossSection b i₂ a₂ ⊆ ρ₁ := by
        rw [hρ₁, h]; exact hu.under_left_subset hε₁
      have e4 : crossSection b i₂ a₂' ⊆ ρ₂ := by
        rw [hρ₂, h, neg_neg]; exact hu.under_right_subset hε₁'
      refine ⟨union_subset (e3.trans subset_union_left) (e4.trans subset_union_right), ?_, ?_⟩
      · obtain ⟨x, hx⟩ := crossSection_nonempty b i₂ a₂
        exact ⟨x, e3 hx, hτ₂r hx⟩
      · obtain ⟨x, hx⟩ := crossSection_nonempty b i₂ a₂'
        exact ⟨x, hτ₂l hx, e4 hx⟩
  obtain ⟨hE2, hne1, hne2⟩ := hends
  -- the other bands
  set C : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} → Set M := fun j => band b j with hC
  have hCB : ∀ j, Disjoint (C j) B := fun j => disjoint_band_ball hb hP' j.2.1 j.2.2
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  have hS₁B : strip b i₁ a₁ a₁' ⊆ B := fun x hx =>
    (hP'.symm ▸ (Or.inl hx : x ∈ strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') : x ∈ bandSet b ∩ B).2
  have hS₂B : strip b i₂ a₂ a₂' ⊆ B := fun x hx =>
    (hP'.symm ▸ (Or.inr hx : x ∈ strip b i₁ a₁ a₁' ∪ strip b i₂ a₂ a₂') : x ∈ bandSet b ∩ B).2
  -- the decomposition of the smoothing
  have hL' : L' = (⋃ j, C j) ∪ (τ₁ ∪ τ₂) ∪ (ρ₁ ∪ ρ₂) := by
    refine eq_union_of_outside hin hout ?_ ?_ ?_
    · refine union_subset (iUnion_subset fun j => hsub j) (union_subset ?_ ?_)
      · exact (strip_subset_band _ _ _ _).trans (hsub i₁)
      · exact (strip_subset_band _ _ _ _).trans (hsub i₂)
    · rintro x ⟨hx, hxB⟩
      rw [bandSet_eq_iUnion] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      by_cases hj1 : j = i₁
      · subst hj1
        rw [hb.band_eq_strip j a₁, ← strip_union_strip b j ho.2.1.le ho.2.2.1.le] at hj
        rcases hj with hj | hj
        · exact absurd (hS₁B hj) hxB
        · exact Or.inr (Or.inl hj)
      by_cases hj2 : j = i₂
      · subst hj2
        rw [hb.band_eq_strip j a₂, ← strip_union_strip b j hu.2.1.le hu.2.2.1.le] at hj
        rcases hj with hj | hj
        · exact absurd (hS₂B hj) hxB
        · exact Or.inr (Or.inr hj)
      · exact Or.inl (mem_iUnion.mpr ⟨⟨j, hj1, hj2⟩, hj⟩)
    · rintro x ⟨hx | hx | hx, hxB⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact absurd hxB (Set.disjoint_left.mp (hCB j) hj)
      · have hxP : x ∈ bandSet b ∩ B := ⟨hsub i₁ (strip_subset_band _ _ _ _ hx), hxB⟩
        rw [hP'] at hxP
        rcases hxP with h | h
        · have := hb.strip_inter_strip_subset i₁ (u := a₁') (v := a₁ + 1) (a := a₁) (a' := a₁')
            (m := 0) (by simp) (by simp) ⟨hx, h⟩
          rcases this with h' | h'
          · exact Or.inl (e1 h')
          · have h1 := hb.crossSection_add_int i₁ a₁ 1
            rw [Int.cast_one] at h1
            rw [h1] at h'
            exact Or.inr (e2 h')
        · exact absurd h (Set.disjoint_left.mp (hb.disjoint_strip_of_ne hne _ _ _ _) hx)
      · have hxP : x ∈ bandSet b ∩ B := ⟨hsub i₂ (strip_subset_band _ _ _ _ hx), hxB⟩
        rw [hP'] at hxP
        rcases hxP with h | h
        · exact absurd h (Set.disjoint_left.mp (hb.disjoint_strip_of_ne hne.symm _ _ _ _) hx)
        · have := hb.strip_inter_strip_subset i₂ (u := a₂') (v := a₂ + 1) (a := a₂) (a' := a₂')
            (m := 0) (by simp) (by simp) ⟨hx, h⟩
          rcases this with h' | h'
          · exact hE2 (Or.inr h')
          · have h1 := hb.crossSection_add_int i₂ a₂ 1
            rw [Int.cast_one] at h1
            rw [h1] at h'
            exact hE2 (Or.inl h')
  -- the new component
  set W := τ₁ ∪ ρ₁ ∪ τ₂ ∪ ρ₂ with hW
  have hτ₁c : IsConnected τ₁ := hb.isConnected_strip i₁ (by linarith [ho.2.2.1])
  have hτ₂c : IsConnected τ₂ := hb.isConnected_strip i₂ (by linarith [hu.2.2.1])
  have hρ₁c : IsConnected ρ₁ := isConnected_image_smoothingArc hφc hε₁ hβ
  have hρ₂c : IsConnected ρ₂ := isConnected_image_smoothingArc hφc hε₁' hβ'
  have hWc : IsConnected W := by
    refine FinitePieces.isConnected_union_chain hτ₁c hρ₁c hτ₂c hρ₂c ?_ hne1 hne2
    obtain ⟨x, hx⟩ := crossSection_nonempty b i₁ a₁'
    exact ⟨x, hτ₁l hx, e1 hx⟩
  have hWcl : IsClosed W :=
    (((hb.isCompact_strip i₁ _ _).isClosed.union (isClosed_image_smoothingArc hφc hε₁ hβ)).union
      (hb.isCompact_strip i₂ _ _).isClosed).union (isClosed_image_smoothingArc hφc hε₁' hβ')
  have hρ₁B : ρ₁ ⊆ B := image_mono (smoothingArc_subset_standardBall _ _)
  have hρ₂B : ρ₂ ⊆ B := image_mono (smoothingArc_subset_standardBall _ _)
  have hCW : ∀ j, Disjoint (C j) W := by
    intro j
    rw [Set.disjoint_left]
    rintro x hx (((h | h) | h) | h)
    · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2.1) hx (strip_subset_band _ _ _ _ h)
    · exact Set.disjoint_left.mp (hCB j) hx (hρ₁B h)
    · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2.2) hx (strip_subset_band _ _ _ _ h)
    · exact Set.disjoint_left.mp (hCB j) hx (hρ₂B h)
  have hL'' : L' = (⋃ j, C j) ∪ W := by
    rw [hL', hW]
    ext x
    simp only [mem_union]
    tauto
  have hcount := FinitePieces.card_connectedComponents_union (C := C)
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h)) hWc hWcl hCW
  have hn := FinitePieces.natCard_ne_ne hne
  subst hL''
  omega

/-- If both strands of a crossing lie on the same band, the interval of the lower strand can be
translated by an integer into the gap left by the interval of the upper strand in one full
turn. -/
theorem exists_int_shift (hb : IsBandFamily I b) (hφ : InjOn φ standardBall) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hu : IsStripPiece b φ underStrip i a₂ a₂' ε₂) :
    ∃ k : ℤ, a₁' < a₂ + k ∧ a₂' + k < a₁ + 1 := by
  have hd := disjoint_strip_of_isStripPiece hφ ho hu
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf0 := Int.fract_nonneg (a₂ - a₁)
  have hf1 := Int.fract_lt_one (a₂ - a₁)
  have hfl : (a₂ : ℝ) + ((-⌊a₂ - a₁⌋ : ℤ) : ℝ) = a₁ + Int.fract (a₂ - a₁) := by
    rw [Int.fract]
    push_cast
    ring
  refine ⟨-⌊a₂ - a₁⌋, ?_, ?_⟩
  · by_contra hcon
    rw [hfl] at hcon
    have hx2 : b i (a₂, 0) ∈ strip b i a₂ a₂' := ⟨(a₂, 0), ⟨⟨le_rfl, hu.2.1.le⟩, h0⟩, rfl⟩
    have hx1 : b i (a₂, 0) ∈ strip b i a₁ a₁' := by
      refine ⟨(a₁ + Int.fract (a₂ - a₁), 0), ⟨⟨by linarith, by linarith⟩, h0⟩, ?_⟩
      rw [← hfl]
      exact hb.apply_add_int i a₂ 0 _
    exact Set.disjoint_left.mp hd hx1 hx2
  · by_contra hcon
    have hx1 : b i (a₁, 0) ∈ strip b i a₁ a₁' := ⟨(a₁, 0), ⟨⟨le_rfl, ho.2.1.le⟩, h0⟩, rfl⟩
    have hx2 : b i (a₁, 0) ∈ strip b i a₂ a₂' := by
      refine ⟨(a₁ + ((1 + ⌊a₂ - a₁⌋ : ℤ) : ℝ), 0), ⟨⟨?_, ?_⟩, h0⟩, hb.apply_add_int i a₁ 0 _⟩
      · have := hfl
        push_cast at this ⊢
        linarith
      · push_cast at hcon ⊢
        linarith
    exact Set.disjoint_left.mp hd hx1 hx2

/-- The part of a link outside the ball of a crossing whose two strands lie on the same band:
besides the other bands it consists of two disjoint strips, each of which meets the ball only in
its two end cross-sections. -/
theorem outside_of_eq (hb : IsBandFamily I b) {i : Fin n}
    (hP : bandSet b ∩ φ '' standardBall = strip b i a₁ a₁' ∪ strip b i a₂ a₂') (h0 : a₁ < a₁')
    (h1 : a₁' < a₂) (h3 : a₂ < a₂') (h2 : a₂' < a₁ + 1) :
    bandSet b \ φ '' standardBall ⊆
        (⋃ j : {j : Fin n // j ≠ i}, band b j) ∪ (strip b i a₁' a₂ ∪ strip b i a₂' (a₁ + 1)) ∧
      strip b i a₁' a₂ ∩ φ '' standardBall ⊆ crossSection b i a₁' ∪ crossSection b i a₂ ∧
      strip b i a₂' (a₁ + 1) ∩ φ '' standardBall ⊆ crossSection b i a₂' ∪ crossSection b i a₁ ∧
      Disjoint (strip b i a₁' a₂) (strip b i a₂' (a₁ + 1)) := by
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  have hS₁B : strip b i a₁ a₁' ⊆ φ '' standardBall := fun x hx =>
    (hP.symm ▸ (Or.inl hx : x ∈ strip b i a₁ a₁' ∪ strip b i a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  have hS₂B : strip b i a₂ a₂' ⊆ φ '' standardBall := fun x hx =>
    (hP.symm ▸ (Or.inr hx : x ∈ strip b i a₁ a₁' ∪ strip b i a₂ a₂') :
      x ∈ bandSet b ∩ φ '' standardBall).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxB⟩
    rw [bandSet_eq_iUnion] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · subst hji
      rw [hb.band_eq_strip j a₁, ← strip_union_strip b j (v := a₂') (by linarith) h2.le,
        ← strip_union_strip b j (v := a₂) (by linarith) h3.le,
        ← strip_union_strip b j h0.le h1.le] at hj
      rcases hj with ((hj | hj) | hj) | hj
      · exact absurd (hS₁B hj) hxB
      · exact Or.inr (Or.inl hj)
      · exact absurd (hS₂B hj) hxB
      · exact Or.inr (Or.inr hj)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  · rintro x ⟨hx, hxB⟩
    have hxP : x ∈ bandSet b ∩ φ '' standardBall :=
      ⟨hsub i (strip_subset_band _ _ _ _ hx), hxB⟩
    rw [hP] at hxP
    rcases hxP with h | h
    · exact hb.strip_inter_strip_subset i (m := 0) (by simp) (by simp; linarith) ⟨hx, h⟩
    · exact hb.strip_inter_strip_subset i (m := -1) (by push_cast; linarith)
        (by push_cast; linarith) ⟨hx, h⟩
  · rintro x ⟨hx, hxB⟩
    have hxP : x ∈ bandSet b ∩ φ '' standardBall :=
      ⟨hsub i (strip_subset_band _ _ _ _ hx), hxB⟩
    have hcs := hb.crossSection_add_int i a₁ 1
    rw [Int.cast_one] at hcs
    rw [hP] at hxP
    rw [← hcs]
    rcases hxP with h | h
    · exact hb.strip_inter_strip_subset i (m := 0) (by simp; linarith) (by simp) ⟨hx, h⟩
    · exact hb.strip_inter_strip_subset i (m := 0) (by simp) (by simp; linarith) ⟨hx, h⟩
  · exact hb.disjoint_strip i (m := -1) (by push_cast; linarith) (by push_cast; linarith)

/-- **Smoothing a self-crossing so that the band splits.**  If both strands of a crossing lie on
the same band of a family of `n` bands, a set which agrees with the link outside the ball and
consists inside of the two bands of the smoothing that joins each outside strip to itself has
`n + 1` connected components. -/
theorem card_connectedComponents_smoothing_split_aux [T2Space M] (hb : IsBandFamily I b)
    (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hu : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) {L' : Set M}
    (hin : L' ∩ φ '' standardBall = φ '' smoothingArc ε₁ (-ε₂) ∪ φ '' smoothingArc (-ε₁) ε₂)
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    Nat.card (ConnectedComponents L') = n + 1 := by
  have hP' := bandSet_inter_ball hP ho hu
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hu.1
  have hε₂' : |-ε₂| = 1 := by rw [abs_neg]; exact hε₂
  obtain ⟨hcov, hτ₁B, hτ₂B, hττ⟩ := outside_of_eq hb hP' ho.2.1 h1 hu.2.1 h2
  set B := φ '' standardBall with hBdef
  set τ₁ := strip b i a₁' a₂ with hτ₁
  set τ₂ := strip b i a₂' (a₁ + 1) with hτ₂
  set ρ₁ := φ '' smoothingArc ε₁ (-ε₂) with hρ₁
  set ρ₂ := φ '' smoothingArc (-ε₁) ε₂ with hρ₂
  -- the ends
  have e1 : crossSection b i a₁' ⊆ ρ₁ := ho.over_right_subset hε₂'
  have e2 : crossSection b i a₂ ⊆ ρ₁ := hu.under_left_subset hε₁
  have e3 : crossSection b i a₂' ⊆ ρ₂ := hu.under_right_subset hε₁'
  have e4 : crossSection b i a₁ ⊆ ρ₂ := ho.over_left_subset hε₂
  have hρρ : Disjoint ρ₁ ρ₂ := by
    have := disjoint_image_smoothingArc hφ ε₁ (-ε₂)
    rwa [neg_neg] at this
  have hρ₁B : ρ₁ ⊆ B := image_mono (smoothingArc_subset_standardBall _ _)
  have hρ₂B : ρ₂ ⊆ B := image_mono (smoothingArc_subset_standardBall _ _)
  set C : {j : Fin n // j ≠ i} → Set M := fun j => band b j with hC
  have hCB : ∀ j, Disjoint (C j) B := fun j => disjoint_band_ball hb hP' j.2 j.2
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  have hL' : L' = (⋃ j, C j) ∪ (τ₁ ∪ τ₂) ∪ (ρ₁ ∪ ρ₂) := by
    refine eq_union_of_outside hin hout ?_ hcov ?_
    · exact union_subset (iUnion_subset fun j => hsub j)
        (union_subset ((strip_subset_band _ _ _ _).trans (hsub i))
          ((strip_subset_band _ _ _ _).trans (hsub i)))
    · rintro x ⟨hx | hx | hx, hxB⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact absurd hxB (Set.disjoint_left.mp (hCB j) hj)
      · rcases hτ₁B ⟨hx, hxB⟩ with h | h
        · exact Or.inl (e1 h)
        · exact Or.inl (e2 h)
      · rcases hτ₂B ⟨hx, hxB⟩ with h | h
        · exact Or.inr (e3 h)
        · exact Or.inr (e4 h)
  -- the two new components
  have hW₁c : IsConnected (τ₁ ∪ ρ₁) := by
    refine (hb.isConnected_strip i h1.le).union ?_
      (isConnected_image_smoothingArc hφc hε₁ hε₂')
    obtain ⟨x, hx⟩ := crossSection_nonempty b i a₁'
    exact ⟨x, crossSection_subset_strip_left b i h1.le hx, e1 hx⟩
  have hW₂c : IsConnected (τ₂ ∪ ρ₂) := by
    refine (hb.isConnected_strip i h2.le).union ?_
      (isConnected_image_smoothingArc hφc hε₁' hε₂)
    obtain ⟨x, hx⟩ := crossSection_nonempty b i a₂'
    exact ⟨x, crossSection_subset_strip_left b i h2.le hx, e3 hx⟩
  have hW₁cl : IsClosed (τ₁ ∪ ρ₁) :=
    (hb.isCompact_strip i _ _).isClosed.union (isClosed_image_smoothingArc hφc hε₁ hε₂')
  have hW₂cl : IsClosed (τ₂ ∪ ρ₂) :=
    (hb.isCompact_strip i _ _).isClosed.union (isClosed_image_smoothingArc hφc hε₁' hε₂)
  have hCW₁ : ∀ j, Disjoint (C j) (τ₁ ∪ ρ₁) := by
    intro j
    rw [Set.disjoint_left]
    rintro x hx (h | h)
    · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2) hx (strip_subset_band _ _ _ _ h)
    · exact Set.disjoint_left.mp (hCB j) hx (hρ₁B h)
  have hCW₂ : ∀ j, Disjoint (C j) (τ₂ ∪ ρ₂) := by
    intro j
    rw [Set.disjoint_left]
    rintro x hx (h | h)
    · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2) hx (strip_subset_band _ _ _ _ h)
    · exact Set.disjoint_left.mp (hCB j) hx (hρ₂B h)
  have hWW : Disjoint (τ₁ ∪ ρ₁) (τ₂ ∪ ρ₂) := by
    rw [Set.disjoint_left]
    rintro x (h | h) (h' | h')
    · exact Set.disjoint_left.mp hττ h h'
    · rcases hτ₁B ⟨h, hρ₂B h'⟩ with h'' | h''
      · exact Set.disjoint_left.mp hρρ (e1 h'') h'
      · exact Set.disjoint_left.mp hρρ (e2 h'') h'
    · rcases hτ₂B ⟨h', hρ₁B h⟩ with h'' | h''
      · exact Set.disjoint_left.mp hρρ h (e3 h'')
      · exact Set.disjoint_left.mp hρρ h (e4 h'')
    · exact Set.disjoint_left.mp hρρ h h'
  have hL'' : L' = (⋃ j, C j) ∪ (τ₁ ∪ ρ₁) ∪ (τ₂ ∪ ρ₂) := by
    rw [hL']
    ext x
    simp only [mem_union]
    tauto
  have hcount := FinitePieces.card_connectedComponents_union_union (C := C)
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h)) hW₁c hW₁cl hCW₁
    hW₂c hW₂cl hCW₂ hWW
  have hn := FinitePieces.natCard_ne i
  subst hL''
  omega

/-- **Smoothing a self-crossing so that the band stays in one piece.**  If both strands of a
crossing lie on the same band of a family of `n` bands, a set which agrees with the link outside
the ball and consists inside of the two bands of the smoothing that joins the two outside strips
to each other has `n` connected components. -/
theorem card_connectedComponents_smoothing_join_aux [T2Space M] (hb : IsBandFamily I b)
    (hφc : Continuous φ)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hu : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    (h1 : a₁' < a₂) (h2 : a₂' < a₁ + 1) {L' : Set M}
    (hin : L' ∩ φ '' standardBall = φ '' smoothingArc ε₁ ε₂ ∪ φ '' smoothingArc (-ε₁) (-ε₂))
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    Nat.card (ConnectedComponents L') = n := by
  have hP' := bandSet_inter_ball hP ho hu
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hu.1
  have hε₂' : |-ε₂| = 1 := by rw [abs_neg]; exact hε₂
  obtain ⟨hcov, hτ₁B, hτ₂B, -⟩ := outside_of_eq hb hP' ho.2.1 h1 hu.2.1 h2
  set B := φ '' standardBall with hBdef
  set τ₁ := strip b i a₁' a₂ with hτ₁
  set τ₂ := strip b i a₂' (a₁ + 1) with hτ₂
  set ρ₁ := φ '' smoothingArc ε₁ ε₂ with hρ₁
  set ρ₂ := φ '' smoothingArc (-ε₁) (-ε₂) with hρ₂
  -- the ends
  have e1 : crossSection b i a₁' ⊆ ρ₁ := ho.over_right_subset hε₂
  have e2 : crossSection b i a₂ ⊆ ρ₂ := hu.under_left_subset hε₁'
  have e3 : crossSection b i a₂' ⊆ ρ₁ := hu.under_right_subset hε₁
  have e4 : crossSection b i a₁ ⊆ ρ₂ := ho.over_left_subset hε₂'
  have hρ₁B : ρ₁ ⊆ B := image_mono (smoothingArc_subset_standardBall _ _)
  have hρ₂B : ρ₂ ⊆ B := image_mono (smoothingArc_subset_standardBall _ _)
  set C : {j : Fin n // j ≠ i} → Set M := fun j => band b j with hC
  have hCB : ∀ j, Disjoint (C j) B := fun j => disjoint_band_ball hb hP' j.2 j.2
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]; exact subset_iUnion _ j
  have hL' : L' = (⋃ j, C j) ∪ (τ₁ ∪ τ₂) ∪ (ρ₁ ∪ ρ₂) := by
    refine eq_union_of_outside hin hout ?_ hcov ?_
    · exact union_subset (iUnion_subset fun j => hsub j)
        (union_subset ((strip_subset_band _ _ _ _).trans (hsub i))
          ((strip_subset_band _ _ _ _).trans (hsub i)))
    · rintro x ⟨hx | hx | hx, hxB⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact absurd hxB (Set.disjoint_left.mp (hCB j) hj)
      · rcases hτ₁B ⟨hx, hxB⟩ with h | h
        · exact Or.inl (e1 h)
        · exact Or.inr (e2 h)
      · rcases hτ₂B ⟨hx, hxB⟩ with h | h
        · exact Or.inl (e3 h)
        · exact Or.inr (e4 h)
  -- the component through the ball
  set W := τ₁ ∪ ρ₁ ∪ τ₂ ∪ ρ₂ with hW
  have hcs := hb.crossSection_add_int i a₁ 1
  rw [Int.cast_one] at hcs
  have hWc : IsConnected W := by
    refine FinitePieces.isConnected_union_chain (hb.isConnected_strip i h1.le)
      (isConnected_image_smoothingArc hφc hε₁ hε₂) (hb.isConnected_strip i h2.le)
      (isConnected_image_smoothingArc hφc hε₁' hε₂') ?_ ?_ ?_
    · obtain ⟨x, hx⟩ := crossSection_nonempty b i a₁'
      exact ⟨x, crossSection_subset_strip_left b i h1.le hx, e1 hx⟩
    · obtain ⟨x, hx⟩ := crossSection_nonempty b i a₂'
      exact ⟨x, e3 hx, crossSection_subset_strip_left b i h2.le hx⟩
    · obtain ⟨x, hx⟩ := crossSection_nonempty b i a₁
      refine ⟨x, ?_, e4 hx⟩
      rw [← hcs] at hx
      exact crossSection_subset_strip_right b i h2.le hx
  have hWcl : IsClosed W :=
    (((hb.isCompact_strip i _ _).isClosed.union (isClosed_image_smoothingArc hφc hε₁ hε₂)).union
      (hb.isCompact_strip i _ _).isClosed).union (isClosed_image_smoothingArc hφc hε₁' hε₂')
  have hCW : ∀ j, Disjoint (C j) W := by
    intro j
    rw [Set.disjoint_left]
    rintro x hx (((h | h) | h) | h)
    · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2) hx (strip_subset_band _ _ _ _ h)
    · exact Set.disjoint_left.mp (hCB j) hx (hρ₁B h)
    · exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2) hx (strip_subset_band _ _ _ _ h)
    · exact Set.disjoint_left.mp (hCB j) hx (hρ₂B h)
  have hL'' : L' = (⋃ j, C j) ∪ W := by
    rw [hL', hW]
    ext x
    simp only [mem_union]
    tauto
  have hcount := FinitePieces.card_connectedComponents_union (C := C)
    (fun j => hb.isConnected_band j) (fun j => (hb.isCompact_band j).isClosed)
    (fun j k hjk => hb.pairwise_disjoint_band fun h => hjk (Subtype.ext h)) hWc hWcl hCW
  have hn := FinitePieces.natCard_ne i
  subst hL''
  omega

/-- **Smoothing a crossing of two different components**, for either smoothing: the result has
one component less than the link. -/
theorem card_connectedComponents_smoothing_of_ne [T2Space M] (hb : IsBandFamily I b)
    (hφc : Continuous φ)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (ho : IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁)
    (hu : IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂) (hne : i₁ ≠ i₂) {α β : ℝ} (hα : |α| = 1)
    (hβ : |β| = 1) {L' : Set M}
    (hin : L' ∩ φ '' standardBall = φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β))
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    Nat.card (ConnectedComponents L') + 1 = n := by
  rcases abs_eq_abs.mp (hα.trans ho.1.symm) with hα' | hα'
  · rw [hα'] at hin
    exact card_connectedComponents_smoothing_of_ne_aux hb hφc hP ho hu hne hβ hin hout
  · rw [hα', union_comm, neg_neg] at hin
    refine card_connectedComponents_smoothing_of_ne_aux hb hφc hP ho hu hne (β := -β)
      (by rw [abs_neg]; exact hβ) ?_ hout
    rw [neg_neg]
    exact hin

/-- **Smoothing a self-crossing**, for either smoothing: the result has as many components as
the link if the smoothing joins the two outside strips of the band to each other, and one more
if it joins each of them to itself.  Which case occurs is decided by the signs of the smoothing
and the directions in which the two strands run along the band. -/
theorem card_connectedComponents_smoothing_of_eq [T2Space M] (hb : IsBandFamily I b)
    (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁) (hu : IsStripPiece b φ underStrip i a₂ a₂' ε₂)
    {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {L' : Set M}
    (hin : L' ∩ φ '' standardBall = φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β))
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    Nat.card (ConnectedComponents L') = if α * β = ε₁ * ε₂ then n else n + 1 := by
  obtain ⟨k, hk1, hk2⟩ := exists_int_shift hb hφ ho hu
  have hu' := hu.add_int hb k
  have hne0 : ε₁ * ε₂ ≠ 0 := by
    intro h0
    have : |ε₁ * ε₂| = 1 := by rw [abs_mul, ho.1, hu.1, one_mul]
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  rcases abs_eq_abs.mp (hα.trans ho.1.symm) with hα' | hα' <;>
    rcases abs_eq_abs.mp (hβ.trans hu.1.symm) with hβ' | hβ' <;> rw [hα', hβ'] at hin ⊢
  · rw [if_pos rfl]
    exact card_connectedComponents_smoothing_join_aux hb hφc hP ho hu' hk1 hk2 hin hout
  · rw [if_neg (by intro h; apply hne0; linarith)]
    rw [neg_neg] at hin
    exact card_connectedComponents_smoothing_split_aux hb hφc hφ hP ho hu' hk1 hk2 hin hout
  · rw [if_neg (by intro h; apply hne0; linarith)]
    rw [union_comm, neg_neg] at hin
    exact card_connectedComponents_smoothing_split_aux hb hφc hφ hP ho hu' hk1 hk2 hin hout
  · rw [if_pos (neg_mul_neg _ _)]
    rw [union_comm, neg_neg, neg_neg] at hin
    exact card_connectedComponents_smoothing_join_aux hb hφc hP ho hu' hk1 hk2 hin hout

variable [IsManifold I ∞ M]

/-- **The numbers of components of the links of a skein triple.**  In a Hausdorff manifold, either
both smoothings have one component less than `L₊` (the crossing is between two components), or
one smoothing has one component more than `L₊` and the other has as many (a self-crossing). -/
theorem IsSkeinTriple.numComponents_cases [T2Space M] {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1) := by
  obtain ⟨φ, ⟨hφs, -, hφ⟩, ⟨n, b, hb, hLp, hov, hun⟩, hP, h0, hi, hout0, houti⟩ := h
  have hφc : Continuous φ := hφs.continuous
  obtain ⟨i₁, a₁, a₁', ε₁, ho⟩ := hov.exists_isStripPiece hb hφ overStrip_injective
    fun p hp => overStrip_mem_standardBall hp
  obtain ⟨i₂, a₂, a₂', ε₂, hu⟩ := hun.exists_isStripPiece hb hφ underStrip_injective
    fun p hp => underStrip_mem_standardBall hp
  have hn : Lp.numComponentsB = n := FramedLink.numComponents_eq hb hLp
  rw [hLp] at hP hout0 houti
  rw [zeroSmoothing_inter_standardBall, image_union] at h0
  rw [inftySmoothing_inter_standardBall, image_union] at hi
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h0' : (L0 : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc (-1) 1 ∪ φ '' smoothingArc (-(-1)) (-1) := by rw [neg_neg]; exact h0
  rw [hn]
  unfold FramedLink.numComponentsB
  by_cases hne : i₁ = i₂
  · subst hne
    have c0 := card_connectedComponents_smoothing_of_eq hb hφc hφ hP ho hu h1' h1 h0' hout0
    have ci := card_connectedComponents_smoothing_of_eq hb hφc hφ hP ho hu h1 h1 hi houti
    have hεε : ε₁ * ε₂ = 1 ∨ ε₁ * ε₂ = -1 := by
      have : |ε₁ * ε₂| = 1 := by rw [abs_mul, ho.1, hu.1, one_mul]
      rcases abs_eq_abs.mp (this.trans abs_one.symm) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hεε with h | h
    · rw [h] at c0 ci
      rw [if_neg (by norm_num)] at c0
      rw [if_pos (by norm_num)] at ci
      exact Or.inr (Or.inl ⟨c0, ci⟩)
    · rw [h] at c0 ci
      rw [if_pos (by norm_num)] at c0
      rw [if_neg (by norm_num)] at ci
      exact Or.inr (Or.inr ⟨c0, ci⟩)
  · exact Or.inl
      ⟨card_connectedComponents_smoothing_of_ne hb hφc hP ho hu hne h1' h1 h0' hout0,
        card_connectedComponents_smoothing_of_ne hb hφc hP ho hu hne h1 h1 hi houti⟩

omit [IsManifold I ∞ M] in
/-- In a Hausdorff manifold, isotopic framed links have the same number of components. -/
theorem FramedLink.IsotopicB.numComponents_eq [T2Space M] {L L' : FramedLink I M}
    (h : L.IsotopicB L') : L.numComponentsB = L'.numComponentsB := by
  refine h.map_eq (f := FramedLink.numComponentsB) ?_
  rintro L L' ⟨n, F, -, hF, h0, h1⟩
  rw [FramedLink.numComponents_eq (hF 0 ⟨le_rfl, zero_le_one⟩) h0,
    FramedLink.numComponents_eq (hF 1 ⟨zero_le_one, le_rfl⟩) h1]

/-- In a Hausdorff manifold, adding a trivial framed knot to a framed link raises its number of
components by one. -/
theorem IsTrivialUnion.numComponentsB [T2Space M] {o : Manifold.Orientation I M}
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    L'.numComponentsB = L.numComponentsB + 1 := by
  obtain ⟨φ, ⟨hφs, -, hφ⟩, hdisj, hL'⟩ := h
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hLc : (L : Set M) = bandSet b := hL
  have hn : L.numComponentsB = n := FramedLink.numComponents_eq hb hLc
  have hW : IsConnected (φ '' standardAnnulus) :=
    isConnected_standardAnnulus.image _ hφs.continuous.continuousOn
  have hWcl : IsClosed (φ '' standardAnnulus) :=
    (isCompact_standardAnnulus.image hφs.continuous).isClosed
  have hCW : ∀ i, Disjoint (band b i) (φ '' standardAnnulus) := by
    intro i
    rw [Set.disjoint_left]
    intro x hx hx'
    have hxL : x ∈ (L : Set M) := by
      rw [hLc, bandSet_eq_iUnion]
      exact mem_iUnion.mpr ⟨i, hx⟩
    exact Set.disjoint_left.mp hdisj (image_mono standardAnnulus_subset_standardBall hx') hxL
  have hcount := FinitePieces.card_connectedComponents_union (C := band b)
    hb.isConnected_band (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band
    hW hWcl hCW
  rw [hn]
  unfold FramedLink.numComponentsB
  rw [hL', hLc, bandSet_eq_iUnion, hcount, Nat.card_fin]

namespace SkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The augmentation of the Kauffman bracket skein module.**  If `A ^ 3 = -1`, the function
sending a framed link with `k` components to `(A + A⁻¹) ^ k` satisfies both skein relations, for
every Hausdorff oriented manifold `M`; it induces a linear map from the skein module to the ring
of coefficients. -/
def augmentation [T2Space M] (hA : (A : R) ^ 3 = -1) : SkeinModule o R A →ₗ[R] R :=
  lift o R A (fun L => ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB)
    (fun L L' h => by rw [h.numComponents_eq])
    (fun Lp L0 Li h => by
      have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hb := RelatorFunctional.inv_eq_neg_sq hab hA
      simp only [smul_eq_mul]
      rcases h.numComponents_cases with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
      · rw [← h0, show Li.numComponentsB = L0.numComponentsB by omega]
        ring
      · rw [h0, hi]
        linear_combination
          (-((A : R) + ((A⁻¹ : Rˣ) : R)) ^ Lp.numComponentsB) * hab -
            ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ Lp.numComponentsB * hb
      · rw [h0, hi]
        linear_combination
          (((A : R) + ((A⁻¹ : Rˣ) : R)) ^ Lp.numComponentsB * ((A : R) - 1)) * hab -
            (((A : R) + ((A⁻¹ : Rˣ) : R)) ^ Lp.numComponentsB * ((A⁻¹ : Rˣ) : R)) * hb)
    (fun L L' h => by
      have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hl := RelatorFunctional.loop_value_eq hab hA
      simp only [smul_eq_mul]
      rw [h.numComponentsB]
      linear_combination (-((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB) * hl)

/-- The augmentation sends the class of a framed link with `k` components to `(A + A⁻¹) ^ k`. -/
theorem augmentation_mk [T2Space M] (hA : (A : R) ^ 3 = -1) (L : FramedLink I M) :
    augmentation o R A hA (mk o R A L) = ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB :=
  lift_mk o R A _ _ _ _ L

/-- The augmentation sends the class of the empty link to `1`. -/
theorem augmentation_mk_empty [T2Space M] (hA : (A : R) ^ 3 = -1) :
    augmentation o R A hA (mk o R A ∅) = 1 := by
  rw [augmentation_mk, FramedLink.numComponents_empty, pow_zero]

/-- If `A ^ 3 = -1`, the multiples of the class of the empty link form a copy of the ring of
coefficients inside the skein module of any Hausdorff oriented manifold. -/
theorem smul_mk_empty_injective [T2Space M] (hA : (A : R) ^ 3 = -1) :
    Function.Injective fun r : R => r • mk o R A (∅ : FramedLink I M) := by
  intro r s h
  have := congrArg (augmentation o R A hA) h
  simpa [augmentation_mk_empty] using this

/-- **The empty link is not zero.**  If the ring of coefficients `R` has a nontrivial algebra
`R'` in which the image of `A` has cube `-1` (for instance a quotient of `R` in which
`A ^ 3 = -1`), the class of the empty link in the skein module of any Hausdorff oriented
manifold is not zero.  In particular the skein module is not the zero module. -/
theorem mk_empty_ne_zero_of_algebra [T2Space M] (R' : Type*) [CommRing R'] [Algebra R R']
    [Nontrivial R'] (hA : (algebraMap R R' (A : R)) ^ 3 = -1) :
    mk o R A (∅ : FramedLink I M) ≠ 0 := by
  intro h
  have h1 := baseChangeEquiv_tmul_mk o R A R' 1 (∅ : FramedLink I M)
  rw [h, TensorProduct.tmul_zero, map_zero, one_smul] at h1
  have hA' : ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 3 = -1 := hA
  have h2 := augmentation_mk_empty o R' (Units.map (algebraMap R R' : R →* R') A) hA'
  rw [← h1, map_zero] at h2
  exact zero_ne_one h2

end SkeinModule


namespace SkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- Framed links are told apart in the skein module by their numbers of components, as far as the
powers of `A + A⁻¹` tell these numbers apart in an algebra `R'` over the ring of coefficients in
which the image of `A` has cube `-1`. -/
theorem mk_ne_mk_of_pow_ne [T2Space M] (R' : Type*) [CommRing R'] [Algebra R R']
    (hA : (algebraMap R R' (A : R)) ^ 3 = -1) {L L' : FramedLink I M}
    (h : (algebraMap R R' (A : R) + algebraMap R R' ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB ≠
      (algebraMap R R' (A : R) + algebraMap R R' ((A⁻¹ : Rˣ) : R)) ^ L'.numComponentsB) :
    mk o R A L ≠ mk o R A L' := by
  intro hLL
  have h1 := baseChangeEquiv_tmul_mk o R A R' 1 L
  have h2 := baseChangeEquiv_tmul_mk o R A R' 1 L'
  rw [hLL, h2, one_smul, one_smul] at h1
  have hA' : ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 3 = -1 := hA
  have h3 := congrArg (augmentation o R' (Units.map (algebraMap R R' : R →* R') A) hA') h1
  rw [augmentation_mk, augmentation_mk] at h3
  apply h
  simpa [← map_inv] using h3.symm

/-- Over Laurent polynomials, at `A = T`, the class of the empty link in the skein module of any
Hausdorff oriented manifold is not zero. -/
theorem mk_empty_ne_zero_laurent [T2Space M] (k : Type*) [CommRing k] [Nontrivial k]
    (A : (LaurentPolynomial k)ˣ) (hA : (A : LaurentPolynomial k) = LaurentPolynomial.T 1) :
    mk o (LaurentPolynomial k) A (∅ : FramedLink I M) ≠ 0 := by
  let _ : Algebra (LaurentPolynomial k) k :=
    (LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ)).toAlgebra
  refine mk_empty_ne_zero_of_algebra o (LaurentPolynomial k) A k ?_
  change (LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ) (A : LaurentPolynomial k)) ^ 3 = -1
  rw [hA, LaurentPolynomial.eval₂_T]
  simp only [zpow_one, Units.val_neg, Units.val_one]
  ring

/-- A framed link is not zero in the skein module, as long as the power of `A + A⁻¹` given by its
number of components is not zero in an algebra `R'` over the ring of coefficients in which the
image of `A` has cube `-1`. -/
theorem mk_ne_zero_of_pow_ne_zero [T2Space M] (R' : Type*) [CommRing R'] [Algebra R R']
    (hA : (algebraMap R R' (A : R)) ^ 3 = -1) {L : FramedLink I M}
    (h : (algebraMap R R' (A : R) + algebraMap R R' ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB ≠ 0) :
    mk o R A L ≠ 0 := by
  intro hL
  have h1 := baseChangeEquiv_tmul_mk o R A R' 1 L
  rw [hL, TensorProduct.tmul_zero, map_zero, one_smul] at h1
  have hA' : ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 3 = -1 := hA
  have h3 := congrArg (augmentation o R' (Units.map (algebraMap R R' : R →* R') A) hA') h1
  rw [augmentation_mk, map_zero] at h3
  apply h
  simpa [← map_inv] using h3.symm

/-- Over Laurent polynomials with coefficients in a ring of characteristic zero, at `A = T`, the
class of a framed link in the skein module of any Hausdorff oriented manifold is not zero. -/
theorem mk_ne_zero_laurent [T2Space M] {k : Type*} [CommRing k] [CharZero k]
    (A : (LaurentPolynomial k)ˣ)
    (hA : (A : LaurentPolynomial k) = LaurentPolynomial.T 1) (L : FramedLink I M) :
    mk o (LaurentPolynomial k) A L ≠ 0 := by
  let _ : Algebra (LaurentPolynomial k) k :=
    (LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ)).toAlgebra
  have hinv :
      ((A⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = LaurentPolynomial.T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hA, ← LaurentPolynomial.T_add]
    simp
  have e1 : algebraMap (LaurentPolynomial k) k (A : LaurentPolynomial k) = -1 := by
    change LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ) (A : LaurentPolynomial k) = -1
    rw [hA, LaurentPolynomial.eval₂_T]
    simp
  have e2 : algebraMap (LaurentPolynomial k) k
      ((A⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = -1 := by
    change LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ) _ = -1
    rw [hinv, LaurentPolynomial.eval₂_T]
    simp
  refine mk_ne_zero_of_pow_ne_zero o (LaurentPolynomial k) A k (by rw [e1]; ring) ?_
  rw [e1, e2]
  have h2 : ((-1 : k) + -1) = ((-2 : ℤ) : k) := by push_cast; ring
  rw [h2, ← Int.cast_pow, Ne, Int.cast_eq_zero]
  exact pow_ne_zero _ (by norm_num)

/-- Over Laurent polynomials with coefficients in a ring of characteristic zero, at `A = T`,
framed links with different numbers of components have different classes in the skein module of
any Hausdorff oriented manifold. -/
theorem mk_ne_mk_laurent [T2Space M] {k : Type*} [CommRing k] [CharZero k]
    (A : (LaurentPolynomial k)ˣ)
    (hA : (A : LaurentPolynomial k) = LaurentPolynomial.T 1) {L L' : FramedLink I M}
    (h : L.numComponentsB ≠ L'.numComponentsB) :
    mk o (LaurentPolynomial k) A L ≠ mk o (LaurentPolynomial k) A L' := by
  let _ : Algebra (LaurentPolynomial k) k :=
    (LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ)).toAlgebra
  have hinv :
      ((A⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = LaurentPolynomial.T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hA, ← LaurentPolynomial.T_add]
    simp
  have e1 : algebraMap (LaurentPolynomial k) k (A : LaurentPolynomial k) = -1 := by
    change LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ) (A : LaurentPolynomial k) = -1
    rw [hA, LaurentPolynomial.eval₂_T]
    simp
  have e2 : algebraMap (LaurentPolynomial k) k
      ((A⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = -1 := by
    change LaurentPolynomial.eval₂ (RingHom.id k) (-1 : kˣ) _ = -1
    rw [hinv, LaurentPolynomial.eval₂_T]
    simp
  refine mk_ne_mk_of_pow_ne o (LaurentPolynomial k) A k (by rw [e1]; ring) ?_
  rw [e1, e2]
  intro hpow
  apply h
  have h2 : ((-1 : k) + -1) = ((-2 : ℤ) : k) := by push_cast; ring
  rw [h2, ← Int.cast_pow, ← Int.cast_pow] at hpow
  have := congrArg Int.natAbs (Int.cast_injective hpow)
  rw [Int.natAbs_pow, Int.natAbs_pow] at this
  exact Nat.pow_right_injective (le_refl 2) this

end SkeinModule

end Skein
