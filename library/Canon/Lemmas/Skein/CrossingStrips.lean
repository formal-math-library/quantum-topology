/-
The outside part of a band link around a crossing, as a strip system.
-/
import Canon.Lemmas.Skein.StripSystem
import Canon.Lemmas.Skein.Augmentation

/-!
# The strip system of a crossing

Let a framed link of a manifold, swept out by a band family `b`, meet a coordinate cube
`φ '' standardBall` in the image of the standard crossing, the two bands of the crossing being
pieces of bands of `b` run through lengthwise.  Then the part of the link outside the cube is a
strip system in the sense of `Skein.IsStripSystem`: the bands which do not pass through the cube,
and two strips, the pieces outside the cube of the band or of the two bands through the crossing.

## Main results

* `Skein.IsBandFamily.exists_isStripSystem_of_outside`: the general construction, for two
  lengthwise pieces `u ↦ b (i k) (p k + ℓ k * u, t)` of bands which cover the part outside the
  cube of their bands and meet the cube in their ends only.
* `Skein.exists_isStripSystem_of_ne`: the two strands of the crossing lie on two different bands.
* `Skein.exists_isStripSystem_of_eq`: the two strands lie on the same band.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- The lengthwise piece of a band over `[p, p + ℓ]`, parametrised by the rectangle
`[0, 1] × [-1, 1]` through `(u, t) ↦ b i (p + ℓ * u, t)`. -/
theorem image_affine_eq_strip (b : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (fun q : ℝ × ℝ => b i (p + ℓ * q.1, q.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      strip b i p (p + ℓ) := by
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have h1 : 0 ≤ ℓ * u := mul_nonneg hℓ.le hu.1
    have h2 : ℓ * u ≤ ℓ := by nlinarith [hu.2]
    exact ⟨(p + ℓ * u, t), ⟨⟨by linarith, by linarith⟩, ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht⟩, rfl⟩
    refine ⟨((s - p) / ℓ, t), ⟨⟨div_nonneg (by linarith) hℓ.le, ?_⟩, ht⟩, ?_⟩
    · rw [div_le_one hℓ]
      linarith
    · have h1 : p + ℓ * ((s - p) / ℓ) = s := by
        field_simp
        ring
      simp only [h1]

namespace IsBandFamily

/-- A lengthwise piece of a band which is shorter than a full turn is embedded: the map
`(u, t) ↦ b i (p + ℓ * u, t)` is injective on the rectangle `[0, 1] × [-1, 1]` if `0 < ℓ < 1`. -/
theorem injOn_affine (hb : IsBandFamily I b) (i : Fin n) (p : ℝ) {ℓ : ℝ} (h0 : 0 < ℓ)
    (h1 : ℓ < 1) :
    InjOn (fun q : ℝ × ℝ => b i (p + ℓ * q.1, q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨u, t⟩ ⟨hu, ht⟩ ⟨u', t'⟩ ⟨hu', ht'⟩ h
  obtain ⟨-, htt, k, hk⟩ := hb.2.2.2.1 i i _ t _ t' (abs_le.mpr ht) (abs_le.mpr ht') h
  have h2 : 0 ≤ ℓ * u := mul_nonneg h0.le hu.1
  have h3 : ℓ * u ≤ ℓ := by nlinarith [hu.2]
  have h4 : 0 ≤ ℓ * u' := mul_nonneg h0.le hu'.1
  have h5 : ℓ * u' ≤ ℓ := by nlinarith [hu'.2]
  have hk1 : (k : ℝ) < 1 := by linarith
  have hk2 : (-1 : ℝ) < k := by linarith
  have hk1' : k < 1 := by exact_mod_cast hk1
  have hk2' : -1 < k := by exact_mod_cast hk2
  have hk0 : k = 0 := by omega
  subst hk0
  have h6 : ℓ * u' = ℓ * u := by
    push_cast at hk
    linarith
  have h7 : u' = u := mul_left_cancel₀ h0.ne' h6
  exact Prod.ext h7.symm htt

/-- A lengthwise piece of a band over `[p, p + ℓ]` which fills a gap between two consecutive
integer translates of `[a, a']` meets the piece over `[a, a']` only in its two ends: a point
`b i (p + ℓ * u, t)`, with `u` in `[0, 1]`, of the piece over `[a, a']` has `u = 0` or `u = 1`. -/
theorem eq_zero_or_eq_one_of_mem_strip (hb : IsBandFamily I b) (i : Fin n) {p ℓ a a' : ℝ} {m : ℤ}
    (hℓ : 0 < ℓ) (h1 : a' + m ≤ p) (h2 : p + ℓ ≤ a + m + 1) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (h : b i (p + ℓ * u, t) ∈ strip b i a a') : u = 0 ∨ u = 1 := by
  obtain ⟨⟨s', t'⟩, ⟨⟨hs1, hs2⟩, ht'⟩, h⟩ := h
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i i s' t' (p + ℓ * u) t (abs_le.mpr ht') (abs_le.mpr ht) h
  have h3 : 0 ≤ ℓ * u := mul_nonneg hℓ.le hu.1
  have h4 : ℓ * u ≤ ℓ := by nlinarith [hu.2]
  have hk1 : (m : ℝ) ≤ k := by linarith
  have hk2 : (k : ℝ) ≤ m + 1 := by linarith
  have hk1' : m ≤ k := by exact_mod_cast hk1
  have hk2' : k ≤ m + 1 := by exact_mod_cast hk2
  rcases eq_or_lt_of_le hk1' with rfl | hlt
  · left
    have h5 : ℓ * u = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 hℓ.ne'
    · exact h6
  · right
    have hkm : k = m + 1 := by omega
    subst hkm
    push_cast at hk
    have h5 : ℓ * u = ℓ * 1 := by linarith
    exact mul_left_cancel₀ hℓ.ne' h5

/-- If two lengthwise pieces of a band, over `[a₁, a₁']` and over `[a₂, a₂']`, are disjoint, the
second interval can be translated by an integer into the gap left by the first in one full
turn. -/
theorem exists_int_shift_of_disjoint (hb : IsBandFamily I b) (i : Fin n) {a₁ a₁' a₂ a₂' : ℝ}
    (h1 : a₁ ≤ a₁') (h2 : a₂ ≤ a₂') (hd : Disjoint (strip b i a₁ a₁') (strip b i a₂ a₂')) :
    ∃ k : ℤ, a₁' < a₂ + k ∧ a₂' + k < a₁ + 1 := by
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
    have hx2 : b i (a₂, 0) ∈ strip b i a₂ a₂' := ⟨(a₂, 0), ⟨⟨le_rfl, h2⟩, h0⟩, rfl⟩
    have hx1 : b i (a₂, 0) ∈ strip b i a₁ a₁' := by
      refine ⟨(a₁ + Int.fract (a₂ - a₁), 0), ⟨⟨by linarith, by linarith⟩, h0⟩, ?_⟩
      rw [← hfl]
      exact hb.apply_add_int i a₂ 0 _
    exact Set.disjoint_left.mp hd hx1 hx2
  · by_contra hcon
    have hx1 : b i (a₁, 0) ∈ strip b i a₁ a₁' := ⟨(a₁, 0), ⟨⟨le_rfl, h1⟩, h0⟩, rfl⟩
    have hx2 : b i (a₁, 0) ∈ strip b i a₂ a₂' := by
      refine ⟨(a₁ + ((1 + ⌊a₂ - a₁⌋ : ℤ) : ℝ), 0), ⟨⟨?_, ?_⟩, h0⟩, hb.apply_add_int i a₁ 0 _⟩
      · have := hfl
        push_cast at this ⊢
        linarith
      · push_cast at hcon ⊢
        linarith
    exact Set.disjoint_left.mp hd hx1 hx2

/-- The bands of a band family whose index satisfies a given condition form a band family, which
sweeps out the union of these bands. -/
theorem exists_subfamily (hb : IsBandFamily I b) (q : Fin n → Prop) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M), IsBandFamily I bZ ∧
      bandSet bZ = ⋃ j ∈ {j | q j}, band b j := by
  classical
  let e := Fintype.equivFin {j : Fin n // q j}
  refine ⟨Fintype.card {j : Fin n // q j}, fun k => b (e.symm k).1,
    hb.reindex (σ := fun k => (e.symm k).1) (Subtype.val_injective.comp e.symm.injective), ?_⟩
  rw [bandSet_eq_iUnion]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(e.symm k).1, (e.symm k).2, hk⟩
  · rintro ⟨j, hj, hx⟩
    refine ⟨e ⟨j, hj⟩, ?_⟩
    show x ∈ band b (e.symm (e ⟨j, hj⟩)).1
    rw [Equiv.symm_apply_apply]
    exact hx

/-- A piece of a band which is the image of a rectangle `[-3, 3] × [-1, 1]` of a standard
picture, run through with positive speed `c`, is shorter than a full turn: `6 * c < 1`. -/
theorem six_mul_lt_one (hb : IsBandFamily I b) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : InjOn φ standardBall) {τ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hτ : Injective τ)
    (hτC : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, τ q ∈ standardBall) {i : Fin n}
    {t₀ c e : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * x, e * s) = φ (τ (x, s))) :
    6 * c < 1 := by
  by_contra hcon
  have h6 : 1 ≤ 6 * c := not_lt.mp hcon
  have hinv : 1 / c ≤ 6 := by
    rw [div_le_iff₀ hc]
    linarith
  have hinvpos : 0 < 1 / c := by positivity
  have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hx' : -3 + 1 / c ∈ Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : b i (t₀ + c * (-3 + 1 / c), e * 0) = b i (t₀ + c * (-3), e * 0) := by
    have h1 := hb.2.1 i (t₀ + c * (-3)) (e * 0)
    rw [← h1]
    congr 2
    field_simp
    ring
  rw [h _ hx' 0 h0, h _ hm3 0 h0] at key
  have h2 := congrArg Prod.fst (hτ (hφ (hτC _ ⟨hx', h0⟩) (hτC _ ⟨hm3, h0⟩) key))
  simp only at h2
  linarith

end IsBandFamily

omit [TopologicalSpace M] in
/-- The image of a rectangle `[-3, 3] × [-1, 1]` of a standard picture which is a piece of the
band `b i` run through with positive speed `c`, starting from the parameter `t₀` at the middle,
is the lengthwise piece of the band over `[t₀ - 3 * c, t₀ + 3 * c]`. -/
theorem image_image_eq_strip {φ : EuclideanSpace ℝ (Fin 3) → M}
    {τ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} {t₀ c e : ℝ} (hc : 0 < c)
    (he : e = 1 ∨ e = -1)
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * x, e * s) = φ (τ (x, s))) :
    φ '' (τ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) = strip b i (t₀ - 3 * c) (t₀ + 3 * c) := by
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    rcases he with rfl | rfl
    · rw [one_mul]
      exact hs
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hee : ∀ s : ℝ, e * (e * s) = s := by
    intro s
    rcases he with rfl | rfl <;> ring
  ext z
  constructor
  · rintro ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩
    have h1 : -(3 * c) ≤ c * x := by nlinarith [hx.1]
    have h2 : c * x ≤ 3 * c := by nlinarith [hx.2]
    exact ⟨(t₀ + c * x, e * s), ⟨⟨by linarith, by linarith⟩, hes s hs⟩, h x hx s hs⟩
  · rintro ⟨⟨r, s⟩, ⟨⟨hr1, hr2⟩, hs⟩, rfl⟩
    have hx : (r - t₀) / c ∈ Icc (-3 : ℝ) 3 := by
      constructor
      · rw [le_div_iff₀ hc]
        linarith
      · rw [div_le_iff₀ hc]
        linarith
    refine ⟨τ ((r - t₀) / c, e * s), ⟨_, ⟨hx, hes s hs⟩, rfl⟩, ?_⟩
    rw [← h _ hx _ (hes s hs), hee]
    have h1 : t₀ + c * ((r - t₀) / c) = r := by
      field_simp
      ring
    simp only [h1]

/-- The long edges of a lengthwise piece of a band, parametrised affinely, are twice continuously
differentiable. -/
theorem IsBandFamily.contMDiff_affine (hb : IsBandFamily I b) (i : Fin n) (p ℓ τ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I 2 fun v : ℝ => b i (p + ℓ * v, τ) :=
  ((hb.1 i).of_le (WithTop.coe_le_coe.2 le_top)).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const).contMDiff

/-- **The strip system of two lengthwise pieces of bands.**  Let `b` be a band family of a
manifold and `φ '' standardBall` a coordinate cube.  Let two lengthwise pieces of bands
be given, the piece of the band `b (i k)` over `[p k, p k + ℓ k]` for `k = 0, 1`, each shorter
than a full turn, such that: the bands other than `b (i 0)` and `b (i 1)` miss the cube; the part
outside the cube of the bands `b (i 0)` and `b (i 1)` lies on the two pieces; the two pieces are
disjoint; and each piece meets the cube only in its two ends, which are the images under `φ` of
the paths `a k` and `c k`.  Then the other bands and the two pieces, parametrised by
`(u, t) ↦ b (i k) (p k + ℓ k * u, t)`, form a strip system, which is the part of the link
outside the cube. -/
theorem IsBandFamily.exists_isStripSystem_of_outside (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hinj : InjOn φ standardBall) (i : Fin 2 → Fin n) (p ℓ : Fin 2 → ℝ)
    (a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) (hℓ0 : ∀ k, 0 < ℓ k) (hℓ1 : ∀ k, ℓ k < 1)
    (hother : ∀ j, j ≠ i 0 → j ≠ i 1 → Disjoint (band b j) (φ '' standardBall))
    (hcover : ∀ k, band b (i k) \ φ '' standardBall ⊆
      strip b (i 0) (p 0) (p 0 + ℓ 0) ∪ strip b (i 1) (p 1) (p 1 + ℓ 1))
    (hdisj : Disjoint (strip b (i 0) (p 0) (p 0 + ℓ 0)) (strip b (i 1) (p 1) (p 1 + ℓ 1)))
    (hmeet : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      b (i k) (p k + ℓ k * u, t) ∈ φ '' standardBall → u = 0 ∨ u = 1)
    (hstart : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, b (i k) (p k, t) = φ (a k t))
    (hstop : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, b (i k) (p k + ℓ k, t) = φ (c k t)) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M),
      IsStripSystem I φ bZ S a c ∧
      bandSet b \ φ '' standardBall =
        (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall := by
  obtain ⟨m, bZ, hbZ, hset⟩ := hb.exists_subfamily fun j => j ≠ i 0 ∧ j ≠ i 1
  let S : Fin 2 → ℝ × ℝ → M := fun k q => b (i k) (p k + ℓ k * q.1, q.2)
  have himg : ∀ k, S k '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      strip b (i k) (p k) (p k + ℓ k) := fun k => image_affine_eq_strip b (i k) (p k) (hℓ0 k)
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion _ j
  refine ⟨m, bZ, S, ⟨hφ, hinj, hbZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hset, Set.disjoint_left]
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (hother j hj.1 hj.2) hxj
  · intro k
    exact ((hb.continuous (i k)).comp (by fun_prop)).continuousOn
  · intro k
    exact hb.injOn_affine (i k) (p k) (hℓ0 k) (hℓ1 k)
  · rw [himg 0, himg 1]
    exact hdisj
  · intro k
    rw [himg k, hset, Set.disjoint_left]
    intro x hx hx'
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx'
    have hjk : j ≠ i k := by
      fin_cases k
      · exact hj.1
      · exact hj.2
    exact Set.disjoint_left.mp (hb.pairwise_disjoint_band hjk) hxj (strip_subset_band _ _ _ _ hx)
  · intro k u hu t ht hx
    exact hmeet k u hu t ht hx
  · intro k
    exact hb.contMDiff_affine (i k) (p k) (ℓ k) 1
  · intro k
    exact hb.contMDiff_affine (i k) (p k) (ℓ k) (-1)
  · intro k t ht
    show b (i k) (p k + ℓ k * 0, t) = φ (a k t)
    rw [mul_zero, add_zero]
    exact hstart k t ht
  · intro k t ht
    show b (i k) (p k + ℓ k * 1, t) = φ (c k t)
    rw [mul_one]
    exact hstop k t ht
  · rw [himg 0, himg 1, hset]
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      refine ⟨?_, hxB⟩
      rw [bandSet_eq_iUnion] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      by_cases h0 : j = i 0
      · rw [h0] at hj
        exact Or.inr (hcover 0 ⟨hj, hxB⟩)
      by_cases h1 : j = i 1
      · rw [h1] at hj
        exact Or.inr (hcover 1 ⟨hj, hxB⟩)
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, ⟨h0, h1⟩, hj⟩)
    · rintro ⟨hx | hx | hx, hxB⟩
      · obtain ⟨j, -, hxj⟩ := mem_iUnion₂.mp hx
        exact ⟨hsub j hxj, hxB⟩
      · exact ⟨hsub _ (strip_subset_band _ _ _ _ hx), hxB⟩
      · exact ⟨hsub _ (strip_subset_band _ _ _ _ hx), hxB⟩

/-- **The strip system of the two gaps between two pieces of one band.**  Let the link
`bandSet b` meet the cube `φ '' standardBall` in two lengthwise pieces of the band `b i`, over
`[a₁, a₁']` and over `[a₂, a₂']`, where `a₁ < a₁' < a₂ < a₂' < a₁ + 1`.  Then the part of the link
outside the cube is a strip system: the other bands, the piece of `b i` over `[a₂', a₁ + 1]` and
the piece over `[a₁', a₂]`.  The ends of these two strips are the images under `φ` of any paths
`a 0`, `c 0`, `a 1`, `c 1` which parametrise the cross-sections of the band at `a₂'`, `a₁ + 1`,
`a₁'` and `a₂`. -/
theorem IsBandFamily.exists_isStripSystem_of_gaps (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hinj : InjOn φ standardBall) {i : Fin n} {a₁ a₁' a₂ a₂' : ℝ} (h0 : a₁ < a₁')
    (h1 : a₁' < a₂) (h3 : a₂ < a₂') (h2 : a₂' < a₁ + 1)
    (hP : bandSet b ∩ φ '' standardBall = strip b i a₁ a₁' ∪ strip b i a₂ a₂')
    (a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3))
    (hs0 : ∀ t ∈ Icc (-1 : ℝ) 1, b i (a₂', t) = φ (a 0 t))
    (hs1 : ∀ t ∈ Icc (-1 : ℝ) 1, b i (a₁', t) = φ (a 1 t))
    (he0 : ∀ t ∈ Icc (-1 : ℝ) 1, b i (a₁ + 1, t) = φ (c 0 t))
    (he1 : ∀ t ∈ Icc (-1 : ℝ) 1, b i (a₂, t) = φ (c 1 t)) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M),
      IsStripSystem I φ bZ S a c ∧
      bandSet b \ φ '' standardBall =
        (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall := by
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion _ j
  have hband : ∀ (s t : ℝ), t ∈ Icc (-1 : ℝ) 1 → b i (s, t) ∈ band b i :=
    fun s t ht => ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
  obtain ⟨hout, -, -, hd⟩ := outside_of_eq hb hP h0 h1 h3 h2
  have hE0 : a₂' + (a₁ + 1 - a₂') = a₁ + 1 := by ring
  have hE1 : a₁' + (a₂ - a₁') = a₂ := by ring
  have hcov : band b i \ φ '' standardBall ⊆
      strip b i a₂' (a₂' + (a₁ + 1 - a₂')) ∪ strip b i a₁' (a₁' + (a₂ - a₁')) := by
    rintro x ⟨hx, hxB⟩
    rw [hE0, hE1]
    rcases hout ⟨hsub i hx, hxB⟩ with h | h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact absurd hx (Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2) hj)
    · exact Or.inr h
    · exact Or.inl h
  refine hb.exists_isStripSystem_of_outside hφ hinj ![i, i] ![a₂', a₁']
    ![a₁ + 1 - a₂', a₂ - a₁'] a c (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) ?_ (Fin.forall_fin_two.mpr ⟨hcov, hcov⟩) ?_
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (Fin.forall_fin_two.mpr ⟨hs0, hs1⟩)
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show 0 < a₁ + 1 - a₂'
    linarith
  · show 0 < a₂ - a₁'
    linarith
  · show a₁ + 1 - a₂' < 1
    linarith
  · show a₂ - a₁' < 1
    linarith
  · intro j hj0 hj1
    exact disjoint_band_ball hb hP hj0 hj1
  · show Disjoint (strip b i a₂' (a₂' + (a₁ + 1 - a₂'))) (strip b i a₁' (a₁' + (a₂ - a₁')))
    rw [hE0, hE1]
    exact hd.symm
  · intro u hu t ht hx
    have hxP : b i (a₂' + (a₁ + 1 - a₂') * u, t) ∈ bandSet b ∩ φ '' standardBall :=
      ⟨hsub i (hband _ t ht), hx⟩
    rw [hP] at hxP
    rcases hxP with h | h
    · exact hb.eq_zero_or_eq_one_of_mem_strip i (m := 0) (by linarith) (by simp; linarith)
        (by simp) hu ht h
    · exact hb.eq_zero_or_eq_one_of_mem_strip i (m := 0) (by linarith) (by simp)
        (by simp; linarith) hu ht h
  · intro u hu t ht hx
    have hxP : b i (a₁' + (a₂ - a₁') * u, t) ∈ bandSet b ∩ φ '' standardBall :=
      ⟨hsub i (hband _ t ht), hx⟩
    rw [hP] at hxP
    rcases hxP with h | h
    · exact hb.eq_zero_or_eq_one_of_mem_strip i (m := 0) (by linarith) (by simp)
        (by simp; linarith) hu ht h
    · exact hb.eq_zero_or_eq_one_of_mem_strip i (m := -1) (by linarith)
        (by push_cast; linarith) (by push_cast; linarith) hu ht h
  · intro t ht
    show b i (a₂' + (a₁ + 1 - a₂'), t) = φ (c 0 t)
    rw [hE0]
    exact he0 t ht
  · intro t ht
    show b i (a₁' + (a₂ - a₁'), t) = φ (c 1 t)
    rw [hE1]
    exact he1 t ht

/-- **The strip system of a crossing of two different bands.**  Let `b` be a band family of a
manifold and `φ` a smooth map, injective on the standard ball, such that the link
`bandSet b` meets the cube `φ '' standardBall` in the image of the standard crossing, the upper
band being a piece of the band `b io` run through forwards (`b io (t₁ + c₁ * x, s)` is
`φ (overStrip (x, s))` with `c₁ > 0`) and the lower band a piece of another band `b iu`
(`b iu (t₂ + c₂ * y, σ * s)` is `φ (underStrip (y, s))` with `c₂ > 0` and a sign `σ`).  Then the
part of the link outside the cube is a strip system: the bands other than `b io` and `b iu`, the
rest of the band `b io`, which is a strip from the east side of the cube to its west side, and the
rest of the band `b iu`, a strip from the north side to the south side. -/
theorem exists_isStripSystem_of_ne (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hinj : InjOn φ standardBall) {io iu : Fin n} {t₁ c₁ t₂ c₂ σ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hσ : σ = 1 ∨ σ = -1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, σ * s) = φ (underStrip (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hne : io ≠ iu) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M),
      IsStripSystem I φ bZ S ![fun t => overStrip (3, t), fun t => underStrip (3, σ * t)]
        ![fun t => overStrip (-3, t), fun t => underStrip (-3, σ * t)] ∧
      bandSet b \ φ '' standardBall =
        (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall := by
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)) := fun x hx s hs => by
    rw [one_mul]
    exact hover x hx s hs
  have h6₁ : 6 * c₁ < 1 := hb.six_mul_lt_one hinj overStrip_injective
    (fun q hq => overStrip_mem_standardBall hq) hc₁ hover'
  have h6₂ : 6 * c₂ < 1 := hb.six_mul_lt_one hinj underStrip_injective
    (fun q hq => underStrip_mem_standardBall hq) hc₂ hunder
  have hI₁ := image_image_eq_strip hc₁ (Or.inl rfl) hover'
  have hI₂ := image_image_eq_strip hc₂ hσ hunder
  have hP' : bandSet b ∩ φ '' standardBall =
      strip b io (t₁ - 3 * c₁) (t₁ + 3 * c₁) ∪ strip b iu (t₂ - 3 * c₂) (t₂ + 3 * c₂) := by
    rw [hP, crossingTangle_inter_standardBall, image_union, hI₁, hI₂]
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
    show b io (t₁ + 3 * c₁, t) = φ (overStrip (3, t))
    rw [← hover 3 h3 t ht, mul_comm c₁ 3]
  · intro t ht
    show b iu (t₂ + 3 * c₂, t) = φ (underStrip (3, σ * t))
    rw [← hunder 3 h3 (σ * t) (hσt t ht), hσσ, mul_comm c₂ 3]
  · intro t ht
    show b io (t₁ + 3 * c₁ + (1 - 6 * c₁), t) = φ (overStrip (-3, t))
    rw [← hover (-3) hm3 t ht, ← hb.2.1 io (t₁ + c₁ * -3) t]
    congr 2
    ring
  · intro t ht
    show b iu (t₂ + 3 * c₂ + (1 - 6 * c₂), t) = φ (underStrip (-3, σ * t))
    rw [← hunder (-3) hm3 (σ * t) (hσt t ht), hσσ, ← hb.2.1 iu (t₂ + c₂ * -3) t]
    congr 2
    ring

/-- **The strip system of a crossing of a band with itself.**  Let `b` be a band family of a
manifold and `φ` a smooth map, injective on the standard ball, such that the link
`bandSet b` meets the cube `φ '' standardBall` in the image of the standard crossing, both bands
of the crossing being pieces of the same band `b i` run through forwards
(`b i (t₁ + c₁ * x, s)` is `φ (overStrip (x, s))` with `c₁ > 0`, and `b i (t₂ + c₂ * y, σ * s)` is
`φ (underStrip (y, s))` with `c₂ > 0` and a sign `σ`).  Then the part of the link outside the cube
is a strip system: the other bands, and the two pieces of the band `b i` outside the cube, of
which the first is a strip from the north side of the cube to its west side and the second a
strip from the east side to the south side. -/
theorem exists_isStripSystem_of_eq (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hinj : InjOn φ standardBall) {i : Fin n} {t₁ c₁ t₂ c₂ σ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hσ : σ = 1 ∨ σ = -1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, σ * s) = φ (underStrip (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (S : Fin 2 → ℝ × ℝ → M),
      IsStripSystem I φ bZ S ![fun t => underStrip (3, σ * t), fun t => overStrip (3, t)]
        ![fun t => overStrip (-3, t), fun t => underStrip (-3, σ * t)] ∧
      bandSet b \ φ '' standardBall =
        (bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) \ φ '' standardBall := by
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)) := fun x hx s hs => by
    rw [one_mul]
    exact hover x hx s hs
  have hI₁ := image_image_eq_strip hc₁ (Or.inl rfl) hover'
  have hI₂ := image_image_eq_strip hc₂ hσ hunder
  -- the two pieces inside the cube are disjoint
  have hd : Disjoint (strip b i (t₁ - 3 * c₁) (t₁ + 3 * c₁))
      (strip b i (t₂ - 3 * c₂) (t₂ + 3 * c₂)) := by
    rw [← hI₁, ← hI₂, Set.disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, h⟩
    exact overStrip_ne_underStrip hq.2
      (hinj (overStrip_mem_standardBall hq) (underStrip_mem_standardBall hq') h.symm)
  obtain ⟨k, hk1, hk2⟩ := hb.exists_int_shift_of_disjoint i (by linarith) (by linarith) hd
  have hP' : bandSet b ∩ φ '' standardBall = strip b i (t₁ - 3 * c₁) (t₁ + 3 * c₁) ∪
      strip b i (t₂ - 3 * c₂ + k) (t₂ + 3 * c₂ + k) := by
    rw [hP, crossingTangle_inter_standardBall, image_union, hI₁, hI₂, hb.strip_add_int]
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
    show b i (t₂ + 3 * c₂ + k, t) = φ (underStrip (3, σ * t))
    rw [← hunder 3 h3 (σ * t) (hσt t ht), hσσ, ← hb.apply_add_int i (t₂ + c₂ * 3) t k]
    congr 2
    ring
  · intro t ht
    show b i (t₁ + 3 * c₁, t) = φ (overStrip (3, t))
    rw [← hover 3 h3 t ht, mul_comm c₁ 3]
  · intro t ht
    show b i (t₁ - 3 * c₁ + 1, t) = φ (overStrip (-3, t))
    rw [← hover (-3) hm3 t ht, ← hb.2.1 i (t₁ + c₁ * -3) t]
    congr 2
    ring
  · intro t ht
    show b i (t₂ - 3 * c₂ + k, t) = φ (underStrip (-3, σ * t))
    rw [← hunder (-3) hm3 (σ * t) (hσt t ht), hσσ, ← hb.apply_add_int i (t₂ + c₂ * -3) t k]
    congr 2
    ring

end General

end Skein
