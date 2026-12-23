/-
Two families of annuli and Möbius bands with the same underlying set: matching of the bands,
of their interiors and of their edges.
-/
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Topology.FinitePieces

/-!
# Families of annuli and Möbius bands with the same underlying set

A family of annuli and Möbius bands (`Skein.IsTwistedBandFamily`) is a parametrisation of its
underlying set, and the set has many parametrisations.  This file compares two of them.

Going `k` times around the `i`-th band multiplies the width coordinate by the sign
`Skein.windSign b i k`: `1` on an annulus and `(-1) ^ k` on a Möbius band.  Two points of the
strips have the same image exactly when they are related in this way.

## Main results

* `Skein.IsTwistedBandFamily.apply_add_int_mul`, `Skein.IsTwistedBandFamily.eq_and_exists_int_of_apply_eq`:
  the fibres of a family of annuli and Möbius bands.
* `Skein.IsTwistedBandFamily.exists_equiv_band_eq`: two families with the same underlying set
  have the same bands, up to a bijection of the indices.
* `Skein.IsTwistedBandFamily.exists_transition`: near each point of the strip, the second
  parametrisation is obtained from the first by a smooth change of parameters with invertible
  derivative.
* `Skein.IsTwistedBandFamily.abs_lt_one_of_apply_eq`,
  `Skein.IsTwistedBandFamily.abs_eq_one_of_apply_eq`: interior points of a band correspond to
  interior points and edge points to edge points, in any two parametrisations.
* `Skein.IsTwistedBandFamily.bandEdge_eq_of_band_eq`: the edge `Skein.bandEdge b i` of a band
  is the same set in any two parametrisations.
* `Skein.IsTwistedBandFamily.periodic_iff_of_band_eq`: a band is an annulus in both
  parametrisations or a Möbius band in both.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section windSign

variable {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n)

/-- The sign by which going `k` times around the `i`-th band of the family `b` multiplies the
width coordinate: `1` if the band closes up as an annulus, and `(-1) ^ k` otherwise. -/
def windSign (k : ℤ) : ℝ :=
  open Classical in
  if ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) then 1 else (-1) ^ k

/-- The sign of going around a band is `1` or `-1`. -/
theorem windSign_eq_one_or (k : ℤ) : windSign b i k = 1 ∨ windSign b i k = -1 := by
  unfold windSign
  split_ifs
  · exact Or.inl rfl
  · rcases Int.even_or_odd k with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow

/-- Going zero times around changes nothing. -/
@[simp]
theorem windSign_zero : windSign b i 0 = 1 := by
  unfold windSign
  split_ifs <;> simp

/-- The sign of going around a band is its own inverse. -/
@[simp]
theorem windSign_mul_self (k : ℤ) : windSign b i k * windSign b i k = 1 := by
  rcases windSign_eq_one_or b i k with h | h <;> rw [h] <;> norm_num

/-- The signs of going around a band multiply. -/
theorem windSign_add (k l : ℤ) : windSign b i (k + l) = windSign b i k * windSign b i l := by
  unfold windSign
  split_ifs
  · simp
  · exact zpow_add₀ (by norm_num) k l

/-- Going around backwards has the same sign. -/
theorem windSign_neg (k : ℤ) : windSign b i (-k) = windSign b i k := by
  have h := windSign_add b i k (-k)
  rw [add_neg_cancel, windSign_zero] at h
  have h2 := windSign_mul_self b i k
  rcases windSign_eq_one_or b i k with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith

/-- The absolute value of the width coordinate does not change when going around a band. -/
theorem abs_windSign_mul (k : ℤ) (u : ℝ) : |windSign b i k * u| = |u| := by
  rcases windSign_eq_one_or b i k with h | h <;> rw [h] <;> simp

end windSign

/-- The edge of the `i`-th band of a family: the image of the two boundary lines of the strip
`ℝ × [-1, 1]`. -/
def bandEdge {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) : Set M :=
  b i '' (univ ×ˢ {u : ℝ | |u| = 1})

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

namespace IsTwistedBandFamily

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- Each map of a family of annuli and Möbius bands is continuous. -/
theorem continuous (hb : IsTwistedBandFamily I b) (i : Fin n) : Continuous (b i) :=
  (hb.1 i).continuous

/-- Going `k` times around a band: the point of parameters `(s + 2πk, u)` is the point of
parameters `(s, ± u)`, with the sign `Skein.windSign b i k`. -/
theorem apply_add_int_mul (hb : IsTwistedBandFamily I b) (i : Fin n) (k : ℤ) (s u : ℝ) :
    b i (s + k * (2 * Real.pi), u) = b i (s, windSign b i k * u) := by
  by_cases hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)
  · have hp : Function.Periodic (fun s : ℝ => b i (s, u)) (2 * Real.pi) := fun s => hper s u
    have h1 := (hp.int_mul k) s
    simp only [windSign, hper, implies_true, if_true, one_mul]
    exact h1
  · have hanti : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u) := by
      rcases hb.2.1 i with h | h
      · exact absurd h hper
      · exact h
    have hw : ∀ k : ℤ, windSign b i k = (-1) ^ k := fun k => by
      simp only [windSign, hper, if_false]
    have hnat : ∀ (m : ℕ) (s u : ℝ), b i (s + m * (2 * Real.pi), u) = b i (s, (-1) ^ m * u) := by
      intro m
      induction m with
      | zero => intro s u; simp
      | succ m ih =>
        intro s u
        have e1 : s + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = s + m * (2 * Real.pi) + 2 * Real.pi := by
          push_cast
          ring
        rw [e1, hanti, ih, pow_succ]
        congr 2
        ring
    rw [hw]
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · have := hnat m s u
      simpa using this
    · have h1 := hnat m (s + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) ((-1) ^ m * u)
      have e1 : s + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + m * (2 * Real.pi) = s := by
        push_cast
        ring
      have e2 : (-1 : ℝ) ^ m * ((-1) ^ m * u) = u := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [e1, e2] at h1
      rw [← h1, zpow_neg, zpow_natCast]
      congr 2
      rcases Nat.even_or_odd m with h | h
      · rw [h.neg_one_pow]; norm_num
      · rw [h.neg_one_pow]; norm_num

/-- **The fibres of a family of annuli and Möbius bands.**  Two points of the strips with the
same image lie on the same band, and the second is obtained from the first by going around the
band a number of times. -/
theorem eq_and_exists_int_of_apply_eq (hb : IsTwistedBandFamily I b) {i j : Fin n} {s u s' u' : ℝ}
    (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (h : b i (s, u) = b j (s', u')) :
    i = j ∧ ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = windSign b i k * u := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- bring both points into the fundamental domain
  set k₁ : ℤ := ⌊s / (2 * Real.pi)⌋ with hk₁
  set k₂ : ℤ := ⌊s' / (2 * Real.pi)⌋ with hk₂
  have hs₀ : s - k₁ * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
    have h1 := Int.floor_le (s / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (s / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at h2
    rw [le_div_iff₀ hpi] at h1
    constructor <;> linarith
  have hs₀' : s' - k₂ * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
    have h1 := Int.floor_le (s' / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (s' / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at h2
    rw [le_div_iff₀ hpi] at h1
    constructor <;> linarith
  have e1 : b i (s, u) = b i (s - k₁ * (2 * Real.pi), windSign b i k₁ * u) := by
    rw [← hb.apply_add_int_mul i k₁, sub_add_cancel]
  have e2 : b j (s', u') = b j (s' - k₂ * (2 * Real.pi), windSign b j k₂ * u') := by
    rw [← hb.apply_add_int_mul j k₂, sub_add_cancel]
  have hw1 : windSign b i k₁ * u ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_windSign_mul]; exact hu)
  have hw2 : windSign b j k₂ * u' ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_windSign_mul]; exact hu')
  have hinj := @hb.2.2.2.1 (i, s - k₁ * (2 * Real.pi), windSign b i k₁ * u) ⟨hs₀, hw1⟩
    (j, s' - k₂ * (2 * Real.pi), windSign b j k₂ * u') ⟨hs₀', hw2⟩ (by
      show b i (s - k₁ * (2 * Real.pi), windSign b i k₁ * u) =
        b j (s' - k₂ * (2 * Real.pi), windSign b j k₂ * u')
      rw [← e1, ← e2, h])
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨hij, hss, huu⟩ := hinj
  subst hij
  refine ⟨rfl, k₂ - k₁, ?_, ?_⟩
  · push_cast
    linarith
  · rw [sub_eq_add_neg, windSign_add, windSign_neg]
    have h3 := windSign_mul_self b i k₂
    calc u' = windSign b i k₂ * (windSign b i k₂ * u') := by rw [← mul_assoc, h3, one_mul]
      _ = windSign b i k₂ * (windSign b i k₁ * u) := by rw [huu]
      _ = windSign b i k₂ * windSign b i k₁ * u := by ring

/-- Going `k` times around a Möbius band multiplies the width coordinate by `(-1) ^ k`. -/
theorem windSign_of_anti (hb : IsTwistedBandFamily I b) {i : Fin n}
    (hanti : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) (k : ℤ) :
    windSign b i k = (-1) ^ k := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnot : ¬ ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) := fun hper => by
    have h1 : b i (0, 1) = b i (0, -1) := by rw [← hper 0 1, hanti 0 1]
    obtain ⟨-, m, hm, hm'⟩ := hb.eq_and_exists_int_of_apply_eq (by norm_num) (by norm_num) h1
    have hm0 : m = 0 := by
      have : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right hpi.ne'
    rw [hm0, windSign_zero] at hm'
    norm_num at hm'
  simp only [windSign, hnot, if_false]

/-- A band is the image of the compact rectangle `[0, 2π] × [-1, 1]`. -/
theorem band_eq_image_Icc (hb : IsTwistedBandFamily I b) (i : Fin n) :
    band b i = b i '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-1) 1) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  apply subset_antisymm
  · rintro x ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
    set k : ℤ := ⌊s / (2 * Real.pi)⌋ with hk
    have h1 := Int.floor_le (s / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (s / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at h2
    rw [le_div_iff₀ hpi] at h1
    refine ⟨(s - k * (2 * Real.pi), windSign b i k * u), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · exact abs_le.1 (by rw [abs_windSign_mul]; exact abs_le.2 hu)
    · rw [← hb.apply_add_int_mul i k, sub_add_cancel]
  · exact image_mono (prod_mono (subset_univ _) subset_rfl)

/-- A band is compact. -/
theorem isCompact_band (hb : IsTwistedBandFamily I b) (i : Fin n) : IsCompact (band b i) := by
  rw [hb.band_eq_image_Icc i]
  exact (isCompact_Icc.prod isCompact_Icc).image (hb.continuous i)

/-- A band is connected. -/
theorem isConnected_band (hb : IsTwistedBandFamily I b) (i : Fin n) : IsConnected (band b i) := by
  have h1 : IsConnected (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isConnected_univ.prod (isConnected_Icc (by norm_num))
  exact h1.image _ (hb.continuous i).continuousOn

/-- Distinct bands of a family of annuli and Möbius bands are disjoint. -/
theorem pairwise_disjoint_band (hb : IsTwistedBandFamily I b) :
    Pairwise (Disjoint on band b) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ ⟨⟨s', t'⟩, ⟨-, ht'⟩, h⟩
  exact hij (hb.eq_and_exists_int_of_apply_eq (abs_le.mpr ht') (abs_le.mpr ht) h).1.symm

/-- **Two families of annuli and Möbius bands with the same underlying set have the same
bands**, up to a bijection of the indices. -/
theorem exists_equiv_band_eq (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b')
    (h : bandSet b = bandSet b') : ∃ e : Fin n ≃ Fin n', ∀ i, band b i = band b' (e i) := by
  refine FinitePieces.exists_equiv hb.isConnected_band (fun i => (hb.isCompact_band i).isClosed)
    hb.pairwise_disjoint_band hb'.isConnected_band (fun i => (hb'.isCompact_band i).isClosed)
    hb'.pairwise_disjoint_band ?_
  rw [← bandSet_eq_iUnion, ← bandSet_eq_iUnion, h]

/-- Every point of a band near `b i p₀` has parameters near `p₀`. -/
theorem exists_nhds_forall_exists (hb : IsTwistedBandFamily I b) (i : Fin n)
    {p₀ : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 p₀) :
    ∃ V ∈ 𝓝 (b i p₀), ∀ x ∈ V, x ∈ band b i → ∃ q ∈ N, |q.2| ≤ 1 ∧ b i q = x := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set K : Set (ℝ × ℝ) :=
    (Icc (p₀.1 - Real.pi) (p₀.1 + Real.pi) ×ˢ Icc (-1) 1) \ interior N with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff isOpen_interior
  have hcl : IsClosed (b i '' K) := (hKc.image (hb.continuous i)).isClosed
  have hnot : b i p₀ ∉ b i '' K := by
    rintro ⟨q, ⟨⟨hq1, hq2⟩, hqN⟩, hq⟩
    obtain ⟨-, m, hm, ht⟩ := hb.eq_and_exists_int_of_apply_eq (i := i) (j := i) (s := q.1) (u := q.2)
      (s' := p₀.1) (u' := p₀.2) (abs_le.2 hq2) hp₀ hq
    have hm0 : m = 0 := by
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h3 : |(m : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        have h4 : |(m : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
          rw [abs_le]
          constructor <;> linarith [hq1.1, hq1.2]
        rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h4
      nlinarith
    have hqp : q = p₀ := by
      ext
      · simp [hm, hm0]
      · rw [ht, hm0, windSign_zero, one_mul]
    exact hqN (hqp ▸ mem_interior_iff_mem_nhds.2 hN)
  refine ⟨(b i '' K)ᶜ, hcl.isOpen_compl.mem_nhds hnot, fun x hx hxb => ?_⟩
  obtain ⟨q, ⟨-, hq2⟩, rfl⟩ := hxb
  set m : ℤ := round ((q.1 - p₀.1) / (2 * Real.pi)) with hm
  have hq' : b i (q.1 - m * (2 * Real.pi), windSign b i m * q.2) = b i q := by
    rw [← hb.apply_add_int_mul i m, sub_add_cancel]
  have hr := abs_sub_round ((q.1 - p₀.1) / (2 * Real.pi))
  rw [abs_le] at hr
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr1 : -(1 / 2) * (2 * Real.pi) ≤ (q.1 - p₀.1) - m * (2 * Real.pi) := by
    have := mul_le_mul_of_nonneg_right hr.1 h2pi.le
    rw [sub_mul, div_mul_cancel₀ _ h2pi.ne'] at this
    linarith
  have hr2 : (q.1 - p₀.1) - m * (2 * Real.pi) ≤ 1 / 2 * (2 * Real.pi) := by
    have := mul_le_mul_of_nonneg_right hr.2 h2pi.le
    rw [sub_mul, div_mul_cancel₀ _ h2pi.ne'] at this
    linarith
  have hw : |windSign b i m * q.2| ≤ 1 := by
    rw [abs_windSign_mul]; exact abs_le.2 hq2
  refine ⟨(q.1 - m * (2 * Real.pi), windSign b i m * q.2), ?_, hw, hq'⟩
  by_contra hnN
  exact hx ⟨(q.1 - m * (2 * Real.pi), windSign b i m * q.2),
    ⟨⟨⟨by linarith, by linarith⟩, abs_le.1 hw⟩, fun h => hnN (interior_subset h)⟩, hq'⟩

/-- **The transition between two parametrisations.**  If the `i`-th band of `b` lies in the
`i'`-th band of `b'` and `b i p₀ = b' i' p₀'` for points of the strips, there is a map `θ` of the
plane, smooth at `p₀` with injective derivative there, with `θ p₀ = p₀'`, which near `p₀` sends
the strip into the strip and satisfies `b' i' (θ p) = b i p` there. -/
theorem exists_transition (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ p₀' : ℝ × ℝ} (hp₀ : |p₀.2| ≤ 1) (hp₀' : |p₀'.2| ≤ 1) (h0 : b i p₀ = b' i' p₀') :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ θ p₀ ∧ θ p₀ = p₀' ∧
      (∀ᶠ p in 𝓝 p₀, |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ b' i' (θ p) = b i p) ∧
      Function.Injective (fderiv ℝ θ p₀) := by
  obtain ⟨θ, hθ, hθ0, N', hN', hθN⟩ := exists_contDiffAt_transition (hb.1 i) (hb'.1 i') h0
    (hb'.2.2.1 i' p₀'.1 p₀'.2 (abs_le.1 hp₀'))
  obtain ⟨V, hV, hVN⟩ := hb'.exists_nhds_forall_exists i' hp₀' hN'
  have hev : ∀ᶠ p in 𝓝 p₀, |p.2| ≤ 1 → |(θ p).2| ≤ 1 ∧ b' i' (θ p) = b i p := by
    have hpre : b i ⁻¹' V ∈ 𝓝 p₀ := (hb.continuous i).continuousAt.preimage_mem_nhds (h0 ▸ hV)
    filter_upwards [hpre] with p hpV hp
    obtain ⟨q, hqN, hq1, hq2⟩ := hVN (b i p) hpV (h ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩)
    rw [hθN p q hqN hq2]
    exact ⟨hq1, hq2⟩
  refine ⟨θ, hθ, hθ0, hev, ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, b' i' p₀' = x₀ := ⟨_, rfl⟩
  set φ := extChartAt I x₀ with hφ
  have hsrc' : b' i' p₀' ∈ φ.source := by
    rw [hx₀]
    exact mem_extChartAt_source (I := I) x₀
  have hsrc : b i p₀ ∈ φ.source := h0 ▸ hsrc'
  have hc' : ContDiffAt ℝ ∞ (φ ∘ b' i') p₀' := (contDiffOn_extChartAt_comp (hb'.1 i') x₀).contDiffAt
    ((isOpen_preimage_extChartAt_source (hb'.continuous i') x₀).mem_nhds hsrc')
  have hc : ContDiffAt ℝ ∞ (φ ∘ b i) p₀ := (contDiffOn_extChartAt_comp (hb.1 i) x₀).contDiffAt
    ((isOpen_preimage_extChartAt_source (hb.continuous i) x₀).mem_nhds hsrc)
  have hS : UniqueDiffWithinAt ℝ (univ ×ˢ Icc (-1 : ℝ) 1) p₀ :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) p₀ ⟨mem_univ _, abs_le.1 hp₀⟩
  have heq : (φ ∘ b i) =ᶠ[𝓝[univ ×ˢ Icc (-1 : ℝ) 1] p₀] (φ ∘ b' i') ∘ θ := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp hpS
    simp only [Function.comp_apply, (hp (abs_le.2 hpS.2)).2]
  have hd2 : DifferentiableAt ℝ (φ ∘ b i) p₀ := hc.differentiableAt (by simp)
  have hd1' : DifferentiableAt ℝ (φ ∘ b' i') (θ p₀) := by
    rw [hθ0]
    exact hc'.differentiableAt (by simp)
  have hdθ : DifferentiableAt ℝ θ p₀ := hθ.differentiableAt (by simp)
  have hd1 : HasFDerivAt ((φ ∘ b' i') ∘ θ)
      ((fderiv ℝ (φ ∘ b' i') (θ p₀)).comp (fderiv ℝ θ p₀)) p₀ :=
    hd1'.hasFDerivAt.comp p₀ hdθ.hasFDerivAt
  have key : fderiv ℝ (φ ∘ b i) p₀ = (fderiv ℝ (φ ∘ b' i') (θ p₀)).comp (fderiv ℝ θ p₀) := by
    rw [← hd2.fderivWithin hS, heq.fderivWithin_eq (by simp [hθ0, h0]),
      hd1.differentiableAt.fderivWithin hS, hd1.fderiv]
  have hinj2 : Function.Injective (fderiv ℝ (φ ∘ b i) p₀) :=
    (injective_mfderiv_iff_fderiv_extChartAt_comp (hb.1 i) x₀ hsrc).1
      (hb.2.2.1 i p₀.1 p₀.2 (abs_le.1 hp₀))
  rw [key, ContinuousLinearMap.coe_comp] at hinj2
  exact Function.Injective.of_comp hinj2

/-- **Interior points correspond to interior points.**  If the `i`-th band of `b` lies in the
`i'`-th band of `b'`, a point of the open strip of the first is a point of the open strip of the
second. -/
theorem abs_lt_one_of_apply_eq (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i ⊆ band b' i')
    {p₀ p₀' : ℝ × ℝ} (hp₀ : |p₀.2| < 1) (hp₀' : |p₀'.2| ≤ 1) (h0 : b i p₀ = b' i' p₀') :
    |p₀'.2| < 1 := by
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ := hb.exists_transition hb' h hp₀.le hp₀' h0
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_injective _ hinj
  have hd : HasFDerivAt θ (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) p₀ := by
    rw [hA]
    exact (hθ.differentiableAt (by simp)).hasFDerivAt
  have hmap := (hθ.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.2| < 1 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp₀
  have hS : {q : ℝ × ℝ | |q.2| ≤ 1} ∈ 𝓝 (θ p₀) := by
    rw [← hmap, Filter.mem_map]
    filter_upwards [hev, hopen] with p hp hp1
    exact (hp hp1.le).1
  have hline : Icc (-1 : ℝ) 1 ∈ 𝓝 (θ p₀).2 := by
    have hc : ContinuousAt (fun t : ℝ => ((θ p₀).1, t)) (θ p₀).2 := by fun_prop
    have h1 := hc.preimage_mem_nhds hS
    have h2 : (fun t : ℝ => ((θ p₀).1, t)) ⁻¹' {q : ℝ × ℝ | |q.2| ≤ 1} = Icc (-1 : ℝ) 1 := by
      ext t
      simp [abs_le]
    rwa [h2] at h1
  rw [Icc_mem_nhds_iff] at hline
  rw [← hθ0, abs_lt]
  exact hline

/-- **Edge points correspond to edge points.**  If two bands are the same set, a point of the
edge of the first is a point of the edge of the second. -/
theorem abs_eq_one_of_apply_eq (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    {p₀ p₀' : ℝ × ℝ} (hp₀ : |p₀.2| = 1) (hp₀' : |p₀'.2| ≤ 1) (h0 : b i p₀ = b' i' p₀') :
    |p₀'.2| = 1 := by
  by_contra hne
  have hlt : |p₀'.2| < 1 := lt_of_le_of_ne hp₀' hne
  have h3 := hb'.abs_lt_one_of_apply_eq hb h.symm.subset hlt hp₀.le h0.symm
  rw [hp₀] at h3
  exact lt_irrefl _ h3

/-- **The edges of two parametrisations of one band are the same set.** -/
theorem bandEdge_eq_of_band_eq (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    bandEdge b i = bandEdge b' i' := by
  have key : ∀ {m m' : ℕ} {c : Fin m → ℝ × ℝ → M} {c' : Fin m' → ℝ × ℝ → M}
      (_ : IsTwistedBandFamily I c) (_ : IsTwistedBandFamily I c') {j : Fin m} {j' : Fin m'}
      (_ : band c j = band c' j'), bandEdge c j ⊆ bandEdge c' j' := by
    rintro m m' c c' hc hc' j j' hjj x ⟨p, ⟨-, hp⟩, rfl⟩
    have hp1 : |p.2| = 1 := hp
    have hx : c j p ∈ band c' j' := hjj ▸ ⟨p, ⟨mem_univ _, abs_le.1 hp1.le⟩, rfl⟩
    obtain ⟨p', ⟨-, hp'⟩, hpp⟩ := hx
    exact ⟨p', ⟨mem_univ _, hc.abs_eq_one_of_apply_eq hc' hjj hp1 (abs_le.2 hp') hpp.symm⟩, hpp⟩
  exact subset_antisymm (key hb hb' h) (key hb' hb h.symm)

/-- The edge of a Möbius band is connected: it is the image of the upper edge of the strip. -/
theorem isPreconnected_bandEdge_of_anti (hb : IsTwistedBandFamily I b) {i : Fin n}
    (hanti : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) :
    IsPreconnected (bandEdge b i) := by
  have h1 : bandEdge b i = b i '' (univ ×ˢ {(1 : ℝ)}) := by
    apply subset_antisymm
    · rintro x ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hu with h | h
      · exact ⟨(s, u), ⟨mem_univ _, h⟩, rfl⟩
      · refine ⟨(s + 2 * Real.pi, 1), ⟨mem_univ _, rfl⟩, ?_⟩
        have h2 : u = -1 := h
        rw [hanti, h2]
    · refine image_mono (prod_mono subset_rfl ?_)
      rintro u rfl
      show |(1 : ℝ)| = 1
      simp
  rw [h1]
  exact ((isPreconnected_univ.prod isPreconnected_singleton).image _
    (hb.continuous i).continuousOn)

/-- The edge of an annulus is not connected: its two edge circles are disjoint closed sets. -/
theorem not_isPreconnected_bandEdge_of_periodic (hb : IsTwistedBandFamily I b) {i : Fin n}
    (hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) :
    ¬ IsPreconnected (bandEdge b i) := by
  intro hconn
  have hw : ∀ k : ℤ, windSign b i k = 1 := fun k => by
    simp only [windSign, hper, implies_true, if_true]
  -- the two edge circles
  have hcirc : ∀ c : ℝ, b i '' (univ ×ˢ {c}) = b i '' (Icc 0 (2 * Real.pi) ×ˢ {c}) := by
    intro c
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    apply subset_antisymm
    · rintro x ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
      set k : ℤ := ⌊s / (2 * Real.pi)⌋ with hk
      have h1 := Int.floor_le (s / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (s / (2 * Real.pi))
      rw [div_lt_iff₀ hpi] at h2
      rw [le_div_iff₀ hpi] at h1
      refine ⟨(s - k * (2 * Real.pi), u), ⟨⟨by linarith, by linarith⟩, hu⟩, ?_⟩
      have h3 := hb.apply_add_int_mul i k (s - k * (2 * Real.pi)) u
      rw [sub_add_cancel, hw, one_mul] at h3
      exact h3.symm
    · exact image_mono (prod_mono (subset_univ _) subset_rfl)
  have hclosed : ∀ c : ℝ, IsClosed (b i '' (univ ×ˢ {c})) := fun c => by
    rw [hcirc c]
    exact ((isCompact_Icc.prod isCompact_singleton).image (hb.continuous i)).isClosed
  have hcover : bandEdge b i ⊆ b i '' (univ ×ˢ {(1 : ℝ)}) ∪ b i '' (univ ×ˢ {(-1 : ℝ)}) := by
    rintro x ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hu with h | h
    · exact Or.inl ⟨(s, u), ⟨mem_univ _, h⟩, rfl⟩
    · exact Or.inr ⟨(s, u), ⟨mem_univ _, h⟩, rfl⟩
  have hne1 : (bandEdge b i ∩ b i '' (univ ×ˢ {(1 : ℝ)})).Nonempty :=
    ⟨b i (0, 1), ⟨(0, 1), ⟨mem_univ _, by show |(1 : ℝ)| = 1; simp⟩, rfl⟩,
      ⟨(0, 1), ⟨mem_univ _, rfl⟩, rfl⟩⟩
  have hne2 : (bandEdge b i ∩ b i '' (univ ×ˢ {(-1 : ℝ)})).Nonempty :=
    ⟨b i (0, -1), ⟨(0, -1), ⟨mem_univ _, by show |(-1 : ℝ)| = 1; simp⟩, rfl⟩,
      ⟨(0, -1), ⟨mem_univ _, rfl⟩, rfl⟩⟩
  obtain ⟨x, -, ⟨⟨s, u⟩, ⟨-, hu⟩, hx⟩, ⟨⟨s', u'⟩, ⟨-, hu'⟩, hx'⟩⟩ :=
    isPreconnected_closed_iff.1 hconn _ _ (hclosed 1) (hclosed (-1)) hcover hne1 hne2
  have hu1 : u = 1 := hu
  have hu2 : u' = -1 := hu'
  subst hu1 hu2
  obtain ⟨-, k, -, hk⟩ := hb.eq_and_exists_int_of_apply_eq (i := i) (j := i) (s := s) (u := 1) (s' := s')
    (u' := -1) (by simp) (by simp) (hx.trans hx'.symm)
  rw [hw] at hk
  norm_num at hk

/-- **A band is an annulus in both parametrisations or a Möbius band in both.** -/
theorem periodic_iff_of_band_eq (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    (∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) ↔
      ∀ s u, b' i' (s + 2 * Real.pi, u) = b' i' (s, u) := by
  have hE := hb.bandEdge_eq_of_band_eq hb' h
  constructor
  · intro hper
    rcases hb'.2.1 i' with h' | h'
    · exact h'
    · exact absurd (hE ▸ hb'.isPreconnected_bandEdge_of_anti h')
        (hb.not_isPreconnected_bandEdge_of_periodic hper)
  · intro hper
    rcases hb.2.1 i with h' | h'
    · exact h'
    · exact absurd (hE ▸ hb.isPreconnected_bandEdge_of_anti h')
        (hb'.not_isPreconnected_bandEdge_of_periodic hper)

end IsTwistedBandFamily

end Skein
