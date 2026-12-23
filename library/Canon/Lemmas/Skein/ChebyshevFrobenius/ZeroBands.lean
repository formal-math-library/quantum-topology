/-
The bands of the `0`-smoothing of a crossing of a band with itself which splits the band.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingCount

/-!
# The two bands of a `0`-smoothing which splits a band

Let `(L₊, L₀, L∞)` be a skein triple whose crossing is a crossing of a band of `L₊` with itself
(`Skein.KCF.IsSkeinTripleAt` with `i₁ = i₂`).  If the two strands of the crossing are run through
in the same sense of the band (`0 < c₁ * c₂`), the `0`-smoothing cuts the band into two: `L₀` has
one component more than `L₊`, and it is swept out by a family of bands of which the western arm
`x ∈ [-3, -5/2]` of the upper strand and the southern arm `y ∈ [-3, -5/2]` of the lower strand
are affine lengthwise pieces, on the full width, of two different bands.  This is the position
in which the finger move `Skein.KCF.exists_cornerFinger` applies.

## Main results

* `Skein.KCF.exists_piece_closed`: a strip which is a lengthwise piece of a band of a family on
  every shorter strip is a lengthwise piece on its whole length.
* `Skein.KCF.exists_isClosed_disjoint_of_split`: a smoothing which joins each of the two outer
  strips of a band to itself is the union of two disjoint closed sets, each containing one band
  of the smoothing.
* `Skein.KCF.IsSkeinTripleAt.numComponents_zero_of_mul_pos`: if `0 < c₁ * c₂` then `L₀` has one
  component more than `L₊`.
* `Skein.KCF.IsSkeinTripleAt.exists_bands_zero_of_numComponents`,
  `Skein.KCF.exists_bands_zero_of_mul_pos`: the bands of `L₀` with the western and the southern
  arm on two different bands.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An affine function which takes integer values on an interval of positive length is
constant. -/
theorem eq_zero_of_forall_exists_int {u v x₀ x₁ : ℝ} (h01 : x₀ < x₁)
    (h : ∀ x ∈ Icc x₀ x₁, ∃ k : ℤ, u + v * x = k) : v = 0 := by
  by_contra hv
  have hvpos : 0 < |v| := abs_pos.mpr hv
  set δ : ℝ := min (x₁ - x₀) (1 / (2 * |v|)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ x₁ - x₀ := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * |v|) := min_le_right _ _
  obtain ⟨k₀, hk₀⟩ := h x₀ ⟨le_rfl, h01.le⟩
  obtain ⟨k, hk⟩ := h (x₀ + δ) ⟨by linarith, by linarith⟩
  have e : v * δ = ((k - k₀ : ℤ) : ℝ) := by
    push_cast
    linarith
  have habs : |v * δ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hδpos]
    calc |v| * δ ≤ |v| * (1 / (2 * |v|)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hne : v * δ ≠ 0 := mul_ne_zero hv hδpos.ne'
  rw [e] at habs hne
  have hkk : k - k₀ ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  have h1 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hkk
  linarith

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **A piece up to its closed end.**  If the strip `G` over `[x₀, x₁] × [-1, 1]` is, for every
`x₁ < β`, an affine lengthwise piece of a band of the family `b`, then so is the strip over
`[x₀, β] × [-1, 1]`: the band, the speed and the transverse sign of the pieces do not depend on
`x₁`, their starting points differ by integers, and the end `x = β` is reached by continuity. -/
theorem exists_piece_closed [T2Space M] (hb : IsBandFamily I b) {G : ℝ × ℝ → M}
    (hG : Continuous G) {x₀ β : ℝ} (h0 : x₀ < β)
    (hp : ∀ x₁, x₀ < x₁ → x₁ < β → ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
      ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1, b i (a + w * x, e * s) = G (x, s)) :
    ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
      ∀ x ∈ Icc x₀ β, ∀ s ∈ Icc (-1 : ℝ) 1, b i (a + w * x, e * s) = G (x, s) := by
  obtain ⟨i, a, w, e, hw, he, hform⟩ := hp ((x₀ + β) / 2) (by linarith) (by linarith)
  refine ⟨i, a, w, e, hw, he, ?_⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hes : ∀ e : ℝ, |e| = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, |e * s| ≤ 1 := fun e he s hs => by
    rw [abs_mul, he, one_mul]
    exact abs_le.mpr hs
  -- the formula before the end
  have hlt : ∀ x ∈ Ico x₀ β, ∀ s ∈ Icc (-1 : ℝ) 1, b i (a + w * x, e * s) = G (x, s) := by
    intro x hx s hs
    rcases le_or_gt x ((x₀ + β) / 2) with hxm | hxm
    · exact hform x ⟨hx.1, hxm⟩ s hs
    · obtain ⟨i', a', w', e', -, he', hform'⟩ := hp x (by linarith) hx.2
      have hcmp : ∀ y ∈ Icc x₀ ((x₀ + β) / 2), ∀ s ∈ Icc (-1 : ℝ) 1,
          b i (a + w * y, e * s) = b i' (a' + w' * y, e' * s) := fun y hy s hs =>
        (hform y hy s hs).trans (hform' y ⟨hy.1, hy.2.trans hxm.le⟩ s hs).symm
      have hx₀ : x₀ ∈ Icc x₀ ((x₀ + β) / 2) := ⟨le_rfl, by linarith⟩
      obtain ⟨hi, he1, -⟩ := hb.2.2.2.1 i i' _ _ _ _ (hes e he 1 h1) (hes e' he' 1 h1)
        (hcmp x₀ hx₀ 1 h1)
      subst hi
      have hee : e' = e := by linarith
      subst hee
      have hint : ∀ y ∈ Icc x₀ ((x₀ + β) / 2), ∃ k : ℤ, (a' - a) + (w' - w) * y = k := by
        intro y hy
        obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i i _ _ _ _ (hes e' he' 0 hz) (hes e' he' 0 hz)
          (hcmp y hy 0 hz)
        exact ⟨k, by linarith⟩
      have hw0 : w' - w = 0 := eq_zero_of_forall_exists_int (by linarith) hint
      obtain ⟨k, hk⟩ := hint x₀ hx₀
      rw [← hform' x ⟨hx.1, le_rfl⟩ s hs]
      have hpar : a' + w' * x = a + w * x + k := by
        have hww : w' = w := by linarith
        rw [hw0] at hk
        rw [hww]
        linarith
      rw [hpar, hb.apply_add_int]
  -- the end, by continuity
  intro x hx s hs
  rcases hx.2.lt_or_eq with hxlt | rfl
  · exact hlt x ⟨hx.1, hxlt⟩ s hs
  · have hcl : IsClosed {y : ℝ | b i (a + w * y, e * s) = G (y, s)} :=
      isClosed_eq ((hb.continuous i).comp (by fun_prop)) (hG.comp (by fun_prop))
    have hsub : Ico x₀ x ⊆ {y : ℝ | b i (a + w * y, e * s) = G (y, s)} := fun y hy =>
      hlt y hy s hs
    have hclos := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ico h0.ne] at hclos
    exact hclos ⟨h0.le, le_rfl⟩

variable {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The two sides of a splitting smoothing.**  Let both strands of a crossing lie on the band
`i` of a family of bands, and let `L'` agree with the link outside the ball and consist inside
of the two bands of the smoothing which joins each of the two outer strips of the band `i` to
itself.  Then `L'` is the union of two disjoint closed sets, each of which contains one of the
two bands of the smoothing. -/
theorem exists_isClosed_disjoint_of_split [T2Space M] (hb : IsBandFamily I b)
    (hφc : Continuous φ) (hφ : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {i : Fin n}
    {a₁ a₁' ε₁ a₂ a₂' ε₂ : ℝ} (ho : IsStripPiece b φ overStrip i a₁ a₁' ε₁)
    (hu : IsStripPiece b φ underStrip i a₂ a₂' ε₂) {L' : Set M}
    (hin : L' ∩ φ '' standardBall = φ '' smoothingArc ε₁ (-ε₂) ∪ φ '' smoothingArc (-ε₁) ε₂)
    (hout : bandSet b \ φ '' standardBall = L' \ φ '' standardBall) :
    ∃ W₁ W₂ : Set M, IsClosed W₁ ∧ IsClosed W₂ ∧ Disjoint W₁ W₂ ∧ L' = W₁ ∪ W₂ ∧
      φ '' smoothingArc ε₁ (-ε₂) ⊆ W₁ ∧ φ '' smoothingArc (-ε₁) ε₂ ⊆ W₂ := by
  obtain ⟨k, h1, h2⟩ := exists_int_shift hb hφ ho hu
  replace hu := hu.add_int hb k
  have hP' := bandSet_inter_ball hP ho hu
  have hε₁ : |ε₁| = 1 := ho.1
  have hε₁' : |-ε₁| = 1 := by rw [abs_neg]; exact hε₁
  have hε₂ : |ε₂| = 1 := hu.1
  have hε₂' : |-ε₂| = 1 := by rw [abs_neg]; exact hε₂
  obtain ⟨hcov, hτ₁B, hτ₂B, hττ⟩ := outside_of_eq hb hP' ho.2.1 h1 hu.2.1 h2
  set B := φ '' standardBall with hBdef
  set τ₁ := strip b i a₁' (a₂ + k) with hτ₁
  set τ₂ := strip b i (a₂' + k) (a₁ + 1) with hτ₂
  set ρ₁ := φ '' smoothingArc ε₁ (-ε₂) with hρ₁
  set ρ₂ := φ '' smoothingArc (-ε₁) ε₂ with hρ₂
  -- the ends of the outer strips
  have e1 : crossSection b i a₁' ⊆ ρ₁ := ho.over_right_subset hε₂'
  have e2 : crossSection b i (a₂ + k) ⊆ ρ₁ := hu.under_left_subset hε₁
  have e3 : crossSection b i (a₂' + k) ⊆ ρ₂ := hu.under_right_subset hε₁'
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
  have hCcl : IsClosed (⋃ j, C j) :=
    isClosed_iUnion_of_finite fun j => (hb.isCompact_band j).isClosed
  refine ⟨(⋃ j, C j) ∪ (τ₁ ∪ ρ₁), τ₂ ∪ ρ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hCcl.union ((hb.isCompact_strip i _ _).isClosed.union
      (isClosed_image_smoothingArc hφc hε₁ hε₂'))
  · exact (hb.isCompact_strip i _ _).isClosed.union (isClosed_image_smoothingArc hφc hε₁' hε₂)
  · rw [Set.disjoint_left]
    rintro x (hx | h | h) (h' | h')
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hb.pairwise_disjoint_band j.2) hj
        (strip_subset_band _ _ _ _ h')
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hCB j) hj (hρ₂B h')
    · exact Set.disjoint_left.mp hττ h h'
    · rcases hτ₁B ⟨h, hρ₂B h'⟩ with h'' | h''
      · exact Set.disjoint_left.mp hρρ (e1 h'') h'
      · exact Set.disjoint_left.mp hρρ (e2 h'') h'
    · rcases hτ₂B ⟨h', hρ₁B h⟩ with h'' | h''
      · exact Set.disjoint_left.mp hρρ h (e3 h'')
      · exact Set.disjoint_left.mp hρρ h (e4 h'')
    · exact Set.disjoint_left.mp hρρ h h'
  · rw [hL']
    ext x
    simp only [mem_union]
    tauto
  · exact fun x hx => Or.inr (Or.inr hx)
  · exact fun x hx => Or.inr hx

variable {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The sign of a strip piece is the sign of the speed at which the band is run through: if the
band `σ` of a standard picture is the strip of the band `b i` over `[a, a']` with sign `ε`, and
it is the lengthwise piece `(t, s) ↦ b j (t₀ + c t, e s)`, then `ε c` is positive. -/
theorem _root_.Skein.IsStripPiece.mul_speed_pos (hb : IsBandFamily I b) (hφ : InjOn φ standardBall)
    (hσ : Injective σ) (hσC : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall)
    {i j : Fin n} {a a' ε t₀ c e : ℝ} (hp : IsStripPiece b φ σ i a a' ε) (hc : c ≠ 0)
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b j (t₀ + c * t, e * s) = φ (σ (t, s))) :
    0 < ε * c := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hε : |ε| = 1 := hp.1
  have hεc : |ε * c| = |c| := by rw [abs_mul, hε, one_mul]
  have hε3 : 3 * ε ∈ Icc (-3 : ℝ) 3 := by
    have : |3 * ε| ≤ 3 := by rw [abs_mul, hε]; norm_num
    exact abs_le.mp this
  have hε3' : -(3 * ε) ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hε3.2], by linarith [hε3.1]⟩
  have h00 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  -- the strip is shorter than a full turn
  have h6 : 6 * |c| < 1 := by
    by_contra hcon
    have h6 : 1 ≤ 6 * |c| := not_lt.mp hcon
    have hinv : 1 / |c| ≤ 6 := by rw [div_le_iff₀ hcpos]; linarith
    have hinvpos : 0 < 1 / |c| := by positivity
    have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have ht' : -3 + 1 / |c| ∈ Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have key : b j (t₀ + c * (-3 + 1 / |c|), e * 0) = b j (t₀ + c * (-3), e * 0) := by
      rcases abs_cases c with ⟨h1, -⟩ | ⟨h1, -⟩
      · have := hb.apply_add_int j (t₀ + c * (-3)) (e * 0) 1
        rw [← this]
        congr 2
        rw [h1]
        push_cast
        field_simp
        ring
      · have := hb.apply_add_int j (t₀ + c * (-3 + 1 / |c|)) (e * 0) 1
        rw [← this]
        congr 2
        rw [h1]
        push_cast
        field_simp
        ring
    rw [h _ ht' 0 hz, h _ hm3 0 hz] at key
    have := hσ (hφ (hσC _ ⟨ht', hz⟩) (hσC _ ⟨hm3, hz⟩) key)
    have := congrArg Prod.fst this
    simp only at this
    linarith
  -- the two ends and the middle of the strip
  have hend : φ (σ (3 * ε, 0)) ∈ crossSection b i a' := by
    rw [← hp.2.2.2.2.1]
    exact ⟨_, ⟨(3 * ε, 0), ⟨rfl, hz⟩, rfl⟩, rfl⟩
  have hend' : φ (σ (-(3 * ε), 0)) ∈ crossSection b i a := by
    rw [← hp.2.2.2.2.2]
    exact ⟨_, ⟨(-(3 * ε), 0), ⟨rfl, hz⟩, rfl⟩, rfl⟩
  have hmid : φ (σ (0, 0)) ∈ strip b i a a' := by
    rw [← hp.2.2.2.1]
    exact ⟨_, ⟨(0, 0), ⟨h00, hz⟩, rfl⟩, rfl⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := hend
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hxy'⟩ := hend'
  obtain ⟨⟨x'', y''⟩, ⟨hx'', hy''⟩, hxy''⟩ := hmid
  rw [mem_singleton_iff] at hx hx'
  simp only at hx hx' hx'' hy hy' hy''
  subst hx hx'
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i j _ _ _ _ (abs_le.mpr hy) (by simp)
    (hxy.trans (h _ hε3 0 hz).symm)
  obtain ⟨-, -, k', hk'⟩ := hb.2.2.2.1 i j _ _ _ _ (abs_le.mpr hy') (by simp)
    (hxy'.trans (h _ hε3' 0 hz).symm)
  obtain ⟨-, -, m, hm⟩ := hb.2.2.2.1 i j _ _ _ _ (abs_le.mpr hy'') (by simp)
    (hxy''.trans (h _ h00 0 hz).symm)
  by_contra hcon
  have hneg : ε * c < 0 := lt_of_le_of_ne (not_lt.mp hcon) (mul_ne_zero (by
    rintro rfl
    simp at hε) hc)
  have hd : |c| = -(ε * c) := by rw [← hεc, abs_of_neg hneg]
  have hlt := hp.2.1
  have hlt' := hp.2.2.1
  have e1 : c * (3 * ε) = 3 * (ε * c) := by ring
  have e2 : c * -(3 * ε) = -(3 * (ε * c)) := by ring
  rw [e1] at hk
  rw [e2] at hk'
  rw [mul_zero, add_zero] at hm
  have hk1 : (k : ℝ) < k' := by linarith
  have hk2 : (k' : ℝ) < k + 2 := by linarith
  have hk1' : k < k' := by exact_mod_cast hk1
  have hk2' : k' < k + 2 := by exact_mod_cast hk2
  have hkk : k' = k + 1 := by omega
  subst hkk
  push_cast at hk'
  have hm1 : (m : ℝ) < ((k + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [hx''.1]
  have hm2 : (k : ℝ) < (m : ℝ) := by linarith [hx''.2]
  have hm1' : m < k + 1 := by exact_mod_cast hm1
  have hm2' : k < m := by exact_mod_cast hm2
  omega

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} [T2Space M]

/-- At a crossing of a band with itself whose two strands are run through in the same sense of
the band, the `0`-smoothing cuts the band into two: `L₀` has one component more than `L₊`. -/
theorem IsSkeinTripleAt.numComponents_zero_of_mul_pos {i : Fin n}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hc : 0 < c₁ * c₂) :
    L0.numComponentsB = Lp.numComponentsB + 1 := by
  obtain ⟨a₁, a₁', ε₁, a₂, a₂', ε₂, ho, hu⟩ := h.exists_isStripPiece
  have hφ : InjOn φ standardBall := h.ball.2.2
  have h1 := ho.mul_speed_pos h.bands hφ overStrip_injective
    (fun p hp => overStrip_mem_standardBall hp) h.speed_over h.over
  have h2 := hu.mul_speed_pos h.bands hφ underStrip_injective
    (fun p hp => underStrip_mem_standardBall hp) h.speed_under h.under
  have hpos : 0 < ε₁ * ε₂ := by
    have h3 : 0 < ε₁ * c₁ * (ε₂ * c₂) := mul_pos h1 h2
    have h4 : ε₁ * c₁ * (ε₂ * c₂) = ε₁ * ε₂ * (c₁ * c₂) := by ring
    rw [h4] at h3
    exact pos_of_mul_pos_left h3 hc.le
  have hφc : Continuous φ := h.ball.1.continuous
  have hP := h.inter_crossing
  have h0 := h.inter_zero
  have hout0 := h.diff_zero
  rw [h.coe_eq] at hP hout0
  rw [zeroSmoothing_inter_standardBall, image_union] at h0
  have h1' : |(1 : ℝ)| = 1 := abs_one
  have hm1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h0' : (L0 : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc (-1) 1 ∪ φ '' smoothingArc (-(-1)) (-1) := by rw [neg_neg]; exact h0
  have c0 : L0.numComponentsB = if (-1 : ℝ) * 1 = ε₁ * ε₂ then n else n + 1 :=
    card_connectedComponents_smoothing_of_eq h.bands hφc hφ hP ho hu hm1 h1' h0' hout0
  rw [FramedLink.numComponents_eq h.bands h.coe_eq, c0, if_neg (by linarith)]

/-- **The bands of a `0`-smoothing which splits a band.**  At a crossing of a band with itself
whose `0`-smoothing has one component more than `L₊`, the framed link `L₀` is swept out by a
family of bands of which the western arm of the upper strand and the southern arm of the lower
strand, in the coordinates of the ball, are affine lengthwise pieces, on the full width, of two
different bands. -/
theorem IsSkeinTripleAt.exists_bands_zero_of_numComponents {i : Fin n}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    (hcount : L0.numComponentsB = Lp.numComponentsB + 1) :
    ∃ (n0 : ℕ) (b0 : Fin n0 → ℝ × ℝ → M) (iW iS : Fin n0) (tW cW eW tS cS eS : ℝ),
      IsBandFamily I b0 ∧ (L0 : Set M) = bandSet b0 ∧ iW ≠ iS ∧ cW ≠ 0 ∧ |eW| = 1 ∧ cS ≠ 0 ∧
        |eS| = 1 ∧
        (∀ x ∈ Icc (-3 : ℝ) (-(5 / 2)), ∀ s ∈ Icc (-1 : ℝ) 1,
          b0 iW (tW + cW * x, eW * s) = φ !₂[x, s / 4, 0]) ∧
        ∀ y ∈ Icc (-3 : ℝ) (-(5 / 2)), ∀ s ∈ Icc (-1 : ℝ) 1,
          b0 iS (tS + cS * y, eS * s) = φ !₂[s / 4, y, 0] := by
  have hφc : Continuous φ := h.ball.1.continuous
  have hφ : InjOn φ standardBall := h.ball.2.2
  obtain ⟨n0, b0, hb0, hL0, hover, hunder⟩ := h.exists_bands_zero
  -- the two arms, up to the box
  obtain ⟨iW, tW, cW, eW, hcW, heW, hW⟩ := exists_piece_closed hb0
    (G := fun q => φ (overStrip q)) (hφc.comp continuous_overStrip)
    (show (-3 : ℝ) < -(5 / 2) by norm_num)
    fun x₁ h0 h1 => hover (-3) x₁ le_rfl h0.le (by linarith) (Or.inl h1)
  obtain ⟨iS, tS, cS, eS, hcS, heS, hS⟩ := exists_piece_closed hb0
    (G := fun q => φ (underStrip q)) (hφc.comp continuous_underStrip)
    (show (-3 : ℝ) < -(5 / 2) by norm_num)
    fun x₁ h0 h1 => hunder (-3) x₁ le_rfl h0.le (by linarith) (Or.inl h1)
  -- the two sides of the smoothing
  obtain ⟨a₁, a₁', ε₁, a₂, a₂', ε₂, ho, hu⟩ := h.exists_isStripPiece
  have hP := h.inter_crossing
  have h0 := h.inter_zero
  have hout0 := h.diff_zero
  rw [h.coe_eq] at hP hout0
  rw [zeroSmoothing_inter_standardBall, image_union] at h0
  have h1' : |(1 : ℝ)| = 1 := abs_one
  have hm1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h0' : (L0 : Set M) ∩ φ '' standardBall =
      φ '' smoothingArc (-1) 1 ∪ φ '' smoothingArc (-(-1)) (-1) := by rw [neg_neg]; exact h0
  have c0 : L0.numComponentsB = if (-1 : ℝ) * 1 = ε₁ * ε₂ then n else n + 1 :=
    card_connectedComponents_smoothing_of_eq h.bands hφc hφ hP ho hu hm1 h1' h0' hout0
  rw [FramedLink.numComponents_eq h.bands h.coe_eq] at hcount
  have hεε : ε₁ * ε₂ ≠ -1 := by
    intro hε
    rw [hε, if_pos (by norm_num)] at c0
    omega
  have hsep : ∃ A B : Set M, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ (L0 : Set M) = A ∪ B ∧
      φ '' smoothingArc (-1) 1 ⊆ A ∧ φ '' smoothingArc 1 (-1) ⊆ B := by
    rcases eq_or_eq_neg_of_abs_eq ho.1 with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hu.1 with rfl | rfl
    · obtain ⟨W₁, W₂, hc₁, hc₂, hd, hLW, hs₁, hs₂⟩ := exists_isClosed_disjoint_of_split h.bands
        hφc hφ hP ho hu (L' := (L0 : Set M)) (by rw [h0, union_comm]) hout0
      exact ⟨W₂, W₁, hc₂, hc₁, hd.symm, by rw [hLW, union_comm], hs₂, hs₁⟩
    · exact absurd (by norm_num) hεε
    · exact absurd (by norm_num) hεε
    · obtain ⟨W₁, W₂, hc₁, hc₂, hd, hLW, hs₁, hs₂⟩ := exists_isClosed_disjoint_of_split h.bands
        hφc hφ hP ho hu (L' := (L0 : Set M)) (by rw [h0, neg_neg]) hout0
      rw [neg_neg] at hs₁ hs₂
      exact ⟨W₁, W₂, hc₁, hc₂, hd, hLW, hs₁, hs₂⟩
  obtain ⟨A, B, hA, hB, hAB, hLAB, hWA, hSB⟩ := hsep
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) (-(5 / 2)) := ⟨le_rfl, by norm_num⟩
  have hne : iW ≠ iS := by
    rintro rfl
    have hsub : band b0 iW ⊆ A ∪ B := by
      rw [← hLAB, hL0, bandSet_eq_iUnion]
      exact subset_iUnion _ iW
    have hpW : b0 iW (tW + cW * -3, eW * 0) ∈ band b0 iW ∩ A := by
      refine ⟨⟨_, ⟨mem_univ _, by simp⟩, rfl⟩, hWA ?_⟩
      rw [hW (-3) hm3 0 hz]
      have := overStrip_mem_smoothingArc (α := -1) (β := 1) hm1 h1' hz
      rw [show (3 : ℝ) * -1 = -3 by norm_num] at this
      exact ⟨_, this, rfl⟩
    have hpS : b0 iW (tS + cS * -3, eS * 0) ∈ band b0 iW ∩ B := by
      refine ⟨⟨_, ⟨mem_univ _, by simp⟩, rfl⟩, hSB ?_⟩
      rw [hS (-3) hm3 0 hz]
      have := underStrip_mem_smoothingArc (α := 1) (β := -1) h1' hm1 hz
      rw [show (3 : ℝ) * -1 = -3 by norm_num] at this
      exact ⟨_, this, rfl⟩
    obtain ⟨x, -, hxA, hxB⟩ := (isPreconnected_closed_iff.mp (hb0.isConnected_band iW).isPreconnected)
      A B hA hB hsub ⟨_, hpW⟩ ⟨_, hpS⟩
    exact Set.disjoint_left.mp hAB hxA hxB
  refine ⟨n0, b0, iW, iS, tW, cW, eW, tS, cS, eS, hb0, hL0, hne, hcW, heW, hcS, heS,
    fun x hx s hs => ?_, fun y hy s hs => ?_⟩
  · rw [hW x hx s hs, overStrip, hill_eq_zero (by nlinarith [hx.1, hx.2])]
  · rw [hS y hy s hs, underStrip, hill_eq_zero (by nlinarith [hy.1, hy.2]), neg_zero]

/-- **The bands of the `0`-smoothing at a crossing of a band with itself**, run through in the
same sense along the two strands: the `0`-smoothing is swept out by a family of bands of which
the western and the southern arm of the flat cross are affine lengthwise pieces, on the full
width, of two different bands. -/
theorem exists_bands_zero_of_mul_pos {i : Fin n}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hc : 0 < c₁ * c₂) :
    ∃ (n0 : ℕ) (b0 : Fin n0 → ℝ × ℝ → M) (iW iS : Fin n0) (tW cW eW tS cS eS : ℝ),
      IsBandFamily I b0 ∧ (L0 : Set M) = bandSet b0 ∧ iW ≠ iS ∧ cW ≠ 0 ∧ |eW| = 1 ∧ cS ≠ 0 ∧
        |eS| = 1 ∧
        (∀ x ∈ Icc (-3 : ℝ) (-(5 / 2)), ∀ s ∈ Icc (-1 : ℝ) 1,
          b0 iW (tW + cW * x, eW * s) = φ !₂[x, s / 4, 0]) ∧
        ∀ y ∈ Icc (-3 : ℝ) (-(5 / 2)), ∀ s ∈ Icc (-1 : ℝ) 1,
          b0 iS (tS + cS * y, eS * s) = φ !₂[s / 4, y, 0] :=
  h.exists_bands_zero_of_numComponents (h.numComponents_zero_of_mul_pos hc)

end Skein.KCF
