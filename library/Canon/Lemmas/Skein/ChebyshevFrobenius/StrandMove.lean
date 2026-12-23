/-
One-strand moves of a picture in a coordinate ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellMove
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.TwistSurgery

/-!
# One-strand moves of a picture in a coordinate ball

Let a family of bands meet an oriented coordinate ball `φ` of a manifold in the image of a
picture, a subset of the standard ball of `ℝ³`, which consists of a strand `σ₀`, the image of
the rectangle `[-3, 3] × [-1, 1]`, and of a rest `Z`.  A *one-strand move* replaces the strand
`σ₀` by another strand `σ₁` inside a cell `Γ` of the standard ball which contains both strands
and misses the rest: in the coordinates of the cell the two strands are strips of the standard
ball which are joined by a family of germs of strips.

* `Skein.KCF.IsStrandMove Γ σ₀ σ₁ Z`: the data of a one-strand move, in the coordinates of the
  cube.
* `Skein.KCF.IsStrandMove.exists_move`: if the strand `σ₀` is a lengthwise piece of a band of
  the family, parametrised by a clock which is affine near the two ends, then the framed link
  of the family is isotopic to a framed link with the picture `σ₁ ∪ Z` in the ball, which has a
  family of bands with the strand `σ₁` as an affinely parametrised lengthwise piece, and with
  the same parametrisation as before on the rest `Z`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

/-- **A one-strand move of a picture in the standard cube.**  The cell `Γ` is an oriented
coordinate ball of `ℝ³` inside the standard ball, which misses the rest `Z` of the picture; the
strands `σ₀` and `σ₁` are, on the rectangle `[-3, 3] × [-1, 1]`, the images under `Γ` of two
strips of the standard ball which are joined by a family of germs of strips. -/
structure IsStrandMove (Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ₀ σ₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (Z : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isOrientedBall : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ
  image_subset : Γ '' standardBall ⊆ standardBall
  disjoint : Disjoint Z (Γ '' standardBall)
  exists_strips : ∃ (S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)), IsStripOn 1 S₀ ℓ ∧ IsStripOn 1 S₁ ℓ ∧
      StripIsotopic S₀ ℓ S₁ ℓ ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, Γ (S₀ (t, s)) = σ₀ (t, s)) ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, Γ (S₁ (t, s)) = σ₁ (t, s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {σ₀ σ₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- A clock on `[-3, 3]` which is affine with the speed `lam` near the two ends takes every
value of `[-3, 3]`. -/
private theorem exists_clock_eq {κ : ℝ → ℝ} {lam : ℝ}
    (hκ : ContinuousOn κ (Icc (-3 : ℝ) 3))
    (hκ₀ : ∀ t ∈ Icc (-3 : ℝ) (-2), κ t = -3 + lam * (t + 3))
    (hκ₁ : ∀ t ∈ Icc (2 : ℝ) 3, κ t = 3 + lam * (t - 3)) {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) :
    ∃ t ∈ Icc (-3 : ℝ) 3, κ t = y := by
  have h0 : κ (-3) = -3 := by
    rw [hκ₀ (-3) ⟨le_rfl, by norm_num⟩]
    ring
  have h1 : κ 3 = 3 := by
    rw [hκ₁ 3 ⟨by norm_num, le_rfl⟩]
    ring
  have := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 3) hκ
  rw [h0, h1] at this
  exact this hy

/-- **A one-strand move in a coordinate ball.**  Let the family of bands `b` meet the oriented
coordinate ball `φ` in the image of the picture `σ₀ ∪ Z`, and let the strand `σ₀` be the
lengthwise piece `b i₀ (t₀ + c κ t, e s)` of the band `i₀`, for a clock `κ` of `[-3, 3]` which is
affine with a speed `lam < 3` near the two ends.  Then a one-strand move from `σ₀` to `σ₁`
gives a framed link isotopic to the link of `b`, which differs from it only in the ball, where
it is the image of the picture `σ₁ ∪ Z`; it has a family of bands `b'` with the strand `σ₁` as an
affinely parametrised lengthwise piece of the band `i₀`, and which agrees with `b` at all
parameters of the rest `Z`. -/
theorem IsStrandMove.exists_move [T2Space M] (hm : IsStrandMove Γ σ₀ σ₁ Z)
    (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b) (hZ : Z ⊆ standardBall)
    (hZc : IsCompact Z)
    (hbT : bandSet b ∩ φ '' standardBall =
      φ '' (σ₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ Z))
    {κ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) (hlam3 : lam < 3)
    (hκ : ContinuousOn κ (Icc (-3 : ℝ) 3))
    (hκ₀ : ∀ t ∈ Icc (-3 : ℝ) (-2), κ t = -3 + lam * (t + 3))
    (hκ₁ : ∀ t ∈ Icc (2 : ℝ) 3, κ t = 3 + lam * (t - 3))
    (hκ3 : ∀ t ∈ Icc (-3 : ℝ) 3, |κ t| ≤ 3)
    {i₀ : Fin n} {t₀ c e : ℝ} (hc : c ≠ 0) (he : |e| = 1)
    (hwin : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (t₀ + c * κ t, e * s) = φ (σ₀ (t, s))) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (hb' : IsBandFamily I b') (t₀' c' e' : ℝ), c' ≠ 0 ∧ |e'| = 1 ∧
      bandSet b' ∩ φ '' standardBall =
        φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ Z) ∧
      bandSet b' \ φ '' standardBall = bandSet b \ φ '' standardBall ∧
      (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M).IsotopicB ⟨bandSet b', n, b', hb', rfl⟩ ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₀ (t₀' + c' * t, e' * s) = φ (σ₁ (t, s))) ∧
      ∀ i τ s, |s| ≤ 1 → b i (τ, s) ∈ φ '' Z → b' i (τ, s) = b i (τ, s) := by
  obtain ⟨S₀, S₁, ℓ, hS₀, hS₁, hiso, hΓ₀, hΓ₁⟩ := hm.exists_strips
  have hinj : InjOn φ standardBall := hφ.2.2
  have hΓinj : InjOn Γ standardBall := hm.isOrientedBall.2.2
  have hγ : IsOrientedBall o fun p => φ (Γ p) :=
    hφ.comp_euclidean hm.isOrientedBall hm.image_subset
  have hee : e * e = 1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 he with h | h <;> rw [h] <;> norm_num
  -- the two strands in the cell
  have himg₀ : Γ '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      σ₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [image_image]
    exact image_congr fun q hq => hΓ₀ q.1 hq.1 q.2 hq.2
  have himg₁ : Γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [image_image]
    exact image_congr fun q hq => hΓ₁ q.1 hq.1 q.2 hq.2
  have hsub₀ : σ₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ Γ '' standardBall := by
    rw [← himg₀]
    refine image_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hS₀.mem q.1 hq.1 q.2 (abs_le.2 hq.2)
  have hsub₁ : σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ Γ '' standardBall := by
    rw [← himg₁]
    refine image_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hS₁.mem q.1 hq.1 q.2 (abs_le.2 hq.2)
  have hγimg : (fun p => φ (Γ p)) '' standardBall = φ '' (Γ '' standardBall) :=
    (image_image φ Γ standardBall).symm
  have hγ₀ : (fun p => φ (Γ p)) '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      φ '' (σ₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← himg₀, image_image φ Γ]
  have hγ₁ : (fun p => φ (Γ p)) '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← himg₁, image_image φ Γ]
  -- the family meets the cell in the strand
  have hset : bandSet b ∩ (fun p => φ (Γ p)) '' standardBall =
      (fun p => φ (Γ p)) '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [hγ₀, hγimg]
    apply Subset.antisymm
    · rintro x ⟨hx, p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := hbT.subset ⟨hx, p, hm.image_subset hp, rfl⟩
      have hqb : q ∈ standardBall :=
        hq.elim (fun h => hm.image_subset (hsub₀ h)) fun h => hZ h
      have hqp' : q = p := hinj hqb (hm.image_subset hp) hqp
      subst hqp'
      rcases hq with hq | hq
      · exact ⟨q, hq, rfl⟩
      · exact absurd hp (Set.disjoint_left.1 hm.disjoint hq)
    · rintro x ⟨q, hq, rfl⟩
      exact ⟨(hbT.superset ⟨q, Or.inl hq, rfl⟩).1, q, hsub₀ hq, rfl⟩
  -- the window is shorter than a period
  have hc6 : 6 * |c| < 1 := by
    by_contra hlt
    rw [not_lt] at hlt
    have hcpos : 0 < |c| := abs_pos.2 hc
    have hy : -3 + 1 / |c| ∈ Icc (-3 : ℝ) 3 := by
      refine ⟨by linarith [one_div_pos.2 hcpos], ?_⟩
      have : 1 / |c| ≤ 6 := by
        rw [div_le_iff₀ hcpos]
        linarith
      linarith
    obtain ⟨t', ht', hκt'⟩ := exists_clock_eq hκ hκ₀ hκ₁ hy
    have hκm3 : κ (-3) = -3 := by
      rw [hκ₀ (-3) ⟨le_rfl, by norm_num⟩]
      ring
    have hm3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 := hwin t' ht' 0 hs0
    have h2 := hwin (-3) hm3 0 hs0
    rw [hκt'] at h1
    rw [hκm3] at h2
    have hper : b i₀ (t₀ + c * (-3 + 1 / |c|), e * 0) = b i₀ (t₀ + c * -3, e * 0) := by
      rcases abs_cases c with ⟨h, -⟩ | ⟨h, -⟩
      · have : t₀ + c * (-3 + 1 / |c|) = t₀ + c * -3 + ((1 : ℤ) : ℝ) := by
          rw [h]
          field_simp
          push_cast
          ring
        rw [this, hb.apply_add_int]
      · have : t₀ + c * (-3 + 1 / |c|) = t₀ + c * -3 + ((-1 : ℤ) : ℝ) := by
          rw [h]
          field_simp
          push_cast
          ring
        rw [this, hb.apply_add_int]
    rw [h1, h2] at hper
    have hmem : ∀ t ∈ Icc (-3 : ℝ) 3, σ₀ (t, 0) ∈ standardBall := fun t ht =>
      hm.image_subset (hsub₀ ⟨(t, 0), ⟨ht, hs0⟩, rfl⟩)
    have h3 := hinj (hmem t' ht') (hmem (-3) hm3) hper
    rw [← hΓ₀ t' ht' 0 hs0, ← hΓ₀ (-3) hm3 0 hs0] at h3
    have h4 := hΓinj (hS₀.mem t' ht' 0 (by norm_num)) (hS₀.mem (-3) hm3 0 (by norm_num)) h3
    have h5 := (hS₀.inj t' ht' (-3) hm3 0 0 (by norm_num) (by norm_num) h4).1
    rw [h5, hκm3] at hκt'
    have : 1 / |c| = 0 := by linarith
    exact (one_div_pos.2 hcpos).ne' this
  -- the cell
  have hcc : 0 < c * c := mul_self_pos.2 hc
  have hcell : IsCell I o b (fun p => φ (Γ p)) i₀ (t₀ - 3 * c) (c * lam) (t₀ + 3 * c) (c * lam)
      e := by
    refine ⟨hb, hγ, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : c * lam * (t₀ + 3 * c - (t₀ - 3 * c)) = 6 * lam * (c * c) := by ring
      rw [this]
      positivity
    · have : c * lam * (t₀ + 3 * c - (t₀ - 3 * c)) = 6 * lam * (c * c) := by ring
      rw [this]
      positivity
    · have : t₀ + 3 * c - (t₀ - 3 * c) = 6 * c := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact hc6
    · have : t₀ + 3 * c - (t₀ - 3 * c) = 6 * c := by ring
      rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hlam]
      nlinarith [abs_pos.2 hc]
    · intro t ht s hs
      have ht3 : t ∈ Icc (-3 : ℝ) 3 := ⟨ht.1, by linarith [ht.2]⟩
      have h1 := hwin t ht3 s hs
      rw [hκ₀ t ht, ← hΓ₀ t ht3 s hs,
        hS₀.flat t s (by rw [le_abs]; right; linarith [ht.2])] at h1
      rw [← h1]
      congr 2
      ring
    · intro t ht s hs
      have ht3 : t ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.1], ht.2⟩
      have h1 := hwin t ht3 s hs
      rw [hκ₁ t ht, ← hΓ₀ t ht3 s hs,
        hS₀.flat t s (by rw [le_abs]; left; exact ht.1)] at h1
      rw [← h1]
      congr 2
      ring
    · rw [hset, hγ₀]
      apply Subset.antisymm
      · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        have hκq := abs_le.1 (hκ3 q.1 hq.1)
        refine ⟨(t₀ + c * κ q.1, e * q.2), ⟨?_, ?_⟩, hwin q.1 hq.1 q.2 hq.2⟩
        · rw [mem_uIcc]
          rcases lt_or_gt_of_ne hc with h | h
          · right
            constructor <;> nlinarith [hκq.1, hκq.2]
          · left
            constructor <;> nlinarith [hκq.1, hκq.2]
        · have : |e * q.2| ≤ 1 := by
            rw [abs_mul, he, one_mul]
            exact abs_le.2 hq.2
          exact abs_le.1 this
      · rintro _ ⟨⟨τ, s'⟩, ⟨hτ, hs'⟩, rfl⟩
        have hy : (τ - t₀) / c ∈ Icc (-3 : ℝ) 3 := by
          rw [mem_uIcc] at hτ
          rcases lt_or_gt_of_ne hc with h | h
          · rcases hτ with hτ | hτ
            · exfalso
              nlinarith [hτ.1, hτ.2]
            · constructor
              · rw [le_div_iff_of_neg h]
                linarith [hτ.2]
              · rw [div_le_iff_of_neg h]
                linarith [hτ.1]
          · rcases hτ with hτ | hτ
            · constructor
              · rw [le_div_iff₀ h]
                linarith [hτ.1]
              · rw [div_le_iff₀ h]
                linarith [hτ.2]
            · exfalso
              nlinarith [hτ.1, hτ.2]
        obtain ⟨t, ht, hκt⟩ := exists_clock_eq hκ hκ₀ hκ₁ hy
        have hes : e * s' ∈ Icc (-1 : ℝ) 1 := by
          have : |e * s'| ≤ 1 := by
            rw [abs_mul, he, one_mul]
            exact abs_le.2 hs'
          exact abs_le.1 this
        refine ⟨σ₀ (t, e * s'), ⟨(t, e * s'), ⟨ht, hes⟩, rfl⟩, ?_⟩
        rw [← hwin t ht (e * s') hes, hκt]
        have h1 : t₀ + c * ((τ - t₀) / c) = τ := by
          field_simp
          ring
        have h2 : e * (e * s') = s' := by rw [← mul_assoc, hee, one_mul]
        rw [h1, h2]
  -- the rest of the picture stays away from the window
  have hKd : ∀ τ s, |s| ≤ 1 → b i₀ (τ, s) ∈ φ '' Z → τ ∉ uIcc (t₀ - 3 * c) (t₀ + 3 * c) := by
    intro τ s hs hK hτ
    have h1 : b i₀ (τ, s) ∈ bandSet b ∩ (fun p => φ (Γ p)) '' standardBall := by
      rw [hcell.inter]
      exact ⟨(τ, s), ⟨hτ, abs_le.1 hs⟩, rfl⟩
    obtain ⟨p, hp, hpx⟩ := h1.2
    obtain ⟨z, hz, hzx⟩ := hK
    have hpz : Γ p = z := hinj (hm.image_subset ⟨p, hp, rfl⟩) (hZ hz) (hpx.trans hzx.symm)
    exact Set.disjoint_left.1 hm.disjoint hz ⟨p, hp, hpz⟩
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ s, |s| ≤ 1 → b i₀ (τ, s) ∈ φ '' Z →
      ∀ k : ℤ, τ + (k : ℝ) ∉ Icc (min (t₀ - 3 * c) (t₀ + 3 * c) - δ)
        (max (t₀ - 3 * c) (t₀ + 3 * c) + δ) := by
    set lo := min (t₀ - 3 * c) (t₀ + 3 * c) with hlo
    set hi := max (t₀ - 3 * c) (t₀ + 3 * c) with hhi
    have hKc : IsClosed (φ '' Z) := (hZc.image hφ.1.continuous).isClosed
    set A : Set (ℝ × ℝ) := (Icc (lo - 1) (hi + 1) ×ˢ Icc (-1 : ℝ) 1) ∩ b i₀ ⁻¹' (φ '' Z) with hA
    have hAc : IsCompact A :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (hKc.preimage (hb.continuous i₀))
    have hAout : ∀ q ∈ A, 0 < max (lo - q.1) (q.1 - hi) := by
      rintro ⟨τ, s⟩ ⟨⟨-, hs⟩, hK⟩
      have := hKd τ s (abs_le.2 hs) hK
      rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at this
      rcases this with h | h
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    obtain ⟨δ₀, hδ₀, hδ₀A⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q ∈ A, δ₀ ≤ max (lo - q.1) (q.1 - hi) := by
      rcases A.eq_empty_or_nonempty with hAe | hAne
      · exact ⟨1, one_pos, by simp [hAe]⟩
      · have hcont : ContinuousOn (fun q : ℝ × ℝ => max (lo - q.1) (q.1 - hi)) A :=
          (Continuous.max (continuous_const.sub continuous_fst)
            (continuous_fst.sub continuous_const)).continuousOn
        obtain ⟨q₀, hq₀, hmin⟩ := hAc.exists_isMinOn hAne hcont
        exact ⟨_, hAout q₀ hq₀, fun q hq => hmin hq⟩
    refine ⟨min (δ₀ / 2) (1 / 2), by positivity, ?_⟩
    intro τ s hs hK k hk
    have hle1 : min (δ₀ / 2) (1 / 2) ≤ δ₀ / 2 := min_le_left _ _
    have hle2 : min (δ₀ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hq : (τ + (k : ℝ), s) ∈ A := by
      refine ⟨⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, abs_le.1 hs⟩, ?_⟩
      show b i₀ (τ + (k : ℝ), s) ∈ φ '' Z
      rw [hb.apply_add_int]
      exact hK
    have h1 := hδ₀A _ hq
    have h2 : max (lo - (τ + (k : ℝ))) (τ + (k : ℝ) - hi) ≤ δ₀ / 2 :=
      max_le (by linarith [hk.1]) (by linarith [hk.2])
    linarith
  -- the move
  obtain ⟨b', t₀', c', e', hb', hc', he', hset', hiso', hpiece, hother, hoff⟩ :=
    hcell.exists_move hS₀ hS₁ hiso hset hδ
  refine ⟨b', hb', t₀', c', e', hc', he', ?_, ?_, hiso', ?_, ?_⟩
  · rw [hset', hγ₁, hγimg, union_inter_distrib_right]
    have h1 : φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∩ φ '' standardBall =
        φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) :=
      inter_eq_left.2 (image_mono (hsub₁.trans hm.image_subset))
    have h2 : (bandSet b \ φ '' (Γ '' standardBall)) ∩ φ '' standardBall = φ '' Z := by
      apply Subset.antisymm
      · rintro x ⟨⟨hx, hnot⟩, hxb⟩
        obtain ⟨q, hq, rfl⟩ := hbT.subset ⟨hx, hxb⟩
        rcases hq with hq | hq
        · exact absurd ⟨q, hsub₀ hq, rfl⟩ hnot
        · exact ⟨q, hq, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        have hqb := hbT.superset ⟨q, Or.inr hq, rfl⟩
        refine ⟨⟨hqb.1, ?_⟩, hqb.2⟩
        rintro ⟨p, hp, hpq⟩
        have : p = q := hinj (hm.image_subset hp) (hZ hq) hpq
        exact Set.disjoint_left.1 hm.disjoint hq (this ▸ hp)
    rw [h1, h2, image_union, union_comm]
  · rw [hset', hγ₁, hγimg, union_sdiff_distrib]
    have h1 : φ '' (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) \ φ '' standardBall = ∅ :=
      sdiff_eq_empty.2 (image_mono (hsub₁.trans hm.image_subset))
    have h2 : (bandSet b \ φ '' (Γ '' standardBall)) \ φ '' standardBall =
        bandSet b \ φ '' standardBall := by
      rw [sdiff_sdiff, union_eq_right.2 (image_mono hm.image_subset)]
    rw [h1, h2, union_empty]
  · intro t ht s hs
    rw [hpiece t ht s hs, hΓ₁ t ht s hs]
  · intro i τ s hs hK
    by_cases hi : i = i₀
    · subst hi
      exact hoff τ s hs (hδK τ s hs hK)
    · exact hother i hi τ s hs

end Skein.KCF
