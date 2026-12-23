/-
A stated tangle of the bigon which is straight near the boundary lines is isotopic to a collared
one.
-/
import Canon.Lemmas.Skein.BigonWallLevels
import Canon.Lemmas.Skein.BigonWallMove

/-!
# From straight ends to the collar normal form

A parametrisation of a stated tangle of the bigon is *straight near the boundary lines* when
over the two collars the bands are the translates, orthogonally to the boundary lines, of the
ends, with vertical segments across the bands.  A wall move
(`Canon/Lemmas/Skein/BigonWallMove.lean`) then brings the ends on each boundary line to the
levels `0, 1, …` in the order of their heights (`Canon/Lemmas/Skein/BigonWallLevels.lean`),
which makes the tangle collared (`Skein.Bigon.IsCollaredParam`).

## Main definitions and results

* `Skein.Bigon.IsStraightParam δ c a`: the parametrisation is straight near the boundary lines.
* `Skein.Bigon.IsStraightParam.exists_isCollaredParam`: a stated tangle with such a
  parametrisation is isotopic to a collared one.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-- The parametrisation `c`, `a` of bands in the thickened bigon is *straight near the boundary
lines*, over the two collars of width `δ`:

* a point over `x ≤ δ` is a point of the bands exactly when the point of the left boundary line
  with the same second coordinate and the same height is one; likewise over `x ≥ 1 - δ` with
  the right boundary line;
* at a point of a rectangle over the two collars, off the boundary lines, the segment across the
  band is vertical, run through upwards, and the first coordinate of the curve along the band
  has a non-zero derivative. -/
structure IsStraightParam (δ : ℝ) {n m : ℕ} (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop where
  /-- The width of the collars is positive. -/
  pos : 0 < δ
  /-- The collars are narrow. -/
  le : δ ≤ 1 / 4
  /-- The bands over the left collar. -/
  left : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ δ →
    (p ∈ bandSystemSet c a ↔
      ((⟨0, left_mem_Icc.2 zero_le_one⟩, p.1.2), p.2) ∈ bandSystemSet c a)
  /-- The bands over the right collar. -/
  right : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
    (p ∈ bandSystemSet c a ↔
      ((⟨1, right_mem_Icc.2 zero_le_one⟩, p.1.2), p.2) ∈ bandSystemSet c a)
  /-- The rectangles cross the collars vertically and transversally. -/
  vertical : ∀ j, ∀ p ∈ bandRect,
    (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) →
      (∀ s ∈ Icc (-1 : ℝ) 1, (a j (p.1, s)).1 = (a j p).1) ∧
        StrictMonoOn (fun s => (a j (p.1, s)).2) (Icc (-1) 1) ∧
        ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => ((a j (t, p.2)).1.1 : ℝ)) d p.1

section Wall

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- A point of the bands of a boundary tangle of the strip on a boundary line lies on an end
over this line. -/
theorem IsTangleParam.exists_end_of_mem_wall
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {w : Icc (0 : ℝ) 1}
    (hw : (w : ℝ) = 0 ∨ (w : ℝ) = 1) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : p ∈ bandSystemSet c a) (hx : p.1.1 = w) :
    ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧ p ∈ endSegment a e := by
  obtain ⟨e, s, hs, rfl⟩ := h.exists_mem_endSegment hp
    ((mem_boundary_thickStrip_iff p).2 (by rw [hx]; exact hw))
  refine ⟨e, ?_, s, hs, rfl⟩
  rw [← (h.2.1 e.1 _ (endParam_mem e.2) s hs).2, hx]

variable {w : Icc (0 : ℝ) 1} {N : ℕ} {g τ : ℝ → ℝ} {κ : Fin m × Bool → ℕ} {D : Set ℝ}

/-- The image of the bands over a collar under a map which there shifts along the boundary line
by `τ` and changes the heights by `g`, for the levels `κ` of the ends on the line: the flat
bands at the levels `k < N`. -/
theorem mem_image_iff_of_wallLevels
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hw : (w : ℝ) = 0 ∨ (w : ℝ) = 1)
    (hW1 : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      κ e < N ∧ ∀ p ∈ endSegment a e, p.1.2 + τ p.2 = κ e ∧ |g p.2 - κ e| ≤ 1 / 4)
    (hW2 : ∀ k < N, ∀ z : ℝ, |z - k| ≤ 1 / 4 → ∃ e : Fin m × Bool,
      ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧ κ e = k ∧ ∃ p ∈ endSegment a e, g p.2 = z)
    (hstr : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ∈ D →
      (p ∈ bandSystemSet c a ↔ ((w, p.1.2), p.2) ∈ bandSystemSet c a))
    {F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hF1 : ∀ p, (F p).1.1 = p.1.1)
    (hF : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ∈ D →
      F p = ((p.1.1, p.1.2 + τ p.2), g p.2))
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : (q.1.1 : ℝ) ∈ D) :
    q ∈ F '' bandSystemSet c a ↔ ∃ k : ℕ, k < N ∧ q.1.2 = k ∧ |q.2 - k| ≤ 1 / 4 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hF1] at hq
    obtain ⟨e, he, hpe⟩ := IsTangleParam.exists_end_of_mem_wall h hw ((hstr p hq).1 hp) rfl
    obtain ⟨hk, hlev⟩ := hW1 e he
    obtain ⟨h1, h2⟩ := hlev _ hpe
    rw [hF p hq]
    exact ⟨κ e, hk, h1, h2⟩
  · rintro ⟨k, hk, hy, hz⟩
    obtain ⟨e, he, hκ, p₀, hp₀, hg⟩ := hW2 k hk q.2 hz
    have hp₀w : p₀.1.1 = w := by
      obtain ⟨s, hs, rfl⟩ := hp₀
      exact Subtype.ext (by rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs).2, he])
    have hp₀B : p₀ ∈ bandSystemSet c a := (h.endSegment_subset e hp₀).1
    have hp : (((q.1.1, p₀.1.2), p₀.2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ bandSystemSet c a := by
      refine (hstr ((q.1.1, p₀.1.2), p₀.2) hq).2 ?_
      have e₀ : (((w, p₀.1.2), p₀.2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) = p₀ :=
        Prod.ext (Prod.ext hp₀w.symm rfl) rfl
      rw [e₀]
      exact hp₀B
    refine ⟨_, hp, ?_⟩
    rw [hF ((q.1.1, p₀.1.2), p₀.2) hq]
    refine Prod.ext (Prod.ext rfl ?_) hg
    show p₀.1.2 + τ p₀.2 = q.1.2
    rw [((hW1 e he).2 p₀ hp₀).1, hκ, hy]

/-- Along a vertical segment across a band over a collar the shift `τ` along the boundary line
is constant. -/
theorem shift_eq_of_wallLevels
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hw : (w : ℝ) = 0 ∨ (w : ℝ) = 1)
    (hW1 : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      κ e < N ∧ ∀ p ∈ endSegment a e, p.1.2 + τ p.2 = κ e ∧ |g p.2 - κ e| ≤ 1 / 4)
    (hstr : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ∈ D →
      (p ∈ bandSystemSet c a ↔ ((w, p.1.2), p.2) ∈ bandSystemSet c a))
    {j : Fin m} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z₀ : Icc (0 : ℝ) 1 × ℝ}
    (hz₀ : (z₀.1 : ℝ) ∈ D) (hv : ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = z₀)
    {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) :
    τ (a j (t, s)).2 = τ (a j (t, s')).2 := by
  have hmem : ∀ r ∈ Icc (-1 : ℝ) 1, a j (t, r) ∈ bandSystemSet c a := fun r hr =>
    Or.inr (mem_iUnion.2 ⟨j, (t, r), ⟨ht, hr⟩, rfl⟩)
  have hcont : ContinuousOn (fun r : ℝ => (((w, z₀.2), (a j (t, r)).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ)) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.prodMk (continuous_snd.comp_continuousOn
      ((h.1.2.1 j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr => ⟨ht, hr⟩))
  have hV := isPreconnected_Icc.image _ hcont
  have hsub : (fun r : ℝ => (((w, z₀.2), (a j (t, r)).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ)) ''
      Icc (-1 : ℝ) 1 ⊆ bandSystemSet c a ∩
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨?_, (mem_boundary_thickStrip_iff _).2 hw⟩
    have h1 := (hstr (a j (t, r)) (by rw [hv r hr]; exact hz₀)).1 (hmem r hr)
    rwa [hv r hr] at h1
  obtain ⟨e, he, hpe⟩ := IsTangleParam.exists_end_of_mem_wall h hw
    (hsub ⟨s, hs, rfl⟩).1 rfl
  have hVe := h.subset_endSegment_of_isPreconnected hV hsub ⟨s, hs, rfl⟩ hpe
  have h1 := ((hW1 e he).2 _ (hVe ⟨s, hs, rfl⟩)).1
  have h2 := ((hW1 e he).2 _ (hVe ⟨s', hs', rfl⟩)).1
  simp only at h1 h2
  linarith

end Wall

/-! ### The two cutoffs -/

/-- A smooth function which is `1` for `x ≤ 1/4` and `0` for `x ≥ 1/2`. -/
def cutLeft (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * x - 1)

/-- A smooth function which is `0` for `x ≤ 1/2` and `1` for `x ≥ 3/4`. -/
def cutRight (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x - 2)

theorem contDiff_cutLeft : ContDiff ℝ ∞ cutLeft :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_cutRight : ContDiff ℝ ∞ cutRight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem cutLeft_of_le {x : ℝ} (hx : x ≤ 1 / 4) : cutLeft x = 1 := by
  rw [cutLeft, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cutLeft_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : cutLeft x = 0 := by
  rw [cutLeft, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem cutRight_of_le {x : ℝ} (hx : x ≤ 1 / 2) : cutRight x = 0 := by
  rw [cutRight, Real.smoothTransition.zero_of_nonpos (by linarith)]

theorem cutRight_of_ge {x : ℝ} (hx : 3 / 4 ≤ x) : cutRight x = 1 := by
  rw [cutRight, Real.smoothTransition.one_of_one_le (by linarith)]

theorem cutLeft_mem_Icc (x : ℝ) : cutLeft x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem cutRight_mem_Icc (x : ℝ) : cutRight x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The change of heights which goes from the identity to `gL` near the left boundary line and
to `gR` near the right one has positive derivative at all times of `[0, 1]`. -/
theorem deriv_wallHeight_pos {gL gR : ℝ → ℝ} (hgL : ContDiff ℝ ∞ gL) (hgR : ContDiff ℝ ∞ gR)
    (hL : ∀ z, 0 < deriv gL z) (hR : ∀ z, 0 < deriv gR z) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (x z : ℝ) :
    0 < deriv (fun z' => z' + u * (cutLeft x * (gL z' - z') + cutRight x * (gR z' - z'))) z := by
  have hdL : HasDerivAt gL (deriv gL z) z := (hgL.differentiable (by simp) z).hasDerivAt
  have hdR : HasDerivAt gR (deriv gR z) z := (hgR.differentiable (by simp) z).hasDerivAt
  have hd : HasDerivAt
      (fun z' => z' + u * (cutLeft x * (gL z' - z') + cutRight x * (gR z' - z')))
      (1 + u * (cutLeft x * (deriv gL z - 1) + cutRight x * (deriv gR z - 1))) z :=
    (hasDerivAt_id z).add ((((hdL.sub (hasDerivAt_id z)).const_mul (cutLeft x)).add
      ((hdR.sub (hasDerivAt_id z)).const_mul (cutRight x))).const_mul u)
  rw [hd.deriv]
  have key : ∀ {β d : ℝ}, β ∈ Icc (0 : ℝ) 1 → 0 < d → 0 < 1 + u * (β * (d - 1)) := by
    intro β d hβ hd
    have ha0 : 0 ≤ u * β := mul_nonneg hu.1 hβ.1
    have ha1 : u * β ≤ 1 := mul_le_one₀ hu.2 hβ.1 hβ.2
    rcases ha1.lt_or_eq with hlt | heq
    · nlinarith [mul_nonneg ha0 hd.le]
    · have e : 1 + u * (β * (d - 1)) = 1 - u * β + u * β * d := by ring
      rw [e, heq]
      linarith
  rcases le_total x (1 / 2) with hx | hx
  · rw [cutRight_of_le hx, zero_mul, add_zero]
    exact key (cutLeft_mem_Icc x) (hL z)
  · rw [cutLeft_of_ge hx, zero_mul, zero_add]
    exact key (cutRight_mem_Icc x) (hR z)

/-! ### A tangle which is straight near the boundary lines is isotopic to a collared one -/

section Std

variable {δ : ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **From straight to collared.**  A stated tangle of the bigon with a parametrisation which is
straight near the boundary lines is isotopic to a collared one: a wall move, which is the
identity in the first coordinate, brings the ends on each boundary line to the levels
`0, 1, …` in the order of their heights, the end of level `k` over the point of second
coordinate `k` at the heights within `1 / 4` of `k`. -/
theorem IsStraightParam.exists_isCollaredParam (hs : IsStraightParam δ c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (σ : Fin m → Bool → ℤˣ) :
    ∃ (nL nR : ℕ) (F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun i => F ∘ c i) (fun j => F ∘ a j)),
      (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) ∧
        IsCollaredParam δ nL nR (fun i => F ∘ c i) (fun j => F ∘ a j) := by
  obtain ⟨NL, gL, τL, κL, hgL, hgLd, hτL, hL1, hL2⟩ := exists_wallLevels h 0
  obtain ⟨NR, gR, τR, κR, hgR, hgRd, hτR, hR1, hR2⟩ := exists_wallLevels h 1
  -- the wall move
  let B : ℝ → ℝ → ℝ := fun x z => cutLeft x * τL z + cutRight x * τR z
  let Z : ℝ → ℝ → ℝ := fun x z => cutLeft x * (gL z - z) + cutRight x * (gR z - z)
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    ((contDiff_cutLeft.comp contDiff_fst).mul (hτL.comp contDiff_snd)).add
      ((contDiff_cutRight.comp contDiff_fst).mul (hτR.comp contDiff_snd))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2 :=
    ((contDiff_cutLeft.comp contDiff_fst).mul ((hgL.comp contDiff_snd).sub contDiff_snd)).add
      ((contDiff_cutRight.comp contDiff_fst).mul ((hgR.comp contDiff_snd).sub contDiff_snd))
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x z, 0 < deriv (fun z' => z' + u * Z x z') z :=
    fun u hu x z => deriv_wallHeight_pos hgL hgR hgLd hgRd hu x z
  have hmonoZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, StrictMono fun z => z + u * Z x z :=
    fun u hu x => strictMono_of_deriv_pos (hpos u hu x)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- over the collars the wall move is the shift by `τ` and the change of heights by `g`
  have hFL : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ 1 / 4 →
      wallMove B Z 1 p = ((p.1.1, p.1.2 + τL p.2), gL p.2) := by
    intro p hp
    have e1 : B p.1.1 p.2 = τL p.2 := by
      show cutLeft p.1.1 * τL p.2 + cutRight p.1.1 * τR p.2 = _
      rw [cutLeft_of_le hp, cutRight_of_le (by linarith), one_mul, zero_mul, add_zero]
    have e2 : Z p.1.1 p.2 = gL p.2 - p.2 := by
      show cutLeft p.1.1 * (gL p.2 - p.2) + cutRight p.1.1 * (gR p.2 - p.2) = _
      rw [cutLeft_of_le hp, cutRight_of_le (by linarith), one_mul, zero_mul, add_zero]
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * Z p.1.1 p.2) = _
    rw [e1, e2, one_mul, one_mul, add_sub_cancel]
  have hFR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 3 / 4 ≤ (p.1.1 : ℝ) →
      wallMove B Z 1 p = ((p.1.1, p.1.2 + τR p.2), gR p.2) := by
    intro p hp
    have e1 : B p.1.1 p.2 = τR p.2 := by
      show cutLeft p.1.1 * τL p.2 + cutRight p.1.1 * τR p.2 = _
      rw [cutLeft_of_ge (by linarith), cutRight_of_ge hp, one_mul, zero_mul, zero_add]
    have e2 : Z p.1.1 p.2 = gR p.2 - p.2 := by
      show cutLeft p.1.1 * (gL p.2 - p.2) + cutRight p.1.1 * (gR p.2 - p.2) = _
      rw [cutLeft_of_ge (by linarith), cutRight_of_ge hp, one_mul, zero_mul, zero_add]
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * Z p.1.1 p.2) = _
    rw [e1, e2, one_mul, one_mul, add_sub_cancel]
  -- the shift is constant along every end
  have hendB : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 =
        B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2 := by
    intro e s hs
    have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs
    have hx : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = (a e.1 (endParam e.2, 0)).1.1 := by
      rw [h1.2]
    have hy : (a e.1 (endParam e.2, s)).1.2 = (a e.1 (endParam e.2, 0)).1.2 := by rw [h1.2]
    have hps : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
    have hp0 : a e.1 (endParam e.2, 0) ∈ endSegment a e := ⟨0, h0, rfl⟩
    show cutLeft _ * τL _ + cutRight _ * τR _ = cutLeft _ * τL _ + cutRight _ * τR _
    rw [hx]
    rcases (mem_boundary_strip_iff _).1 (h.2.1 e.1 _ (endParam_mem e.2) 0 h0).1 with hw | hw
    · have e1 := ((hL1 e hw).2 _ hps).1
      have e2 := ((hL1 e hw).2 _ hp0).1
      rw [hw, cutRight_of_le (by norm_num), zero_mul, zero_mul, add_zero, add_zero]
      congr 1
      linarith
    · have e1 := ((hR1 e hw).2 _ hps).1
      have e2 := ((hR1 e hw).2 _ hp0).1
      rw [hw, cutLeft_of_ge (by norm_num), zero_mul, zero_mul, zero_add, zero_add]
      congr 1
      linarith
  -- the wall move carries the tangle to tangles at all times
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => wallMove B Z u ∘ c i) (fun j => wallMove B Z u ∘ a j) := by
    intro u hu
    have hendF : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
        (wallMove B Z u (a e.1 (endParam e.2, s))).1 ∈
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
          (wallMove B Z u (a e.1 (endParam e.2, s))).1 =
            (wallMove B Z u (a e.1 (endParam e.2, 0))).1 := by
      intro e s hs
      have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs
      refine ⟨(mem_boundary_strip_iff (wallMove B Z u (a e.1 (endParam e.2, s))).1).2
        ((mem_boundary_strip_iff (a e.1 (endParam e.2, s)).1).1 h1.1), ?_⟩
      show ((a e.1 (endParam e.2, s)).1.1, (a e.1 (endParam e.2, s)).1.2 +
          u * B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2) =
        ((a e.1 (endParam e.2, 0)).1.1, (a e.1 (endParam e.2, 0)).1.2 +
          u * B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2)
      rw [hendB e s hs, h1.2]
    have hupF : ∀ e : Fin m × Bool,
        StrictMonoOn (fun s => (wallMove B Z u (a e.1 (endParam e.2, s))).2) (Icc (-1) 1) := by
      intro e s hs s' hs' hlt
      have hh := h.2.2.1 e.1 _ (endParam_mem e.2) hs hs' hlt
      have hx : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = (a e.1 (endParam e.2, s')).1.1 := by
        rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs).2, (h.2.1 e.1 _ (endParam_mem e.2) s' hs').2]
      show (a e.1 (endParam e.2, s)).2 + u * Z (a e.1 (endParam e.2, s)).1.1 _ <
        (a e.1 (endParam e.2, s')).2 + u * Z (a e.1 (endParam e.2, s')).1.1 _
      rw [hx]
      exact hmonoZ u hu _ hh
    refine h.comp_of_mem_boundary_iff (contMDiff_wallMove_apply hB hZ u)
      (injective_wallMove (hmonoZ u hu)) (injective_mfderiv_wallMove hB hZ (hpos u hu))
      (wallMove_mem_boundary_iff B Z u) ?_ ?_ ?_
    · rintro j t (rfl | rfl) s hs
      · exact hendF (j, false) s hs
      · exact hendF (j, true) s hs
    · rintro j t (rfl | rfl)
      · exact hupF (j, false)
      · exact hupF (j, true)
    · intro p hp q hq hpb hqb hcomp hheq
      have hpX : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        TangleStack.mem_boundary_prod_real_iff.1 hpb
      have hqX : q.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        TangleStack.mem_boundary_prod_real_iff.1 hqb
      have hpX' : (wallMove B Z u p).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (mem_boundary_strip_iff (wallMove B Z u p).1).2 ((mem_boundary_strip_iff p.1).1 hpX)
      have hqX' : (wallMove B Z u q).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (mem_boundary_strip_iff (wallMove B Z u q).1).2 ((mem_boundary_strip_iff q.1).1 hqX)
      rw [connectedComponentIn_boundary_strip hpX', connectedComponentIn_boundary_strip hqX']
        at hcomp
      have hx : (p.1.1 : ℝ) = q.1.1 := by
        have h1 : (wallMove B Z u p).1 ∈
            {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((wallMove B Z u q).1.1 : ℝ)} := by
          rw [← hcomp]
          rfl
        exact h1
      have hz : p.2 = q.2 := by
        have h2 : p.2 + u * Z p.1.1 p.2 = q.2 + u * Z q.1.1 q.2 := hheq
        rw [hx] at h2
        exact (hmonoZ u hu _).injective h2
      refine h.2.2.2 p hp q hq hpb hqb ?_ hz
      rw [connectedComponentIn_boundary_strip hpX, connectedComponentIn_boundary_strip hqX, hx]
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨NL, NR, wallMove B Z 1, hT 1 h11,
    h.isotopicB_comp (contMDiff_wallMove hB hZ) (wallMove_zero B Z) hT σ,
    hs.pos, by linarith [hs.le], fun q hq => ?_, fun q hq => ?_, fun j p hp hcase => ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
    exact mem_image_iff_of_wallLevels (w := ⟨0, left_mem_Icc.2 zero_le_one⟩) (D := Iic δ)
      (F := wallMove B Z 1) h (Or.inl rfl) hL1 hL2 hs.left (fun _ => rfl)
      (fun p hp => hFL p (le_trans hp hs.le)) hq
  · rw [TangleStack.bandSystemSet_comp]
    exact mem_image_iff_of_wallLevels (w := ⟨1, right_mem_Icc.2 zero_le_one⟩) (D := Ici (1 - δ))
      (F := wallMove B Z 1) h (Or.inr rfl) hR1 hR2 hs.right (fun _ => rfl)
      (fun p hp => hFR p (by have := hs.le; have : 1 - δ ≤ (p.1.1 : ℝ) := hp; linarith)) hq
  · have hcase' : (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) := hcase
    obtain ⟨hv1, hv2, hv3⟩ := hs.vertical j p hp hcase'
    have hxs : ∀ s ∈ Icc (-1 : ℝ) 1, ((a j (p.1, s)).1.1 : ℝ) = (a j p).1.1 := fun s hs' => by
      rw [hv1 s hs']
    refine ⟨fun s hs' => ?_, fun s hs' s' hs'' hlt => ?_, hv3⟩
    · have hτ : B (a j (p.1, s)).1.1 (a j (p.1, s)).2 = B (a j p).1.1 (a j p).2 := by
        show cutLeft _ * τL _ + cutRight _ * τR _ = cutLeft _ * τL _ + cutRight _ * τR _
        rw [hxs s hs']
        rcases hcase' with ⟨-, hle⟩ | ⟨hge, -⟩
        · have e1 := shift_eq_of_wallLevels (w := ⟨0, left_mem_Icc.2 zero_le_one⟩) (D := Iic δ)
            h (Or.inl rfl) hL1 hs.left hp.1 (z₀ := (a j p).1) hle hv1 hs' hp.2
          rw [cutRight_of_le (by have := hs.le; linarith), zero_mul, zero_mul, add_zero,
            add_zero, e1]
        · have e1 := shift_eq_of_wallLevels (w := ⟨1, right_mem_Icc.2 zero_le_one⟩)
            (D := Ici (1 - δ)) h (Or.inr rfl) hR1 hs.right hp.1 (z₀ := (a j p).1) hge hv1 hs'
            hp.2
          rw [cutLeft_of_ge (by have := hs.le; linarith), zero_mul, zero_mul, zero_add,
            zero_add, e1]
      show ((a j (p.1, s)).1.1, (a j (p.1, s)).1.2 + 1 * B (a j (p.1, s)).1.1 (a j (p.1, s)).2) =
        ((a j p).1.1, (a j p).1.2 + 1 * B (a j p).1.1 (a j p).2)
      rw [hτ, hv1 s hs']
    · have hh := hv2 hs' hs'' hlt
      show (a j (p.1, s)).2 + 1 * Z (a j (p.1, s)).1.1 _ <
        (a j (p.1, s')).2 + 1 * Z (a j (p.1, s')).1.1 _
      rw [hxs s hs', hxs s' hs'']
      exact hmonoZ 1 h11 _ hh

end Std

end Bigon

end Skein
