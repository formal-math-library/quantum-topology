/-
The centre lines of the bands of the three links of a skein triple.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces
import Canon.Lemmas.Skein.Kauffman.ColumnGeometry
import Canon.Lemmas.Skein.LinkingSign.Defs
import Canon.Lemmas.Skein.SmoothingTransfer

/-!
# The centre lines of the three links of a skein triple

Let `(L₊, L₀, L∞)` be a skein triple at an oriented coordinate ball `φ` of a three-manifold and
`b` the family of bands of `L₊` which crosses in the ball.  Inside the ball the centre lines of
`b` are the images of the centre lines `Skein.KauffmanSphere.crossArcs` of the standard crossing,
and each of the two smoothings is swept out by a family of bands whose centre lines are those of
`b` outside the ball and the images of the centre lines `Skein.KauffmanSphere.zeroArcs`,
respectively `Skein.KauffmanSphere.inftyArcs`, of the standard smoothing inside.  The three sets
of centre lines agree off the image of the box `Skein.KauffmanSphere.crossBox` of half-side
`5/2`.

These are the hypotheses on the sets under which a path transport on the complement of the
centre lines of one of the three links is replaced, inside the ball, by a model transport of
another of the three pictures (`Skein.IsOrientedBall.exists_isCocycleOn_implant`).

## Main results

* `Skein.KCF.IsSkeinTripleAt.coreSet_inter`: the centre lines of `L₊` inside the ball.
* `Skein.KCF.IsSkeinTripleAt.exists_bands_coreSet`: bands of a smoothing with their centre
  lines.
* `Skein.KCF.IsSkeinTripleAt.exists_bands_coreSet_zero`,
  `Skein.KCF.IsSkeinTripleAt.exists_bands_coreSet_infty`: bands of `L₀` and of `L∞` whose centre
  lines are the model ones in the open cube and those of `L₊` off the box.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KauffmanSphere

/-- Off the box of half-side `5/2` the centre lines of each of the two standard smoothings are
those of the standard crossing. -/
theorem mem_smoothing_iff_mem_crossArcs_of_notMem_crossBox {S : Set E3}
    (hS : S = zeroArcs ∨ S = inftyArcs) {p : E3} (hp : p ∉ crossBox) :
    p ∈ S ↔ p ∈ crossArcs := by
  by_cases h2 : 2 < |p 0| ∨ 2 < |p 1|
  · exact mem_smoothing_iff_mem_crossArcs hS h2
  · rw [not_or, not_lt, not_lt] at h2
    have h52 : 5 / 2 < |p 2| := by
      by_contra hn
      refine hp fun k => ?_
      fin_cases k
      · exact h2.1.trans (by norm_num)
      · exact h2.2.trans (by norm_num)
      · exact not_lt.1 hn
    have hz : p 2 ≠ 0 := fun h => by rw [h, abs_zero] at h52; norm_num at h52
    have hhill : ∀ x : ℝ, |hill x| ≤ 1 := fun x =>
      abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩
    constructor
    · intro h
      rcases hS with rfl | rfl
      · exact absurd h.1 hz
      · exact absurd h.1 hz
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · rw [h] at h52
        linarith [hhill (p 0)]
      · rw [h, abs_neg] at h52
        linarith [hhill (p 1)]

end Skein.KauffmanSphere

namespace Skein.KCF

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

omit [T2Space M] in
/-- **The centre lines of `L₊` inside the ball of a skein triple** are the images of the centre
lines of the two bands of the standard crossing. -/
theorem IsSkeinTripleAt.coreSet_inter
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    coreSet b ∩ φ '' standardBall = φ '' (crossArcs ∩ standardBall) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : ∀ {e : ℝ}, |e| = 1 → e ≠ 0 := fun he h0 => by
    rw [h0, abs_zero] at he
    exact zero_ne_one he
  have he₁ : e₁ ≠ 0 := hne h.side_over
  have he₂ : e₂ ≠ 0 := hne h.side_under
  have hes : ∀ {e : ℝ}, |e| = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, |e * s| ≤ 1 := fun he s hs => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  ext x
  constructor
  · rintro ⟨⟨j, s, rfl⟩, hx⟩
    have hband : b j (s, 0) ∈ bandSet b ∩ φ '' standardBall :=
      ⟨⟨j, s, 0, by simp, rfl⟩, hx⟩
    rw [← h.coe_eq, h.inter_crossing] at hband
    obtain ⟨p, ⟨hp, hpb⟩, hpx⟩ := hband
    refine ⟨p, ⟨?_, hpb⟩, hpx⟩
    have h0 := abs_le.1 (hpb 0)
    have h1 := abs_le.1 (hpb 1)
    rcases hp with ⟨hw, hh⟩ | ⟨hw, hh⟩
    · have hs : 4 * p 1 ∈ Icc (-1 : ℝ) 1 := by
        have := abs_le.1 hw
        constructor <;> linarith [this.1, this.2]
      have hpe : p = overStrip (p 0, 4 * p 1) := by
        ext k
        fin_cases k
        · simp [overStrip]
        · simp [overStrip]
        · simpa [overStrip] using hh
      have e := h.over (p 0) ⟨h0.1, h0.2⟩ (4 * p 1) hs
      rw [← hpe, hpx] at e
      have := (h.bands.2.2.2.1 i₁ j _ _ s 0 (hes h.side_over _ hs) (by simp) e).2.1
      refine Or.inl ⟨?_, hh⟩
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' he₁
      · linarith
    · have hs : 4 * p 0 ∈ Icc (-1 : ℝ) 1 := by
        have := abs_le.1 hw
        constructor <;> linarith [this.1, this.2]
      have hpe : p = underStrip (p 1, 4 * p 0) := by
        ext k
        fin_cases k
        · simp [underStrip]
        · simp [underStrip]
        · simpa [underStrip] using hh
      have e := h.under (p 1) ⟨h1.1, h1.2⟩ (4 * p 0) hs
      rw [← hpe, hpx] at e
      have := (h.bands.2.2.2.1 i₂ j _ _ s 0 (hes h.side_under _ hs) (by simp) e).2.1
      refine Or.inr ⟨?_, hh⟩
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' he₂
      · linarith
  · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
    refine ⟨?_, p, hpb, rfl⟩
    have h0 := abs_le.1 (hpb 0)
    have h1 := abs_le.1 (hpb 1)
    rcases hp with ⟨hw, hh⟩ | ⟨hw, hh⟩
    · have hpe : p = overStrip (p 0, 0) := by
        ext k
        fin_cases k
        · simp [overStrip]
        · simpa [overStrip] using hw
        · simpa [overStrip] using hh
      have e := h.over (p 0) ⟨h0.1, h0.2⟩ 0 hz
      rw [← hpe, mul_zero] at e
      exact ⟨i₁, _, e⟩
    · have hpe : p = underStrip (p 1, 0) := by
        ext k
        fin_cases k
        · simpa [underStrip] using hw
        · simp [underStrip]
        · simpa [underStrip] using hh
      have e := h.under (p 1) ⟨h1.1, h1.2⟩ 0 hz
      rw [← hpe, mul_zero] at e
      exact ⟨i₂, _, e⟩

omit [T2Space M] in
/-- A point of the standard ball is sent by the chart of a skein triple to a centre line of
`L₊` exactly when it lies on a centre line of the standard crossing. -/
theorem IsSkeinTripleAt.apply_mem_coreSet_iff
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {q : E3}
    (hq : q ∈ standardBall) : φ q ∈ coreSet b ↔ q ∈ crossArcs := by
  constructor
  · intro hc
    have : φ q ∈ coreSet b ∩ φ '' standardBall := ⟨hc, q, hq, rfl⟩
    rw [h.coreSet_inter] at this
    obtain ⟨p, ⟨hp, hpb⟩, hpq⟩ := this
    rwa [← h.ball.2.2 hpb hq hpq]
  · intro hc
    have : φ q ∈ φ '' (crossArcs ∩ standardBall) := ⟨q, ⟨hc, hq⟩, rfl⟩
    rw [← h.coreSet_inter] at this
    exact this.1

/-- **The bands of a smoothing of a skein triple, with their centre lines.**  The framed link
`X` which agrees with `L₊` outside the ball and is the picture `T` of a smoothing inside is
swept out by a family of bands whose centre lines are those of `L₊` outside the ball and the
images of the centre lines `C` of the smoothing inside. -/
theorem IsSkeinTripleAt.exists_bands_coreSet
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs))
    {X : FramedLink I M} (hin : (X : Set M) ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    (hout : (Lp : Set M) \ φ '' standardBall = (X : Set M) \ φ '' standardBall) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (X : Set M) = bandSet b' ∧
      coreSet b' = coreSet b \ φ '' standardBall ∪ φ '' (C ∩ standardBall) := by
  have hfin : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [h.ball.finrank_eq]; norm_num)
  obtain ⟨n', b', hb', hset, hcore, -⟩ := Skein.exists_bands_of_smoothing h.bands h.ball.1
    h.ball.2.2 (fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall h.ball p).1)
    (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall h.ball p) h.speed_over
    h.speed_under h.side_over h.side_under h.over h.under (h.coe_eq ▸ h.inter_crossing)
    (fun hi => by subst hi; exact h.mul_mul_mul_neg) hT
  refine ⟨n', b', hb', ?_, ?_⟩
  · rw [hset, ← h.coe_eq, hout, ← hin]
    exact (sdiff_union_inter _ _).symm
  · ext x
    exact hcore x

omit [T2Space M] in
/-- Centre lines which are those of `L₊` outside the ball of a skein triple and the images of
the centre lines `C` of a standard smoothing inside: a point of the standard ball is sent to
them exactly when it lies in `C`, and off the image of the box of half-side `5/2` they are the
centre lines of `L₊`. -/
theorem IsSkeinTripleAt.coreSet_of_eq
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {C : Set E3}
    (hC : C = zeroArcs ∨ C = inftyArcs) {S : Set M}
    (hS : S = coreSet b \ φ '' standardBall ∪ φ '' (C ∩ standardBall)) :
    (∀ q ∈ standardBall, (φ q ∈ S ↔ q ∈ C)) ∧
      ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ S) := by
  have hin : ∀ q ∈ standardBall, (φ q ∈ S ↔ q ∈ C) := by
    intro q hq
    rw [hS]
    constructor
    · rintro (⟨-, hn⟩ | ⟨p, ⟨hp, hpb⟩, hpq⟩)
      · exact absurd ⟨q, hq, rfl⟩ hn
      · rwa [← h.ball.2.2 hpb hq hpq]
    · exact fun hc => Or.inr ⟨q, ⟨hc, hq⟩, rfl⟩
  refine ⟨hin, fun x hx => ?_⟩
  by_cases hxb : x ∈ φ '' standardBall
  · obtain ⟨q, hq, rfl⟩ := hxb
    have hqb : q ∉ crossBox := fun hqb => hx ⟨q, hqb, rfl⟩
    rw [hin q hq, h.apply_mem_coreSet_iff hq,
      mem_smoothing_iff_mem_crossArcs_of_notMem_crossBox hC hqb]
  · rw [hS]
    constructor
    · exact fun hc => Or.inl ⟨hc, hxb⟩
    · rintro (⟨hc, -⟩ | ⟨p, ⟨-, hpb⟩, rfl⟩)
      · exact hc
      · exact absurd ⟨p, hpb, rfl⟩ hxb

/-- **The bands of `L₀` in a skein triple**: the `0`-smoothing is swept out by a family of bands
whose centre lines are, in the image of the standard ball, the images of the centre lines of the
standard `0`-smoothing and, off the image of the box of half-side `5/2`, the centre lines of
`L₊`. -/
theorem IsSkeinTripleAt.exists_bands_coreSet_zero
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (L0 : Set M) = bandSet b' ∧
      (∀ q ∈ standardBall, (φ q ∈ coreSet b' ↔ q ∈ zeroArcs)) ∧
      ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b') := by
  obtain ⟨n', b', hb', hset, hcore⟩ :=
    h.exists_bands_coreSet (Or.inl ⟨rfl, rfl⟩) h.inter_zero h.diff_zero
  exact ⟨n', b', hb', hset, h.coreSet_of_eq (Or.inl rfl) hcore⟩

/-- **The bands of `L∞` in a skein triple**: the `∞`-smoothing is swept out by a family of bands
whose centre lines are, in the image of the standard ball, the images of the centre lines of the
standard `∞`-smoothing and, off the image of the box of half-side `5/2`, the centre lines of
`L₊`. -/
theorem IsSkeinTripleAt.exists_bands_coreSet_infty
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (Li : Set M) = bandSet b' ∧
      (∀ q ∈ standardBall, (φ q ∈ coreSet b' ↔ q ∈ inftyArcs)) ∧
      ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b') := by
  obtain ⟨n', b', hb', hset, hcore⟩ :=
    h.exists_bands_coreSet (Or.inr ⟨rfl, rfl⟩) h.inter_infty h.diff_infty
  exact ⟨n', b', hb', hset, h.coreSet_of_eq (Or.inr rfl) hcore⟩

end Skein.KCF
