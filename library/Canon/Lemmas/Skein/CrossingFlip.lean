/-
Normalising the bands through a crossing: running bands backwards and turning them over.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Pictures

/-!
# Normalising the bands through a crossing

A band family stays a band family, sweeping out the same set, when some of its bands are run
backwards and some are turned over: the map `b i (s, t)` is replaced by `b i (ε i * s, δ i * t)`
with signs `ε i = ±1` and `δ i = ±1`.

At a crossing the two bands are pieces of bands of a band family, run through lengthwise with
some speeds and with some transverse signs.  After such a change of the family both pieces are
run through forwards, and the transverse signs are the standard ones.

## Main results

* `Skein.IsBandFamily.mulSigns`, `Skein.bandSet_mulSigns`: running bands backwards and turning
  them over gives a band family sweeping out the same set.
* `Skein.exists_bandFamily_crossing_of_ne`: normalising a crossing of two different bands.
* `Skein.exists_bandFamily_crossing_of_eq`: normalising a crossing of a band with itself.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The linear map `(s, t) ↦ (ε * s, δ * t)` of the plane. -/
def signFlipMap (ε δ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (δ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The map `signFlipMap ε δ` sends `(s, t)` to `(ε * s, δ * t)`. -/
@[simp]
theorem signFlipMap_apply (ε δ : ℝ) (p : ℝ × ℝ) : signFlipMap ε δ p = (ε * p.1, δ * p.2) := by
  simp [signFlipMap]

/-- The map `(s, t) ↦ (ε * s, δ * t)` is injective when `ε` and `δ` do not vanish. -/
theorem signFlipMap_injective {ε δ : ℝ} (hε : ε ≠ 0) (hδ : δ ≠ 0) :
    Function.Injective (signFlipMap ε δ) := by
  intro p q h
  simp only [signFlipMap_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hε h.1) (mul_left_cancel₀ hδ h.2)

/-- The sign `1` of a positive real number and `-1` of the other real numbers, as a real
number. -/
def speedSign (c : ℝ) : ℝ := if 0 < c then 1 else -1

/-- The sign of a real number is `1` or `-1`. -/
theorem speedSign_eq_or (c : ℝ) : speedSign c = 1 ∨ speedSign c = -1 := by
  unfold speedSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign of a real number times its absolute value is the number. -/
theorem speedSign_mul_abs (c : ℝ) : speedSign c * |c| = c := by
  unfold speedSign
  split_ifs with h
  · rw [abs_of_pos h, one_mul]
  · rw [abs_of_nonpos (not_lt.1 h)]
    ring

/-- The square of the sign of a real number is `1`. -/
theorem speedSign_mul_self (c : ℝ) : speedSign c * speedSign c = 1 := by
  rcases speedSign_eq_or c with h | h <;> rw [h] <;> norm_num

/-- Real numbers with a positive product have the same sign. -/
theorem speedSign_eq_of_mul_pos {c₁ c₂ : ℝ} (h : 0 < c₁ * c₂) : speedSign c₁ = speedSign c₂ := by
  unfold speedSign
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_pos h2]
  · rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le)]

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- Running some of the bands of a band family backwards and turning some of them over gives a
band family: the map `b i (s, t)` is replaced by `b i (ε i * s, δ i * t)` with `ε i = ±1` and
`δ i = ±1`. -/
theorem IsBandFamily.mulSigns (hb : IsBandFamily I b) {ε δ : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    IsBandFamily I fun i p => b i (ε i * p.1, δ i * p.2) := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hδ0 : ∀ i, δ i ≠ 0 := fun i => by rcases hδ i with h | h <;> rw [h] <;> norm_num
  have habs : ∀ i t, |δ i * t| = |t| := fun i t => by
    rcases hδ i with h | h <;> rw [h] <;> simp
  have hcomp : ∀ i, (fun p : ℝ × ℝ => b i (ε i * p.1, δ i * p.2)) =
      b i ∘ signFlipMap (ε i) (δ i) := fun i => by
    funext p
    simp
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t ht => hb.2.2.2.2 i _ _ (by rw [habs]; exact ht)⟩
  · beta_reduce
    rw [hcomp i]
    exact (hb.1 i).comp (signFlipMap (ε i) (δ i)).contMDiff
  · rcases hε i with h | h
    · simp only [h, one_mul]
      exact hb.2.1 i s _
    · have := hb.apply_add_int i (-1 * s) (δ i * t) (-1)
      simp only [h]
      rw [← this]
      push_cast
      ring_nf
  · beta_reduce
    rw [hcomp i, mfderiv_comp (s, t) ((hb.1 i).mdifferentiableAt (by simp))
      (signFlipMap (ε i) (δ i)).mdifferentiableAt, ContinuousLinearMap.mfderiv_eq]
    have h1 := hb.2.2.1 i (ε i * s) (δ i * t) (by rw [habs]; exact ht)
    have h2 : signFlipMap (ε i) (δ i) (s, t) = (ε i * s, δ i * t) := by simp
    rw [h2]
    exact h1.comp (signFlipMap_injective (hε0 i) (hδ0 i))
  · obtain ⟨hij, htt, k, hk⟩ := hb.2.2.2.1 i j (ε i * s) (δ i * t) (ε j * s') (δ j * t')
      (by rw [habs]; exact ht) (by rw [habs]; exact ht') h
    subst hij
    refine ⟨rfl, mul_left_cancel₀ (hδ0 i) htt, ?_⟩
    rcases hε i with h | h
    · exact ⟨k, by rw [h] at hk; linarith⟩
    · exact ⟨-k, by rw [h] at hk; push_cast; linarith⟩

omit [TopologicalSpace M] in
/-- Running some of the bands backwards and turning some of them over does not change the set
swept out. -/
theorem bandSet_mulSigns (b : Fin n → ℝ × ℝ → M) {ε δ : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    bandSet (fun i p => b i (ε i * p.1, δ i * p.2)) = bandSet b := by
  have habs : ∀ i t, |δ i * t| = |t| := fun i t => by
    rcases hδ i with h | h <;> rw [h] <;> simp
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, ε i * s, δ i * t, by rw [habs]; exact ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, ε i * s, δ i * t, by rw [habs]; exact ht, ?_⟩
    have h1 : ε i * (ε i * s) = s := by
      rcases hε i with h | h <;> rw [h] <;> ring
    have h2 : δ i * (δ i * t) = t := by
      rcases hδ i with h | h <;> rw [h] <;> ring
    simp [h1, h2]

/-- **Normalising a crossing of two different bands.**  If the upper band of a crossing is a piece
of the band `b io` of a band family and the lower band a piece of another band `b iu`, run through
lengthwise with any speeds `c₁`, `c₂ ≠ 0` and transverse signs `e₁`, `e₂`, then after running
these two bands backwards and turning them over as needed one gets a band family sweeping out the
same set in which both pieces are run through forwards, the upper band with its transverse
coordinate and the lower band with the opposite of its transverse coordinate. -/
theorem exists_bandFamily_crossing_of_ne (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {io iu : Fin n} (hne : io ≠ iu)
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (t₁' c₁' t₂' c₂' : ℝ),
      IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      0 < c₁' ∧ 0 < c₂' ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' io (t₁' + c₁' * x, s) = φ (overStrip (x, s))) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' iu (t₂' + c₂' * y, -1 * s) = φ (underStrip (y, s)) := by
  have he₁' : e₁ = 1 ∨ e₁ = -1 := (abs_eq zero_le_one).1 he₁
  have he₂' : e₂ = 1 ∨ e₂ = -1 := (abs_eq zero_le_one).1 he₂
  set ε : Fin n → ℝ := fun i => if i = io then speedSign c₁ else if i = iu then speedSign c₂ else 1
    with hεdef
  set δ : Fin n → ℝ := fun i => if i = io then e₁ else if i = iu then -e₂ else 1 with hδdef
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
    · rcases he₂' with h | h <;> rw [h] <;> norm_num
    · exact Or.inl rfl
  have hεo : ε io = speedSign c₁ := by simp [hεdef]
  have hδo : δ io = e₁ := by simp [hδdef]
  have hεu : ε iu = speedSign c₂ := by simp [hεdef, hne.symm]
  have hδu : δ iu = -e₂ := by simp [hδdef, hne.symm]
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
    · ring

/-- **Normalising a crossing of a band with itself.**  If both bands of a crossing are pieces of
the same band `b i` of a band family, run through lengthwise in the same direction (the speeds
`c₁`, `c₂` have the same sign) with transverse signs `e₁`, `e₂`, then after running this band
backwards and turning it over as needed one gets a band family sweeping out the same set in which
both pieces are run through forwards, the upper band with its transverse coordinate and the lower
band with its transverse coordinate multiplied by the sign `e₁ * e₂`. -/
theorem exists_bandFamily_crossing_of_eq (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {i : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (t₁' c₁' t₂' c₂' : ℝ),
      IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      0 < c₁' ∧ 0 < c₂' ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i (t₁' + c₁' * x, s) = φ (overStrip (x, s))) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i (t₂' + c₂' * y, e₁ * e₂ * s) = φ (underStrip (y, s)) := by
  have he₁' : e₁ = 1 ∨ e₁ = -1 := (abs_eq zero_le_one).1 he₁
  have _ := he₂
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

end Family

end Skein
