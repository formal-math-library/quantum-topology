/-
A knot run backwards.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgePair
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPushChange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain

/-!
# Turns of a knot run backwards or turned over

A knot run backwards has the same width, and low and high stretches of it are those of the knot.
For the opposite height a high stretch is a low one. So a turn which comes after another is one
which comes before it, and statements about high stretches follow from those about low ones.

## Main results

* `Manifold3.SeifertIsotopy.Thin.pairWidth_comp_neg`
* `Manifold3.SeifertIsotopy.Thin.HasFiniteExtrema.comp_neg`
* `Manifold3.SeifertIsotopy.Thin.IsLowStretch.flip`, `IsHighStretch.flip`: stretches run backwards
* `Manifold3.SeifertIsotopy.Thin.IsLowStretch.neg`, `IsHighStretch.neg`: the opposite height
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Backwards, a periodic function has its minima and maxima at the opposite times. -/
theorem bijOn_fract_neg {g : ℝ → ℝ} (hg : Periodic g 1) :
    BijOn (fun θ : ℝ => Int.fract (-θ)) (periodMinima fun u => g (-u)) (periodMinima g) ∧
      BijOn (fun θ : ℝ => Int.fract (-θ)) (periodMaxima fun u => g (-u)) (periodMaxima g) := by
  have hinv : ∀ θ ∈ Ico (0 : ℝ) 1, Int.fract (-Int.fract (-θ)) = θ := fun θ hθ => by
    rw [show -Int.fract (-θ) = θ + (⌊-θ⌋ : ℤ) by rw [Int.fract]; ring, Int.fract_add_intCast,
      Int.fract_eq_self.2 hθ]
  have hper' : Periodic (fun u => g (-u)) 1 := fun u => by
    show g (-(u + 1)) = g (-u)
    rw [show -(u + 1) = -u - 1 by ring, hg.sub_eq]
  have hcn : ∀ (f : ℝ → ℝ) (x : ℝ), (IsLocalMin f x → IsLocalMin (fun u => f (-u)) (-x)) ∧
      (IsLocalMax f x → IsLocalMax (fun u => f (-u)) (-x)) := fun f x => by
    constructor <;> intro h <;>
      · have ht : Tendsto (fun u : ℝ => -u) (𝓝 (-x)) (𝓝 x) := by
          simpa using continuous_neg.continuousAt (x := -x) |>.tendsto
        refine (ht.eventually h).mono fun u hu => ?_
        simpa using hu
  have hfr : ∀ x : ℝ, x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x := fun x => by
    rw [Int.fract]; push_cast; ring
  constructor <;> refine InvOn.bijOn (f' := fun θ => Int.fract (-θ)) ⟨fun θ hθ => hinv θ hθ.1,
    fun θ hθ => hinv θ hθ.1⟩ (fun θ hθ => ?_) fun θ hθ => ?_ <;>
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩ <;>
      (try dsimp only) <;> rw [← hfr]
  · exact isLocalMin_add_int hg _ (by simpa using (hcn _ θ).1 hθ.2)
  · exact isLocalMin_add_int hper' _ ((hcn _ θ).1 hθ.2)
  · exact isLocalMax_add_int hg _ (by simpa using (hcn _ θ).2 hθ.2)
  · exact isLocalMax_add_int hper' _ ((hcn _ θ).2 hθ.2)

/-- The width does not see the direction. -/
theorem pairWidth_comp_neg {g : ℝ → ℝ} (hg : Periodic g 1) :
    pairWidth (fun u => g (-u)) = pairWidth g := by
  obtain ⟨hmin, hmax⟩ := bijOn_fract_neg hg
  have hval : ∀ θ, g (Int.fract (-θ)) = g (-θ) := fun θ => by
    rw [Int.fract]
    simpa using hg.sub_int_mul_eq ⌊-θ⌋ (x := -θ)
  have himage : Prod.map (fun θ : ℝ => Int.fract (-θ)) (fun θ : ℝ => Int.fract (-θ)) ''
      risingPairs (fun u => g (-u)) = risingPairs g := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, he⟩
      simp only [Prod.map, Prod.mk.injEq] at he
      rw [← he.1, ← he.2]
      exact ⟨⟨hmin.mapsTo hu, hmax.mapsTo hv⟩, by simpa only [hval] using huv⟩
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      obtain ⟨u, hu, rfl⟩ := hmin.surjOn hx
      obtain ⟨v, hv, rfl⟩ := hmax.surjOn hy
      exact ⟨(u, v), ⟨⟨hu, hv⟩, by simpa only [hval] using hxy⟩, rfl⟩
  rw [pairWidth, pairWidth, ← himage, InjOn.ncard_image]
  rintro ⟨u, v⟩ hp ⟨u', v'⟩ hq he
  simp only [Prod.map, Prod.mk.injEq] at he
  exact Prod.ext (hmin.injOn hp.1.1 hq.1.1 he.1) (hmax.injOn hp.1.2 hq.1.2 he.2)

/-- Finitely many extrema are kept by the change of direction. -/
theorem HasFiniteExtrema.comp_neg {g : ℝ → ℝ} (h : HasFiniteExtrema g) (hg : Periodic g 1) :
    HasFiniteExtrema fun u => g (-u) := by
  obtain ⟨hmin, hmax⟩ := bijOn_fract_neg hg
  exact ⟨hmin.finite_iff_finite.2 h.1, hmax.finite_iff_finite.2 h.2⟩

variable {M : Type} [TopologicalSpace M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {f : M → M}
  {W : ℝ → M} {t₀ t₁ T A B ρ p q η m : ℝ} {y τ : ℝ → ℝ}

/-- The coordinates of a stretch run backwards. -/
theorem flip_coords (hy : ContDiff ℝ ∞ y) (hym : StrictMonoOn y (Icc p q))
    (hyl : ∀ u ≤ p, y u = -1) (hyr : ∀ u, q ≤ u → y u = 1)
    (hyd : ∀ u ∈ Ioo p q, 0 < deriv y u) (hdn : ∀ u ∈ Ico p m, deriv τ u < 0)
    (hup : ∀ u ∈ Ioc m q, 0 < deriv τ u) :
    ContDiff ℝ ∞ (fun u => -y (-u)) ∧ StrictMonoOn (fun u => -y (-u)) (Icc (-q) (-p)) ∧
      (∀ u ≤ -q, -y (-u) = -1) ∧ (∀ u, -p ≤ u → -y (-u) = 1) ∧
      (∀ u ∈ Ioo (-q) (-p), 0 < deriv (fun v => -y (-v)) u) ∧
      (∀ u ∈ Ico (-q) (-m), deriv (fun v => τ (-v)) u < 0) ∧
      ∀ u ∈ Ioc (-m) (-p), 0 < deriv (fun v => τ (-v)) u := by
  refine ⟨(hy.comp contDiff_neg).neg, fun u hu v hv huv => neg_lt_neg (hym ?_ ?_ (neg_lt_neg huv)),
    fun u hu => by rw [hyr _ (le_neg.1 hu)], fun u hu => by rw [hyl _ (neg_le.1 hu), neg_neg],
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · exact ⟨le_neg.1 hv.2, neg_le.1 hv.1⟩
  · exact ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hyd _ ⟨lt_neg.1 hu.2, neg_lt.1 hu.1⟩
  · rw [deriv_comp_neg]
    exact neg_neg_of_pos (hup _ ⟨lt_neg.1 hu.2, neg_le.1 hu.1⟩)
  · rw [deriv_comp_neg]
    exact neg_pos.2 (hdn _ ⟨le_neg.1 hu.2, neg_lt.1 hu.1⟩)

/-- A low stretch of the knot run backwards. -/
theorem IsLowStretch.flip (hl : IsLowStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m) :
    IsLowStretch h (fun u => γ (-u)) Θ f t₀ t₁ T (fun r => W (-r)) (-B) (-A) ρ (fun u => -y (-u))
      (fun u => τ (-u)) (-q) (-p) η (-m) := by
  obtain ⟨hy, hm, hl', hr, hd, hdn, hup⟩ :=
    flip_coords hl.y_smooth hl.y_mono hl.y_left hl.y_right hl.y_deriv hl.falls hl.rises
  exact ⟨hy, hl.τ_smooth.comp contDiff_neg, ⟨by linarith [hl.finish_mem.2],
    neg_lt_neg hl.finish_mem.1⟩, ⟨neg_lt_neg hl.start_mem.2, by linarith [hl.start_mem.1]⟩, hl.pos,
    hl.η_le, ⟨neg_lt_neg hl.min_mem.2, neg_lt_neg hl.min_mem.1⟩, hm, hl', hr, hd,
    fun u hu => by simpa using hl.layer (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    fun u hu => hl.bound (-u) ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩, hdn, hup⟩

/-- A high stretch of the knot run backwards. -/
theorem IsHighStretch.flip (hl : IsHighStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m) :
    IsHighStretch h (fun u => γ (-u)) Θ f t₀ t₁ T (fun r => W (-r)) (-B) (-A) ρ (fun u => -y (-u))
      (fun u => τ (-u)) (-q) (-p) η (-m) := by
  obtain ⟨hy, hm, hl', hr, hd, hdn, hup⟩ :=
    flip_coords hl.y_smooth hl.y_mono hl.y_left hl.y_right hl.y_deriv hl.falls hl.rises
  exact ⟨hy, hl.τ_smooth.comp contDiff_neg, ⟨by linarith [hl.finish_mem.2],
    neg_lt_neg hl.finish_mem.1⟩, ⟨neg_lt_neg hl.start_mem.2, by linarith [hl.start_mem.1]⟩, hl.pos,
    hl.η_le, ⟨neg_lt_neg hl.min_mem.2, neg_lt_neg hl.min_mem.1⟩, hm, hl', hr, hd,
    fun u hu => by simpa using hl.layer (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    fun u hu => hl.bound (-u) ⟨le_neg.1 hu.2, neg_le.1 hu.1⟩, hdn, hup⟩

/-- For the opposite height a high stretch is low. -/
theorem IsHighStretch.neg (hl : IsHighStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m) :
    IsLowStretch (fun x => -h x) γ (fun s => Θ (-s)) f (-t₁) (-t₀) (-T) W A B ρ y τ p q η m :=
  { hl with
    layer := fun u hu => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hl.layer u hu
      exact ⟨⟨by linarith, by linarith⟩, by linarith,
        h4.trans (congrArg (fun s => Θ s (W (y u))) (by ring))⟩ }

/-- For the opposite height a low stretch is high. -/
theorem IsLowStretch.neg (hl : IsLowStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m) :
    IsHighStretch (fun x => -h x) γ (fun s => Θ (-s)) f (-t₁) (-t₀) (-T) W A B ρ y τ p q η m :=
  { hl with
    layer := fun u hu => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hl.layer u hu
      exact ⟨⟨by linarith, by linarith⟩, by linarith,
        h4.trans (congrArg (fun s => Θ s (W (y u))) (by ring))⟩ }

end Manifold3.SeifertIsotopy.Thin

end
