/-
The normalised change of parameters between two parametrisations of a band.
-/
import Canon.Lemmas.Skein.SameBands.StripImmersion
import Canon.Lemmas.Skein.SameBands.StripLift

/-!
# The normalised change of parameters between two parametrisations of a band

Let `b i` and `b' i'` be two parametrisations of the same band, each from a family of annuli and
Möbius bands (`Skein.IsTwistedBandFamily`).  The strip lift of the first through the second
(`Skein.IsStripLift`) goes once around, forwards or backwards, and keeps the two edges or swaps
them.  Reflecting the second parametrisation in its first or its second parameter where needed,
one obtains a strip immersion (`Skein.IsStripImmersion`) which goes once around forwards and keeps
the upper edge up: this is `Skein.IsTwistedBandFamily.exists_isStripImmersion`, the form in which
the comparison of the cores of the two families uses the change of parameters.

## Main results

* `Skein.IsStripLift.injOn`, `Skein.IsStripLift.injective_fderivWithin`: a strip lift between two
  parametrisations of the same band is injective, with injective derivative up to the edges.
* `Skein.IsTwistedBandFamily.exists_isStripImmersion`: the normalised change of parameters.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

namespace IsStripLift

variable {i : Fin n} {i' : Fin n'} {ψ : ℝ × ℝ → ℝ × ℝ}

/-- A strip lift between two parametrisations of the same band is injective on the strip. -/
theorem injOn (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i = band b' i') :
    InjOn ψ (univ ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨φ, -, hφψ, -⟩ := hψ.exists_inverse hb hb' h
  intro p hp q hq hpq
  rw [← hφψ p (abs_le.2 hp.2), ← hφψ q (abs_le.2 hq.2), hpq]

/-- The derivative of a strip lift within the strip is injective, also at the points of the
edges. -/
theorem injective_fderivWithin (hψ : IsStripLift b b' i i' ψ) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : band b i ⊆ band b' i') {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    Injective (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p) := by
  obtain ⟨θ, hθ, hinj, hev, h0⟩ := hψ.exists_local hb hb' h hp
  have h1 : HasFDerivWithinAt ψ (fderiv ℝ θ p) (univ ×ˢ Icc (-1 : ℝ) 1) p :=
    (hθ.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hev h0
  rw [h1.fderivWithin (uniqueDiffOn_closedStrip p (mem_closedStrip hp))]
  exact hinj

end IsStripLift

/-- **The normalised change of parameters between two parametrisations of a band.**  If the
`i`-th band of `b` and the `i'`-th band of `b'` are the same set, there are signs `κ` and `e` and
a strip immersion `ψ` which lifts `b i` through the reflected parametrisation
`q ↦ b' i' (κ * q.1, e * q.2)` and commutes with going once around: with the translation by `2π`
along the strip for an annulus, and with the glide `(s, u) ↦ (s + 2π, -u)` for a Möbius band. -/
theorem IsTwistedBandFamily.exists_isStripImmersion (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    ∃ (κ e : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ), (κ = 1 ∨ κ = -1) ∧ (e = 1 ∨ e = -1) ∧ IsStripImmersion ψ ∧
      (∀ p : ℝ × ℝ, |p.2| ≤ 1 → b' i' (κ * (ψ p).1, e * (ψ p).2) = b i p) ∧
      ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + 2 * Real.pi, windSign b i 1 * p.2) =
        ((ψ p).1 + 2 * Real.pi, windSign b i 1 * (ψ p).2) := by
  -- a strip lift, its direction and what it does to the edges
  have h0 : |((0 : ℝ), (0 : ℝ)).2| ≤ 1 := by simp
  obtain ⟨q, ⟨-, hq⟩, hqp⟩ : b i (0, 0) ∈ band b' i' :=
    h ▸ ⟨(0, 0), ⟨mem_univ _, by simp⟩, rfl⟩
  obtain ⟨ψ₀, hψ₀, -⟩ := hb.exists_isStripLift hb' h.subset h0 (abs_le.2 hq) hqp.symm
  obtain ⟨k, hk, hdeck⟩ := hψ₀.exists_deck_sign hb hb' h
  obtain ⟨e, he, hedge⟩ := hψ₀.exists_edge_sign hb hb' h
  have hκ : (k : ℝ) = 1 ∨ (k : ℝ) = -1 := by
    rcases hk with rfl | rfl <;> simp
  have hκκ : (k : ℝ) * k = 1 := by rcases hκ with h1 | h1 <;> rw [h1] <;> norm_num
  have hee : e * e = 1 := by rcases he with h1 | h1 <;> rw [h1] <;> norm_num
  -- the reflection, as a linear map
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((k : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLapp : ∀ q : ℝ × ℝ, L q = ((k : ℝ) * q.1, e * q.2) := fun q => rfl
  have hLinj : Injective L := by
    intro q q' hqq
    rw [hLapp, hLapp, Prod.mk.injEq] at hqq
    refine Prod.ext ?_ ?_
    · have := congrArg (fun x => (k : ℝ) * x) hqq.1
      simpa [← mul_assoc, hκκ] using this
    · have := congrArg (fun x => e * x) hqq.2
      simpa [← mul_assoc, hee] using this
  have hwind : windSign b' i' k = windSign b i 1 := by
    have h1 : windSign b' i' k = windSign b' i' 1 := by
      rcases hk with rfl | rfl
      · rfl
      · exact windSign_neg b' i' 1
    rw [h1]
    unfold windSign
    by_cases hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)
    · rw [if_pos hper, if_pos ((hb.periodic_iff_of_band_eq hb' h).1 hper)]
    · rw [if_neg hper, if_neg fun h' => hper ((hb.periodic_iff_of_band_eq hb' h).2 h')]
  refine ⟨k, e, fun p => L (ψ₀ p), hκ, he, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact L.contDiff.comp_contDiffOn (hψ₀.contDiffOn hb hb' h.subset)
  · exact hLinj.comp_injOn (hψ₀.injOn hb hb' h)
  · intro p hp
    have h1 := (L.hasFDerivAt (x := ψ₀ p)).comp_hasFDerivWithinAt p
      ((hψ₀.contDiffOn hb hb' h.subset).differentiableOn (by simp) p hp).hasFDerivWithinAt
    have h2 : fderivWithin ℝ (fun p => L (ψ₀ p)) (univ ×ˢ Icc (-1 : ℝ) 1) p =
        L.comp (fderivWithin ℝ ψ₀ (univ ×ˢ Icc (-1 : ℝ) 1) p) :=
      h1.fderivWithin (uniqueDiffOn_closedStrip p hp)
    rw [h2, ContinuousLinearMap.coe_comp]
    exact hLinj.comp (hψ₀.injective_fderivWithin hb hb' h.subset (abs_le.2 hp.2))
  · intro s
    rw [hLapp]
    show e * (ψ₀ (s, 1)).2 = 1
    rw [(hedge s).1, hee]
  · intro s
    rw [hLapp]
    show e * (ψ₀ (s, -1)).2 = -1
    rw [(hedge s).2, mul_neg, hee]
  · intro p hp
    rw [hLapp]
    show |e * (ψ₀ p).2| < 1
    have h1 : |(ψ₀ p).2| ≠ 1 := fun h2 =>
      hp.ne ((hψ₀.abs_snd_eq_one_iff hb hb' h hp.le).1 h2)
    have h2 : |e * (ψ₀ p).2| = |(ψ₀ p).2| := by
      rcases he with h3 | h3 <;> rw [h3] <;> simp
    rw [h2]
    exact lt_of_le_of_ne (hψ₀.abs_snd_le hp.le) h1
  · intro p hp
    show b' i' ((k : ℝ) * (L (ψ₀ p)).1, e * (L (ψ₀ p)).2) = b i p
    rw [hLapp]
    show b' i' ((k : ℝ) * ((k : ℝ) * (ψ₀ p).1), e * (e * (ψ₀ p).2)) = b i p
    rw [← mul_assoc, ← mul_assoc, hκκ, hee, one_mul, one_mul]
    exact hψ₀.apply_eq hp
  · intro p hp
    have h1 := hdeck 1 p hp
    simp only [bandDeck, mul_one, Int.cast_one, one_mul, hwind] at h1
    show L (ψ₀ (p.1 + 2 * Real.pi, windSign b i 1 * p.2)) =
      ((L (ψ₀ p)).1 + 2 * Real.pi, windSign b i 1 * (L (ψ₀ p)).2)
    rw [hLapp, hLapp, h1]
    ext
    · show (k : ℝ) * ((ψ₀ p).1 + k * (2 * Real.pi)) = k * (ψ₀ p).1 + 2 * Real.pi
      rw [mul_add, ← mul_assoc, hκκ, one_mul]
    · show e * (windSign b i 1 * (ψ₀ p).2) = windSign b i 1 * (e * (ψ₀ p).2)
      ring

end Skein
