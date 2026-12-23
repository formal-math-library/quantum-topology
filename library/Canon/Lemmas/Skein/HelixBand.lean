/-
A band with a full twist across the thickened strip, and why its transverse direction is
determined.
-/
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TangleBands
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The helix band

The band `Skein.helix` runs across the thickened strip `([0, 1] × ℝ) × ℝ` over the straight path
`t ↦ (t, 0)` and makes one full turn on the way.  It is a boundary tangle: its two ends are
vertical and run through upwards.  Over the middle line of the strip the band is vertical again,
but upside down, and no other parametrisation of the same set of points can change that: the
transverse direction of a band is carried along the band from its ends.

## Main results

* `Skein.not_antitoneOn_of_band`, `Skein.not_crossing_antitone`: an immersed rectangle of the
  plane that starts increasingly on a vertical line does not cross another vertical line
  decreasingly.
* `Skein.isTangleParam_helix`: the helix band is a boundary tangle.
* `Skein.IsTangleParam.exists_arc_eq_of_isPreconnected`: a connected tangle with a boundary point
  is a single rectangle.
* `Skein.not_upwards_over_middle_of_helix`: no system of bands that sweeps out the helix band
  crosses the middle line of the strip along vertical segments run through upwards.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein

/-! ### The transverse direction of an immersed rectangle -/


/-- If a real function has a minimum at `a` on the segment from `a` to `a + v`, then its
derivative at `a` within a set containing the segment is nonnegative in the direction `v`. -/
theorem hasFDerivWithinAt_nonneg_of_segment {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ}
    {a v : ℝ × ℝ} {D : Set (ℝ × ℝ)} (hf : HasFDerivWithinAt f f' D a)
    (hseg : segment ℝ a (a + v) ⊆ D) (hmin : ∀ x ∈ segment ℝ a (a + v), f a ≤ f x) :
    0 ≤ f' v := by
  have h1 : IsLocalMinOn f (segment ℝ a (a + v)) a :=
    eventually_mem_nhdsWithin.mono fun x hx => hmin x hx
  exact h1.hasFDerivWithinAt_nonneg (hf.mono hseg)
    (mem_posTangentConeAt_of_segment_subset subset_rfl)

/-- If a real function has a maximum at `a` on the segment from `a` to `a + v`, then its
derivative at `a` within a set containing the segment is nonpositive in the direction `v`. -/
theorem hasFDerivWithinAt_nonpos_of_segment {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ}
    {a v : ℝ × ℝ} {D : Set (ℝ × ℝ)} (hf : HasFDerivWithinAt f f' D a)
    (hseg : segment ℝ a (a + v) ⊆ D) (hmax : ∀ x ∈ segment ℝ a (a + v), f x ≤ f a) :
    f' v ≤ 0 := by
  have h1 : IsLocalMaxOn f (segment ℝ a (a + v)) a :=
    eventually_mem_nhdsWithin.mono fun x hx => hmax x hx
  exact h1.hasFDerivWithinAt_nonpos (hf.mono hseg)
    (mem_posTangentConeAt_of_segment_subset subset_rfl)

/-- The rectangle `[0, 1] × [-1, 1]` is convex. -/
theorem convex_bandRect : Convex ℝ bandRect :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)

/-- The rectangle `[0, 1] × [-1, 1]` has unique derivatives. -/
theorem uniqueDiffOn_bandRect : UniqueDiffOn ℝ bandRect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

/-- A point of the segment from `a` to `a + v`. -/
theorem exists_eq_add_smul_of_mem_segment {a v x : ℝ × ℝ} (hx : x ∈ segment ℝ a (a + v)) :
    ∃ θ ∈ Icc (0 : ℝ) 1, x = a + θ • v := by
  obtain ⟨θ₁, θ₂, h1, h2, h12, rfl⟩ := hx
  refine ⟨θ₂, ⟨h2, by linarith⟩, ?_⟩
  have : θ₁ = 1 - θ₂ := by linarith
  subst this
  simp only [smul_add, sub_smul, one_smul]
  abel


/-- **The transverse direction of a band cannot flip.**  Let `ψ` be a map of the rectangle
`[0, 1] × [-1, 1]` to the plane, continuously differentiable with injective differential.
Suppose that `ψ` sends the side `t = 0` into the line `x = 0`, increasingly in the second
coordinate, that its first coordinate is nonnegative, and that it sends the segment `t = t₁` into
a line `x = const` which the first coordinate of `ψ (t, 0)` does not exceed for `t ≤ t₁`.  Then
the second coordinate of `ψ` is not decreasing along the segment `t = t₁`. -/
theorem not_antitoneOn_of_band {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiffOn ℝ 1 ψ bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ ψ bandRect p))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (ψ (0, s)).1 = 0) (hnn : ∀ p ∈ bandRect, 0 ≤ (ψ p).1)
    (hmono : MonotoneOn (fun s => (ψ (0, s)).2) (Icc (-1) 1))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioc (0 : ℝ) 1) (hmax : ∀ t ∈ Icc 0 t₁, (ψ (t, 0)).1 ≤ (ψ (t₁, 0)).1)
    (hc : ∀ s ∈ Icc (-1 : ℝ) 1, (ψ (t₁, s)).1 = (ψ (t₁, 0)).1) :
    ¬ AntitoneOn (fun s => (ψ (t₁, s)).2) (Icc (-1) 1) := by
  intro hanti
  set J : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p => fderivWithin ℝ ψ bandRect p with hJdef
  have hJ : ∀ p ∈ bandRect, HasFDerivWithinAt ψ (J p) bandRect p := fun p hp =>
    ((hψ.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt
  have hJX : ∀ p ∈ bandRect, HasFDerivWithinAt (fun q => (ψ q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (J p)) bandRect p := fun p hp => (hJ p hp).fst
  have hJU : ∀ p ∈ bandRect, HasFDerivWithinAt (fun q => (ψ q).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (J p)) bandRect p := fun p hp => (hJ p hp).snd
  have hJcont : ContinuousOn J bandRect :=
    hψ.continuousOn_fderivWithin uniqueDiffOn_bandRect le_rfl
  set det : ℝ × ℝ → ℝ := fun p =>
    (J p (1, 0)).1 * (J p (0, 1)).2 - (J p (0, 1)).1 * (J p (1, 0)).2 with hdet
  have hdet_cont : ContinuousOn det bandRect := by
    have e : ∀ v : ℝ × ℝ, ContinuousOn (fun p => J p v) bandRect := fun v =>
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous.comp_continuousOn hJcont
    exact ((continuous_fst.comp_continuousOn (e (1, 0))).mul
      (continuous_snd.comp_continuousOn (e (0, 1)))).sub
      ((continuous_fst.comp_continuousOn (e (0, 1))).mul
        (continuous_snd.comp_continuousOn (e (1, 0))))
  have hdet_ne : ∀ p ∈ bandRect, det p ≠ 0 := by
    intro p hp h
    have hi := hinj p hp
    have hlin : ∀ v : ℝ × ℝ, J p v = v.1 • J p (1, 0) + v.2 • J p (0, 1) := by
      intro v
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    set a := (J p (1, 0)).1
    set c := (J p (1, 0)).2
    set b := (J p (0, 1)).1
    set d := (J p (0, 1)).2
    have hdet' : a * d - b * c = 0 := h
    have k1 : J p (b, -a) = 0 := by
      rw [hlin]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        change b * a + -a * b = 0
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        change b * c + -a * d = 0
        linarith
    have k2 : J p (d, -c) = 0 := by
      rw [hlin]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        change d * a + -c * b = 0
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        change d * c + -c * d = 0
        ring
    have z1 : ((b, -a) : ℝ × ℝ) = 0 := hi (k1.trans (map_zero _).symm)
    have z2 : ((d, -c) : ℝ × ℝ) = 0 := hi (k2.trans (map_zero _).symm)
    have ha : a = 0 := by simpa using congrArg Prod.snd z1
    have hc' : c = 0 := by simpa using congrArg Prod.snd z2
    have k3 : J p (1, 0) = 0 := Prod.ext ha hc'
    have z3 : ((1, 0) : ℝ × ℝ) = 0 := hi (k3.trans (map_zero _).symm)
    have : (1 : ℝ) = 0 := congrArg Prod.fst z3
    exact one_ne_zero this
  have hp0 : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp1 : ((t₁, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨ht₁.1.le, ht₁.2⟩, ⟨by norm_num, by norm_num⟩⟩
  -- the signs at the corner `(0, 0)`
  have a0 : 0 ≤ (J (0, 0) (1, 0)).1 := by
    refine hasFDerivWithinAt_nonneg_of_segment (hJX _ hp0)
      (convex_bandRect.segment_subset hp0 ?_) ?_
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    · intro x hx
      obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
      have h00 : (ψ (0, 0)).1 = 0 := h0 0 ⟨by norm_num, by norm_num⟩
      rw [h00]
      exact hnn _ ⟨⟨by simpa using hθ.1, by simpa using hθ.2⟩, ⟨by simp, by simp⟩⟩
  have b0 : (J (0, 0) (0, 1)).1 = 0 := by
    apply le_antisymm
    · refine hasFDerivWithinAt_nonpos_of_segment (hJX _ hp0)
        (convex_bandRect.segment_subset hp0 ?_) ?_
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · intro x hx
        obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
        have e : ((0, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) = (0, θ) := by ext <;> simp
        rw [e, h0 θ ⟨by linarith [hθ.1], hθ.2⟩, h0 0 ⟨by norm_num, by norm_num⟩]
    · refine hasFDerivWithinAt_nonneg_of_segment (hJX _ hp0)
        (convex_bandRect.segment_subset hp0 ?_) ?_
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · intro x hx
        obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
        have e : ((0, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) = (0, θ) := by ext <;> simp
        rw [e, h0 θ ⟨by linarith [hθ.1], hθ.2⟩, h0 0 ⟨by norm_num, by norm_num⟩]
  have d0 : 0 ≤ (J (0, 0) (0, 1)).2 := by
    refine hasFDerivWithinAt_nonneg_of_segment (hJU _ hp0)
      (convex_bandRect.segment_subset hp0 ?_) ?_
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    · intro x hx
      obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
      have e : ((0, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) = (0, θ) := by ext <;> simp
      rw [e]
      exact hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1
  -- the signs at the point `(t₁, 0)`
  have a1 : 0 ≤ (J (t₁, 0) (1, 0)).1 := by
    have h := hasFDerivWithinAt_nonpos_of_segment (v := (-t₁, 0)) (hJX _ hp1)
      (convex_bandRect.segment_subset hp1 ?_) ?_
    · have e : ((-t₁, 0) : ℝ × ℝ) = (-t₁) • ((1, 0) : ℝ × ℝ) := by ext <;> simp
      rw [e, map_smul] at h
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', Function.comp_apply,
        smul_eq_mul] at h
      have : (J (t₁, 0) ((-t₁) • ((1, 0) : ℝ × ℝ))).1 = -t₁ * (J (t₁, 0) (1, 0)).1 := by
        rw [map_smul]; simp
      nlinarith [ht₁.1]
    · have e : ((t₁, 0) : ℝ × ℝ) + (-t₁, 0) = (0, 0) := by ext <;> simp
      rw [e]; exact hp0
    · intro x hx
      obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
      have e : ((t₁, 0) : ℝ × ℝ) + θ • ((-t₁, 0) : ℝ × ℝ) = ((1 - θ) * t₁, 0) := by
        ext <;> simp; ring
      rw [e]
      exact hmax _ ⟨mul_nonneg (by linarith [hθ.2]) ht₁.1.le, by nlinarith [hθ.1, hθ.2, ht₁.1]⟩
  have b1 : (J (t₁, 0) (0, 1)).1 = 0 := by
    apply le_antisymm
    · refine hasFDerivWithinAt_nonpos_of_segment (hJX _ hp1)
        (convex_bandRect.segment_subset hp1 ?_) ?_
      · exact ⟨⟨by simpa using ht₁.1.le, by simpa using ht₁.2⟩, ⟨by norm_num, by norm_num⟩⟩
      · intro x hx
        obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
        have e : ((t₁, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) = (t₁, θ) := by ext <;> simp
        rw [e, hc θ ⟨by linarith [hθ.1], hθ.2⟩]
    · refine hasFDerivWithinAt_nonneg_of_segment (hJX _ hp1)
        (convex_bandRect.segment_subset hp1 ?_) ?_
      · exact ⟨⟨by simpa using ht₁.1.le, by simpa using ht₁.2⟩, ⟨by norm_num, by norm_num⟩⟩
      · intro x hx
        obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
        have e : ((t₁, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) = (t₁, θ) := by ext <;> simp
        rw [e, hc θ ⟨by linarith [hθ.1], hθ.2⟩]
  have d1 : (J (t₁, 0) (0, 1)).2 ≤ 0 := by
    refine hasFDerivWithinAt_nonpos_of_segment (hJU _ hp1)
      (convex_bandRect.segment_subset hp1 ?_) ?_
    · exact ⟨⟨by simpa using ht₁.1.le, by simpa using ht₁.2⟩, ⟨by norm_num, by norm_num⟩⟩
    · intro x hx
      obtain ⟨θ, hθ, rfl⟩ := exists_eq_add_smul_of_mem_segment hx
      have e : ((t₁, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) = (t₁, θ) := by ext <;> simp
      rw [e]
      exact hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1
  have hd0 : 0 ≤ det (0, 0) := by
    simp only [hdet, b0, zero_mul, sub_zero]
    exact mul_nonneg a0 d0
  have hd1 : det (t₁, 0) ≤ 0 := by
    simp only [hdet, b1, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos a1 d1
  have hpre : IsPreconnected bandRect := convex_bandRect.isPreconnected
  obtain ⟨p, hp, hp'⟩ := hpre.intermediate_value hp1 hp0 hdet_cont ⟨hd1, hd0⟩
  exact hdet_ne p hp hp'


/-- A band that starts on the line `x = 0`, run through increasingly, cannot cross the line
`x = 1 / 2` along segments that are run through decreasingly.  Here `ψ` is a map of the rectangle
`[0, 1] × [-1, 1]` to the plane, continuously differentiable with injective differential, whose
first coordinate is nonnegative; wherever it meets the line `x = 1 / 2` the whole segment across
the rectangle is assumed to go to this line, decreasingly in the second coordinate. -/
theorem not_crossing_antitone {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiffOn ℝ 1 ψ bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ ψ bandRect p))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (ψ (0, s)).1 = 0) (hnn : ∀ p ∈ bandRect, 0 ≤ (ψ p).1)
    (hmono : MonotoneOn (fun s => (ψ (0, s)).2) (Icc (-1) 1))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (hpc : (ψ p).1 = 1 / 2)
    (hvert : ∀ q ∈ bandRect, (ψ q).1 = 1 / 2 →
      (∀ s ∈ Icc (-1 : ℝ) 1, (ψ (q.1, s)).1 = 1 / 2) ∧
        AntitoneOn (fun s => (ψ (q.1, s)).2) (Icc (-1) 1)) : False := by
  have z0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set f : ℝ → ℝ := fun t => (ψ (t, 0)).1 with hf
  have hmaps : MapsTo (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (Icc 0 1) bandRect := fun t ht => ⟨ht, z0⟩
  have hfc : ContinuousOn f (Icc 0 1) :=
    (continuous_fst.comp_continuousOn hψ.continuousOn).comp
      (Continuous.continuousOn (by fun_prop)) hmaps
  have f0 : f 0 = 0 := h0 0 z0
  set Sc : Set ℝ := Icc (0 : ℝ) 1 ∩ f ⁻¹' {1 / 2} with hSc
  have hSc_ne : Sc.Nonempty := ⟨p.1, hp.1, (hvert p hp hpc).1 0 z0⟩
  have hSc_closed : IsClosed Sc := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSc_compact : IsCompact Sc := isCompact_Icc.of_isClosed_subset hSc_closed fun t ht => ht.1
  have ht₁ : sInf Sc ∈ Sc := hSc_compact.sInf_mem hSc_ne
  set t₁ := sInf Sc with ht₁def
  have hft₁ : f t₁ = 1 / 2 := ht₁.2
  have ht₁pos : 0 < t₁ := by
    rcases ht₁.1.1.eq_or_lt with h | h
    · exfalso
      rw [← h, f0] at hft₁
      norm_num at hft₁
    · exact h
  have hq : ((t₁, 0) : ℝ × ℝ) ∈ bandRect := hmaps ht₁.1
  have hle : ∀ t ∈ Icc 0 t₁, f t ≤ f t₁ := by
    intro t ht
    rw [hft₁]
    by_contra hgt
    rw [not_le] at hgt
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (ht.2.trans ht₁.1.2)
    obtain ⟨t', ht', h'⟩ := intermediate_value_Icc ht.1 (hfc.mono hsub)
      (⟨by rw [f0]; norm_num, hgt.le⟩ : (1 / 2 : ℝ) ∈ Icc (f 0) (f t))
    have hmem : t' ∈ Sc := ⟨hsub ht', h'⟩
    have h1 : t₁ ≤ t' := csInf_le hSc_compact.bddBelow hmem
    have h2 : t' = t := le_antisymm ht'.2 (ht.2.trans h1)
    rw [h2] at h'
    linarith
  have hv := hvert (t₁, 0) hq hft₁
  exact not_antitoneOn_of_band hψ hinj h0 hnn hmono ⟨ht₁pos, ht₁.1.2⟩ hle
    (fun s hs => by rw [hv.1 s hs]; exact hft₁.symm) hv.2

/-! ### The helix band -/


/-- The helix band across the thickened strip `([0, 1] × ℝ) × ℝ`: over the straight path
`t ↦ (t, 0)` the band makes one full turn, its point of parameter `(t, s)` being
`((t, s sin 2πt), s cos 2πt)`.  Its two ends are vertical and run through upwards, and over the
middle line `t = 1 / 2` the band is vertical again, but upside down. -/
def helix (p : ℝ × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((projIcc 0 1 zero_le_one p.1, p.2 * Real.sin (2 * Real.pi * p.1)),
    p.2 * Real.cos (2 * Real.pi * p.1))

/-- The coordinates of the helix band: the first coordinate of a point of the thickened strip,
and its coordinate across the band. -/
def helixCoord (w : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ × ℝ :=
  ((w.1.1 : ℝ), w.1.2 * Real.sin (2 * Real.pi * (w.1.1 : ℝ)) +
    w.2 * Real.cos (2 * Real.pi * (w.1.1 : ℝ)))

/-- The coordinates of the point of parameter `p` of the helix band are `p`. -/
theorem helixCoord_helix {p : ℝ × ℝ} (hp : p ∈ bandRect) : helixCoord (helix p) = p := by
  have h1 : ((projIcc 0 1 zero_le_one p.1 : Icc (0 : ℝ) 1) : ℝ) = p.1 := by
    rw [projIcc_of_mem zero_le_one hp.1]
  ext
  · exact h1
  · simp only [helixCoord, helix, h1]
    linear_combination p.2 * Real.sin_sq_add_cos_sq (2 * Real.pi * p.1)

/-- The coordinates of a point of the helix band lie in the rectangle `[0, 1] × [-1, 1]`. -/
theorem helixCoord_mem_bandRect {w : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hw : w ∈ helix '' bandRect) :
    helixCoord w ∈ bandRect := by
  obtain ⟨p, hp, rfl⟩ := hw
  rwa [helixCoord_helix hp]

/-- A point of the helix band is the point of the band with its coordinates as parameter. -/
theorem helix_helixCoord {w : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hw : w ∈ helix '' bandRect) :
    helix (helixCoord w) = w := by
  obtain ⟨p, hp, rfl⟩ := hw
  rw [helixCoord_helix hp]

/-- The helix band is injective on the rectangle `[0, 1] × [-1, 1]`. -/
theorem injOn_helix : InjOn helix bandRect := fun p hp q hq h => by
  rw [← helixCoord_helix hp, ← helixCoord_helix hq, h]

/-- The coordinates of the helix band are smooth functions on the thickened strip. -/
theorem contMDiff_helixCoord :
    ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ helixCoord := by
  have hx : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun w : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (w.1.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_fst)
  have hy : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun w : (Icc (0 : ℝ) 1 × ℝ) × ℝ => w.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hh : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun w : (Icc (0 : ℝ) 1 × ℝ) × ℝ => w.2) := contMDiff_snd
  have hF : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (q.1, q.2.1 * Real.sin (2 * Real.pi * q.1) + q.2.2 * Real.cos (2 * Real.pi * q.1))) :=
    contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).add
      ((contDiff_snd.comp contDiff_snd).mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))))
  exact hF.contMDiff.comp (hx.prodMk_space (hy.prodMk_space hh))

/-- The helix band is smooth on the rectangle `[0, 1] × [-1, 1]`. -/
theorem contMDiffOn_helix :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ helix bandRect := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
      (fun p : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.1) bandRect :=
    contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn bandRect_subset_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * Real.sin (2 * Real.pi * p.1)) :=
    contDiff_snd.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * Real.cos (2 * Real.pi * p.1)) :=
    contDiff_snd.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  exact (h1.prodMk h2.contMDiff.contMDiffOn).prodMk h3.contMDiff.contMDiffOn

/-- The differential of the helix band along the rectangle `[0, 1] × [-1, 1]` is injective. -/
theorem injective_mfderivWithin_helix {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) helix bandRect p) := by
  have hU := uniqueMDiffOn_bandRect p hp
  have h1 : MDifferentiableAt (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) helixCoord
      (helix p) :=
    (contMDiff_helixCoord.mdifferentiable (by simp)) _
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) helix
      bandRect p :=
    (contMDiffOn_helix.mdifferentiableOn (by simp)) p hp
  have e := mfderiv_comp_mfderivWithin (x := p) h1 h2 hU
  have e' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (helixCoord ∘ helix) bandRect p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id bandRect p :=
    mfderivWithin_congr (fun q hq => helixCoord_helix hq) (helixCoord_helix hp)
  rw [e', mfderivWithin_id hU] at e
  refine Function.LeftInverse.injective
    (g := fun w => mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) helixCoord (helix p) w)
    fun v => ?_
  exact (DFunLike.congr_fun e v).symm

/-- The first coordinate of the point of parameter `(t, s)` of the helix band is `t`. -/
theorem helix_fst_fst_coe {p : ℝ × ℝ} (hp : p ∈ bandRect) : ((helix p).1.1 : ℝ) = p.1 := by
  simp [helix, projIcc_of_mem zero_le_one hp.1]

/-- The helix band meets the boundary of the thickened strip exactly in its two ends. -/
theorem helix_mem_boundary_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    helix p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  have : helix p ∈ Set.prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) univ ↔
      (helix p).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  rw [this, mem_boundary_strip_iff, helix_fst_fst_coe hp]

/-- The end `t = 0` of the helix band: the vertical segment over the point `(0, 0)`, run through
upwards. -/
theorem helix_zero (s : ℝ) : helix (0, s) = (stripPath 0, s) := by
  simp [helix, stripPath]

/-- The end `t = 1` of the helix band: the vertical segment over the point `(1, 0)`, run through
upwards. -/
theorem helix_one (s : ℝ) : helix (1, s) = (stripPath 1, s) := by
  simp [helix, stripPath]

/-- **The helix band is a boundary tangle.**  It is an embedded rectangle that meets the boundary
of the thickened strip in its two ends, which are vertical segments over the boundary points
`(0, 0)` and `(1, 0)`, run through upwards. -/
theorem isTangleParam_helix (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (fun _ : Fin 1 => helix) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb0 := (stripPath_mem_boundary_iff z0).2 (Or.inl rfl)
  have hb1 := (stripPath_mem_boundary_iff z1).2 (Or.inr rfl)
  refine ⟨⟨isBandFamily_fin_zero _ c, fun _ => contMDiffOn_helix,
    fun _ p hp => injective_mfderivWithin_helix hp,
    fun _ _ p hp p' hp' h => ⟨Subsingleton.elim _ _, injOn_helix hp hp' h⟩,
    fun _ p hp => helix_mem_boundary_iff hp, ?_⟩, ?_, ?_, ?_⟩
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro _ t ht s _
    rcases ht with rfl | rfl
    · simp only [helix_zero]
      exact ⟨hb0, trivial⟩
    · simp only [helix_one]
      exact ⟨hb1, trivial⟩
  · intro _ t ht
    rcases ht with rfl | rfl
    · simp only [helix_zero]
      exact fun s _ s' _ h => h
    · simp only [helix_one]
      exact fun s _ s' _ h => h
  · intro p hp q hq hpb hqb hcomp hheight
    rw [bandSystemSet_fin_zero_one] at hp hq
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, rfl⟩ := hq
    have hu' := (helix_mem_boundary_iff hu).1 hpb
    have hv' := (helix_mem_boundary_iff hv).1 hqb
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    simp only at hu' hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · simp only [helix_zero] at hheight ⊢
      rw [show u2 = v2 from hheight]
    · simp only [helix_zero, helix_one] at hcomp
      exact absurd hcomp connectedComponentIn_boundary_strip_ne
    · simp only [helix_zero, helix_one] at hcomp
      exact absurd hcomp.symm connectedComponentIn_boundary_strip_ne
    · simp only [helix_one] at hheight ⊢
      rw [show u2 = v2 from hheight]

/-- The helix tangle: the band with one full turn across the thickened strip `([0, 1] × ℝ) × ℝ`,
from the boundary point `(0, 0)` at height `0`, with label `ε₀`, to the boundary point `(1, 0)`
at height `0`, with label `ε₁`. -/
def helixTangle {L : Type*} (ε₀ ε₁ : L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  arcTangle (isTangleParam_helix fun i : Fin 0 => i.elim0) ε₀ ε₁

/-- The points of the helix tangle are the points of the helix band. -/
theorem helixTangle_bands {L : Type*} (ε₀ ε₁ : L) :
    (helixTangle ε₀ ε₁).1.1 = helix '' bandRect :=
  arcTangle_bands _ _ _

/-! ### The helix band over the middle line -/

/-- The helix band over the middle line of the strip: the point of parameter `(1 / 2, s)` is the
point `(1 / 2, 0)` of the strip at height `-s`. -/
theorem helix_half (s : ℝ) :
    ((helix (1 / 2, s)).1.1 : ℝ) = 1 / 2 ∧ (helix (1 / 2, s)).1.2 = 0 ∧
      (helix (1 / 2, s)).2 = -s := by
  have h1 : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact helix_fst_fst_coe (p := (1 / 2, 0)) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · show s * Real.sin (2 * Real.pi * (1 / 2)) = 0
    rw [h1, Real.sin_pi, mul_zero]
  · show s * Real.cos (2 * Real.pi * (1 / 2)) = -s
    rw [h1, Real.cos_pi, mul_neg_one]

/-- Over the middle line of the strip the segments across the helix band are vertical: all their
points lie over the point `(1 / 2, 0)`. -/
theorem helix_fst_eq_of_half {p : ℝ × ℝ} (hp1 : p.1 = 1 / 2) (s : ℝ) :
    (helix (p.1, s)).1 = (helix p).1 := by
  have hpe : p = (1 / 2, p.2) := Prod.ext hp1 rfl
  rw [hp1]
  conv_rhs => rw [hpe]
  exact Prod.ext (Subtype.ext ((helix_half s).1.trans (helix_half p.2).1.symm))
    ((helix_half s).2.1.trans (helix_half p.2).2.1.symm)

/-- The curves along the helix band cross the middle line of the strip transversally: the middle
line is the zero set of the smooth function `w ↦ w.1 - 1 / 2`, and the derivative of this
function along such a curve is `1`. -/
theorem helix_transverse_half {p : ℝ × ℝ} (hp : p ∈ bandRect) (hp1 : p.1 = 1 / 2) :
    ∃ U ∈ 𝓝 ((helix (p.1, p.2)).1), ∃ φ : Icc (0 : ℝ) 1 × ℝ → ℝ,
      ContMDiffOn ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ φ U ∧
      {w : Icc (0 : ℝ) 1 × ℝ | (w.1 : ℝ) = 1 / 2} ∩ U = {z ∈ U | φ z = 0} ∧
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (φ ∘ fun t => (helix (t, p.2)).1) d p.1 := by
  refine ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - 1 / 2, ?_, ?_, 1, one_ne_zero, ?_⟩
  · have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 1 / 2) :=
      (contDiff_id.sub contDiff_const).contMDiff
    exact (h2.comp h1).contMDiffOn
  · ext z
    simp [sub_eq_zero]
  · have h3 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 p.1 := (hasDerivAt_id p.1).sub_const _
    refine h3.congr_of_eventuallyEq ?_
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 p.1 :=
      Ioo_mem_nhds (by rw [hp1]; norm_num) (by rw [hp1]; norm_num)
    filter_upwards [hIoo] with t ht
    show ((helix (t, p.2)).1.1 : ℝ) - 1 / 2 = t - 1 / 2
    rw [helix_fst_fst_coe (p := (t, p.2)) ⟨⟨ht.1.le, ht.2.le⟩, hp.2⟩]

/-- The points of the helix band over the middle line of the strip are the points of the vertical
segment `{(1 / 2, 0)} × [-1, 1]`. -/
theorem mem_helix_image_half (w : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    w ∈ helix '' bandRect ∧ (w.1.1 : ℝ) = 1 / 2 ↔
      (w.1.1 : ℝ) = 1 / 2 ∧ w.1.2 = 0 ∧ w.2 ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hw⟩
    have hu1 : u.1 = 1 / 2 := by rw [← helix_fst_fst_coe hu]; exact hw
    have hue : u = (1 / 2, u.2) := Prod.ext hu1 rfl
    rw [hue]
    refine ⟨(helix_half u.2).1, (helix_half u.2).2.1, ?_⟩
    rw [(helix_half u.2).2.2]
    exact ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩
  · rintro ⟨h1, h2, h3⟩
    have hmem : ((1 / 2, -w.2) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by norm_num, by norm_num⟩, by linarith [h3.2], by linarith [h3.1]⟩
    refine ⟨⟨(1 / 2, -w.2), hmem, ?_⟩, h1⟩
    refine Prod.ext (Prod.ext (Subtype.ext ((helix_half _).1.trans h1.symm))
      ((helix_half _).2.1.trans h2.symm)) ?_
    rw [(helix_half _).2.2, neg_neg]

/-! ### Parametrisations of a connected tangle -/


section Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A connected tangle with a boundary point is a single rectangle.**  If the set of points of
the bands of a boundary tangle is connected and contains a boundary point, it is the image of one
of the rectangles. -/
theorem IsTangleParam.exists_arc_eq_of_isPreconnected [T2Space S] (h : IsTangleParam I X c a)
    (hconn : IsPreconnected (bandSystemSet c a)) {p : S × ℝ} (hp : p ∈ bandSystemSet c a)
    (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ j, bandSystemSet c a = a j '' bandRect := by
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
  have hts : ((t, s) : ℝ × ℝ) ∈ bandRect := by
    refine ⟨?_, hs⟩
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨j, Subset.antisymm ?_ fun x hx => Or.inr (mem_iUnion.2 ⟨j, hx⟩)⟩
  intro q hq
  by_contra hq'
  have hA : IsClosed (a j '' bandRect) :=
    ((show IsCompact bandRect from
      isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.1.continuousOn_arc j)).isClosed
  have hA' : IsClosed (bandSet c ∪ ⋃ j' ∈ {j' : Fin m | j' ≠ j}, a j' '' bandRect) := by
    refine IsClosed.union ?_ ?_
    · rw [bandSet_eq_iUnion]
      exact isClosed_iUnion_of_finite fun i => (h.1.1.isCompact_band i).isClosed
    · exact (Set.toFinite _).isClosed_biUnion fun j' _ =>
        ((show IsCompact bandRect from isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          (h.1.continuousOn_arc j')).isClosed
  have hcover : bandSystemSet c a ⊆
      a j '' bandRect ∪ (bandSet c ∪ ⋃ j' ∈ {j' : Fin m | j' ≠ j}, a j' '' bandRect) := by
    rintro x (hx | hx)
    · exact Or.inr (Or.inl hx)
    · obtain ⟨j', hx'⟩ := mem_iUnion.1 hx
      by_cases hj : j' = j
      · exact Or.inl (hj ▸ hx')
      · exact Or.inr (Or.inr (mem_biUnion (x := j') hj hx'))
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hconn _ _ hA hA' hcover
    ⟨a j (t, s), hp, ⟨_, hts, rfl⟩⟩ ⟨q, hq, (hcover hq).resolve_left hq'⟩
  obtain ⟨u, hu, rfl⟩ := hxA
  rcases hxB with hxB | hxB
  · exact Set.disjoint_left.1 h.1.2.2.2.2.2 hxB (mem_iUnion.2 ⟨j, u, hu, rfl⟩)
  · obtain ⟨j', hj', u', hu', e⟩ := mem_iUnion₂.1 hxB
    exact hj' (h.1.2.2.2.1 j' j u' hu' u hu e).1

end Single

/-! ### The helix band cannot be crossed upwards -/

/-- Reflecting the first coordinate of a map of the plane keeps its differential injective. -/
theorem injective_fderivWithin_flip {ψ : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hd : DifferentiableWithinAt ℝ ψ D p) (hu : UniqueDiffWithinAt ℝ D p)
    (hinj : Function.Injective (fderivWithin ℝ ψ D p)) :
    Function.Injective (fderivWithin ℝ (fun q => (1 - (ψ q).1, (ψ q).2)) D p) := by
  have hτ : Differentiable ℝ (fun q : ℝ × ℝ => (1 - q.1, q.2)) := by fun_prop
  have hd' : DifferentiableWithinAt ℝ (fun q => (1 - (ψ q).1, (ψ q).2)) D p :=
    hτ.differentiableAt.comp_differentiableWithinAt p hd
  have e := fderiv_comp_fderivWithin p (hτ.differentiableAt (x := (1 - (ψ p).1, (ψ p).2))) hd' hu
  have e' : ((fun q : ℝ × ℝ => (1 - q.1, q.2)) ∘ fun q => (1 - (ψ q).1, (ψ q).2)) = ψ := by
    funext q
    simp
  rw [e'] at e
  intro v v' hvv
  apply hinj
  rw [e]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [hvv]

/-- **The helix band is upside down over the middle line.**  Let a system of bands of a boundary
tangle of the thickened strip sweep out the set of points of the helix band.  Then it is not the
case that every rectangle passes over the middle line `{1 / 2} × ℝ` of the strip along segments
across the rectangle that are vertical and run through upwards.  The ends of the rectangle are
run through upwards, this direction is carried along the rectangle, and on the helix band it
arrives at the middle line pointing downwards. -/
theorem not_upwards_over_middle_of_helix {n m : ℕ} {X : Set (Icc (0 : ℝ) 1 × ℝ)}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X c a) (hB : bandSystemSet c a = helix '' bandRect)
    (hv : ∀ j, ∀ p ∈ bandRect, ((a j p).1.1 : ℝ) = 1 / 2 →
      (∀ s ∈ Icc (-1 : ℝ) 1, (a j (p.1, s)).1 = (a j p).1) ∧
        StrictMonoOn (fun s => (a j (p.1, s)).2) (Icc (-1) 1)) : False := by
  have z0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, z0⟩
  have hhalf : ((1 / 2, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨by norm_num, by norm_num⟩, z0⟩
  -- the tangle is a single rectangle `β`
  have hconn : IsPreconnected (bandSystemSet c a) := by
    rw [hB]
    exact convex_bandRect.isPreconnected.image _ contMDiffOn_helix.continuousOn
  obtain ⟨j, hj⟩ := h.exists_arc_eq_of_isPreconnected hconn
    (hB ▸ mem_image_of_mem helix h00) ((helix_mem_boundary_iff h00).2 (Or.inl rfl))
  rw [hB] at hj
  set β := a j with hβ
  have hβmem : ∀ p ∈ bandRect, β p ∈ helix '' bandRect := fun p hp =>
    hj ▸ mem_image_of_mem β hp
  -- the rectangle in the coordinates of the helix band
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => helixCoord (β p) with hψdef
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ β bandRect :=
    h.1.2.1 j
  have hψsm : ContDiffOn ℝ ∞ ψ bandRect :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_helixCoord.comp_contMDiffOn hsm)
  have hψmem : ∀ p ∈ bandRect, ψ p ∈ bandRect := fun p hp =>
    helixCoord_mem_bandRect (hβmem p hp)
  have hhelix : ∀ p ∈ bandRect, helix (ψ p) = β p := fun p hp => helix_helixCoord (hβmem p hp)
  have hψinj : ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ ψ bandRect p) := by
    intro p hp
    have hU := uniqueMDiffOn_bandRect p hp
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) helix
        bandRect (ψ p) := (contMDiffOn_helix.mdifferentiableOn (by simp)) _ (hψmem p hp)
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ bandRect p :=
      ((contMDiff_helixCoord.comp_contMDiffOn hsm).mdifferentiableOn (by simp)) p hp
    have e := mfderivWithin_comp p h1 h2 (fun q hq => hψmem q hq) hU
    have e' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (helix ∘ ψ)
        bandRect p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) β bandRect p :=
      mfderivWithin_congr (fun q hq => hhelix q hq) (hhelix p hp)
    rw [e', mfderivWithin_eq_fderivWithin] at e
    intro v v' hvv
    apply h.1.2.2.1 j p hp
    rw [e]
    exact congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) helix bandRect
      (ψ p)) hvv
  -- the end `t = 0`
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1, (β (0, s)).1 = (β (0, 0)).1 := fun s hs =>
    (h.2.1 j 0 (by simp) s hs).2
  have hxe : ((β (0, 0)).1.1 : ℝ) = 0 ∨ ((β (0, 0)).1.1 : ℝ) = 1 := by
    have hbd := (h.1.2.2.2.2.1 j (0, 0) h00).2 (Or.inl rfl)
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hbd
    exact (mem_boundary_strip_iff _).1 hbd.1
  have hmono0 : StrictMonoOn (fun s => (β (0, s)).2) (Icc (-1) 1) := h.2.2.1 j 0 (by simp)
  have hU0 : ∀ s ∈ Icc (-1 : ℝ) 1, (ψ (0, s)).2 = (β (0, s)).2 := by
    intro s hs
    simp only [hψdef, helixCoord, hend s hs]
    rcases hxe with e | e
    · rw [e]; simp
    · rw [e]; simp
  have hmonoψ : MonotoneOn (fun s => (ψ (0, s)).2) (Icc (-1) 1) := by
    intro s hs s' hs' hss'
    simp only [hU0 s hs, hU0 s' hs']
    exact hmono0.monotoneOn hs hs' hss'
  -- the crossings of the middle line
  obtain ⟨pc, hpc, hpcQ⟩ : ∃ pc ∈ bandRect, β pc = helix (1 / 2, 0) := by
    have : helix (1 / 2, 0) ∈ β '' bandRect := hj ▸ mem_image_of_mem helix hhalf
    exact this
  have hXpc : (ψ pc).1 = 1 / 2 := by
    simp only [hψdef, helixCoord, hpcQ]
    exact helix_fst_fst_coe hhalf
  have hvert : ∀ q ∈ bandRect, (ψ q).1 = 1 / 2 →
      (∀ s ∈ Icc (-1 : ℝ) 1, (ψ (q.1, s)).1 = 1 / 2) ∧
        AntitoneOn (fun s => (ψ (q.1, s)).2) (Icc (-1) 1) := by
    intro q hq hq2
    have hq2' : ((β q).1.1 : ℝ) = 1 / 2 := hq2
    obtain ⟨hv1, hv2⟩ := hv j q hq hq2'
    have hx : ∀ s ∈ Icc (-1 : ℝ) 1, ((β (q.1, s)).1.1 : ℝ) = 1 / 2 := fun s hs => by
      rw [hv1 s hs]; exact hq2'
    refine ⟨fun s hs => hx s hs, ?_⟩
    have hval : ∀ s ∈ Icc (-1 : ℝ) 1, (ψ (q.1, s)).2 = -(β (q.1, s)).2 := by
      intro s hs
      simp only [hψdef, helixCoord, hx s hs]
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
      ring
    intro s hs s' hs' hss'
    simp only [hval s hs, hval s' hs']
    exact neg_le_neg (hv2.monotoneOn hs hs' hss')
  have hX01 : ∀ p : ℝ × ℝ, 0 ≤ (ψ p).1 ∧ (ψ p).1 ≤ 1 := fun p => (β p).1.1.2
  rcases hxe with e | e
  · -- the end `t = 0` lies over the left boundary line
    refine not_crossing_antitone (hψsm.of_le (by norm_num)) hψinj (fun s hs => ?_)
      (fun p _ => (hX01 p).1) hmonoψ hpc hXpc hvert
    simp only [hψdef, helixCoord, hend s hs]
    exact e
  · -- the end `t = 0` lies over the right boundary line: reflect the first coordinate
    have hflip : ContDiffOn ℝ 1 (fun q => (1 - (ψ q).1, (ψ q).2)) bandRect := by
      have hψ1 : ContDiffOn ℝ 1 ψ bandRect := hψsm.of_le (by norm_num)
      exact (contDiffOn_const.sub hψ1.fst).prodMk hψ1.snd
    refine not_crossing_antitone hflip (fun p hp => injective_fderivWithin_flip
      ((hψsm.differentiableOn (by norm_num)) p hp) (uniqueDiffOn_bandRect p hp) (hψinj p hp))
      (fun s hs => ?_) (fun p _ => by simpa using (hX01 p).2) hmonoψ hpc ?_ ?_
    · simp only [hψdef, helixCoord, hend s hs]
      rw [e]; ring
    · simp only [hXpc]; norm_num
    · intro q hq hq2
      have hq2' : (ψ q).1 = 1 / 2 := by
        have : 1 - (ψ q).1 = 1 / 2 := hq2
        linarith
      obtain ⟨w1, w2⟩ := hvert q hq hq2'
      refine ⟨fun s hs => ?_, w2⟩
      simp only [w1 s hs]; norm_num

end Skein
