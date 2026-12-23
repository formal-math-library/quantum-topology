/-
Changes of parameter of the curves of a diagram on a marked surface.
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Skein.MulticurveLink

/-!
# Changes of parameter

The curves of a diagram after increasing changes of parameter, some of them run backwards, form a
diagram.

## Main definitions and results

* `Published3.Links.MarkedLink.IsParamChange`: an increasing change of parameter.
* `Published3.Links.MarkedLink.isTransverseMulticurve_reparam`: the diagram with other parameters.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface
open _root_.Skein.MulticurveLink (revParam)

/-- An increasing smooth change of parameter of an arc, which fixes the two ends, or of a loop,
which commutes with the period. -/
structure IsParamChange (a : Bool) (w : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w (paramDomain a)
  deriv_pos : ∀ t ∈ paramDomain a, 0 < derivWithin w (paramDomain a) t
  ends : a = true → w 0 = 0 ∧ w 1 = 1
  shift : a = false → ∀ t, w (t + 1) = w t + 1

namespace IsParamChange

variable {a : Bool} {w : ℝ → ℝ} (h : IsParamChange a w)

include h

/-- A change of parameter is strictly increasing. -/
theorem strictMonoOn : StrictMonoOn w (paramDomain a) :=
  strictMonoOn_of_deriv_pos (convex_paramDomain a) h.contDiffOn.continuousOn fun t ht => by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
    exact h.deriv_pos t (interior_subset ht)

/-- The ends of an arc stay. -/
theorem endParam (ha : a = true) (b : Bool) :
    w (Canon.MarkedSurface.endParam b) = Canon.MarkedSurface.endParam b := by
  cases b
  · exact (h.ends ha).1
  · exact (h.ends ha).2

/-- Interior parameters go to interior parameters. -/
theorem mapsTo_inner : MapsTo w (innerDomain a) (innerDomain a) := fun t ht => by
  cases a
  · trivial
  · have h0 := h.strictMonoOn (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    have h1 := h.strictMonoOn (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
    rw [(h.ends rfl).1] at h0
    rw [(h.ends rfl).2] at h1
    exact ⟨h0, h1⟩

/-- Parameters go to parameters. -/
theorem mapsTo : MapsTo w (paramDomain a) (paramDomain a) := fun t ht => by
  rcases mem_innerDomain_or_eq_endParam ht with hi | ⟨ha, b, rfl⟩
  · exact innerDomain_subset _ (h.mapsTo_inner hi)
  · rwa [h.endParam ha]

/-- Different places go to different places. -/
theorem eq_add_int {t u : ℝ} (ht : t ∈ innerDomain a) (hu : u ∈ innerDomain a) {k : ℤ}
    (hk : w u = w t + k) : u = t + k := by
  cases a
  · have hs : ∀ k : ℤ, w (t + k) = w t + k := fun k => by
      have hper : Function.Periodic (fun t => w t - t) 1 := fun t => by
        simp only [h.shift rfl]
        ring
      have := hper.int_mul k t
      simp only [mul_one] at this
      linarith
    exact h.strictMonoOn.injOn trivial trivial (hk.trans (hs k).symm)
  · have h1 := h.mapsTo_inner ht
    have h2 := h.mapsTo_inner hu
    have h3 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have h4 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [h1.2, h2.1]
    rw [Int.cast_lt] at h3 h4
    obtain rfl : k = 0 := by omega
    simpa using h.strictMonoOn.injOn (innerDomain_subset _ hu) (innerDomain_subset _ ht)
      (by simpa using hk)

/-- Changes of parameter can be deformed to the identity. -/
theorem mix {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsParamChange a fun t => (1 - σ) * w t + σ * t where
  contDiffOn := (contDiffOn_const.mul h.contDiffOn).add (contDiffOn_const.mul contDiffOn_id)
  deriv_pos t ht := by
    have h1 : HasDerivWithinAt (fun t => (1 - σ) * w t + σ * t)
        ((1 - σ) * derivWithin w (paramDomain a) t + σ * 1) (paramDomain a) t :=
      ((h.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul (1 - σ)).add
        ((hasDerivWithinAt_id t _).const_mul σ)
    rw [h1.derivWithin (uniqueDiffOn_paramDomain _ t ht)]
    have h2 := h.deriv_pos t ht
    rcases hσ.1.eq_or_lt with rfl | h3
    · simpa using h2
    · have := mul_nonneg (sub_nonneg.2 hσ.2) h2.le
      linarith
  ends ha := by
    rw [(h.ends ha).1, (h.ends ha).2]
    constructor <;> ring
  shift ha t := by
    rw [h.shift ha]
    ring

end IsParamChange

/-- The parameters run backwards are parameters. -/
theorem revParam_mem {a : Bool} (r : Bool) {t : ℝ} (ht : t ∈ paramDomain a) :
    revParam r t ∈ paramDomain a := by
  cases r
  · exact ht
  · cases a
    · trivial
    · exact ⟨by simpa [revParam] using ht.2, by simpa [revParam] using ht.1⟩

/-- The interior parameters run backwards are interior parameters. -/
theorem revParam_mem_inner {a : Bool} (r : Bool) {t : ℝ} (ht : t ∈ innerDomain a) :
    revParam r t ∈ innerDomain a := by
  cases r
  · exact ht
  · cases a
    · trivial
    · exact ⟨by simpa [revParam] using ht.2, by simpa [revParam] using ht.1⟩

/-- Running an arc backwards interchanges its ends. -/
theorem revParam_endParam (r b : Bool) : revParam r (endParam b) = endParam (xor b r) := by
  cases r <;> cases b <;> simp [revParam, endParam]

/-- The sign of the orientation. -/
def sign (r : Bool) : ℝ := bif r then -1 else 1

/-- A curve with other parameters has a multiple of the velocity. -/
theorem velocity_reparam {S : Canon.MarkedSurface} {a : Bool} {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a)) (r : Bool) {w : ℝ → ℝ}
    (hw : IsParamChange a w) {t : ℝ} (ht : t ∈ paramDomain a) :
    curveVelocityWithin S a (fun t => c (revParam r (w t))) t =
      (sign r * derivWithin w (paramDomain a) t) •
        curveVelocityWithin S a c (revParam r (w t)) := by
  have h1 : HasDerivWithinAt (fun t => revParam r (w t)) (sign r * derivWithin w (paramDomain a) t)
      (paramDomain a) t := by
    have h := (hw.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
    cases r
    · simpa [revParam, sign] using h
    · simpa [revParam, sign] using h.const_sub 1
  have h2 := ((hc _ (revParam_mem r (hw.mapsTo ht))).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp t (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      h1.hasFDerivWithinAt) fun t ht => revParam_mem r (hw.mapsTo ht)
  refine (DFunLike.congr_fun (h2.mfderivWithin
    (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt) (1 : ℝ)).trans ?_
  refine (congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) (revParam r (w t)))
    (show (1 : ℝ) • (sign r * derivWithin w (paramDomain a) t) =
      (sign r * derivWithin w (paramDomain a) t) • (1 : ℝ) by
        rw [smul_eq_mul, smul_eq_mul, one_mul, mul_one])).trans (map_smul _ _ (1 : ℝ))

/-- The velocity into an arc with other parameters is a positive multiple of that at the
corresponding end. -/
theorem endVelocity_reparam {S : Canon.MarkedSurface} {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) (r : Bool) {w : ℝ → ℝ}
    (hw : IsParamChange true w) (b : Bool) :
    endVelocity S (fun t => c (revParam r (w t))) b =
      derivWithin w (paramDomain true) (endParam b) • endVelocity S c (xor b r) := by
  rw [endVelocity, velocity_reparam hc r hw (endParam_mem_paramDomain b), hw.endParam rfl,
    revParam_endParam, endVelocity, smul_smul, smul_smul]
  congr 1
  cases b <;> cases r <;> simp [sign]

/-- Different places go to different places, also on curves run backwards. -/
theorem IsParamChange.exists_eq_add_int {a : Bool} {w : ℝ → ℝ} (hw : IsParamChange a w) (r : Bool)
    {t u : ℝ} (ht : t ∈ innerDomain a) (hu : u ∈ innerDomain a)
    (h : ∃ k : ℤ, revParam r (w u) = revParam r (w t) + k) : ∃ k : ℤ, u = t + k := by
  obtain ⟨k, hk⟩ := h
  cases r
  · exact ⟨k, hw.eq_add_int ht hu hk⟩
  · refine ⟨-k, hw.eq_add_int ht hu ?_⟩
    simp only [revParam, if_true] at hk
    push_cast
    linarith

/-- **A diagram with other parameters.** -/
theorem isTransverseMulticurve_reparam {S : Canon.MarkedSurface} {n : ℕ} {isArc : Fin n → Bool}
    {c : Fin n → ℝ → S.carrier} (hc : IsTransverseMulticurve S isArc c) (r : Fin n → Bool)
    {w : Fin n → ℝ → ℝ} (hw : ∀ i, IsParamChange (isArc i) (w i)) :
    IsTransverseMulticurve S isArc fun i t => c i (revParam (r i) (w i t)) := by
  have hv : ∀ i, ∀ t ∈ paramDomain (isArc i), sign (r i) * derivWithin (w i)
      (paramDomain (isArc i)) t ≠ 0 := fun i t ht =>
    mul_ne_zero (by cases r i <;> simp [sign]) ((hw i).deriv_pos t ht).ne'
  have hin : ∀ i, ∀ t ∈ innerDomain (isArc i), revParam (r i) (w i t) ∈ innerDomain (isArc i) :=
    fun i t ht => revParam_mem_inner _ ((hw i).mapsTo_inner ht)
  have hpl : ∀ i j, ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc j),
      (i = j ∧ ∃ k : ℤ, revParam (r j) (w j t) = revParam (r i) (w i s) + k) →
        i = j ∧ ∃ k : ℤ, t = s + k := by
    rintro i j s hs t ht ⟨rfl, h⟩
    exact ⟨rfl, (hw i).exists_eq_add_int _ hs ht h⟩
  have hend : ∀ i, isArc i = true → ∀ b, revParam (r i) (w i (endParam b)) =
      endParam (xor b (r i)) := fun i hi b => by rw [(hw i).endParam hi, revParam_endParam]
  refine ⟨fun i hi t => ?_, fun i => ?_, fun i t ht => ?_, fun i hi b => ?_, fun i t ht =>
    hc.2.2.2.2.1 i _ (hin i t ht), fun i j s hs t ht h hne => ?_,
    fun i j k x hx s hs t ht h h' => ?_, fun i j hi hj a b h hne x hx he => ?_⟩
  · show c i (revParam (r i) (w i (t + 1))) = c i (revParam (r i) (w i t))
    rw [(hw i).shift hi]
    cases r i
    · exact hc.periodic hi _
    · simp only [revParam, if_true]
      rw [← sub_sub]
      exact (hc.periodic hi).sub_eq _
  · refine (hc.contMDiffOn i).comp ?_ fun t ht => revParam_mem (r i) ((hw i).mapsTo ht)
    refine contMDiffOn_iff_contDiffOn.2 ?_
    cases r i
    · exact (hw i).contDiffOn
    · exact contDiffOn_const.sub (hw i).contDiffOn
  · rw [velocity_reparam (hc.contMDiffOn i) (r i) (hw i) ht]
    exact smul_ne_zero (hv i t ht)
      (hc.2.2.1 i _ (revParam_mem _ ((hw i).mapsTo ht)))
  · have h1 := hc.2.2.2.1 i hi (xor b (r i))
    refine ⟨by simpa only [hend i hi] using h1.1, fun hb => ?_⟩
    simp only [hend i hi] at hb
    rw [endVelocity_reparam (hi ▸ hc.contMDiffOn i) (r i) (hi ▸ hw i)]
    exact mul_ne_zero ((hi ▸ hw i : IsParamChange true (w i)).deriv_pos _
      (endParam_mem_paramDomain b)).ne' (h1.2 hb)
  · rw [velocity_reparam (hc.contMDiffOn i) (r i) (hw i) (innerDomain_subset _ hs),
      velocity_reparam (hc.contMDiffOn j) (r j) (hw j) (innerDomain_subset _ ht)]
    have h1 := hc.2.2.2.2.2.1 i j _ (hin i s hs) _ (hin j t ht) h fun hp =>
      hne (hpl i j s hs t ht hp)
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [smul_smul, smul_smul] at hxy
    have h2 := LinearIndependent.pair_iff.1 h1 _ _ hxy
    exact ⟨(mul_eq_zero.1 h2.1).resolve_right (hv i s (innerDomain_subset _ hs)),
      (mul_eq_zero.1 h2.2).resolve_right (hv j t (innerDomain_subset _ ht))⟩
  · rcases hc.2.2.2.2.2.2.1 i j k _ (hin i x hx) _ (hin j s hs) _ (hin k t ht) h h' with
      hp | hp | hp
    · exact .inl (hpl i j x hx s hs hp)
    · exact .inr (.inl (hpl j k s hs t ht hp))
    · exact .inr (.inr (hpl i k x hx t ht hp))
  · have hp : ∀ k, isArc k = true → ∀ b, 0 < derivWithin (w k) (paramDomain true) (endParam b) :=
      fun k hk b => (hk ▸ hw k : IsParamChange true (w k)).deriv_pos _ (endParam_mem_paramDomain b)
    simp only [hend i hi, hend j hj] at h
    rw [endVelocity_reparam (hi ▸ hc.contMDiffOn i) (r i) (hi ▸ hw i),
      endVelocity_reparam (hj ▸ hc.contMDiffOn j) (r j) (hj ▸ hw j)] at he
    refine hc.2.2.2.2.2.2.2 i j hi hj _ _ h (fun hp => hne ⟨hp.1, ?_⟩)
      ((derivWithin (w i) (paramDomain true) (endParam a))⁻¹ * (x *
        derivWithin (w j) (paramDomain true) (endParam b)))
      (mul_pos (inv_pos.2 (hp i hi a)) (mul_pos hx (hp j hj b))) ?_
    · obtain ⟨rfl, hp⟩ := hp
      exact Bool.xor_left_inj.1 hp
    · rw [mul_smul, mul_smul, ← he, inv_smul_smul₀ (hp i hi a).ne']

end Published3.Links.MarkedLink
