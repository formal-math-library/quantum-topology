import Canon.Other.Proofs.Lemmas.Knot.Framing.Turns
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop

/-!
# Continuous push-offs of curves with immersed shadow

A continuous field along an embedded curve with immersed vertical projection is deformed, through
fields that are nowhere tangent, to the blackboard field turned as often as the field winds in
the normal plane. So the linking number of the curve with its small shift along the field is
that of the blackboard field plus the winding.

## Main results

* `Canon.IsShadowImmersed.eventually_loopLinking_pushOff`
-/

noncomputable section

open Set Filter Function Complex
open scoped Topology Real ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

lemma shadowNormalCoord_add (v w w' : E) :
    shadowNormalCoord v (w + w') = shadowNormalCoord v w + shadowNormalCoord v w' := by
  apply Complex.ext <;> simp <;> ring

lemma shadowNormalCoord_smul (v w : E) (c : ℝ) :
    shadowNormalCoord v (c • w) = c * shadowNormalCoord v w := by
  apply Complex.ext <;> simp <;> ring

/-- Multiples of the velocity have coordinate zero. -/
lemma ne_smul_of_shadowNormalCoord_ne_zero {v w : E} (h : shadowNormalCoord v w ≠ 0) (c : ℝ) :
    w ≠ c • v := by
  rintro rfl
  refine h ?_
  apply Complex.ext <;> simp <;> ring

/-- The curve misses its small shifts along a continuous field that winds `k` times, and their
linking number with it is that of the blackboard field plus `k`. -/
theorem IsShadowImmersed.eventually_loopLinking_pushOff {γ : ℝ → E} (hγ : IsShadowImmersed γ)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ n : ℤ, s = t₀ + n) {K : ℤ}
    (hK : HasPushOffLinking γ (blackboardField γ) K) {w : ℝ → E} (hwc : Continuous w)
    (hwp : Periodic w 1) {k : ℤ}
    (hw : HasLogShift (fun t => shadowNormalCoord (deriv γ t) (w t)) k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), loopLinking γ (fun t => γ t + s • w t) = K + k := by
  obtain ⟨K', hK', hturn⟩ := hγ.exists_hasPushOffLinking_winding hinj h₀
  obtain rfl : K' = K := by
    obtain ⟨s, h1, h2⟩ := (hK'.and hK).exists
    exact_mod_cast h1.symm.trans h2
  set v := turnedField γ fun t => k * (2 * π) * t
  have hv : IsFraming γ v :=
    hγ.isFraming_turnedField (contDiff_const.mul contDiff_id) (k := k) fun t => by ring
  obtain ⟨θ, hθc, hθe, hθp⟩ := hw
  obtain ⟨η, hηc, hηe, hηp⟩ := hγ.hasLogShift_turnedField k
  set d := deriv γ
  have hdc := hγ.contDiff_deriv.continuous
  let q : ℝ → ℝ := fun t => d t 0 ^ 2 + d t 1 ^ 2
  have hq : ∀ t, q t ≠ 0 := fun t => (hγ.sq_pos t).ne'
  -- a normal vector with a given coordinate
  let lift : ℝ → ℂ → E := fun t z =>
    (z.re / q t) • blackboardField γ t + (z.im / q t) • !₂[(0 : ℝ), 0, 1]
  have hlift : ∀ t z, shadowNormalCoord (d t) (lift t z) = z := fun t z => by
    apply Complex.ext <;> simp [lift, q, d, blackboardField] <;>
      field_simp [hγ.sq_pos t |>.ne']
    ring
  have hliftv : ∀ t, lift t (shadowNormalCoord (d t) (v t)) = v t := fun t => by
    have h : v t 0 = -(Real.cos (k * (2 * π) * t) * d t 1) ∧
        v t 1 = Real.cos (k * (2 * π) * t) * d t 0 ∧ v t 2 = Real.sin (k * (2 * π) * t) := by
      simp [d, v, turnedField, normalField, blackboardField]
    have hre : (shadowNormalCoord (d t) (v t)).re = Real.cos (k * (2 * π) * t) * q t := by
      rw [shadowNormalCoord_re, h.1, h.2.1]; ring
    have him : (shadowNormalCoord (d t) (v t)).im = Real.sin (k * (2 * π) * t) * q t := by
      rw [shadowNormalCoord_im, h.1, h.2.1, h.2.2]; ring
    simp only [lift, hre, him, mul_div_cancel_right₀ _ (hq t)]
    rfl
  let z : ℝ → ℝ → ℂ := fun u t => exp ((1 - u : ℝ) * θ t + (u : ℂ) * η t)
  let W : ℝ → ℝ → E := fun u t =>
    (1 - u) • (w t - lift t (shadowNormalCoord (d t) (w t))) + lift t (z u t)
  have hz : ∀ u t, shadowNormalCoord (d t) (W u t) = z u t := fun u t => by
    rw [show W u t = (1 - u) • (w t + (-1 : ℝ) • lift t (shadowNormalCoord (d t) (w t))) +
      lift t (z u t) by simp [W, sub_eq_add_neg], shadowNormalCoord_add, shadowNormalCoord_smul,
      shadowNormalCoord_add, shadowNormalCoord_smul, hlift, hlift]
    push_cast
    ring
  have hzp : ∀ u t, z u (t + 1) = z u t := fun u t => by
    simp only [z, hθp, hηp]
    rw [show ((1 - u : ℝ) : ℂ) * (θ t + k * (2 * π * I)) + u * (η t + k * (2 * π * I)) =
      ((1 - u : ℝ) * θ t + u * η t) + k * (2 * π * I) by push_cast; ring, exp_add,
      exp_int_mul_two_pi_mul_I, mul_one]
  have hWp : ∀ u, Periodic (W u) 1 := fun u t => by
    simp [W, lift, q, blackboardField, d, hγ.periodic_deriv, hwp t, hzp]
  have hliftc : ∀ {f : ℝ × ℝ → ℂ}, Continuous f →
      Continuous fun p : ℝ × ℝ => lift p.2 (f p) := fun {f} hf => by
    have hd : ∀ i, Continuous fun p : ℝ × ℝ => d p.2 i := fun i =>
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hdc).comp continuous_snd
    refine ((((continuous_re.comp hf).div ((hd 0).pow 2 |>.add ((hd 1).pow 2))
      fun p => hq p.2).smul ?_).add (((continuous_im.comp hf).div
        ((hd 0).pow 2 |>.add ((hd 1).pow 2)) fun p => hq p.2).smul continuous_const))
    exact (hγ.contDiff_normalField (b := fun _ => 1) (c := fun _ => 0) contDiff_const
      contDiff_const).continuous.congr fun p => by simp [normalField]
  have hWc : Continuous (uncurry W) :=
    ((continuous_const.sub continuous_fst).smul ((hwc.comp continuous_snd).sub (hliftc
      (continuous_shadowNormalCoord.comp ((hdc.comp continuous_snd).prodMk
        (hwc.comp continuous_snd)))))).add (hliftc (by fun_prop))
  have hreg : ∀ (u t : ℝ), deriv γ t ≠ 0 := fun _ t h => by simpa [h] using hγ.sq_pos t
  have hne := eventually_pushOff_ne (Γ := fun _ => γ) (hγ.smooth.comp contDiff_snd) hWc
    (fun _ => hγ.periodic) hWp (fun _ => hinj) hreg fun u t =>
      ne_smul_of_shadowNormalCoord_ne_zero (by rw [hz]; exact exp_ne_zero _)
  have hloops := eventually_areDisjointLoops_pushOff (Γ := fun _ => γ) (W := fun _ => v)
    (hγ.smooth.comp contDiff_snd) (hv.smooth.comp contDiff_snd) (fun _ => hγ.periodic)
    (fun _ => hv.periodic) (fun _ => hinj) hreg fun _ => hv.ne_smul_deriv
  filter_upwards [hne.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h),
    hloops.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h),
    hturn v hv k (hγ.hasLogShift_turnedField k)] with s hne hloops hlk
  have h01 := loopLinking_eq_of_homotopy (Γ := fun _ => γ) (Δ := fun u t => γ t + s • W u t)
    (hγ.smooth.continuous.comp continuous_snd)
    ((hγ.smooth.continuous.comp continuous_snd).add (hWc.const_smul s)) (fun _ => hγ.periodic)
    (fun u t => by simp [hγ.periodic t, hWp u t]) hne
  have e0 : W 0 = w := funext fun t => by simp [W, z, hθe, d]
  have e1 : W 1 = v := funext fun t => by simpa [W, z, hηe, v, d] using hliftv t
  simp only [e0, e1] at h01
  have hd := hloops 0 (left_mem_Icc.2 zero_le_one)
  rw [h01, loopLinking_eq_linkingNumber hd]
  exact_mod_cast (linkingNumber_cast hd).trans hlk

end Canon
