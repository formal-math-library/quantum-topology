/-
Gauge fixing of the monopoles of the flat three-torus for a constant perturbation.
-/
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock

/-!
# Monopoles of the flat three-torus for a constant perturbation

On the flat three-torus with the spin-c structure of the third coordinate field `e 2`, let the
perturbation `η` have the constant components `η (e 0, e 1) = t² / 4`,
`η (e 1, e 2) = η (e 2, e 0) = 0` with `t ≠ 0`.  By the Weitzenböck argument
(`SeibergWitten.IsMonopole.ae_parallel_torusFrame`) a monopole `(ψ, A₀ + i a)` of class `L²_1`
has a parallel spinor with `ψ k star ψ = t² k`.  The second equation puts `ψ` in the complex line
of `1`, with `|ψ| = |t|`, so `γ = (ψ.re - i ψ.imK) / t` has modulus one, and the first says
`∂ᵢ γ = -(i aᵢ / 2) γ`.  Hence `γ` is of class `L²_2` (its second derivatives are products of
`γ` with the first derivatives of `a` and with the products `aᵢ aⱼ`, square integrable by the
Sobolev embedding in `L⁴`): it is a gauge transformation, and it carries the monopole to the
constant spinor `t` with the base gauge field.

## Main results

* `SeibergWitten.exists_isGaugeImage_of_isMonopole_torusFrame`: every monopole of class `L²_1`
  for this perturbation is gauge equivalent to the constant one.
* `SeibergWitten.infinite_setOf_isMonopole_torusFrame`: the monopoles themselves are infinitely
  many, the constant spinors `w + z k` with `w² + z² = t²` among them.
-/

open Set Quaternion Manifold MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- The complex function `(ψ.re - i ψ.imK) / t` of the value of a configuration, as a continuous
linear map: for a spinor `ψ = t (cos θ + sin θ k)` it is the phase `exp (-i θ)`. -/
def phaseCoord (t : ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℂ :=
  (t⁻¹ : ℝ) • (Complex.ofRealCLM.comp (spinorCoord 0)
    - Complex.I • Complex.ofRealCLM.comp (spinorCoord 3))

theorem phaseCoord_apply (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ)) :
    phaseCoord t v = (t⁻¹ : ℝ) • ((v.1.re : ℂ) - Complex.I * (v.1.imK : ℂ)) := by
  simp [phaseCoord]

/-- The algebra of the gauge fixing: a spinor `ψ` with `ψ k star ψ = t² k`, `t ≠ 0`, lies in the
complex line of `1` and has norm `|t|`. -/
theorem eq_zero_of_quadratic_eq {w x y z t : ℝ} (ht : t ≠ 0) (h1 : x * z + w * y = 0)
    (h2 : y * z - w * x = 0) (h3 : w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 = t ^ 2) :
    x = 0 ∧ y = 0 ∧ w ^ 2 + z ^ 2 = t ^ 2 := by
  have h4 : (x ^ 2 + y ^ 2) * (w ^ 2 + z ^ 2) = 0 := by
    linear_combination (x * z + w * y) * h1 + (y * z - w * x) * h2
  have h5 : 0 < w ^ 2 + z ^ 2 := by
    have := sq_pos_of_ne_zero ht
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h6 : x ^ 2 + y ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_right h5.ne'
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  refine ⟨hx, hy, ?_⟩
  rw [hx, hy] at h3
  linarith

/-- The pointwise facts behind the gauge fixing of a parallel spinor. -/
theorem phaseCoord_facts {t : ℝ} (ht : t ≠ 0) (v : ℍ[ℝ] × (Fin 3 → ℝ))
    (dv : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))
    (hpar : ∀ i, (dv i).1.re + v.2 i / 2 * v.1.imK = 0 ∧ (dv i).1.imI - v.2 i / 2 * v.1.imJ = 0 ∧
      (dv i).1.imJ + v.2 i / 2 * v.1.imI = 0 ∧ (dv i).1.imK - v.2 i / 2 * v.1.re = 0)
    (h1 : v.1.imI * v.1.imK + v.1.re * v.1.imJ = 0)
    (h2 : v.1.imJ * v.1.imK - v.1.re * v.1.imI = 0)
    (h3 : v.1.re ^ 2 - v.1.imI ^ 2 - v.1.imJ ^ 2 + v.1.imK ^ 2 = t ^ 2) :
    ‖phaseCoord t v‖ = 1 ∧
      (∀ i, phaseCoord t (dv i) = -(Complex.I * ((v.2 i / 2 : ℝ) : ℂ)) * phaseCoord t v) ∧
      spinorSMul (Pi.single 2 1) (phaseCoord t v)⁻¹ v.1 = (t : ℍ[ℝ]) ∧
      ∀ i, v.2 i + 2 * ((phaseCoord t v)⁻¹ * phaseCoord t (dv i)).im = 0 := by
  obtain ⟨hx, hy, hn⟩ := eq_zero_of_quadratic_eq ht h1 h2 h3
  have hγ : phaseCoord t v = ⟨v.1.re / t, -v.1.imK / t⟩ := by
    rw [phaseCoord_apply]
    apply Complex.ext <;> simp <;> field_simp
  have hnorm : Complex.normSq (phaseCoord t v) = 1 := by
    rw [hγ, Complex.normSq_mk]
    field_simp
    linarith
  have hne : phaseCoord t v ≠ 0 := fun h => by simp [h] at hnorm
  have hd : ∀ i, phaseCoord t (dv i) = -(Complex.I * ((v.2 i / 2 : ℝ) : ℂ)) * phaseCoord t v := by
    intro i
    obtain ⟨e0, -, -, e3⟩ := hpar i
    rw [phaseCoord_apply, phaseCoord_apply]
    apply Complex.ext <;> simp <;> field_simp <;> linarith
  refine ⟨?_, hd, ?_, fun i => ?_⟩
  · rw [← Complex.sq_norm] at hnorm
    have := norm_nonneg (phaseCoord t v)
    nlinarith
  · have hinv : (phaseCoord t v)⁻¹ = ⟨v.1.re / t, v.1.imK / t⟩ := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
      rw [hγ]
      apply Complex.ext <;> simp <;> field_simp <;> linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = v.1.re / t := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = v.1.imK / t := ⟨_, rfl⟩
    rw [hinv, ← hr, ← hs]
    have e1 : v.1.re * r + v.1.imK * s = t := by
      rw [hr, hs]
      field_simp
      linarith
    have e2 : v.1.imK * r - v.1.re * s = 0 := by
      rw [hr, hs]
      field_simp
      ring
    simp only [spinorSMul]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hx, hy] <;> linarith
  · rw [hd i, ← mul_assoc, mul_comm (phaseCoord t v)⁻¹, mul_assoc, inv_mul_cancel₀ hne]
    simp
    ring

/-- **Monopoles of the flat three-torus for a constant perturbation are gauge equivalent to the
constant one.**  On the flat three-torus with the spin-c structure of the third coordinate
field, let `η` be a perturbation with the constant components `η (e 0, e 1) = t² / 4`,
`η (e 1, e 2) = η (e 2, e 0) = 0`, `t ≠ 0`.  Then every monopole of class `L²_1` is carried by a
gauge transformation of class `L²_2` to the configuration with constant spinor `t` and the base
gauge field. -/
theorem exists_isGaugeImage_of_isMonopole_torusFrame {t : ℝ} (ht : t ≠ 0)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ q ∂haar 3, ∀ k,
      η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, t ^ 2 / 4] k)
    {c c₁ : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hc : IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η c)
    (hc₁ : ∀ᵐ q ∂haar 3, (c₁.1 q).1 = ((t : ℍ[ℝ]), 0)) :
    ∃ γ : FlatTorus 3 → ℂ, IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ ∧
      IsGaugeImage (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) γ c c₁ := by
  have hpar := hc.ae_parallel_torusFrame hη
  have hw : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun q => phaseCoord t (c.1 q).1) (fun q => phaseCoord t ((c.1 q).2 i)) :=
    fun i => configuration_clm_isWeakFrameDeriv c (phaseCoord t) i
  have hγ2 : MemLp (fun q => phaseCoord t (c.1 q).1) 2 (haar 3) :=
    configuration_clm_memLp c (phaseCoord t)
  have hdγ2 : ∀ i, MemLp (fun q => phaseCoord t ((c.1 q).2 i)) 2 (haar 3) :=
    fun i => configuration_clm_memLp_deriv c (phaseCoord t) i
  have hfacts : ∀ᵐ q ∂haar 3, ‖phaseCoord t (c.1 q).1‖ = 1 ∧
      (∀ i, phaseCoord t ((c.1 q).2 i) =
        -(Complex.I * (((c.1 q).1.2 i / 2 : ℝ) : ℂ)) * phaseCoord t (c.1 q).1) ∧
      spinorSMul (Pi.single 2 1) (phaseCoord t (c.1 q).1)⁻¹ (c.1 q).1.1 = (t : ℍ[ℝ]) ∧
      ∀ i, (c.1 q).1.2 i
        + 2 * ((phaseCoord t (c.1 q).1)⁻¹ * phaseCoord t ((c.1 q).2 i)).im = 0 := by
    filter_upwards [hpar] with q hq
    obtain ⟨h0, h1, h2, h3⟩ := hq
    exact phaseCoord_facts ht (c.1 q).1 (c.1 q).2 h0 h1 h2 (by rw [h3]; ring)
  refine ⟨fun q => phaseCoord t (c.1 q).1, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨hγ2.mono_measure frameVolume_torusFrame_eq_haar.le,
      fun i q => phaseCoord t ((c.1 q).2 i), fun i =>
        ⟨hw i, (hdγ2 i).mono_measure frameVolume_torusFrame_eq_haar.le,
          fun j q => -(Complex.I / 2) * ((((c.1 q).2 j).2 i : ℂ) * phaseCoord t (c.1 q).1
            + ((c.1 q).1.2 i : ℂ) * phaseCoord t ((c.1 q).2 j)), fun j => ?_⟩⟩
    have hf2 : MemLp (fun q => ((c.1 q).1.2 i : ℂ)) 2 (haar 3) :=
      configuration_clm_memLp c (Complex.ofRealCLM.comp (formCoord i))
    have hdf2 : MemLp (fun q => (((c.1 q).2 j).2 i : ℂ)) 2 (haar 3) :=
      configuration_clm_memLp_deriv c (Complex.ofRealCLM.comp (formCoord i)) j
    have hwf : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) j
        (fun q => ((c.1 q).1.2 i : ℂ)) (fun q => (((c.1 q).2 j).2 i : ℂ)) :=
      configuration_clm_isWeakFrameDeriv c (Complex.ofRealCLM.comp (formCoord i)) j
    have hfg : MemLp (fun q => ((c.1 q).1.2 i : ℂ) * phaseCoord t (c.1 q).1) 2 (haar 3) := by
      refine MemLp.of_le_mul (c := 1) hf2 (hf2.1.mul hγ2.1) ?_
      filter_upwards [hfacts] with q hq
      rw [norm_mul, hq.1, mul_one, one_mul]
    have hd1 : MemLp (fun q => (((c.1 q).2 j).2 i : ℂ) * phaseCoord t (c.1 q).1) 2 (haar 3) := by
      refine MemLp.of_le_mul (c := 1) hdf2 (hdf2.1.mul hγ2.1) ?_
      filter_upwards [hfacts] with q hq
      rw [norm_mul, hq.1, mul_one, one_mul]
    have haa : MemLp (fun q => (c.1 q).1.2 i * (c.1 q).1.2 j) 2 (haar 3) :=
      memLp_two_mul_of_memLp_four_real
        (memLp_four_of_memFrameL2Sobolev_one_real
          (configuration_clm_memFrameL2Sobolev c (formCoord i)))
        (memLp_four_of_memFrameL2Sobolev_one_real
          (configuration_clm_memFrameL2Sobolev c (formCoord j)))
    have hd2 : MemLp (fun q => ((c.1 q).1.2 i : ℂ) * phaseCoord t ((c.1 q).2 j)) 2 (haar 3) := by
      refine MemLp.of_le_mul (c := 1) haa (hf2.1.mul (hdγ2 j).1) ?_
      filter_upwards [hfacts] with q hq
      rw [(hq.2.1 j), norm_mul, norm_mul, norm_neg, norm_mul, hq.1, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_div, abs_two]
      have h1 := abs_nonneg ((c.1 q).1.2 i)
      have h2 := abs_nonneg ((c.1 q).1.2 j)
      nlinarith [mul_nonneg h1 h2]
    have hd : MemLp (fun q => (((c.1 q).2 j).2 i : ℂ) * phaseCoord t (c.1 q).1
        + ((c.1 q).1.2 i : ℂ) * phaseCoord t ((c.1 q).2 j)) 2 (haar 3) := hd1.add hd2
    have K := (isWeakFrameDeriv_mul hf2 hγ2 hdf2 (hdγ2 j) hwf (hw j) hfg hd).clm_comp
      (ContinuousLinearMap.mul ℝ ℂ (-(Complex.I / 2)))
    refine ⟨K.congr ?_ (ae_eq_refl _), ?_⟩
    · rw [ae_frameVolume_torusFrame_eq_ae_haar]
      filter_upwards [hfacts] with q hq
      rw [hq.2.1 i]
      simp only [ContinuousLinearMap.mul_apply']
      push_cast
      ring
    · exact (hd.const_mul (-(Complex.I / 2))).mono_measure frameVolume_torusFrame_eq_haar.le
  · rw [ae_frameVolume_torusFrame_eq_ae_haar]
    exact hfacts.mono fun q hq => hq.1
  · refine ⟨fun i q => phaseCoord t ((c.1 q).2 i), hw, ?_⟩
    rw [ae_frameVolume_torusFrame_eq_ae_haar]
    filter_upwards [hfacts, hc₁] with q hq hq₁
    obtain ⟨-, -, h3, h4⟩ := hq
    rw [hq₁, direction_torusFrame_two]
    exact ⟨h3.symm, fun i => (h4 i).symm⟩

/-! ### Constant monopoles -/

/-- **Constant monopoles of the flat three-torus.**  A configuration which is almost everywhere
the constant spinor `ψ₀` with the base gauge field, with vanishing derivative components, is a
monopole for a perturbation whose components are those of `(1 / 4) ψ₀ k star ψ₀`. -/
theorem isMonopole_torusFrame_of_ae_eq_const
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ} {ψ₀ : ℍ[ℝ]}
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hc : ∀ᵐ q ∂haar 3, c.1 q = ((ψ₀, 0), 0))
    (hη : ∀ᵐ q ∂haar 3, ∀ k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] =
      (1 / 4) * ![2 * (ψ₀.imI * ψ₀.imK + ψ₀.re * ψ₀.imJ), 2 * (ψ₀.imJ * ψ₀.imK - ψ₀.re * ψ₀.imI),
        ψ₀.re ^ 2 - ψ₀.imI ^ 2 - ψ₀.imJ ^ 2 + ψ₀.imK ^ 2] k) :
    IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η c := by
  change ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), seibergWittenAt
    (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q (c.1 q) = 0
  rw [ae_frameVolume_torusFrame_eq_ae_haar]
  filter_upwards [hc, hη] with q hq hηq
  rw [seibergWittenAt_torusFrame, hq, Prod.mk_eq_zero]
  refine ⟨by simp, funext fun k => ?_⟩
  rw [hηq k]
  simp

/-- The configuration of the flat three-torus with the constant spinor `w + z k` and the base
gauge field; for `w² + z² = 1` these are the transforms of the spinor `1` by the constant gauge
transformations. -/
def torusPhaseMonopole (w z : ℝ) : Configuration (isLocalFrameOn_torusFrame (d := 3)) :=
  torusConstJet (((⟨w, 0, 0, z⟩ : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))

theorem torusPhaseMonopole_ae (w z : ℝ) :
    ∀ᵐ q ∂haar 3, (torusPhaseMonopole w z).1 q = (((⟨w, 0, 0, z⟩ : ℍ[ℝ]), 0), 0) := by
  have h := torusConstJet_ae (d := 3) (((⟨w, 0, 0, z⟩ : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  rwa [ae_frameVolume_torusFrame_eq_ae_haar] at h

/-- The configurations with constant spinor `w + z k`, `w² + z² = t²`, are monopoles for the
perturbation with components `(0, 0, t² / 4)`. -/
theorem isMonopole_torusPhaseMonopole {t w z : ℝ} (h : w ^ 2 + z ^ 2 = t ^ 2)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ q ∂haar 3, ∀ k,
      η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, t ^ 2 / 4] k) :
    IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η (torusPhaseMonopole w z) := by
  refine isMonopole_torusFrame_of_ae_eq_const (torusPhaseMonopole_ae w z) ?_
  filter_upwards [hη] with q hq k
  rw [hq k]
  fin_cases k <;> simp
  linarith

/-- Two of these constant configurations are equal only if their spinors are. -/
theorem torusPhaseMonopole_injective {w z w' z' : ℝ}
    (h : torusPhaseMonopole w z = torusPhaseMonopole w' z') : w = w' ∧ z = z' := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨q, h1, h2⟩ := ((torusPhaseMonopole_ae w z).and (torusPhaseMonopole_ae w' z')).exists
  rw [h, h2] at h1
  have h3 := congrArg (fun J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) => J.1.1) h1
  exact ⟨(congrArg (fun x : ℍ[ℝ] => x.re) h3).symm, (congrArg (fun x : ℍ[ℝ] => x.imK) h3).symm⟩

/-- **The monopoles themselves are infinitely many.**  For the perturbation with components
`(0, 0, t² / 4)`, `t ≠ 0`, on the flat three-torus the set of monopoles is infinite, although
they form a single gauge equivalence class: it contains the constant spinors `w + z k` with
`w² + z² = t²`. -/
theorem infinite_setOf_isMonopole_torusFrame {t : ℝ} (ht : t ≠ 0)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ q ∂haar 3, ∀ k,
      η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, t ^ 2 / 4] k) :
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3)) |
      IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η c}.Infinite := by
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 + (m : ℝ) ^ 2 := fun m => by positivity
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => torusPhaseMonopole (t * ((1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2)))
      (t * (2 * m / (1 + (m : ℝ) ^ 2)))) ?_ fun m => ?_
  · intro m m' h
    obtain ⟨h1, -⟩ := torusPhaseMonopole_injective h
    have h2 := mul_left_cancel₀ ht h1
    rw [div_eq_div_iff (hpos m).ne' (hpos m').ne'] at h2
    have h3 : (m : ℝ) ^ 2 = (m' : ℝ) ^ 2 := by linarith
    have h4 : (m : ℝ) = m' := by
      have := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h3)
      rwa [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg m')] at this
    exact_mod_cast h4
  · refine isMonopole_torusPhaseMonopole ?_ hη
    have := (hpos m).ne'
    field_simp
    ring

end SeibergWitten
