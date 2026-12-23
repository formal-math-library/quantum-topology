/-
The gap of the linearised equations on a flat neck, as a decay of energy.
-/
import Canon.Lemmas.Analysis.LongNeck.Decay
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayAlgebra
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecaySobolev
import Canon.Lemmas.SeibergWitten.Cylinder.Linearisation

/-!
# Almost linear fields decay along a flat neck

Let `A` carry the first two coordinate vectors to periods, so that the third coordinate of
`A⁻¹ x` runs along the neck, and let `h ≠ 0`.  If on every part `[c - R, c + R]` of a neck the
square of the linearised equations at `(2 h, 0)` of a periodic field is at most a small multiple of
the energy `∫ |w|² + |∇w|²` of the part longer by one at both ends, then the energy decays
geometrically from both ends of the neck, with constants which do not depend on the length.

A cut-off `χ` makes `χ w` compactly supported on the neck, where the linearised equations bound
the energy from below.  They are at most `χ` times those of `w` and the shell where `χ` varies.

## Main definitions

* `SeibergWitten.Cylinder.neckEnergy`: the energy over a part of the neck.
* `SeibergWitten.Cylinder.linearisedSq`: the square of the linearised equations of a field.

## Main results

* `SeibergWitten.Cylinder.neckEnergy_le_linearised`: the gap on the neck.
* `SeibergWitten.Cylinder.exists_neckEnergy_inner_le`: the cut-off estimate.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_pow_mul_of_linearised_le`: the decay.
-/

open scoped ContDiff Quaternion
open Set Quaternion MeasureTheory Real

noncomputable section

namespace SeibergWitten.Cylinder

/-- The energy of a field over the part `[a, b]` of the neck. -/
def neckEnergy (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ))
    (a b : ℝ) : ℝ :=
  ∫ y in neckBox a b, energyDensity w (A y)

/-- The square of the linearised equations at `(2 h, 0)` of a field. -/
def linearisedSq (h : ℝ) (w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  pairingValue (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1))
    (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1))

/-- A continuous function is integrable over a part of the neck. -/
theorem integrableOn_neckBox {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn g (neckBox a b) :=
  hg.continuousOn.integrableOn_compact isCompact_Icc

/-- Adjacent parts of the neck. -/
theorem setIntegral_neckBox_add {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ y in neckBox a c, g y = (∫ y in neckBox a b, g y) + ∫ y in neckBox b c, g y := by
  have hu : neckBox a c = neckBox a b ∪ neckBox b c := by
    ext y
    simp only [mem_union, mem_neckBox, mem_Icc]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact (le_total (y 2) b).imp (fun h => ⟨h0, h1, h2.1, h⟩) fun h => ⟨h0, h1, h, h2.2⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h0, h1, h2.1, h2.2.trans hbc⟩
      · exact ⟨h0, h1, hab.trans h2.1, h2.2⟩
  have hd : AEDisjoint volume (neckBox a b) (neckBox b c) := by
    refine measure_mono_null (t := neckBox b b) (fun y hy => ?_) ?_
    · simp only [mem_inter_iff, mem_neckBox, mem_Icc] at hy
      exact mem_neckBox.2 ⟨hy.1.1, hy.1.2.1, hy.2.2.2.1, hy.1.2.2.2⟩
    · simp [neckBox, Real.volume_Icc_pi, Fin.prod_univ_three]
  rw [hu, setIntegral_union₀ hd measurableSet_Icc.nullMeasurableSet (integrableOn_neckBox hg a b)
    (integrableOn_neckBox hg b c)]

/-- The parts of length one. -/
theorem setIntegral_neckBox_eq_sum {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (a : ℝ) (n : ℕ) :
    ∫ y in neckBox a (a + n), g y =
      ∑ j ∈ Finset.range n, ∫ y in neckBox (a + j) (a + j + 1), g y := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty]
    refine setIntegral_measure_zero _ ?_
    simp [neckBox, Real.volume_Icc_pi, Fin.prod_univ_three]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc,
      setIntegral_neckBox_add hg (b := a + n) (by simp) (by simp)]

/-- A smaller part has smaller integral. -/
theorem setIntegral_neckBox_mono {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y)
    {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    ∫ y in neckBox a b, g y ≤ ∫ y in neckBox a' b', g y :=
  setIntegral_mono_set (integrableOn_neckBox hg a' b') (ae_of_all _ h0)
    (LE.le.eventuallyLE fun y hy => by
      rw [mem_neckBox, mem_Icc (a := a), mem_Icc (a := (0 : ℝ)), mem_Icc (a := (0 : ℝ))] at hy
      exact mem_neckBox.2 ⟨hy.1, hy.2.1, ha.trans hy.2.2.1, hy.2.2.2.trans hb⟩)

/-- The square of a variation is continuous. -/
theorem continuous_pairing_self :
    Continuous fun u : ℍ[ℝ] × (Fin 3 → ℝ) => pairing u u := by
  have h0 := Quaternion.continuous_re
  have h1 := Quaternion.continuous_imI
  have h2 := Quaternion.continuous_imJ
  have h3 := Quaternion.continuous_imK
  simp only [pairing, Fin.sum_univ_three]
  fun_prop

variable {w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)}

/-- The energy density of a continuously differentiable field is continuous. -/
theorem continuous_energyDensity (hw : ContDiff ℝ 1 w) : Continuous (energyDensity w) :=
  (continuous_pairing_self.comp hw.continuous).add (continuous_finsetSum _ fun _ _ =>
    continuous_pairing_self.comp ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- Periods are periods of the derivative. -/
theorem fderiv_periodic {l : Fin 3 → ℝ} (hper : ∀ x, w (x + l) = w x) (x : Fin 3 → ℝ) :
    fderiv ℝ w (x + l) = fderiv ℝ w x := by
  rw [← fderiv_comp_add_right, funext hper]

/-- The square of the linearised equations of a continuously differentiable field is continuous. -/
theorem continuous_linearisedSq (h : ℝ) (hw : ContDiff ℝ 1 w) : Continuous (linearisedSq h w) := by
  have hd := fun j : Fin 3 => (hw.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := (Pi.single j 1 : Fin 3 → ℝ)))
  have hc := hw.continuous
  have h0 := Quaternion.continuous_re
  have h1 := Quaternion.continuous_imI
  have h2 := Quaternion.continuous_imJ
  have h3 := Quaternion.continuous_imK
  unfold linearisedSq
  simp only [pairingValue, linearised]
  fun_prop

/-- The flux of the gap identity is continuously differentiable. -/
theorem contDiff_flux (h : ℝ) (hw : ContDiff ℝ 2 w) (k : Fin 3) : ContDiff ℝ 1 (flux h w k) := by
  let L : ℝ → ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ] :=
    fun s =>
      { toFun := fun z => linearised s z.1 z.2
        map_add' := fun z z' => by
          refine Prod.ext ?_ ?_ <;> ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
              Quaternion.imJ_add, Quaternion.imK_add] <;>
            simp [linearised] <;> ring
        map_smul' := fun c z => by
          refine Prod.ext ?_ ?_ <;> ext <;>
            simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul,
              Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
            simp [linearised] <;> ring }
  have hL : ∀ s, ContDiff ℝ 1 (L s) := fun s => (LinearMap.toContinuousLinearMap (L s)).contDiff
  have hP : ∀ P : ℍ[ℝ] →ₗ[ℝ] ℝ, ContDiff ℝ 1 P := fun P =>
    (LinearMap.toContinuousLinearMap P).contDiff
  have h0 : ContDiff ℝ 1 fun q : ℍ[ℝ] => q.re := hP (QuaternionAlgebra.reₗ (-1) 0 (-1))
  have h1 : ContDiff ℝ 1 fun q : ℍ[ℝ] => q.imI := hP (QuaternionAlgebra.imIₗ (-1) 0 (-1))
  have h2 : ContDiff ℝ 1 fun q : ℍ[ℝ] => q.imJ := hP (QuaternionAlgebra.imJₗ (-1) 0 (-1))
  have h3 : ContDiff ℝ 1 fun q : ℍ[ℝ] => q.imK := hP (QuaternionAlgebra.imKₗ (-1) 0 (-1))
  have hV : ContDiff ℝ 1 fun z : (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => pairingValue z.1 z.2 := by
    simp only [pairingValue]
    fun_prop
  have hU : ContDiff ℝ 1 fun z : (ℍ[ℝ] × (Fin 3 → ℝ)) × (ℍ[ℝ] × (Fin 3 → ℝ)) =>
      pairing z.1 z.2 := by
    simp only [pairing, Fin.sum_univ_three]
    fun_prop
  have hd := fun j : Fin 3 => (hw.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := (Pi.single j 1 : Fin 3 → ℝ)))
  have hc : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hk : ContDiff ℝ 1 fun x => (Pi.single k (w x) : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
    (LinearMap.toContinuousLinearMap
      (LinearMap.single ℝ (fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ)) k)).contDiff.comp hc
  exact (hV.comp (((hL 0).comp (contDiff_const (c := 0).prodMk hk)).prodMk
    ((hL h).comp (hc.prodMk (contDiff_pi.2 hd))))).sub (hU.comp (hc.prodMk (hd k)))

variable (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))

/-- **The gap on the neck**: a periodic field which vanishes at both ends has energy bounded by
the linearised equations. -/
theorem neckEnergy_le_linearised (h : ℝ) (hw : ContDiff ℝ 2 w)
    (hper : ∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) {R : ℝ} (hR : 0 ≤ R)
    (hend : ∀ y, R ≤ |y 2| → w (A y) = 0 ∧ fderiv ℝ w (A y) = 0) :
    min 1 (h ^ 2) * neckEnergy A w (-R) R ≤
      ∫ y in neckBox (-R) R, linearisedSq h w (A y) := by
  unfold linearisedSq
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  let G : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k y => flux h w k (A y)
  have hG : ∀ k, ContDiff ℝ 1 (G k) := fun k => (contDiff_flux h hw k).comp A.contDiff
  have hGd : ∀ k y, fderiv ℝ (G k) y (A.symm (Pi.single k 1)) =
      deriv (fun t : ℝ => flux h w k (A y + t • (Pi.single k 1 : Fin 3 → ℝ))) 0 := fun k y => by
    have hd : HasFDerivAt (flux h w k) (fderiv ℝ (flux h w k) (A y)) (A y) :=
      ((contDiff_flux h hw k).differentiable one_ne_zero _).hasFDerivAt
    have h1 := (hd.comp y A.hasFDerivAt).fderiv
    have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin 3 → ℝ)).const_add (A y)) (by simp)
    simp only [Function.comp_def] at h1 h2
    simp only [id, one_smul] at h2
    rw [h1, h2.deriv]
    simp
  have hdiv : ∀ k, ∫ y in neckBox (-R) R,
      deriv (fun t : ℝ => flux h w k (A y + t • (Pi.single k 1 : Fin 3 → ℝ))) 0 = 0 := fun k => by
    simp only [← hGd]
    refine setIntegral_fderiv_eq_zero (hG k) hR (fun i hi y => ?_) (fun y hy => ?_) _
    · simp only [G, flux, map_add, hper i hi, fderiv_periodic (hper i hi)]
    · simp [G, flux, (hend y hy).1, (hend y hy).2, symbolAt, linearised, pairing, pairingValue,
        Fin.sum_univ_three]
  have hi : ∀ k, IntegrableOn
      (fun y => deriv (fun t : ℝ => flux h w k (A y + t • (Pi.single k 1 : Fin 3 → ℝ))) 0)
      (neckBox (-R) R) := fun k => by
    simp only [← hGd]
    exact integrableOn_neckBox
      (((hG k).continuous_fderiv one_ne_zero).clm_apply continuous_const) _ _
  have hP : IntegrableOn (fun y => pairingValue
      (linearised h (w (A y)) fun j => fderiv ℝ w (A y) (Pi.single j 1))
      (linearised h (w (A y)) fun j => fderiv ℝ w (A y) (Pi.single j 1))) (neckBox (-R) R) :=
    integrableOn_neckBox ((continuous_linearisedSq h hw1).comp A.continuous) _ _
  rw [neckEnergy, ← integral_const_mul, ← sub_zero (∫ y in neckBox (-R) R, pairingValue _ _),
    show (0 : ℝ) = ∫ y in neckBox (-R) R, ∑ k,
      deriv (fun t : ℝ => flux h w k (A y + t • (Pi.single k 1 : Fin 3 → ℝ))) 0 by
      rw [integral_finsetSum _ fun k _ => hi k]; simp [hdiv],
    ← integral_sub hP (integrable_finsetSum _ fun k _ => hi k)]
  refine setIntegral_mono ((integrableOn_neckBox ((continuous_energyDensity hw1).comp A.continuous)
    _ _).const_mul _) (hP.sub (integrable_finsetSum _ fun k _ => hi k)) fun y => ?_
  have e := pairingValue_linearised_eq (h := h) hw (A y)
  have h0 := pairing_self_nonneg (w (A y))
  have h1 : 0 ≤ ∑ k,
      pairing (fderiv ℝ w (A y) (Pi.single k 1)) (fderiv ℝ w (A y) (Pi.single k 1)) :=
    Finset.sum_nonneg fun _ _ => pairing_self_nonneg _
  simp only [energyDensity]
  nlinarith [min_le_left (1 : ℝ) (h ^ 2), min_le_right (1 : ℝ) (h ^ 2)]


/-- The cut-off of the inner part `[-R, R]` of a neck. -/
def neckCutoff (R t : ℝ) : ℝ := smoothTransition (R - t) * smoothTransition (R + t)

/-- The properties of the cut-off. -/
theorem neckCutoff_properties (R t : ℝ) :
    neckCutoff R t ∈ Icc 0 1 ∧ |deriv (neckCutoff R) t| ≤ 4 ∧
      (|t| ≤ R - 1 → neckCutoff R t = 1 ∧ deriv (neckCutoff R) t = 0) ∧
      (R ≤ |t| → neckCutoff R t = 0 ∧ deriv (neckCutoff R) t = 0) := by
  have hs : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd : ∀ s, 0 ≤ deriv smoothTransition s := fun s => smoothTransition.monotone.deriv_nonneg
  have h : HasDerivAt (neckCutoff R)
      (-deriv smoothTransition (R - t) * smoothTransition (R + t) +
        smoothTransition (R - t) * deriv smoothTransition (R + t)) t := by
    refine (((hs (R - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub R)).mul
      ((hs (R + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add R))).congr_deriv ?_
    simp
  have b1 := smoothTransition.nonneg (R - t)
  have b2 := smoothTransition.nonneg (R + t)
  have c1 := smoothTransition.le_one (R - t)
  have c2 := smoothTransition.le_one (R + t)
  refine ⟨⟨mul_nonneg b1 b2, mul_le_one₀ c1 b2 c2⟩, ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [h.deriv, abs_le]
    constructor <;> nlinarith [hd (R - t), hd (R + t), deriv_smoothTransition_le_two (R - t),
      deriv_smoothTransition_le_two (R + t)]
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    rw [h.deriv, deriv_smoothTransition_of_one_le (by linarith),
      deriv_smoothTransition_of_one_le (by linarith), neckCutoff,
      smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
    simp
  · rw [h.deriv, neckCutoff]
    rcases le_abs.1 ht with h1 | h1
    · rw [smoothTransition.zero_of_nonpos (x := R - t) (by linarith),
        deriv_smoothTransition_of_nonpos (x := R - t) (by linarith)]
      simp
    · rw [smoothTransition.zero_of_nonpos (x := R + t) (by linarith),
        deriv_smoothTransition_of_nonpos (x := R + t) (by linarith)]
      simp


/-- The cut-off estimate around the middle `0` of a neck. -/
private theorem exists_neckEnergy_inner_le_zero {h : ℝ} (hh : h ≠ 0) :
    ∃ m K : ℝ, 0 < m ∧ 0 ≤ K ∧ ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) → ∀ R : ℝ, 1 ≤ R →
      m * neckEnergy A w (-(R - 1)) (R - 1) ≤
        2 * (∫ y in neckBox (-R) R, linearisedSq h w (A y)) +
          K * ((∫ y in neckBox (-R) (-(R - 1)), pairing (w (A y)) (w (A y))) +
            ∫ y in neckBox (R - 1) R, pairing (w (A y)) (w (A y))) := by
  set m := min 1 (h ^ 2) with hm_def
  have hm : 0 < m := lt_min one_pos (by positivity)
  refine ⟨m, 128, hm, by norm_num, fun A hA w hw hper R hR => ?_⟩
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (A.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  have hℓ : ℓ = ContinuousLinearMap.proj 2 := ContinuousLinearMap.ext fun y => by
    change A.symm y 2 = y 2
    conv_rhs => rw [← A.apply_symm_apply y, hA]
  set K : ℝ := 128 with hKdef
  have hK : K = 128 * ∑ j, ℓ (Pi.single j 1) ^ 2 := by
    simp [hKdef, hℓ, Fin.sum_univ_three]
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  set χ := neckCutoff R
  have hχ : ContDiff ℝ 2 χ := (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  set W : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) := fun x => χ (ℓ x) • w x
  have hW : ContDiff ℝ 2 W := (hχ.comp ℓ.contDiff).smul hw
  have hℓA : ∀ y, ℓ (A y) = y 2 := fun y => by simp [ℓ]
  have hdW : ∀ x v, fderiv ℝ W x v =
      χ (ℓ x) • fderiv ℝ w x v + (deriv χ (ℓ x) * ℓ v) • w x := fun x v => by
    have hd : HasFDerivAt W _ x :=
      ((hχ.differentiable two_ne_zero (ℓ x)).hasDerivAt.comp_hasFDerivAt x ℓ.hasFDerivAt).smul
        (hw.differentiable two_ne_zero x).hasFDerivAt
    rw [hd.fderiv]
    simp
  have hWper : ∀ i : Fin 3, i ≠ 2 → ∀ x, W (x + A (Pi.single i 1)) = W x := fun i hi x => by
    simp only [W, map_add, hℓA, Pi.single_eq_of_ne hi.symm, add_zero, hper i hi]
  have hWend : ∀ y, R + 1 ≤ |y 2| → W (A y) = 0 ∧ fderiv ℝ W (A y) = 0 := fun y hy => by
    obtain ⟨h1, h2⟩ := (neckCutoff_properties R (y 2)).2.2.2 (by linarith)
    refine ⟨by simp [W, hℓA, χ, h1], ContinuousLinearMap.ext fun v => ?_⟩
    rw [hdW, hℓA]
    simp [χ, h1, h2]
  -- the inner energy is at most that of the cut-off field
  set Ei := neckEnergy A w (-(R - 1)) (R - 1)
  have hin : Ei ≤ neckEnergy A W (-(R + 1)) (R + 1) := by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun y hy => ?_)
      (setIntegral_neckBox_mono ((continuous_energyDensity (hW.of_le (by norm_num))).comp
        A.continuous) (fun y => energyDensity_nonneg _ _) (by linarith) (by linarith))
    obtain ⟨h1, h2⟩ := (neckCutoff_properties R (y 2)).2.2.1
      (abs_le.2 (mem_neckBox.1 hy).2.2)
    simp only [Function.comp_apply, energyDensity, hdW, hℓA]
    simp [W, hℓA, χ, h1, h2]
  -- the linearised equations of the cut-off field
  set L : (Fin 3 → ℝ) → ℝ := fun y =>
    pairingValue (linearised h (W (A y)) fun j => fderiv ℝ W (A y) (Pi.single j 1))
      (linearised h (W (A y)) fun j => fderiv ℝ W (A y) (Pi.single j 1))
  set g : (Fin 3 → ℝ) → ℝ := fun y => 8 * (∑ j, (deriv χ (y 2) * ℓ (Pi.single j 1)) ^ 2) *
    pairing (w (A y)) (w (A y))
  set q : (Fin 3 → ℝ) → ℝ := fun y => χ (y 2) ^ 2 * (2 * linearisedSq h w (A y))
  have hL : ∀ y, L y ≤ q y + g y := fun y => by
    have e : L y = pairingValue
        (linearised h (χ (y 2) • w (A y)) fun j => χ (y 2) • fderiv ℝ w (A y) (Pi.single j 1) +
          (deriv χ (y 2) * ℓ (Pi.single j 1)) • w (A y))
        (linearised h (χ (y 2) • w (A y)) fun j => χ (y 2) • fderiv ℝ w (A y) (Pi.single j 1) +
          (deriv χ (y 2) * ℓ (Pi.single j 1)) • w (A y)) := by
      simp only [L, hdW, hℓA, W]
    rw [e]
    refine (pairingValue_linearised_smul_le _ _ _ _ _).trans (add_le_add ?_ le_rfl)
    simp only [q, linearisedSq]
    exact le_of_eq (by ring)
  have hy2 : Continuous fun y : Fin 3 → ℝ => y 2 := continuous_apply 2
  have hp : Continuous fun y => pairing (w (A y)) (w (A y)) :=
    continuous_pairing_self.comp (hw.continuous.comp A.continuous)
  have hsc : Continuous fun y => linearisedSq h w (A y) :=
    (continuous_linearisedSq h hw1).comp A.continuous
  have hqc : Continuous q := ((hχ.continuous.comp hy2).pow 2).mul (hsc.const_mul 2)
  have hgc : Continuous g := by
    have hd := (hχ.continuous_deriv (by norm_num)).comp hy2
    exact ((continuous_finsetSum _ fun j _ => (hd.mul_const _).pow 2).const_mul 8).mul hp
  have hgle : ∀ y, g y ≤ K * pairing (w (A y)) (w (A y)) := fun y => by
    have hb : deriv χ (y 2) ^ 2 ≤ 16 := by
      rw [← sq_abs]
      nlinarith [(neckCutoff_properties R (y 2)).2.1, abs_nonneg (deriv χ (y 2))]
    have h0 : 0 ≤ ∑ j, ℓ (Pi.single j 1) ^ 2 := by positivity
    have h1 := pairing_self_nonneg (w (A y))
    simp only [g, hK, mul_pow, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_right hb h0, mul_nonneg h0 h1]
  have hin' : ∀ {f : (Fin 3 → ℝ) → ℝ}, Continuous f → (∀ y, R ≤ |y 2| → f y = 0) →
      ∫ y in neckBox (-(R + 1)) (R + 1), f y = ∫ y in neckBox (-R) R, f y := fun {f} hf h0 => by
    have hz : ∀ a b : ℝ, (∀ t ∈ Icc a b, R ≤ |t|) → ∫ y in neckBox a b, f y = 0 :=
      fun a b h => setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
        h0 y (h _ (mem_neckBox.1 hy).2.2)
    rw [setIntegral_neckBox_add hf (b := -R) (by linarith) (by linarith),
      setIntegral_neckBox_add hf (a := -R) (b := R) (by linarith) (by linarith),
      hz _ _ (fun t ht => le_abs.2 (.inr (by linarith [ht.2]))),
      hz _ _ (fun t ht => le_abs.2 (.inl ht.1)), zero_add, add_zero]
  have hg : ∫ y in neckBox (-(R + 1)) (R + 1), g y ≤
      K * ((∫ y in neckBox (-R) (-(R - 1)), pairing (w (A y)) (w (A y))) +
        ∫ y in neckBox (R - 1) R, pairing (w (A y)) (w (A y))) := by
    rw [hin' hgc fun y hy => by simp [g, χ, ((neckCutoff_properties R (y 2)).2.2.2 hy).2],
      setIntegral_neckBox_add hgc (b := -(R - 1)) (by linarith) (by linarith),
      setIntegral_neckBox_add hgc (a := -(R - 1)) (b := R - 1) (by linarith) (by linarith),
      setIntegral_eq_zero_of_forall_eq_zero (t := neckBox (-(R - 1)) (R - 1)) fun y hy => by
        simp [g, χ, ((neckCutoff_properties R (y 2)).2.2.1 (abs_le.2 (mem_neckBox.1 hy).2.2)).2],
      zero_add, mul_add, ← integral_const_mul, ← integral_const_mul]
    exact add_le_add
      (setIntegral_mono (integrableOn_neckBox hgc _ _)
        ((integrableOn_neckBox hp _ _).const_mul K) hgle)
      (setIntegral_mono (integrableOn_neckBox hgc _ _)
        ((integrableOn_neckBox hp _ _).const_mul K) hgle)
  have hq : ∫ y in neckBox (-(R + 1)) (R + 1), q y ≤
      2 * ∫ y in neckBox (-R) R, linearisedSq h w (A y) := by
    rw [hin' hqc fun y hy => by simp [q, χ, ((neckCutoff_properties R (y 2)).2.2.2 hy).1],
      ← integral_const_mul]
    refine setIntegral_mono (integrableOn_neckBox hqc _ _)
      ((integrableOn_neckBox hsc _ _).const_mul 2) fun y => ?_
    obtain ⟨h0, h1⟩ := (neckCutoff_properties R (y 2)).1
    exact mul_le_of_le_one_left (mul_nonneg zero_le_two (pairingValue_self_nonneg _))
      (pow_le_one₀ h0 h1)
  refine ((mul_le_mul_of_nonneg_left hin hm.le).trans
    (neckEnergy_le_linearised A h hW hWper (R := R + 1) (by linarith) hWend)).trans ?_
  refine (setIntegral_mono (integrableOn_neckBox
    ((continuous_linearisedSq h (hW.of_le (by norm_num))).comp A.continuous) _ _)
    ((integrableOn_neckBox hqc _ _).add (integrableOn_neckBox hgc _ _)) hL).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrableOn_neckBox hqc _ _) (integrableOn_neckBox hgc _ _)]
  exact add_le_add hq hg

/-- **The cut-off estimate**: the energy inside is bounded by the linearised equations and the
square of the field on the two end pieces. -/
theorem exists_neckEnergy_inner_le {h : ℝ} (hh : h ≠ 0) :
    ∃ m K : ℝ, 0 < m ∧ 0 ≤ K ∧ ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) → ∀ c R : ℝ, 1 ≤ R →
      m * neckEnergy A w (c - (R - 1)) (c + (R - 1)) ≤
        2 * (∫ y in neckBox (c - R) (c + R), linearisedSq h w (A y)) +
          K * ((∫ y in neckBox (c - R) (c - (R - 1)), pairing (w (A y)) (w (A y))) +
            ∫ y in neckBox (c + (R - 1)) (c + R), pairing (w (A y)) (w (A y))) := by
  obtain ⟨m, K, hm, hK, hin⟩ := exists_neckEnergy_inner_le_zero hh
  refine ⟨m, K, hm, hK, fun A hA w hw hper c R hR => ?_⟩
  set a : Fin 3 → ℝ := A (Pi.single 2 c)
  set v : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) := fun x => w (x + a)
  have hdv : ∀ x, fderiv ℝ v x = fderiv ℝ w (x + a) := fun x => fderiv_comp_add_right a
  have e : ∀ (f : (Fin 3 → ℝ) → ℝ) (p q : ℝ),
      ∫ y in neckBox p q, f (A y + a) = ∫ y in neckBox (p + c) (q + c), f (A y) := fun f p q => by
    rw [← setIntegral_neckBox_comp_add _ p q c]
    simp only [map_add, a]
  have h' := hin A hA v (hw.comp (contDiff_id.add contDiff_const))
    (fun i hi x => by simp only [v, add_right_comm x _ a, hper i hi]) R hR
  simp only [neckEnergy, energyDensity, linearisedSq, hdv, v] at h'
  rw [e fun x => pairing (w x) (w x) + ∑ k, pairing (fderiv ℝ w x (Pi.single k 1))
      (fderiv ℝ w x (Pi.single k 1)),
    e fun x => pairingValue (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1))
      (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1)),
    e fun x => pairing (w x) (w x), e fun x => pairing (w x) (w x)] at h'
  simp only [neckEnergy, energyDensity, linearisedSq]
  ring_nf at h' ⊢
  linarith

/-- **The shell inequality**: a field whose linearised equations are small against its energy is
controlled inside by its shell. -/
theorem exists_neckEnergy_le_shell {h : ℝ} (hh : h ≠ 0) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 ≤ C ∧ ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) → ∀ c R : ℝ, 1 ≤ R →
      ∫ y in neckBox (c - R) (c + R), linearisedSq h w (A y) ≤
        μ * neckEnergy A w (c - (R + 1)) (c + (R + 1)) →
      neckEnergy A w (c - (R - 1)) (c + (R - 1)) ≤
        C * (neckEnergy A w (c - (R + 1)) (c + (R + 1)) -
          neckEnergy A w (c - (R - 1)) (c + (R - 1))) := by
  obtain ⟨m, K, hm, hK, hin⟩ := exists_neckEnergy_inner_le hh
  refine ⟨m / 4, (2 * K + m) / m, by positivity, by positivity,
    fun A hA w hw hper c R hR hsmall => ?_⟩
  have hec : Continuous fun y => energyDensity w (A y) :=
    (continuous_energyDensity (hw.of_le (by norm_num))).comp A.continuous
  have hpe : ∀ p q p' q' : ℝ, p' ≤ p → q ≤ q' →
      ∫ y in neckBox p q, pairing (w (A y)) (w (A y)) ≤ neckEnergy A w p' q' :=
    fun p q p' q' hp hq =>
    (setIntegral_mono (integrableOn_neckBox
      (continuous_pairing_self.comp (hw.continuous.comp A.continuous)) _ _)
      (integrableOn_neckBox hec _ _) fun y => le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => pairing_self_nonneg _)).trans
      (setIntegral_neckBox_mono hec (fun y => energyDensity_nonneg _ _) hp hq)
  have hsplit : neckEnergy A w (c - (R + 1)) (c + (R + 1)) =
      neckEnergy A w (c - (R + 1)) (c - (R - 1)) + (neckEnergy A w (c - (R - 1)) (c + (R - 1)) +
        neckEnergy A w (c + (R - 1)) (c + (R + 1))) := by
    simp only [neckEnergy]
    rw [← setIntegral_neckBox_add hec (by linarith) (by linarith),
      ← setIntegral_neckBox_add hec (by linarith) (by linarith)]
  have h1 := hin A hA w hw hper c R hR
  have h2 := hpe (c - R) (c - (R - 1)) (c - (R + 1)) (c - (R - 1)) (by linarith) le_rfl
  have h3 := hpe (c + (R - 1)) (c + R) (c + (R - 1)) (c + (R + 1)) le_rfl (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hK
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  rw [hsplit] at hsmall ⊢
  linarith

/-- **Decay from both ends**: if on every part `[c - R, c + R]` of a neck the linearised equations
of a periodic field are small against the energy of the part longer by one at both ends, the energy
decays geometrically in the distance from the ends, at a rate which does not depend on the
length. -/
theorem exists_neckEnergy_le_pow_mul_of_linearised_le {h : ℝ} (hh : h ≠ 0) :
    ∃ μ θ : ℝ, 0 < μ ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) →
      ∀ (c : ℝ) (N : ℕ),
      (∀ R : ℕ, R + 1 ≤ N → ∫ y in neckBox (c - R) (c + R), linearisedSq h w (A y) ≤
        μ * neckEnergy A w (c - (R + 1)) (c + (R + 1))) →
      ∀ k : ℕ, 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
        θ ^ k * neckEnergy A w (c - N) (c + N) := by
  obtain ⟨μ, C, hμ, hC, hs⟩ := exists_neckEnergy_le_shell hh
  refine ⟨μ, C / (1 + C), hμ, by positivity, (div_lt_one (by linarith)).2 (by linarith),
    fun A hA w hw hper c N hsmall k hk => ?_⟩
  let S : ℕ → ℝ := fun j => neckEnergy A w (c - (N - 2 * j)) (c + (N - 2 * j))
  have hshell : ∀ j < N / 2, S (j + 1) ≤ C * (S j - S (j + 1)) := fun j hj => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 * j + 2 ≤ N by omega)
    have hdR : (N : ℝ) = 2 * j + 2 + d := by exact_mod_cast hd
    have h' := hs A hA w hw hper c (d + 1 : ℕ) (by simp) (hsmall (d + 1) (by omega))
    simp only [S]
    push_cast at h' ⊢
    rw [hdR]
    ring_nf at h' ⊢
    exact h'
  have h' := LongNeck.le_pow_mul_of_shell hC hshell (k := k) (by omega)
  simp only [S] at h'
  push_cast at h'
  ring_nf at h' ⊢
  exact h'

end SeibergWitten.Cylinder
