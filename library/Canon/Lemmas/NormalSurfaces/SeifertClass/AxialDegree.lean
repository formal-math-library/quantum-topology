/-
The local degree of a periodic homeomorphism of the plane times the line.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Winding
import Canon.Lemmas.Topology.LocalDegreeFibred
import Mathlib.Analysis.Complex.Tietze

/-!
# The local degree of a periodic homeomorphism of `ℂ × ℝ`

Let the homeomorphism `F` of `ℂ × ℝ` carry the translation by `1` along the line to the one by
`s = ±1`.  Then its plane part tends to infinity with `‖z‖`, uniformly in `t`; its winding `d`
around the axis is `±1` when the winding along the axis vanishes, and the local degree of `F` is
`d s`: on a large cylinder around the axis `F` is deformed to a product.

## Main results

* `NormalSurfaces.SeifertClass.exists_radius_of_periodic`: the plane part is proper.
* `NormalSurfaces.SeifertClass.exists_winding_of_periodic`: the logarithm far from the axis, with
  winding `d = ±1` and the degree `d s` of `F`.
-/

open Set Function Metric Complex Filter Topology
open scoped ComplexConjugate

namespace NormalSurfaces.SeifertClass

variable {F : ℂ × ℝ ≃ₜ ℂ × ℝ} {s : ℤ}

/-- A homeomorphism equivariant for the unit translation is equivariant for all integral ones. -/
theorem apply_add_intCast (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ))) (z : ℂ) (t : ℝ)
    (n : ℤ) : F (z, t + n) = F (z, t) + (0, ((n * s : ℤ) : ℝ)) := by
  induction n using Int.induction_on with
  | zero => simp [Prod.ext_iff]
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hF, ih, add_mul, one_mul]
    simp [add_assoc]
  | pred k ih =>
    have h := hF z (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    push_cast at h ih ⊢
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at h
    rw [eq_comm, ← eq_sub_iff_add_eq] at h
    rw [h, sub_mul, one_mul]
    simp [Prod.ext_iff]
    ring

/-- The inverse is equivariant too. -/
theorem symm_apply_add (hs : s = 1 ∨ s = -1) (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ)))
    (w : ℂ) (u : ℝ) : F.symm (w, u + 1) = F.symm (w, u) + (0, (s : ℝ)) := by
  refine F.injective ?_
  cases hx : F.symm (w, u) with
  | mk z t =>
    rw [Homeomorph.apply_symm_apply, Prod.mk_add_mk, add_zero, apply_add_intCast hF, ← hx,
      Homeomorph.apply_symm_apply]
    rcases hs with rfl | rfl <;> simp

/-- **Properness.**  The plane part of a periodic homeomorphism is large far from the axis. -/
theorem exists_radius_of_periodic (hs : s = 1 ∨ s = -1)
    (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ))) (C : ℝ) :
    ∃ R, 1 ≤ R ∧ ∀ z t, R ≤ ‖z‖ → C < ‖(F (z, t)).1‖ := by
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℂ) C).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.image (continuous_fst.comp F.symm.continuous)).isBounded.exists_norm_le
  refine ⟨max 1 (K + 1), le_max_left .., fun z t hz => lt_of_not_ge fun hC => ?_⟩
  have h := apply_add_intCast (symm_apply_add hs hF) (F (z, t)).1 (Int.fract (F (z, t)).2)
    ⌊(F (z, t)).2⌋
  rw [Int.fract_add_floor, Prod.mk.eta, Homeomorph.symm_apply_apply] at h
  have := hK _ ⟨((F (z, t)).1, Int.fract (F (z, t)).2),
    ⟨mem_closedBall_zero_iff.2 hC, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  have hfst := congrArg Prod.fst h
  simp only [Prod.fst_add, add_zero] at hfst
  simp only [comp_apply, ← hfst] at this
  linarith [le_max_right 1 (K + 1)]

/-- **The winding is a unit.** -/
theorem winding_isUnit (hs : s = 1 ∨ s = -1) (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ)))
    {R : ℝ} {G : ℂ × ℝ → ℂ} {d : ℤ} (hG : IsLogLift (fun x => (F x).1) R G d 0) :
    d = 1 ∨ d = -1 := by
  obtain ⟨R', hR', hne'⟩ := exists_radius_of_periodic hs (symm_apply_add hs hF) 0
  obtain ⟨G', d', e', hG'⟩ := exists_logLift (P := fun x => (F.symm x).1)
    (continuous_fst.comp F.symm.continuous) (zero_lt_one.trans_le hR')
    (fun z t hz => norm_pos_iff.1 (hne' z t hz)) fun z t => by simp [symm_apply_add hs hF]
  obtain ⟨R₁, hR₁, hbig⟩ := exists_radius_of_periodic hs hF R'
  set R₂ := max R₁ R
  have hR₂ : (0 : ℝ) < R₂ := zero_lt_one.trans_le (hR₁.trans (le_max_left ..))
  set S : Set (ℂ × ℝ) := {x | Real.log R₂ ≤ x.1.re}
  have hS : PreconnectedSpace S := Subtype.preconnectedSpace <| by
    exact (convex_halfSpace_ge (f := fun x : ℂ × ℝ => x.1.re) ⟨fun _ _ => by simp,
      fun _ _ => by simp⟩ _).isPreconnected
  have : Nonempty S := ⟨⟨((Real.log R₂ : ℝ), 0), by simp [S]⟩⟩
  have hfar : ∀ x ∈ S, R₂ ≤ ‖exp x.1‖ := fun x hx => by
    rw [norm_exp, ← Real.exp_log hR₂, Real.exp_le_exp]
    exact hx
  have hGc := hG.continuous
  have hG'c := hG'.continuous
  obtain ⟨m, hm⟩ := exists_int_sub_eq (X := S) (g := fun x => x.1.1)
    (f := fun x => G' (G x.1, (F (exp x.1.1, x.1.2)).2)) (by fun_prop) (by fun_prop) fun x => by
    have hP := hG.exp_eq x.1.1 x.1.2 ((le_max_right _ _).trans (hfar _ x.2))
    rw [hG'.exp_eq, hP, Prod.mk.eta, Homeomorph.symm_apply_apply]
    rw [hP]
    exact (hbig _ _ ((le_max_left _ _).trans (hfar _ x.2))).le
  let x₀ : ℂ := (Real.log R₂ : ℝ)
  have h₀ := hm ⟨(x₀, 0), by simp [S, x₀]⟩
  have h₁ := hm ⟨(x₀ + 2 * Real.pi * I, 0), by simp [S, x₀]⟩
  have hexp : exp (x₀ + 2 * Real.pi * I) = exp x₀ := by simp [exp_add]
  simp only [hexp, hG.around] at h₁
  have h₂ := hG'.shift (G (x₀, 0)) (F (exp x₀, 0)).2 d 0
  simp only [Int.cast_zero, add_zero, mul_zero] at h₂
  rw [h₂, h₀] at h₁
  have h₃ : ((d' * d : ℤ) : ℂ) * (2 * Real.pi * I) = (1 : ℤ) * (2 * Real.pi * I) := by
    linear_combination h₁
  rw [mul_left_inj' (by simp [Real.pi_ne_zero]), Int.cast_inj] at h₃
  exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm d d').trans h₃)

/-- The scale that makes the cylinder of radius `R` and height `L` the unit sphere. -/
noncomputable def cylinderGauge (R L : ℝ) (y : ℂ × ℝ) : ℝ :=
  max (‖y.1‖ / R) (|y.2| / L)

/-- Vanishing only at the centre. -/
theorem cylinderGauge_pos {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {y : ℂ × ℝ} (hy : y ≠ 0) :
    0 < cylinderGauge R L y := by
  rw [cylinderGauge, lt_max_iff]
  by_contra! h
  refine hy (Prod.ext (norm_le_zero_iff.1 ?_) (abs_nonpos_iff.1 ?_))
  · simpa using (div_le_iff₀ hR).1 h.1
  · simpa using (div_le_iff₀ hL).1 h.2

/-- Homogeneity. -/
theorem cylinderGauge_inv_smul {R L : ℝ} {y : ℂ × ℝ} (hy : 0 < cylinderGauge R L y) :
    cylinderGauge R L ((cylinderGauge R L y)⁻¹ • y) = 1 := by
  set N := cylinderGauge R L y with hN
  have hnn : 0 ≤ N⁻¹ := (inv_pos.2 hy).le
  rw [cylinderGauge, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hnn,
    smul_eq_mul, abs_mul, abs_of_nonneg hnn, mul_div_assoc, mul_div_assoc,
    ← mul_max_of_nonneg _ _ hnn, ← cylinderGauge, ← hN, inv_mul_cancel₀ hy.ne']

/-- **A deformation on a cylinder is one on a punctured ball.**  An injective `f` has local degree
one at `0` if on some cylinder around it `f - f 0` is deformed to the identity without zeros. -/
theorem isOrientationPreservingAt_zero_of_cylinder {f : ℂ × ℝ → ℂ × ℝ} (hc : Continuous f)
    (hi : Injective f) {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (H : ℝ → ℂ × ℝ → ℂ × ℝ)
    (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ {y | cylinderGauge R L y = 1}))
    (h0 : ∀ y, cylinderGauge R L y = 1 → H 0 y = f y - f 0)
    (h1 : ∀ y, cylinderGauge R L y = 1 → H 1 y = y)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, cylinderGauge R L y = 1 → H u y ≠ 0) :
    IsOrientationPreservingAt f 0 := by
  set S : Set (ℂ × ℝ) := ball 0 1 \ {0}
  set N : ℂ × ℝ → ℝ := cylinderGauge R L
  have hNc : Continuous N := by unfold N cylinderGauge; fun_prop
  have hpos : ∀ y ∈ S, 0 < N y := fun y hy => cylinderGauge_pos hR hL hy.2
  have hpc : ContinuousOn (fun y => (N y)⁻¹ • y) S :=
    (hNc.continuousOn.inv₀ fun y hy => (hpos y hy).ne').smul continuousOn_id
  have hlam : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, 0 < (1 - u) + u * (N y)⁻¹ := by
    intro u hu y hy
    have := inv_pos.2 (hpos y hy)
    rcases hu.2.eq_or_lt with rfl | h
    · simpa using this
    · nlinarith [hu.1]
  have hfst : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ S) S := fun p hp => hp.2
  have hlc : ContinuousOn (fun p : ℝ × (ℂ × ℝ) => (1 - p.1) + p.1 * (N p.2)⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ S) :=
    (continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.mul
      ((hNc.continuousOn.inv₀ fun y hy => (hpos y hy).ne').comp continuousOn_snd hfst))
  obtain ⟨φ, a, hφ, ha, hom₁⟩ := NonvanishingHomotopy.exists_homotopic (S := S)
    (f₀ := fun y => f y - f 0) (f₁ := fun y => f ((N y)⁻¹ • y) - f 0)
    (fun u y => f (((1 - u) + u * (N y)⁻¹) • y) - f 0)
    ((hc.comp_continuousOn (hlc.smul continuousOn_snd)).sub continuousOn_const)
    (fun y _ => by simp) (fun y _ => by simp) fun u hu y hy =>
      sub_ne_zero.2 fun e => hy.2 ((smul_eq_zero.1 (hi e)).resolve_left (hlam u hu y hy).ne')
  obtain ⟨b, c, hb, hc', hom₂⟩ := NonvanishingHomotopy.exists_homotopic (S := S)
    (f₀ := fun y => f ((N y)⁻¹ • y) - f 0) (f₁ := fun y => (N y)⁻¹ • y)
    (fun u y => H u ((N y)⁻¹ • y))
    (hH.comp (continuousOn_fst.prodMk (hpc.comp continuousOn_snd hfst)) fun p hp =>
      ⟨hp.1, cylinderGauge_inv_smul (hpos _ hp.2)⟩)
    (fun y hy => h0 _ (cylinderGauge_inv_smul (hpos y hy)))
    (fun y hy => h1 _ (cylinderGauge_inv_smul (hpos y hy)))
    fun u hu y hy => hne u hu _ (cylinderGauge_inv_smul (hpos y hy))
  obtain ⟨d, ψ, hd, hψ, hom₃⟩ := NonvanishingHomotopy.exists_homotopic (S := S)
    (f₀ := fun y => (N y)⁻¹ • y) (f₁ := fun y => y)
    (fun u y => ((1 - (1 - u)) + (1 - u) * (N y)⁻¹) • y)
    ((hlc.comp (f := fun p : ℝ × (ℂ × ℝ) => ((1 : ℝ) - p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩).smul continuousOn_snd)
    (fun y _ => by simp) (fun y _ => by simp) fun u hu y hy =>
      smul_ne_zero (hlam (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ y hy).ne' hy.2
  have e₁ : a = b := ContinuousMap.ext fun y => Subtype.ext ((ha y).trans (hb y).symm)
  have e₂ : c = d := ContinuousMap.ext fun y => Subtype.ext ((hc' y).trans (hd y).symm)
  exact ⟨hc.continuousAt, 1, one_pos, φ, ψ, hφ, fun y => (hψ y).trans (sub_zero _).symm,
    hom₁.trans (e₁ ▸ hom₂.trans (e₂ ▸ hom₃))⟩

/-- A continuous logarithm of winding one and none along the axis, less the logarithm of the
plane coordinate, is continuous on the vertical cylinder. -/
theorem continuousOn_sub_log {P : ℂ × ℝ → ℂ} {R₀ R : ℝ} (hR : 0 < R) {G : ℂ × ℝ → ℂ}
    (hG : IsLogLift P R₀ G 1 0) :
    ContinuousOn (fun y => G (log y.1, y.2) - log y.1) {y : ℂ × ℝ | ‖y.1‖ = R} := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  have hy0 : y.1 ≠ 0 := fun h => hR.ne (by simpa [h] using hy)
  have hGc := hG.continuous
  by_cases hsl : y.1 ∈ slitPlane
  · exact (hGc.continuousAt.comp ((continuousAt_fst.clog hsl).prodMk continuousAt_snd)).sub
      (continuousAt_fst.clog hsl)
  · have hneg : -y.1 ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hsl ⊢
      push Not at hsl
      left
      have hre : y.1.re ≠ 0 := fun h => hy0 (Complex.ext h hsl.2)
      simpa using hsl.1.lt_of_ne hre
    have hlog : ContinuousAt (fun x : ℂ × ℝ => log (-x.1) + Real.pi * I) y :=
      ((continuous_fst.neg.continuousAt).clog hneg).add continuousAt_const
    refine ((hGc.continuousAt.comp (hlog.prodMk continuousAt_snd)).sub hlog).congr ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hy0)] with x hx
    obtain ⟨k, hk⟩ : ∃ k : ℤ, log (-x.1) + Real.pi * I = log x.1 + k * (2 * Real.pi * I) :=
      exp_eq_exp_iff_exists_int.1 (by
        rw [exp_add, exp_log (neg_ne_zero.2 hx), exp_pi_mul_I, exp_log hx]; ring)
    have hsh := hG.shift (log x.1) x.2 k 0
    simp only [Int.cast_zero, add_zero, mul_zero, one_mul] at hsh
    simp only [comp_apply, Pi.sub_apply, hk, hsh]
    ring

/-- **The side of a cylinder.**  If the plane part has winding one and is larger than `‖c‖` on the
vertical cylinder, the segment from it, less `c`, to the coordinate is corrected by a continuous
`D`, vanishing at both ends, to a family without zeros. -/
theorem exists_correction {P : ℂ × ℝ → ℂ} (hP : Continuous P) {R₀ R : ℝ} (hR : 0 < R)
    (hR₀ : R₀ ≤ R) {G : ℂ × ℝ → ℂ} (hG : IsLogLift P R₀ G 1 0) {c : ℂ}
    (hc : ∀ y : ℂ × ℝ, ‖y.1‖ = R → ‖c‖ < ‖P y‖) :
    ∃ D : C(ℝ × (ℂ × ℝ), ℂ), (∀ y, D (0, y) = 0) ∧ (∀ y, D (1, y) = 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : ℂ × ℝ, ‖y.1‖ = R →
        (1 - u : ℝ) * (P y - c) + u * y.1 + D (u, y) ≠ 0 := by
  set side : Set (ℂ × ℝ) := {y | ‖y.1‖ = R}
  have hside0 : ∀ y ∈ side, y.1 ≠ 0 := fun y hy h => hR.ne' (by simpa [side, h] using hy.symm)
  set W : ℂ × ℝ → ℂ := fun y => G (log y.1, y.2) - log y.1 + log (1 - c / P y)
  have hslit : ∀ y ∈ side, 1 - c / P y ∈ slitPlane := fun y hy => by
    refine mem_slitPlane_of_norm_lt_one (z := -(c / P y)) ?_
    rw [norm_neg, norm_div, div_lt_one ((norm_nonneg c).trans_lt (hc y hy))]
    exact hc y hy
  have hP0 : ∀ y ∈ side, P y ≠ 0 := fun y hy =>
    norm_pos_iff.1 ((norm_nonneg c).trans_lt (hc y hy))
  have hW : ContinuousOn W side := (continuousOn_sub_log hR hG).add
    ((continuousOn_const.sub (continuousOn_const.div hP.continuousOn hP0)).clog hslit)
  set H₁ : ℝ × (ℂ × ℝ) → ℂ := fun p => exp (((1 - p.1 : ℝ) : ℂ) * W p.2) * p.2.1
  set lin : ℝ × (ℂ × ℝ) → ℂ := fun p => (1 - p.1 : ℝ) * (P p.2 - c) + p.1 * p.2.1
  have h₁0 : ∀ y ∈ side, H₁ (0, y) = P y - c := fun y hy => by
    have hy0 := hside0 y hy
    have hexp := hG.exp_eq (log y.1) y.2 (by rwa [exp_log hy0, hy])
    rw [exp_log hy0] at hexp
    simp only [H₁, sub_zero, ofReal_one, one_mul, W]
    rw [exp_add, exp_sub, hexp, exp_log hy0, exp_log (slitPlane_ne_zero (hslit y hy))]
    field_simp [hP0 y hy]
  have hS : IsClosed (Icc (0 : ℝ) 1 ×ˢ side) :=
    isClosed_Icc.prod (isClosed_eq (continuous_fst.norm) continuous_const)
  have hH₁ : ContinuousOn H₁ (Icc (0 : ℝ) 1 ×ˢ side) :=
    ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul
      (hW.comp continuousOn_snd fun p hp => hp.2)).cexp.mul
      (continuous_fst.comp continuous_snd).continuousOn
  have hlin : Continuous lin := by fun_prop
  obtain ⟨D, hD⟩ := ContinuousMap.exists_extension' hS.isClosedEmbedding_subtypeVal
    ⟨fun p => H₁ p.1 - lin p.1, by exact (hH₁.sub hlin.continuousOn).domRestrict⟩
  have hD' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ side, D (u, y) = H₁ (u, y) - lin (u, y) :=
    fun u hu y hy => congrFun hD ⟨(u, y), hu, hy⟩
  refine ⟨⟨fun p => D p - (1 - p.1 : ℝ) * D (0, p.2) - p.1 * D (1, p.2), by fun_prop⟩,
    fun y => by simp, fun y => by simp, fun u hu y hy h => ?_⟩
  simp only [ContinuousMap.coe_mk, hD' u hu y hy, hD' 0 (left_mem_Icc.2 zero_le_one) y hy,
    hD' 1 (right_mem_Icc.2 zero_le_one) y hy, h₁0 y hy] at h
  simp only [H₁, lin] at h
  push_cast at h
  simp only [sub_self, zero_mul, exp_zero, one_mul, sub_zero, add_zero, mul_zero] at h
  ring_nf at h
  simp [exp_ne_zero, hside0 y hy] at h

/-- **Winding one means degree one.**  A periodic homeomorphism that keeps the direction of the
line, of winding one around the axis and zero along it, has local degree one. -/
theorem isOrientationPreservingAt_of_winding_one
    (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, 1)) {R₀ : ℝ} {G : ℂ × ℝ → ℂ}
    (hG : IsLogLift (fun x => (F x).1) R₀ G 1 0) : IsOrientationPreservingAt F 0 := by
  have hF' : ∀ z t, F (z, t + 1) = F (z, t) + (0, ((1 : ℤ) : ℝ)) := by simpa using hF
  obtain ⟨R₁, hR₁, hbig⟩ := exists_radius_of_periodic (Or.inl rfl) hF' ‖(F 0).1‖
  set R := max R₁ R₀
  have hR : 0 < R := zero_lt_one.trans_le (hR₁.trans (le_max_left ..))
  obtain ⟨D, hD0, hD1, hD⟩ := exists_correction (P := fun x => (F x).1)
    (continuous_fst.comp F.continuous) hR (le_max_right ..) hG (c := (F 0).1)
    fun y hy => hbig y.1 y.2 ((le_max_left _ _).trans hy.ge)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image
    (show Continuous fun z => (F (z, 0)).2 - (F 0).2 by fun_prop)).isBounded.exists_norm_le
  set n : ℕ := ⌈B⌉₊ + 1 with hn'
  have hn : B < n := (Nat.le_ceil B).trans_lt (by simp [n])
  have hn0 : (0 : ℝ) < n := by simp only [n]; push_cast; positivity
  let H : ℝ → ℂ × ℝ → ℂ × ℝ := fun u y =>
    ((1 - u : ℝ) * ((F y).1 - (F 0).1) + u * y.1 + D (u, y),
      (1 - u) * ((F y).2 - (F 0).2) + u * y.2)
  refine isOrientationPreservingAt_zero_of_cylinder F.continuous F.injective hR hn0 H
    (by unfold H uncurry; fun_prop) (fun y _ => by simp [H, hD0, Prod.ext_iff])
    (fun y _ => by simp [H, hD1]) fun u hu y hy he => ?_
  rcases max_choice (‖y.1‖ / R) (|y.2| / n) with hm | hm <;> rw [cylinderGauge, hm] at hy
  · exact hD u hu y ((div_eq_one_iff_eq hR.ne').1 hy) (congrArg Prod.fst he)
  · have hle : ‖y.1‖ ≤ R := by
      have := le_max_left (‖y.1‖ / R) (|y.2| / n)
      rwa [hm, hy, div_le_one hR] at this
    have hb := hB _ ⟨y.1, mem_closedBall_zero_iff.2 hle, rfl⟩
    rw [Real.norm_eq_abs, abs_le] at hb
    have h := congrArg Prod.snd he
    simp only [H, Prod.snd_zero] at h
    rw [div_eq_one_iff_eq hn0.ne', abs_eq hn0.le] at hy
    have hu0 := hu.1
    have hu1 := hu.2
    rcases hy with hy | hy
    · have hT := apply_add_intCast hF' y.1 0 n
      rw [zero_add, Int.cast_natCast, ← hy, Prod.mk.eta] at hT
      rw [hT, Prod.snd_add, hy] at h
      push_cast at h
      nlinarith
    · have hT := apply_add_intCast hF' y.1 0 (-(n : ℤ))
      rw [zero_add, Int.cast_neg, Int.cast_natCast, ← hy, Prod.mk.eta] at hT
      rw [hT, Prod.snd_add, hy] at h
      push_cast at h
      nlinarith

/-- **The winding and the degree of a periodic homeomorphism.**  If a loop along the line far from
the axis has a logarithm, then far from the axis the plane part has winding `d = ±1` around it
and none along it, and `F` has local degree one at `0` exactly when `d s = 1`. -/
theorem exists_winding_of_periodic (hs : s = 1 ∨ s = -1)
    (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ)))
    (hloop : ∀ R : ℝ, ∃ z g, R ≤ ‖z‖ ∧ Continuous g ∧ g 1 = g 0 ∧
      ∀ t, exp (g t) = (F (z, t)).1) :
    ∃ R G d, 0 < R ∧ IsLogLift (fun x => (F x).1) R G d 0 ∧ (d = 1 ∨ d = -1) ∧
      (IsOrientationPreservingAt F 0 ↔ d * s = 1) := by
  obtain ⟨R, hR, hne⟩ := exists_radius_of_periodic hs hF 0
  obtain ⟨G, d, e, hG⟩ := exists_logLift (P := fun x => (F x).1)
    (continuous_fst.comp F.continuous) (zero_lt_one.trans_le hR)
    (fun z t hz => norm_pos_iff.1 (hne z t hz)) fun z t => by simp [hF]
  obtain ⟨z, g, hz, hg, hg1, hge⟩ := hloop R
  obtain rfl := hG.axis_eq_zero hz (norm_pos_iff.1 (zero_lt_one.trans_le (hR.trans hz)))
    hg hg1 hge
  have hd := winding_isUnit hs hF hG
  refine ⟨R, G, d, zero_lt_one.trans_le hR, hG, hd, ?_⟩
  -- composed with the signs, winding and shift are one
  have key : ∀ (K : ℂ ≃ₜ ℂ) (ν : ℝ ≃ₜ ℝ),
      (K = .refl ℂ ∧ d = 1 ∨ K = conjCLE.toHomeomorph ∧ d = -1) →
      (ν = .refl ℝ ∧ s = 1 ∨ ν = .neg ℝ ∧ s = -1) →
      IsOrientationPreservingAt (F.trans (K.prodCongr ν)) 0 := by
    intro K ν hK hν
    rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine isOrientationPreservingAt_of_winding_one (R₀ := R) (G := G) (fun z t => ?_) hG
      rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hF, Prod.ext_iff, Homeomorph.prodCongr, add_comm]
    · refine isOrientationPreservingAt_of_winding_one (R₀ := R) (G := fun x => conj (G x))
        (fun z t => ?_)
        ⟨continuous_conj.comp hG.continuous, fun ζ t h => ?_, fun ζ t => ?_, fun ζ t => ?_⟩
      · rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [hF, Prod.ext_iff, Homeomorph.prodCongr, add_comm]
      · simp [exp_conj, hG.exp_eq ζ t h, Homeomorph.prodCongr]
      · simp [hG.around, map_ofNat]
      · simp [hG.along]
  have hid : (F.trans ((Homeomorph.refl ℂ).prodCongr (Homeomorph.refl ℝ)) :
      ℂ × ℝ → ℂ × ℝ) = F := rfl
  rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
  · exact hid ▸ key _ _ (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
  · intro h
    have h' := key _ (.neg ℝ) (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
    refine ((isOrientationPreservingAt_conj_neg _).comp h).not_prodMap_conj_comp ?_
    convert h' using 1
    funext x
    simp [Prod.ext_iff]
  · intro h
    have h' := key conjCLE.toHomeomorph _ (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
    exact h.not_prodMap_conj_comp h'
  · have h := key conjCLE.toHomeomorph (.neg ℝ) (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
    convert (isOrientationPreservingAt_conj_neg _).comp h using 1
    funext x
    simp [Prod.ext_iff]

end NormalSurfaces.SeifertClass
