/-
Families of diffeomorphisms of the plane on the plane with a circle of directions at the origin.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.StableMappingClass.DiscDiffeo.Contraction
import Canon.Lemmas.Surface.CircleCompletion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Blowing up families of diffeomorphisms of the plane

Replace the origin of the plane by the circle of directions.  A family of diffeomorphisms with
compact support, brought back to the origin by translations, acts there through its differentials,
continuously up to the circle.  So, by Smale's theorem, a diffeomorphism with support in a punctured
disc is isotopic to the identity on the annulus, through homeomorphisms with compact support which
may turn the circle.

## Main results

* `Surface.exists_blowUp`: the action of a family.
* `Surface.exists_annulus_isotopy`: the isotopy.
-/

noncomputable section

open Set Filter Function Metric Topology Jordan
open scoped NNReal ContDiff

namespace Surface

/-- The translation by `-w`, damped off the disc of radius `R`. -/
def dampedShift (R : ℝ) (w x : ℂ) : ℂ :=
  x - (projIcc (0 : ℝ) 1 zero_le_one ((3 * R - ‖x‖) / (2 * R)) : ℝ) * w

/-- The damped translations depend continuously on the vector and the point. -/
theorem continuous_dampedShift (R : ℝ) : Continuous fun p : ℂ × ℂ => dampedShift R p.1 p.2 := by
  have h : Continuous fun p : ℂ × ℂ =>
      (projIcc (0 : ℝ) 1 zero_le_one ((3 * R - ‖p.2‖) / (2 * R)) : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  unfold dampedShift
  fun_prop

variable {R : ℝ} {w x : ℂ}

/-- In the disc they are translations. -/
theorem dampedShift_of_le (hR : 0 < R) (h : ‖x‖ ≤ R) : dampedShift R w x = x - w := by
  rw [dampedShift, projIcc_of_right_le _ ((one_le_div (by positivity)).2 (by linarith))]
  simp

/-- Far off they are the identity. -/
theorem dampedShift_of_ge (hR : 0 < R) (h : 3 * R ≤ ‖x‖) : dampedShift R w x = x := by
  rw [dampedShift, projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))]
  simp

/-- For a vector of the disc they are bijective. -/
theorem bijective_dampedShift (hR : 0 < R) (hw : ‖w‖ ≤ R) : Bijective (dampedShift R w) := by
  have h : ApproximatesLinearOn (dampedShift R w)
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ (1 / 2) := fun x _ y _ => by
    have h1 : |(projIcc (0 : ℝ) 1 zero_le_one ((3 * R - ‖y‖) / (2 * R)) : ℝ) -
        projIcc (0 : ℝ) 1 zero_le_one ((3 * R - ‖x‖) / (2 * R))| ≤ ‖x - y‖ / (2 * R) := by
      have h := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul
        ((3 * R - ‖y‖) / (2 * R)) ((3 * R - ‖x‖) / (2 * R))
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← sub_div,
        abs_div, abs_of_pos (by positivity : 0 < 2 * R)] at h
      refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [show 3 * R - ‖y‖ - (3 * R - ‖x‖) = ‖x‖ - ‖y‖ by ring]
      exact abs_norm_sub_norm_le x y
    have h2 : dampedShift R w x - dampedShift R w y -
        (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) (x - y) =
        ((projIcc (0 : ℝ) 1 zero_le_one ((3 * R - ‖y‖) / (2 * R)) -
          projIcc (0 : ℝ) 1 zero_le_one ((3 * R - ‖x‖) / (2 * R)) : ℝ) : ℂ) * w := by
      simp only [dampedShift, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
      push_cast
      ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ‖x - y‖ / (2 * R) * R := mul_le_mul h1 hw (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖ := by
        push_cast
        field_simp
  refine (h.toHomeomorph _ (.inr ?_)).bijective
  have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
    ContinuousLinearMap.nnnorm_id
  rw [this, inv_one]
  exact NNReal.half_lt_self one_ne_zero

/-- A positive multiple has the same direction. -/
theorem dir_real_smul {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z ≠ 0) : dir (y • z) = dir z := by
  conv_lhs => rw [← norm_mul_dir hz, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  exact dir_ofReal_mul (mul_pos hy (norm_pos_iff.2 hz)) _

/-- **The blow-up of a family of diffeomorphisms.**  A smooth family of diffeomorphisms of the
plane with support in a disc acts continuously on the plane with a circle of directions at the
origin, through bijections with bounded support; the stages that fix the origin act on the circle by
their differentials. -/
theorem exists_blowUp {Φ : ℝ × ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ t, Bijective fun z => Φ (t, z))
    (hi : ∀ t z, Injective (fderiv ℝ (fun z => Φ (t, z)) z)) (hR : 0 < R)
    (hs : ∀ t (z : ℂ), R ≤ ‖z‖ → Φ (t, z) = z) :
    ∃ B : ℝ → Circle × ℝ≥0 → Circle × ℝ≥0, Continuous (fun p : ℝ × Circle × ℝ≥0 => B p.1 p.2) ∧
      (∀ t, Bijective (B t)) ∧ (∀ t q, 3 * R ≤ q.2 → B t q = q) ∧ ∀ t, Φ (t, 0) = 0 →
        (∀ q, rimPoint (B t q) = Φ (t, rimPoint q)) ∧
          ∀ u : Circle, B t (u, 0) = (dir (fderiv ℝ (fun z => Φ (t, z)) 0 u), 0) := by
  have hle : ∀ t (z : ℂ), ‖z‖ ≤ R → ‖Φ (t, z)‖ ≤ R := fun t z hz => by
    by_contra! h
    have h' : Φ (t, z) = z := (hb t).1 (hs t _ h.le)
    exact (h' ▸ h).not_ge hz
  -- the stages brought back to the origin
  let G : ℝ → ℂ → ℂ := fun t z => dampedShift R (Φ (t, 0)) (Φ (t, z))
  have hG : Continuous fun p : ℝ × ℂ => G p.1 p.2 :=
    (continuous_dampedShift R).comp ((hΦ.continuous.comp (by fun_prop :
      Continuous fun p : ℝ × ℂ => (p.1, (0 : ℂ)))).prodMk hΦ.continuous)
  have hGb : ∀ t, Bijective (G t) := fun t =>
    (bijective_dampedShift hR (hle t 0 (by simpa using hR.le))).comp (hb t)
  have hG0 : ∀ t, G t 0 = 0 := fun t => by
    show dampedShift R (Φ (t, 0)) (Φ (t, 0)) = 0
    rw [dampedShift_of_le hR (hle t 0 (by simpa using hR.le)), sub_self]
  -- the mean velocities
  let N : ℝ × ℝ × ℂ → ℂ := fun p =>
    ∫ s in (0 : ℝ)..1, fderiv ℝ Φ (p.1, s • p.2.1 • p.2.2) (0, p.2.2)
  have hN : Continuous N := by
    refine (contDiff_intervalIntegral_of_contDiff (ψ := fun (p : ℝ × ℝ × ℂ) (s : ℝ) =>
      fderiv ℝ Φ (p.1, s • p.2.1 • p.2.2) (0, p.2.2)) ?_).continuous
    have h1 : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ × ℂ) × ℝ => (p.1.1, p.2 • p.1.2.1 • p.1.2.2) := by
      fun_prop
    exact (h1.comp h2).clm_apply (contDiff_const.prodMk contDiff_fst.snd.snd)
  have hNd : ∀ t y u, y • N (t, y, u) = Φ (t, y • u) - Φ (t, 0) := fun t y u => by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Φ (t, s • y • u))
        (y • fderiv ℝ Φ (t, s • y • u) (0, u)) s := fun s _ => by
      have h1 : HasDerivAt (fun s : ℝ => (t, s • y • u)) (0, y • u) s := by
        refine (hasDerivAt_const s t).prodMk ?_
        simpa using (hasDerivAt_id s).smul_const (y • u)
      have h2 := ((hΦ.differentiable (by simp)) (t, s • y • u)).hasFDerivAt.comp_hasDerivAt s h1
      rwa [show ((0 : ℝ), y • u) = y • ((0 : ℝ), u) by simp, map_smul] at h2
    have hc : Continuous fun s : ℝ => y • fderiv ℝ Φ (t, s • y • u) (0, u) := by
      have h1 : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
      exact ((h1.continuous.comp (by fun_prop : Continuous fun s : ℝ => (t, s • y • u))).clm_apply
        continuous_const).const_smul y
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rwa [intervalIntegral.integral_smul, one_smul, zero_smul] at h
  have hN0 : ∀ t u, N (t, 0, u) = fderiv ℝ (fun z => Φ (t, z)) 0 u := fun t u => by
    have h1 : HasFDerivAt (fun z => Φ (t, z))
        ((fderiv ℝ Φ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
      ((hΦ.differentiable (by simp)) (t, 0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right t 0)
    rw [h1.fderiv]
    simp [N]
  have hne : ∀ t (y : ℝ) (u : ℂ), u ≠ 0 → N (t, y, u) ≠ 0 := fun t y u hu h => by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hN0] at h
      exact hu (hi t 0 (h.trans (map_zero _).symm))
    · have h1 := hNd t y u
      rw [h, smul_zero, eq_comm, sub_eq_zero] at h1
      exact smul_ne_zero hy hu ((hb t).1 h1)
  have hNu : ∀ t (y : ℝ) (u : Circle), N (t, y, u) ≠ 0 := fun t y u => hne t y u u.coe_ne_zero
  have hGN : ∀ t (q : Circle × ℝ≥0), (q.2 : ℝ) ≤ R →
      G t (rimPoint q) = (q.2 : ℝ) • N (t, q.2, q.1) := fun t q hq => by
      have h1 : ‖rimPoint q‖ ≤ R := by rwa [norm_rimPoint]
      show dampedShift R (Φ (t, 0)) (Φ (t, rimPoint q)) = _
      rw [dampedShift_of_le hR (hle t _ h1), hNd, Complex.real_smul]
      rfl
  have hrim : ∀ {q : Circle × ℝ≥0}, rimPoint q = 0 ↔ q.2 = 0 := fun {q} => by
    rw [← norm_eq_zero, norm_rimPoint, NNReal.coe_eq_zero]
  have hGne : ∀ t {q : Circle × ℝ≥0}, q.2 ≠ 0 → G t (rimPoint q) ≠ 0 := fun t q hq h =>
    hq (hrim.1 ((hGb t).1 (h.trans (hG0 t).symm)))
  let B : ℝ → Circle × ℝ≥0 → Circle × ℝ≥0 := fun t q =>
    if q.2 = 0 then (dir (N (t, 0, q.1)), 0) else (dir (G t (rimPoint q)), ‖G t (rimPoint q)‖₊)
  have hB0 : ∀ t u, B t (u, 0) = (dir (N (t, 0, u)), 0) := fun t u => if_pos rfl
  have hB : ∀ t {q}, q.2 ≠ 0 → B t q = (dir (G t (rimPoint q)), ‖G t (rimPoint q)‖₊) :=
    fun t q hq => if_neg hq
  have hBN : ∀ t {q}, (q.2 : ℝ) ≤ R →
      B t q = (dir (N (t, q.2, q.1)), q.2 * ‖N (t, q.2, q.1)‖₊) := by
    rintro t ⟨u, y⟩ hy
    rcases eq_or_ne y 0 with rfl | h0
    · rw [hB0, zero_mul, NNReal.coe_zero]
    · have h1 : (0 : ℝ) < y := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
      rw [hB t h0, hGN t _ hy, dir_real_smul h1 (hNu _ _ _), nnnorm_smul]
      congr
      simp
  have hB2 : ∀ t q, (B t q).2 = 0 ↔ q.2 = 0 := fun t q => by
    by_cases hq : q.2 = 0
    · exact iff_of_true (by simp [B, hq]) hq
    · refine iff_of_false ?_ hq
      rw [hB t hq]
      exact nnnorm_ne_zero_iff.2 (hGne t hq)
  have hBr : ∀ t q, rimPoint (B t q) = G t (rimPoint q) := fun t q => by
    by_cases hq : q.2 = 0
    · rw [hrim.2 hq, hG0, hrim, hB2, hq]
    · rw [hB t hq, rimPoint_dir (hGne t hq)]
  refine ⟨B, continuous_iff_continuousAt.2 ?_, fun t => ⟨fun q q' h => ?_, fun q => ?_⟩,
    fun t q hq => ?_, fun t ht => ⟨fun q => ?_, fun u => by rw [hB0, hN0]⟩⟩
  · rintro ⟨t, q⟩
    have hdir : ∀ {z : ℂ}, z ≠ 0 → ContinuousAt dir z := fun hz =>
      continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hz)
    by_cases hq : q.2 = 0
    · have h1 : Continuous fun p : ℝ × Circle × ℝ≥0 => N (p.1, p.2.2, p.2.1) :=
        hN.comp (by fun_prop)
      have h2 : ContinuousAt (fun p : ℝ × Circle × ℝ≥0 => dir (N (p.1, p.2.2, p.2.1))) (t, q) :=
        ContinuousAt.comp (f := fun p : ℝ × Circle × ℝ≥0 => N (p.1, p.2.2, p.2.1))
          (hdir (hNu t q.2 q.1)) h1.continuousAt
      refine (h2.prodMk (g := fun p => p.2.2 * ‖N (p.1, p.2.2, p.2.1)‖₊)
        (continuous_snd.snd.mul h1.nnnorm).continuousAt).congr ?_
      have h3 : IsOpen {p : ℝ × Circle × ℝ≥0 | (p.2.2 : ℝ) < R} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [h3.mem_nhds (show (q.2 : ℝ) < R by rwa [hq, NNReal.coe_zero])] with p hp
      exact (hBN p.1 (le_of_lt hp)).symm
    · have h1 : Continuous fun p : ℝ × Circle × ℝ≥0 => G p.1 (rimPoint p.2) :=
        hG.comp (continuous_fst.prodMk (continuous_rimPoint.comp continuous_snd))
      have h2 : ContinuousAt (fun p : ℝ × Circle × ℝ≥0 => dir (G p.1 (rimPoint p.2))) (t, q) :=
        ContinuousAt.comp (f := fun p : ℝ × Circle × ℝ≥0 => G p.1 (rimPoint p.2))
          (hdir (hGne t hq)) h1.continuousAt
      refine (h2.prodMk (g := fun p => ‖G p.1 (rimPoint p.2)‖₊) h1.nnnorm.continuousAt).congr ?_
      have h3 : IsOpen {p : ℝ × Circle × ℝ≥0 | p.2.2 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      filter_upwards [h3.mem_nhds hq] with p hp using (hB p.1 hp).symm
  · by_cases hq : q.2 = 0
    · have hq' : q'.2 = 0 := (hB2 t q').1 (h ▸ (hB2 t q).2 hq)
      obtain ⟨u, y⟩ := q
      obtain ⟨u', y'⟩ := q'
      obtain rfl : y = 0 := hq
      obtain rfl : y' = 0 := hq'
      rw [hB0, hB0] at h
      have h1 : dir (N (t, 0, u)) = dir (N (t, 0, u')) := (Prod.ext_iff.1 h).1
      have h2 : ‖N (t, 0, u')‖ • N (t, 0, u) = ‖N (t, 0, u)‖ • N (t, 0, u') := by
        conv_lhs => rw [← norm_mul_dir (hNu t 0 u)]
        conv_rhs => rw [← norm_mul_dir (hNu t 0 u')]
        rw [h1, Complex.real_smul, Complex.real_smul]
        ring
      rw [hN0, hN0, ← map_smul, ← map_smul] at h2
      have h3 := hi t 0 h2
      have h4 := congrArg norm h3
      rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, norm_norm,
        norm_norm] at h4
      rw [h4] at h3
      rw [Circle.coe_injective (smul_right_injective ℂ (norm_ne_zero_iff.2 (hN0 t u ▸ hNu t 0 u))
        h3)]
    · exact eq_of_rimPoint_eq ((hGb t).1 (by rw [← hBr, ← hBr, h])) hq
  · by_cases hq : q.2 = 0
    · obtain ⟨v, y⟩ := q
      obtain rfl : y = 0 := hq
      obtain ⟨z, hz⟩ : ∃ z, fderiv ℝ (fun z => Φ (t, z)) 0 z = v :=
        LinearMap.injective_iff_surjective.1 (hi t 0) v
      have hz0 : z ≠ 0 := fun h => v.coe_ne_zero (by rw [← hz, h, map_zero])
      have hzn := norm_pos_iff.2 hz0
      refine ⟨(dir z, 0), ?_⟩
      rw [hB0, hN0]
      refine Prod.ext ?_ rfl
      show dir _ = v
      rw [← dir_real_smul hzn (hN0 t (dir z) ▸ hNu t 0 (dir z)), ← map_smul, Complex.real_smul,
        norm_mul_dir hz0, hz]
      simpa using dir_ofReal_mul one_pos v
    · obtain ⟨z, hz⟩ := (hGb t).2 (rimPoint q)
      have hz0 : z ≠ 0 := fun h => hq (hrim.1 (by rw [← hz, h, hG0]))
      refine ⟨(dir z, ‖z‖₊), eq_of_rimPoint_eq ?_ ?_⟩
      · rw [hBr, rimPoint_dir hz0, hz]
      · rw [Ne, hB2]
        exact nnnorm_ne_zero_iff.2 hz0
  · have h1 : R ≤ ‖rimPoint q‖ := by
      rw [norm_rimPoint]
      linarith
    have hq0 : q.2 ≠ 0 := fun h => by
      rw [h, NNReal.coe_zero] at hq
      linarith
    refine eq_of_rimPoint_eq ?_ (by rwa [Ne, hB2])
    rw [hBr]
    show dampedShift R (Φ (t, 0)) (Φ (t, rimPoint q)) = _
    rw [hs t _ h1, dampedShift_of_ge hR (by rwa [norm_rimPoint])]
  · rw [hBr]
    show dampedShift R (Φ (t, 0)) (Φ (t, rimPoint q)) = _
    rw [ht]
    simp [dampedShift]

/-- **Diffeomorphisms with support in a punctured disc.**  On the closed annulus they are isotopic
to the identity, through homeomorphisms with bounded support which may turn the circle. -/
theorem exists_annulus_isotopy {r : ℂ → ℂ} (hr : ContDiff ℝ ∞ r) (hb : Bijective r)
    (hi : ∀ z, Injective (fderiv ℝ r z)) (h0 : r =ᶠ[𝓝 0] id) (hR : 0 < R)
    (hs : ∀ z : ℂ, R ≤ ‖z‖ → r z = z) :
    ∃ B : unitInterval → Circle × ℝ≥0 → Circle × ℝ≥0,
      Continuous (fun p : unitInterval × Circle × ℝ≥0 => B p.1 p.2) ∧ (∀ t, Bijective (B t)) ∧
      (∀ t q, 3 * R ≤ q.2 → B t q = q) ∧ (∀ q, rimPoint (B 0 q) = r (rimPoint q)) ∧
      (∀ u, B 0 (u, 0) = (u, 0)) ∧ ∀ q, B 1 q = q := by
  obtain ⟨Φ, hΦ, hΦb, hΦi, hΦs, hΦ0, hΦ1, -⟩ :=
    StableMappingClass.DiscDiffeo.exists_contraction_disc (P := ℝ) hR (φ := fun p => r p.2)
      (hr.comp contDiff_snd) (fun _ => hb) (fun _ => hi) fun _ => hs
  obtain ⟨B, hB, hBb, hBs, hBf⟩ := exists_blowUp (Φ := fun p : ℝ × ℂ => Φ (p.1, 0, p.2))
    (hΦ.comp (by fun_prop)) (fun t => hΦb t 0) (fun t => hΦi t 0) hR fun t => hΦs t 0
  have hdir : ∀ u : Circle, dir (u : ℂ) = u := fun u => by simpa using dir_ofReal_mul one_pos u
  obtain ⟨h1, h2⟩ := hBf 0 (by rw [hΦ0 0 le_rfl]; exact h0.self_of_nhds)
  obtain ⟨h3, h4⟩ := hBf 1 (hΦ1 1 le_rfl _ _)
  have h5 : ∀ u, B 1 (u, 0) = (u, 0) := fun u => by
    rw [h4, show (fun z => Φ (1, 0, z)) = id from funext (hΦ1 1 le_rfl 0), fderiv_id]
    exact Prod.ext (hdir u) rfl
  have hBc : Continuous fun p : unitInterval × Circle × ℝ≥0 => B p.1 p.2 :=
    hB.comp (f := fun p : unitInterval × Circle × ℝ≥0 => ((p.1 : ℝ), p.2)) (by fun_prop)
  refine ⟨fun t => B t, hBc, fun t => hBb t, fun t => hBs t, fun q => ?_, fun u => ?_,
    fun ⟨u, y⟩ => ?_⟩
  · exact (h1 q).trans (hΦ0 0 le_rfl _ _)
  · refine (h2 u).trans ?_
    rw [show (fun z => Φ (0, 0, z)) = r from funext (hΦ0 0 le_rfl 0), h0.fderiv_eq, fderiv_id]
    exact Prod.ext (hdir u) rfl
  · rcases eq_or_ne y 0 with rfl | hy
    · exact h5 u
    · exact (eq_of_rimPoint_eq ((h3 _).trans (hΦ1 1 le_rfl _ _)).symm hy).symm

end Surface
