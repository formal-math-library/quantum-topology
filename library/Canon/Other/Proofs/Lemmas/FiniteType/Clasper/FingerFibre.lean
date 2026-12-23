import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ArmChart
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.FingerTube
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.ClaspTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# The tube about an oval, read along fingers

The fibre over a point of the left oval is carried into the plane by a Möbius map and a shear
that make the unit circle of the fibre at one the right oval. Along the real line this is an
explicit increasing function, which is nearly linear in a thin fibre.

## Main results

* `Canon.Clasper.exists_fingerTube`: the tube, with its values on the real lines of the fibres;
* `Canon.Clasper.eventually_fingerRadius_estimate`: near linearity in thin fibres.
-/

noncomputable section

open Complex Set Topology Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)
open BorromeanTubes (squeeze norm_squeeze_lt injective_squeeze isLocalDiffeomorph_squeeze)
open SlamDunk (fibreScale)

/-! ### The fibre map -/

/-- The Möbius map that keeps the origin and the real line and carries the unit circle to the
circle of centre `7/2` and radius `13/2`. -/
def fibreMobius (w : ℂ) : ℂ := 60 * w / (13 - 7 * w)

/-- The shear that carries that circle onto the right oval, seen from the core. -/
def fibreShear : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun v := ⟨v.re, √(ovalFactor (3 / 2 + v.re)) * v.im⟩
  invFun v := ⟨v.re, (√(ovalFactor (3 / 2 + v.re)))⁻¹ * v.im⟩
  left_inv v := by simp [(Real.sqrt_pos.2 (ovalFactor_pos (3 / 2 + v.re))).ne']
  right_inv v := by simp [(Real.sqrt_pos.2 (ovalFactor_pos (3 / 2 + v.re))).ne']
  contMDiff_toFun := (equivRealProdCLM.symm.contDiff.comp (reCLM.contDiff.prodMk
    ((contDiff_sqrt_ovalFactor.comp (contDiff_const.add reCLM.contDiff)).mul
      imCLM.contDiff))).contMDiff
  contMDiff_invFun := (equivRealProdCLM.symm.contDiff.comp (reCLM.contDiff.prodMk
    (((contDiff_sqrt_ovalFactor.comp (contDiff_const.add reCLM.contDiff)).inv
      fun _ => (Real.sqrt_pos.2 (ovalFactor_pos _)).ne').mul imCLM.contDiff))).contMDiff

theorem fibreShear_apply (v : ℂ) :
    fibreShear v = ⟨v.re, √(ovalFactor (3 / 2 + v.re)) * v.im⟩ := rfl

/-- The fibre map. -/
def fingerFibre (w : ℂ) : ℂ := fibreShear (fibreMobius w)

theorem fingerFibre_apply (w : ℂ) : fingerFibre w =
    ⟨(fibreMobius w).re, √(ovalFactor (3 / 2 + (fibreMobius w).re)) * (fibreMobius w).im⟩ :=
  rfl

theorem fibreMobius_den_ne {w : ℂ} (hw : ‖w‖ < 13 / 7) : 13 - 7 * w ≠ 0 := fun h => by
  have : ‖(7 : ℂ) * w‖ = ‖(13 : ℂ)‖ := by rw [← sub_eq_zero.1 h]
  simp at this
  linarith

/-- The Möbius map is injective and a local diffeomorphism in the disc of radius `13/7`. -/
theorem isLocalDiffeomorphAt_fingerFibre {w : ℂ} (hw : ‖w‖ < 13 / 7) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fingerFibre w := by
  have hback : ∀ v : ℂ, 13 - 7 * v ≠ 0 → 60 + 7 * fibreMobius v = 780 / (13 - 7 * v) := by
    intro v hv
    unfold fibreMobius
    field_simp
    ring
  have hforth : ∀ v : ℂ, 60 + 7 * v ≠ 0 →
      13 - 7 * (13 * v / (60 + 7 * v)) = 780 / (60 + 7 * v) := by
    intro v hv
    field_simp
    ring
  refine IsLocalDiffeomorphAt.comp _ _
    (⟨{  toFun := fibreMobius
         invFun := fun v => 13 * v / (60 + 7 * v)
         source := {v | 13 - 7 * v ≠ 0}
         target := {v | 60 + 7 * v ≠ 0}
         map_source' := fun v hv => by
           simp [hback v hv, show (13 : ℂ) - 7 * v ≠ 0 from hv]
         map_target' := fun v hv => by
           simp [hforth v hv, show (60 : ℂ) + 7 * v ≠ 0 from hv]
         left_inv' := fun v hv => by
           have hv' : (13 : ℂ) - 7 * v ≠ 0 := hv
           rw [hback v hv', fibreMobius]
           generalize (13 : ℂ) - 7 * v = D at hv' ⊢
           field_simp
           ring
         right_inv' := fun v hv => by
           have hv' : (60 : ℂ) + 7 * v ≠ 0 := hv
           rw [fibreMobius, hforth v hv']
           generalize (60 : ℂ) + 7 * v = D at hv' ⊢
           field_simp
           ring
         open_source := isOpen_ne_fun (by fun_prop) continuous_const
         open_target := isOpen_ne_fun (by fun_prop) continuous_const
         contMDiffOn_toFun := fun v (hv : 13 - 7 * v ≠ 0) => by
           refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
           unfold fibreMobius
           simp only [div_eq_mul_inv]
           fun_prop (disch := exact hv)
         contMDiffOn_invFun := fun v (hv : 60 + 7 * v ≠ 0) => by
           refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
           simp only [div_eq_mul_inv]
           fun_prop (disch := exact hv) }, fibreMobius_den_ne hw, fun _ _ => rfl⟩ :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fibreMobius w)
    (fibreShear.isLocalDiffeomorph _)

/-- The fibre map is injective in the disc of radius `13/7`. -/
theorem fingerFibre_injOn : InjOn fingerFibre {w | ‖w‖ < 13 / 7} := fun v hv w hw e => by
  have h := fibreShear.injective e
  simp only [fibreMobius, div_eq_div_iff (fibreMobius_den_ne hv) (fibreMobius_den_ne hw)] at h
  linear_combination h / 780

/-- The fibre map is real exactly on the real line. -/
theorem fingerFibre_im_eq_zero {w : ℂ} (hw : ‖w‖ < 13 / 7) :
    (fingerFibre w).im = 0 ↔ w.im = 0 := by
  have hd := Complex.normSq_pos.2 (fibreMobius_den_ne hw)
  have e : (fibreMobius w).im = 780 * w.im / normSq (13 - 7 * w) := by
    simp [fibreMobius, div_im]
    field_simp
    ring
  simp [fingerFibre_apply, (Real.sqrt_pos.2 (ovalFactor_pos _)).ne', e, hd.ne']

/-- The fibre map on the real line. -/
def fibreLine (s : ℝ) : ℝ := 60 * s / (13 - 7 * s)

theorem fingerFibre_ofReal (s : ℝ) : fingerFibre (s : ℂ) = (fibreLine s : ℂ) := by
  have : fibreMobius (s : ℂ) = (fibreLine s : ℂ) := by simp [fibreMobius, fibreLine]
  simp [fingerFibre_apply, this, Complex.ext_iff]

theorem hasDerivAt_fibreLine {s : ℝ} (hs : s < 13 / 7) :
    HasDerivAt fibreLine (780 / (13 - 7 * s) ^ 2) s :=
  (((hasDerivAt_id s).const_mul 60).div (((hasDerivAt_id s).const_mul 7).const_sub 13)
    (by simp only [id]; linarith)).congr_deriv (by simp only [id]; ring)

theorem fibreLine_lt {s t : ℝ} (ht : t < 13 / 7) (h : s < t) : fibreLine s < fibreLine t := by
  rw [fibreLine, fibreLine, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The disc of radius one goes into the disc of the right oval, and its circle onto that oval,
placed from the core. -/
theorem fingerMap_fingerFibre :
    (∀ w : ℂ, ‖w‖ ≤ 1 → fingerMap (1, fingerFibre w) ∈ ovalDisc true) ∧
      range (fun u : Circle => fingerMap (1, fingerFibre (u : ℂ))) = oval true := by
  have hcoord : ∀ v : ℂ, endCoord true true (fingerMap (1, fibreShear v)) =
      !₂[17 / 2 - v.re, √(ovalFactor (3 / 2 + v.re)) * v.im, 0] := fun v => by
    rw [fingerMap_one]
    ext i
    fin_cases i <;> simp [endCoord, fibreShear_apply]
    ring
  have hsym : ∀ x : ℝ, ovalFactor (17 / 2 - x) = ovalFactor (3 / 2 + x) := fun x => by
    rw [← ovalFactor_symm]; ring_nf
  have hnorm : ∀ w : ℂ, ‖w‖ < 13 / 7 → ((fibreMobius w).re - 7 / 2) ^ 2 + (fibreMobius w).im ^ 2 =
      169 / 4 - (169 / 4) * (120 * (1 - ‖w‖ ^ 2)) / normSq (13 - 7 * w) := fun w hw => by
    have hd := fibreMobius_den_ne hw
    have e : fibreMobius w - (7 / 2 : ℝ) = (13 / 2 : ℝ) * (13 * w - 7) / (13 - 7 * w) := by
      rw [fibreMobius, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
      push_cast
      ring
    have hn : normSq (13 * w - 7) = normSq (13 - 7 * w) - 120 * (1 - ‖w‖ ^ 2) := by
      simp [← Complex.normSq_eq_norm_sq, normSq_apply]
      ring
    have hpos := (Complex.normSq_pos.2 hd).ne'
    calc _ = normSq (fibreMobius w - (7 / 2 : ℝ)) := by simp [normSq_apply]; ring
      _ = 169 / 4 * normSq (13 * w - 7) / normSq (13 - 7 * w) := by
          rw [e, normSq_div, normSq_mul, normSq_ofReal]; norm_num
      _ = _ := by rw [hn]; field_simp
  have hin : ∀ w : ℂ, ‖w‖ ≤ 1 → ((fibreMobius w).re - 7 / 2) ^ 2 + (fibreMobius w).im ^ 2 ≤
      169 / 4 := fun w hw => by
    rw [hnorm w (by linarith)]
    have := normSq_nonneg (13 - 7 * w)
    have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have : 0 ≤ (169 / 4 : ℝ) * (120 * (1 - ‖w‖ ^ 2)) / normSq (13 - 7 * w) := by positivity
    linarith
  refine ⟨fun w hw => ?_, Subset.antisymm ?_ fun x hx => ?_⟩
  · have h := hin w hw
    obtain ⟨ha, hb⟩ := abs_le_of_sq_le_sq' (show ((fibreMobius w).re - 7 / 2) ^ 2 ≤ (13 / 2) ^ 2 by
      nlinarith [sq_nonneg (fibreMobius w).im]) (by norm_num)
    refine ⟨?_, ?_, ?_⟩ <;> rw [fingerFibre, hcoord] <;> simp
    · constructor <;> linarith
    · rw [← abs_one (α := ℝ), ← abs_mul, ← sq_le_sq, mul_pow,
          Real.sq_sqrt (ovalFactor_pos _).le, one_pow]
      set x := (fibreMobius w).re
      refine le_trans (mul_le_mul_of_nonneg_left (show (fibreMobius w).im ^ 2 ≤
        169 / 4 - (x - 7 / 2) ^ 2 by linarith) (ovalFactor_pos _).le) ?_
      rcases le_total (3 / 2 + x) 6 with h6 | h6
      · calc _ = ovalFactor (3 / 2 + x) * (169 / 4 - (3 / 2 + x - 5) ^ 2) := by ring
          _ = _ := ovalFactor_mul h6
          _ ≤ 1 := profile_le_one _
      · calc _ = ovalFactor (17 / 2 - x) * (169 / 4 - (17 / 2 - x - 5) ^ 2) := by
              rw [hsym]; ring
          _ = _ := ovalFactor_mul (by linarith)
          _ ≤ 1 := profile_le_one _
  · rintro _ ⟨u, rfl⟩
    have h := hnorm (u : ℂ) (by rw [Circle.norm_coe]; norm_num)
    simp [Circle.norm_coe] at h
    show widen.symm (endCoord true true _) ∈ roundOval
    simp only [fingerFibre, hcoord]
    show (!₂[_, _, _] : V) ∈ roundOval
    simp [roundOval, hsym,
      (Real.sqrt_pos.2 (ovalFactor_pos (3 / 2 + (fibreMobius (u : ℂ)).re))).ne']
    linarith
  · have hx' : (!₂[_, _, _] : V) ∈ roundOval := hx
    simp [roundOval] at hx'
    obtain ⟨h2, h⟩ := hx'
    simp [endCoord] at h2 h
    set v : ℂ := ⟨x 0 - 3 / 2, (√(ovalFactor (10 - x 0)))⁻¹ * x 2⟩ with hv
    have hcirc : (v.re - 7 / 2) ^ 2 + v.im ^ 2 = 169 / 4 := by
      rw [hv]; simp only; linarith
    have hden : 60 + 7 * v ≠ 0 := fun e => by
      have e0 := congrArg Complex.re e
      have e1 := congrArg Complex.im e
      simp at e0 e1
      rw [e1] at hcirc
      nlinarith
    set w : ℂ := 13 * v / (60 + 7 * v) with hw
    have hw1 : ‖w‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, hw, normSq_div, div_eq_one_iff_eq
        (normSq_pos.2 hden).ne']
      simp [normSq_apply]
      linear_combination (120 : ℝ) * hcirc
    refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, ?_⟩
    have hmw : fibreMobius w = v := by
      have e : (13 : ℂ) - 7 * w = 780 / (60 + 7 * v) := by
        rw [hw, eq_div_iff hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]
        ring
      rw [fibreMobius, e, hw]
      generalize (60 : ℂ) + 7 * v = D at hden ⊢
      field_simp
      ring
    show fingerMap (1, fingerFibre w) = x
    rw [fingerFibre, hmw, fingerMap_one]
    have hs := (Real.sqrt_pos.2 (ovalFactor_pos (10 - x 0))).ne'
    ext i
    fin_cases i <;> simp [fibreShear_apply, hv]
    · exact h2.symm
    · rw [ovalFactor_symm] at *
      field_simp

/-! ### The radius along the real line of a fibre -/

/-- The first coordinate in the fibre of thickness `κ` of the point at distance `r`. -/
def fingerRadius (δ a κ r : ℝ) : ℝ :=
  fibreLine (κ * (δ * (κ * a * r) / √(1 + (κ * a * r) ^ 2)))

theorem abs_div_sqrt_le (x : ℝ) : |x / √(1 + x ^ 2)| ≤ |x| ∧ |x / √(1 + x ^ 2)| < 1 := by
  have h1 : (1 : ℝ) ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < √(1 + x ^ 2) by linarith)]
  refine ⟨div_le_self (abs_nonneg x) h1, (div_lt_one (by linarith)).2 ?_⟩
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem hasDerivAt_div_sqrt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / √(1 + y ^ 2)) ((√(1 + x ^ 2))⁻¹ / (1 + x ^ 2)) x := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h2 := Real.sq_sqrt h.le
  have hs := Real.sqrt_pos.2 h
  refine ((hasDerivAt_id' x).div (((hasDerivAt_pow 2 x).const_add 1).sqrt h.ne') hs.ne')
    |>.congr_deriv ?_
  rw [h2]
  field_simp
  rw [h2]
  ring

theorem strictMono_div_sqrt : StrictMono fun x : ℝ => x / √(1 + x ^ 2) :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_div_sqrt x).deriv]; positivity

variable {δ a κ : ℝ}

/-- In a fibre of thickness at most one the radius is defined and increasing. -/
theorem strictMono_fingerRadius (hδ : 0 < δ) (hδ' : δ < 13 / 7) (ha : 0 < a) (hκ : 0 < κ)
    (hκ' : κ ≤ 1) : StrictMono (fingerRadius δ a κ) ∧ fingerRadius δ a κ 0 = 0 := by
  refine ⟨fun r s h => fibreLine_lt ?_ ?_, by simp [fingerRadius, fibreLine]⟩
  · have := (abs_div_sqrt_le (κ * a * s)).2
    rw [mul_div_assoc]
    calc κ * (δ * (κ * a * s / √(1 + (κ * a * s) ^ 2))) ≤ 1 * (δ * 1) :=
          le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_lt.1 this).2.le hδ.le) hκ.le) (mul_le_mul_of_nonneg_right hκ' (by linarith))
      _ < 13 / 7 := by linarith
  · simp only [mul_div_assoc δ]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (strictMono_div_sqrt (mul_lt_mul_of_pos_left h (by positivity))) hδ) hκ

/-- In thin fibres the radius is nearly linear, uniformly on bounded intervals. -/
theorem eventually_fingerRadius_estimate (hδ : 0 < δ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc (-L) L, ∃ d,
      HasDerivAt (fingerRadius δ a η) d r ∧ |d - η ^ 2 * (60 / 13 * δ * a)| ≤ η ^ 2 * ε ∧
        |fingerRadius δ a η r - η ^ 2 * (60 / 13 * δ * a) * r| ≤ η ^ 2 * ε * |r| := by
  set Λ : ℝ × ℝ → ℝ := fun p => 780 / (13 - 7 * p.1) ^ 2 *
    (δ * ((√(1 + p.2 ^ 2))⁻¹ / (1 + p.2 ^ 2))) * a
    with hΛ
  have hΛc : ContinuousAt Λ 0 := by
    rw [hΛ]
    fun_prop (disch := simp)
  have hΛ0 : Λ 0 = 60 / 13 * δ * a := by simp [hΛ]; norm_num
  obtain ⟨d, hd, hΛd⟩ := Metric.continuousAt_iff.1 hΛc ε hε
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η * δ < min d 1 ∧ η * a * (|L| + 1) < d := by
    refine eventually_mem_nhdsWithin.and ((?_ : ∀ᶠ η in 𝓝 (0 : ℝ), _).filter_mono inf_le_left)
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul δ)).eventually
      (gt_mem_nhds (lt_min hd one_pos))).and ?_
    exact (((continuous_id.mul continuous_const).mul continuous_const).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds hd)
  filter_upwards [hsmall] with η ⟨hη, hη1, hη2⟩
  have key : ∀ r ∈ Icc (-L) L, HasDerivAt (fingerRadius δ a η)
      (η ^ 2 * Λ (η * (δ * (η * a * r) / √(1 + (η * a * r) ^ 2)), η * a * r)) r ∧
      |η ^ 2 * Λ (η * (δ * (η * a * r) / √(1 + (η * a * r) ^ 2)), η * a * r) -
        η ^ 2 * (60 / 13 * δ * a)| ≤ η ^ 2 * ε := fun r hr => by
    set x := η * a * r with hx
    set s := η * (δ * x / √(1 + x ^ 2)) with hs
    have hs' : |s| < min d 1 := by
      rw [hs, abs_mul, abs_of_pos hη, mul_div_assoc, abs_mul, abs_of_pos hδ]
      calc η * (δ * |x / √(1 + x ^ 2)|) ≤ η * (δ * 1) := by gcongr; exact (abs_div_sqrt_le x).2.le
        _ < _ := by rwa [mul_one]
    have hlin : HasDerivAt (fun y : ℝ => η * a * y) (η * a) r := by
      simpa using (hasDerivAt_id r).const_mul (η * a)
    have hf : HasDerivAt (fun y : ℝ => δ * y / √(1 + y ^ 2))
        (δ * ((√(1 + x ^ 2))⁻¹ / (1 + x ^ 2))) x := by
      simpa only [mul_div_assoc] using (hasDerivAt_div_sqrt x).const_mul δ
    refine ⟨((hasDerivAt_fibreLine (s := s) ?_).comp r ((hf.comp r hlin).const_mul η))
      |>.congr_deriv ?_, ?_⟩
    · linarith [(abs_lt.1 hs').2, min_le_right d 1]
    · simp only [hΛ]; ring
    · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hΛ0, ← Real.dist_eq]
      refine (hΛd ?_).le
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right, Real.norm_eq_abs]
      refine ⟨hs'.trans_le (min_le_left _ _), lt_of_le_of_lt ?_ hη2⟩
      rw [hx, abs_mul, abs_of_pos (mul_pos hη ha)]
      gcongr
      linarith [abs_le.2 (show -L ≤ r ∧ r ≤ L from hr), le_abs_self L]
  intro r hr
  refine ⟨_, (key r hr).1, (key r hr).2, ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
  have hsub : uIcc 0 r ⊆ Icc (-L) L := uIcc_subset_Icc h0 hr
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := η ^ 2 * ε)
    (f := fun y => fingerRadius δ a η y - η ^ 2 * (60 / 13 * δ * a) * y) (s := uIcc 0 r)
    (fun y hy => ((key y (hsub hy)).1.sub
      ((hasDerivAt_id y).const_mul _)).hasDerivWithinAt)
    (fun y hy => by simpa using (key y (hsub hy)).2) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  simpa [fingerRadius, fibreLine] using this

/-! ### The tube -/

/-- The thickness: one at the right end and thin away from it. -/
def fingerThin (ρ η : ℝ) (z : ℂ) : ℝ :=
  η + (1 - η) * Real.smoothTransition ((z.re - ρ) / (1 - ρ))

theorem fingerThin_props {ρ η : ℝ} (hρ : ρ < 1) (hη : 0 < η) (hη' : η ≤ 1) (z : ℂ) :
    0 < fingerThin ρ η z ∧ fingerThin ρ η z ≤ 1 ∧ (z.re ≤ ρ → fingerThin ρ η z = η) := by
  have h0 := Real.smoothTransition.nonneg ((z.re - ρ) / (1 - ρ))
  have h1 := Real.smoothTransition.le_one ((z.re - ρ) / (1 - ρ))
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold fingerThin; nlinarith
  · unfold fingerThin; nlinarith
  · rw [fingerThin, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring

/-- The tubes about the left oval around the disc of the right one, thin away from the right
end; on the real line of a fibre they are given by `fingerRadius`. -/
theorem exists_fingerTube {O : Set V} (hO : IsOpen O) (hB : ClaspModel.leftOval ⊆ O)
    (hA : ovalDisc true ⊆ O) :
    ∃ δ a ρ η₀ : ℝ, 1 < δ ∧ δ < 13 / 7 ∧ 0 < a ∧ ρ ∈ Ico (19 / 20 : ℝ) 1 ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η ∈ Ioo 0 η₀, ∃ Φ : Circle × ℂ → V,
        IsOrientedTube (standardOrientation 3) (oval false) Φ ∧ range Φ ⊆ O ∧
          (∀ z (w : ℂ), Φ (z, w) 2 = 0 ↔ w.im = 0) ∧ (∀ w : ℂ, Φ (1, w) 1 = 0) ∧
          range (fun u : Circle => Φ (1, (u : ℂ))) = oval true ∧
          ∀ (z : Circle) (r : ℝ),
            Φ (z, (r : ℂ)) = fingerMap (z, (fingerRadius δ a (fingerThin ρ η z) r : ℂ)) := by
  -- where the map is a chart into `O`
  obtain ⟨hdisc, hcircle⟩ := fingerMap_fingerFibre
  set U := fingerMap ⁻¹' O ∩ {p | -4 < p.2.re}
  have hU : IsOpen U := (hO.preimage continuous_fingerMap).inter
    (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
  set Q : Circle × ℂ → Circle × ℂ := fun p => (p.1, fingerFibre p.2)
  set D : Set (Circle × ℂ) := {p | ‖p.2‖ < 13 / 7}
  have hD : IsOpen D := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hQc : ContinuousOn Q D := continuousOn_fst.prodMk fun p hp =>
    (((isLocalDiffeomorphAt_fingerFibre hp).contMDiffAt.continuousAt).comp
      continuous_snd.continuousAt).continuousWithinAt
  have hfib0 : fingerFibre 0 = 0 := by
    simp [fingerFibre_apply, fibreMobius, Complex.ext_iff]
  set C : Set (Circle × ℂ) := univ ×ˢ {0} ∪ {1} ×ˢ (fingerFibre '' Metric.closedBall 0 1)
  have hC : IsCompact C := (isCompact_univ.prod isCompact_singleton).union (isCompact_singleton.prod
    ((isCompact_closedBall _ _).image_of_continuousOn fun w hw =>
      (isLocalDiffeomorphAt_fingerFibre (by
        rw [mem_closedBall_zero_iff] at hw; linarith)).contMDiffAt.continuousAt.continuousWithinAt))
  have hCU : C ⊆ U := by
    rintro ⟨z, v⟩ (⟨-, (rfl : v = 0)⟩ | ⟨(rfl : z = 1), w, hw, rfl⟩)
    · exact ⟨hB (range_fingerMap_zero.subset ⟨z, rfl⟩), by simp⟩
    · rw [mem_closedBall_zero_iff] at hw
      refine ⟨hA (hdisc w hw), ?_⟩
      have h := (hdisc w hw).2.1
      simp [endCoord, fingerMap_one] at h
      show -4 < (fingerFibre w).re
      linarith
  have hCloc : ∀ p ∈ C, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fingerMap p := by
    rintro ⟨z, v⟩ (⟨-, (rfl : v = 0)⟩ | ⟨(rfl : z = 1), -⟩)
    · exact isLocalDiffeomorphAt_fingerMap (.inl rfl)
    · exact isLocalDiffeomorphAt_fingerMap (.inr rfl)
  obtain ⟨W₀, hW₀, hCW₀, hinj⟩ := Set.InjOn.exists_isOpen_superset
    (fingerMap_injOn.mono fun p hp => by
      rcases hp with ⟨-, h⟩ | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, (hCU (Or.inr ⟨h, h'⟩)).2.le⟩)
    hC (fun p _ => continuous_fingerMap.continuousAt) fun p hp => by
      obtain ⟨e, hpe, he⟩ := hCloc p hp
      exact ⟨e.source, e.open_source.mem_nhds hpe,
        e.toPartialEquiv.injOn.congr fun x hx => (he hx).symm⟩
  set G := {p | IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fingerMap p}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun p ⟨e, hpe, he⟩ =>
    mem_of_superset (e.open_source.mem_nhds hpe) fun x hx => ⟨e, hx, he⟩
  set W := D ∩ Q ⁻¹' (W₀ ∩ U ∩ G)
  have hW : IsOpen W := hQc.isOpen_inter_preimage hD ((hW₀.inter hU).inter hG)
  have hW0 : ∀ z : Circle, (z, (0 : ℂ)) ∈ W := fun z => by
    have : Q (z, 0) ∈ C := Or.inl ⟨mem_univ _, hfib0⟩
    exact ⟨by simp [D], ⟨hCW₀ this, hCU this⟩, hCloc _ this⟩
  have hW1 : ∀ w : ℂ, ‖w‖ ≤ 1 → ((1 : Circle), w) ∈ W := fun w hw => by
    have : Q (1, w) ∈ C := Or.inr ⟨rfl, w, mem_closedBall_zero_iff.2 hw, rfl⟩
    exact ⟨show ‖w‖ < 13 / 7 by linarith, ⟨hCW₀ this, hCU this⟩, hCloc _ this⟩
  -- the two thicknesses
  obtain ⟨u, v, hu, hv, hu1, hvs, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : Circle))) (isCompact_closedBall (0 : ℂ) 1) hW
    fun p hp => by
      rw [← Prod.mk.eta (p := p), show p.1 = 1 from hp.1]
      exact hW1 _ (mem_closedBall_zero_iff.1 hp.2)
  obtain ⟨d, hd, hdv⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hv hvs
  rw [cthickening_closedBall hd.le zero_le_one] at hdv
  obtain ⟨u', v', -, hv', hu', hv'0, huv'⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ))) hW
    fun p hp => by rw [← Prod.mk.eta (p := p), show p.2 = 0 from hp.2]; exact hW0 _
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv' 0 (hv'0 rfl)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu 1 (hu1 rfl)
  set δ : ℝ := min (1 + d) (3 / 2)
  have hδ1 : 1 < δ := lt_min (by linarith) (by norm_num)
  have hδ0 : 0 < δ := one_pos.trans hδ1
  have hδd : δ ≤ d + 1 := (min_le_left _ _).trans_eq (add_comm _ _)
  set ρ : ℝ := max (19 / 20) (1 - r ^ 2 / 2)
  have hρ : ρ < 1 := max_lt (by norm_num) (by nlinarith)
  have hclose : ∀ z : Circle, ρ < (z : ℂ).re → z ∈ u := fun z hz => hru <| by
    show dist (z : ℂ) ((1 : Circle) : ℂ) < r
    rw [Circle.coe_one, dist_eq_norm, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero,
      ← Complex.normSq_eq_norm_sq, normSq_apply]
    have h1 := Circle.normSq_coe z
    rw [normSq_apply] at h1
    simp
    nlinarith [le_max_right (19 / 20 : ℝ) (1 - r ^ 2 / 2)]
  set a : ℝ := 1 / √(δ ^ 2 - 1)
  have hgap : 0 < δ ^ 2 - 1 := by nlinarith
  have ha : 0 < a := div_pos one_pos (Real.sqrt_pos.2 hgap)
  refine ⟨δ, a, ρ, min 1 (ε / δ), hδ1, (min_le_right _ _).trans_lt (by norm_num), ha,
    ⟨le_max_left _ _, hρ⟩, lt_min one_pos (div_pos hε hδ0), min_le_left _ _, fun η hη => ?_⟩
  have hη1 : η ≤ 1 := hη.2.le.trans (min_le_left _ _)
  have hκ := fun z : ℂ => fingerThin_props hρ hη.1 hη1 z
  let κ : Circle → ℝ := fun z => fingerThin ρ η z
  have hκs : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ κ :=
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((reCLM.contDiff.sub contDiff_const).div_const _)))).contMDiff.comp
        (contMDiff_coe_sphere (n := 1))
  let S : Circle × ℂ → Circle × ℂ := fun p => (p.1, κ p.1 • squeeze δ ((κ p.1 * a) • p.2))
  have hS : ∀ p, S p ∈ W := fun ⟨z, w⟩ => by
    set x := squeeze δ ((κ z * a) • w)
    have hx : ‖x‖ < δ := norm_squeeze_lt hδ0 _
    have hn : ‖κ z • x‖ = κ z * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (hκ z).1.le]
    by_cases hz : z ∈ u
    · refine huv ⟨hz, hdv (mem_closedBall_zero_iff.2 ?_)⟩
      rw [hn]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hκ z).2.1).trans hx.le).trans hδd
    · refine huv' ⟨hu' (mem_univ _), hεv (mem_ball_zero_iff.2 ?_)⟩
      rw [hn, show κ z = η from (hκ z).2.2 (not_lt.1 fun h => hz (hclose z h))]
      calc η * ‖x‖ ≤ η * δ := mul_le_mul_of_nonneg_left hx.le hη.1.le
        _ < ε := (lt_div_iff₀ hδ0).1 (hη.2.trans_le (min_le_right _ _))
  have hne : ∀ z, κ z * a ≠ 0 := fun z => mul_ne_zero (hκ _).1.ne' ha.ne'
  have hSld : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ S := fun p =>
    ((fibreScale (fun z => κ z * a) (hκs.mul contMDiff_const) hne).isLocalDiffeomorph p).comp _ _
      (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
        (isLocalDiffeomorph_squeeze hδ0.ne' _)) |>.comp _ _
      ((fibreScale κ hκs fun z => (hκ z).1.ne').isLocalDiffeomorph _)
  have hSinj : Injective S := fun p q e => by
    have e1 : p.1 = q.1 := (congrArg Prod.fst e :)
    have e2 : κ p.1 • squeeze δ ((κ p.1 * a) • p.2) = κ q.1 • squeeze δ ((κ q.1 * a) • q.2) :=
      (congrArg Prod.snd e :)
    rw [e1] at e2
    exact Prod.ext e1 (smul_right_injective ℂ (hne q.1) (injective_squeeze hδ0.ne'
      (smul_right_injective ℂ (hκ q.1).1.ne' e2)))
  let Φ : Circle × ℂ → V := fingerMap ∘ Q ∘ S
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ := fun p =>
    ((hSld p).comp _ _ (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _).prodMap
      (isLocalDiffeomorphAt_fingerFibre (hS p).1))).comp _ _ (hS p).2.2
  have he : IsOpenEmbedding Φ := IsLocalHomeomorph.isOpenEmbedding_of_injective
    hl.isLocalHomeomorph fun p q e => by
      have e' := hinj (hS p).2.1.1 (hS q).2.1.1 e
      exact hSinj (Prod.ext (congrArg Prod.fst e' :)
        (fingerFibre_injOn (hS p).1 (hS q).1 (congrArg Prod.snd e' :)))
  have hK : range (fun z : Circle => Φ (z, 0)) = oval false := by
    rw [oval_eq.1, ← range_fingerMap_zero]
    congr 1
    funext z
    simp [Φ, Q, S, BorromeanTubes.squeeze_zero, hfib0]
  have him : ∀ z (w : ℂ), Φ (z, w) 2 = 0 ↔ w.im = 0 := fun z w => by
    show (fingerFibre (S (z, w)).2).im = 0 ↔ _
    rw [fingerFibre_im_eq_zero (hS (z, w)).1]
    simp [S, squeeze, OpenPartialHomeomorph.univUnitBall_apply, (hκ _).1.ne', hδ0.ne', ha.ne', κ]
    exact fun h => absurd h (Real.sqrt_pos.2 (by positivity)).ne'
  have hκ1 : κ 1 = 1 := by
    show fingerThin ρ η ((1 : Circle) : ℂ) = 1
    simp [fingerThin, div_self (sub_ne_zero.2 hρ.ne')]
  have hcirc : range (fun u : Circle => Φ (1, (u : ℂ))) = oval true := by
    rw [← hcircle]
    congr 1
    funext u
    show fingerMap (1, fingerFibre (S (1, (u : ℂ))).2) = _
    have hsq : √(1 + a ^ 2) = δ * a := by
      rw [show 1 + a ^ 2 = (δ * a) ^ 2 by
        simp only [a, mul_div, mul_one, div_pow, one_pow, Real.sq_sqrt hgap.le]
        field_simp
        ring, Real.sqrt_sq (by positivity)]
    congr 3
    show κ 1 • squeeze δ ((κ 1 * a) • (u : ℂ)) = u
    rw [hκ1, one_smul, one_mul, squeeze, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
      Circle.norm_coe, mul_one, Real.norm_of_nonneg ha.le, hsq, smul_smul, smul_smul]
    rw [show δ * (δ * a)⁻¹ * a = 1 by field_simp, one_smul]
  have hreal : ∀ (z : Circle) (r : ℝ),
      Φ (z, (r : ℂ)) = fingerMap (z, (fingerRadius δ a (fingerThin ρ η z) r : ℂ)) := fun z r => by
    rw [fingerRadius, ← fingerFibre_ofReal]
    show fingerMap (z, fingerFibre _) = _
    congr 3
    simp [S, κ, squeeze, OpenPartialHomeomorph.univUnitBall_apply, sq_abs, mul_pow]
    left
    ring
  have hone : ∀ w : ℂ, Φ (1, w) 1 = 0 := fun w => by
    show fingerMap (1, fingerFibre _) 1 = 0
    simp [fingerMap_one]
  have hrange : range Φ ⊆ O := range_subset_iff.2 fun p => (hS p).2.1.2.1
  rcases isOrientedTube_or_discConj (o := standardOrientation 3) he hl hK with h | h
  · exact ⟨Φ, h, hrange, him, hone, hcirc, hreal⟩
  · have hconj : ∀ (z : Circle) (w : ℂ), discConj (z, w) = (z, conj w) := fun _ _ => rfl
    refine ⟨Φ ∘ discConj, h, (range_comp_subset_range _ _).trans hrange, fun z w => ?_,
      fun w => ?_, ?_, fun z r => ?_⟩
    · rw [comp_apply, hconj, him, conj_im, neg_eq_zero]
    · rw [comp_apply, hconj]; exact hone _
    · rw [← hcirc, show (fun u : Circle => (Φ ∘ discConj) (1, (u : ℂ))) =
        (fun u : Circle => Φ (1, (u : ℂ))) ∘ Inv.inv from funext fun u => by
          simp only [comp_apply, hconj, Circle.coe_inv_eq_conj]]
      exact inv_surjective.range_comp _
    · rw [comp_apply, hconj, Complex.conj_ofReal]; exact hreal z r

end Canon.Clasper
