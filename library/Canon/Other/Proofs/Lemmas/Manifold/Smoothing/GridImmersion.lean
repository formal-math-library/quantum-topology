import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphGerm
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridPieces
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Immersion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A periodic immersion of the plane without the holes of odd index

The projection of the tube is an immersion of the plane near the integer lines, periodic under
`ℤ²`. The diffeomorphism of the line `a ↦ a - π⁻¹ arctan u` that carries the tangent of `π a` to
`l` times it squeezes the complements of small intervals about the half integers to the integers,
and an affine change carries `(ℤ + 1/2)²` to the centres of odd index. Composed with a
diffeomorphism that straightens the germ at the origin this gives a periodic immersion of the plane
without the holes that is the identity near the centre of index zero.

## Main results

* `Canon.Smoothing.exists_periodic_localDiffeomorph_plane`
* `Canon.Smoothing.exists_gridImmersion`
-/

noncomputable section

open Set Filter Topology Function Real Metric
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A periodic local diffeomorphism of the plane along a neighbourhood of the coordinate lines: an
immersion of the torus without a square. -/
theorem exists_periodic_localDiffeomorph_plane :
    ∃ ε, 0 < ε ∧ ∃ F : E2 → E2, (∀ x k, F (x + latticeVec k) = F x) ∧
      ∀ x ∈ planesNhd 2 ε, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F x := by
  obtain ⟨ε, hε, hJ⟩ := exists_planeJacobian_pos
  let T : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (2 * π) • (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x i => tube (T x) i.castSucc
  have hT : ∀ x, T x = (2 * π * x 0, 2 * π * x 1) := fun x => rfl
  have hG : ContDiff ℝ ∞ G :=
    contDiff_pi.2 fun i => (contDiff_pi.1 (contDiff_tube.comp T.contDiff) i.castSucc)
  refine ⟨ε, hε, exists_periodic_localDiffeomorph (G := G) (fun x k => ?_) hG.contDiffOn
    fun x hx => ?_⟩
  · funext i
    have h := (tube_add_period (T x) (k 0) (k 1)).1
    simp only [G]
    rw [← h]
    congr 1
    simp [hT, mul_add]
    constructor <;> ring
  · let cs := along (cos (T x).1) (sin (T x).1) (cos (T x).2) (sin (T x).2)
    let cd := around (cos (T x).1) (sin (T x).1) (cos (T x).2) (sin (T x).2)
    have h : HasFDerivAt G (ContinuousLinearMap.pi fun i : Fin 2 =>
        (ContinuousLinearMap.proj i.castSucc).comp
          ((((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight cs) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight cd).comp T)) x :=
      hasFDerivAt_pi.2 fun i => (ContinuousLinearMap.proj i.castSucc :
        (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x ((hasFDerivAt_tube (T x)).comp x T.hasFDerivAt)
    rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
    have hp := hJ _ _ _ _ (cos_sq_add_sin_sq (T x).1) (cos_sq_add_sin_sq (T x).2)
      (by simpa [hT, Fin.prod_univ_two] using hx)
    have hπ : 0 < (2 * π) * (2 * π) := by positivity
    have := mul_pos hπ hp
    simp [LinearMap.toMatrix'_apply, cs, cd, planeJacobian, hT, T] at this ⊢
    linarith [mul_lt_mul_of_pos_left this hπ]

/-- The diffeomorphism of the line that multiplies the tangent of `π a` by `l`. -/
private def lineSqueeze (l a : ℝ) : ℝ :=
  a - arctan ((1 - l) * (sin (π * a) * cos (π * a)) /
    (cos (π * a) ^ 2 + l * sin (π * a) ^ 2)) / π

private theorem lineSqueeze_denom_pos {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (a : ℝ) :
    0 < cos (π * a) ^ 2 + l * sin (π * a) ^ 2 := by
  have := sin_sq_add_cos_sq (π * a)
  nlinarith [sq_nonneg (cos (π * a)), sq_nonneg (sin (π * a))]

private theorem lineSqueeze_add_int (l a : ℝ) (n : ℤ) :
    lineSqueeze l (a + n) = lineSqueeze l a + n := by
  have hs : sin (π * (a + n)) = (-1) ^ n * sin (π * a) := by
    rw [mul_add, mul_comm π (n : ℝ), sin_add_int_mul_pi]
  have hc : cos (π * (a + n)) = (-1) ^ n * cos (π * a) := by
    rw [mul_add, mul_comm π (n : ℝ), cos_add_int_mul_pi]
  have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_zpow]; simp
  simp only [lineSqueeze, hs, hc, mul_pow, sq ((-1 : ℝ) ^ n), h1, one_mul,
    show ∀ u v : ℝ, (-1) ^ n * u * ((-1) ^ n * v) = u * v * ((-1) ^ n * (-1) ^ n) from
      fun u v => by ring, mul_one]
  ring

private theorem hasDerivAt_lineSqueeze {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (a : ℝ) :
    HasDerivAt (lineSqueeze l) (l / (cos (π * a) ^ 2 + l ^ 2 * sin (π * a) ^ 2)) a := by
  have hd := lineSqueeze_denom_pos hl hl1 a
  have hs : HasDerivAt (fun y => sin (π * y)) (cos (π * a) * π) a :=
    (hasDerivAt_sin _).comp a (by simpa using (hasDerivAt_id a).const_mul π)
  have hc : HasDerivAt (fun y => cos (π * y)) (-sin (π * a) * π) a :=
    (hasDerivAt_cos _).comp a (by simpa using (hasDerivAt_id a).const_mul π)
  have h := (hasDerivAt_id a).sub
    ((((hs.mul hc).const_mul (1 - l)).div ((hc.pow 2).add ((hs.pow 2).const_mul l))
      hd.ne').arctan.div_const π)
  refine h.congr_deriv ?_
  have h1 := sin_sq_add_cos_sq (π * a)
  set S := sin (π * a)
  set C := cos (π * a)
  have hπ := pi_pos.ne'
  have he : (C ^ 2 + l * S ^ 2) ^ 2 + ((1 - l) * (S * C)) ^ 2 = C ^ 2 + l ^ 2 * S ^ 2 := by
    linear_combination (C ^ 2 + l ^ 2 * S ^ 2) * h1
  have hq : 0 < C ^ 2 + l ^ 2 * S ^ 2 := by nlinarith
  have key : ∀ D q X : ℝ, D ≠ 0 → q ≠ 0 → X = q - l →
      1 - (q / D ^ 2)⁻¹ * (π * X / D ^ 2) / π = l / q := by
    intro D q X hD hq hX
    subst hX
    field_simp
    ring
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
  have hN : (1 - l) * (C * π * C + S * (-S * π)) * (C ^ 2 + l * S ^ 2) -
      (1 - l) * (S * C) * (2 * C * (-S * π) + l * (2 * S * (C * π))) =
      π * ((1 - l) * (C ^ 2 - l * S ^ 2)) := by
    linear_combination π * (1 - l) * (C ^ 2 - l * S ^ 2) * h1
  norm_num [Nat.cast_ofNat] at hN ⊢
  rw [hN, div_pow, one_add_div (pow_ne_zero _ hd.ne'), he]
  refine key _ _ ((1 - l) * (C ^ 2 - l * S ^ 2)) hd.ne' hq.ne' ?_
  linear_combination (-l) * h1

private theorem contDiff_lineSqueeze {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ContDiff ℝ ∞ (lineSqueeze l) :=
  contDiff_id.sub ((contDiff_arctan.comp (ContDiff.div (by fun_prop) (by fun_prop)
    fun a => (lineSqueeze_denom_pos hl hl1 a).ne')).div_const π)

private theorem lineSqueeze_bijective {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    Bijective (lineSqueeze l) := by
  have hmono : StrictMono (lineSqueeze l) := strictMono_of_hasDerivAt_pos
    (hasDerivAt_lineSqueeze hl hl1) fun a =>
      div_pos hl (lineSqueeze_denom_pos (pow_pos hl 2) (pow_le_one₀ hl.le hl1) a)
  have hb : ∀ a, |lineSqueeze l a - a| ≤ 1 := fun a => by
    have := abs_le.1 (le_of_lt (abs_lt.2 ⟨neg_pi_div_two_lt_arctan
      ((1 - l) * (sin (π * a) * cos (π * a)) / (cos (π * a) ^ 2 + l * sin (π * a) ^ 2)),
      arctan_lt_pi_div_two _⟩))
    rw [lineSqueeze, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos pi_pos,
      div_le_one pi_pos]
    exact abs_le.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine ⟨hmono.injective, fun b => ?_⟩
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc (show b - 1 ≤ b + 1 by linarith)
    (contDiff_lineSqueeze hl hl1).continuous.continuousOn
    (show b ∈ Icc (lineSqueeze l (b - 1)) (lineSqueeze l (b + 1)) from
      ⟨by linarith [(abs_le.1 (hb (b - 1))).2], by linarith [(abs_le.1 (hb (b + 1))).1]⟩)
  exact ⟨a, ha⟩

/-- A small `l` squeezes the points off a neighbourhood of the half integers to the integers. -/
private theorem exists_lineSqueeze {η : ℝ} (hη : 0 < η) : ∃ l, 0 < l ∧ l ≤ 1 ∧
    ∀ a : ℝ, ∀ n : ℤ, |a - n| ≤ 2 / 5 → |lineSqueeze l a - n| < η := by
  have h : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ a ∈ Icc (-(2 / 5) : ℝ) (2 / 5), |lineSqueeze l a| < η := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
    have hc : 0 < cos (π * a) := cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, ha.1], by nlinarith [pi_pos, ha.2]⟩
    have h0 : lineSqueeze 0 a = 0 := by
      have : (sin (π * a) * cos (π * a)) / cos (π * a) ^ 2 = tan (π * a) := by
        rw [tan_eq_sin_div_cos]; field_simp
      simp only [lineSqueeze, sub_zero, one_mul, zero_mul, add_zero, this]
      rw [arctan_tan (by nlinarith [pi_pos, ha.1]) (by nlinarith [pi_pos, ha.2])]
      field_simp
      ring
    refine (ContinuousAt.abs ?_).eventually_lt_const (show |lineSqueeze 0 a| < η by simpa [h0])
    unfold lineSqueeze
    fun_prop (disch := simp [hc.ne'])
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hl : min (ρ / 2) 1 ≤ 1 := min_le_right _ _
  refine ⟨min (ρ / 2) 1, lt_min (half_pos hρ) one_pos, hl, fun a n ha => ?_⟩
  have := hball (y := min (ρ / 2) 1) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hρ) one_pos)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)) (a - n) (abs_le.1 ha)
  rwa [show a - n = a + ((-n : ℤ) : ℝ) by push_cast; ring, lineSqueeze_add_int,
    Int.cast_neg, ← sub_eq_add_neg] at this

/-- A local diffeomorphism of Euclidean space agrees near a point with a diffeomorphism. -/
private theorem exists_diffeomorph_eventuallyEq {P : E2 → E2} {V : Set E2} (hV : IsOpen V)
    (hP : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P x) (h0 : (0 : E2) ∈ V) :
    ∃ H : E2 ≃ₘ[ℝ] E2, ∀ᶠ x in 𝓝 0, H x = P x := by
  have hPd : ContDiffOn ℝ ∞ P V := fun x hx =>
    (contMDiffAt_iff_contDiffAt.1 (hP x hx).contMDiffAt).contDiffWithinAt
  let L : E2 ≃L[ℝ] E2 := (hP 0 h0).mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ v, L v = fderiv ℝ P 0 v := fun v => by rw [← mfderiv_eq_fderiv]; rfl
  let φ : ℝ × E2 → E2 := fun q => (1 - q.1) • q.2 + q.1 • L.symm (P q.2 - P 0)
  have hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ V) :=
    ((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_snd).add (contDiffOn_fst.smul
      (L.symm.contDiff.comp_contDiffOn
        ((hPd.comp contDiffOn_snd fun q hq => hq.2).sub contDiffOn_const)))
  obtain ⟨H, hH⟩ := exists_diffeomorph_germ (K := {0}) isCompact_singleton hV
    (singleton_subset_iff.2 h0) hφ (fun t _ y hy => by simp [φ, show y = 0 from hy])
    (fun t _ y hy => by
      obtain rfl : y = 0 := hy
      have hd : HasFDerivAt (fun z => φ (t, z)) (ContinuousLinearMap.id ℝ E2) 0 := by
        have h1 : HasFDerivAt P (L : E2 →L[ℝ] E2) 0 :=
          ((hPd.contDiffAt (hV.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
            (ContinuousLinearMap.ext fun v => (hL v).symm)
        refine (((hasFDerivAt_id (0 : E2)).fun_const_smul (1 - t)).fun_add
          (((L.symm : E2 →L[ℝ] E2).hasFDerivAt.comp (0 : E2)
            (h1.sub_const (P 0))).fun_const_smul t)).congr_fderiv ?_
        ext v : 1
        simp [← add_smul]
      rw [hd.fderiv]
      exact fun _ _ h => h)
    (Eventually.of_forall fun y => by simp [φ])
  refine ⟨H.trans (L.toDiffeomorph.trans
    ⟨Equiv.addRight (P 0), contMDiff_id.add contMDiff_const, contMDiff_id.sub contMDiff_const⟩), ?_⟩
  rw [nhdsSet_singleton] at hH
  filter_upwards [hH] with x hx
  show L (H x) + P 0 = P x
  simp [hx, φ]

/-- The coordinates in which the lattice of even indices is `ℤ²`. -/
private def gridCoord : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[(y 0 + y 1) / 10, (y 0 - y 1) / 10]
      invFun := fun x => !₂[5 * (x 0 + x 1), 5 * (x 0 - x 1)]
      left_inv := fun y => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun x => by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun y z => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring }

/-- The plane without the holes of odd index has an immersion in the plane that is periodic under
the translations of even index and the identity near the centre of index zero. -/
theorem exists_gridImmersion :
    ∃ F : E2 → E2, (∀ y, ∀ k : Fin 2 → ℤ, Even (k 0 + k 1) →
        F (y + WithLp.toLp 2 fun i => 5 * (k i : ℝ)) = F y) ∧
      (∀ y, (∀ k : Fin 2 → ℤ, Odd (k 0 + k 1) → 1 < ‖y - gridCentre k‖) →
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F y) ∧
      EqOn F id (ball (gridCentre 0) (11 / 5)) := by
  obtain ⟨ε, hε, P, hPper, hP⟩ := exists_periodic_localDiffeomorph_plane
  obtain ⟨H, hH⟩ := exists_diffeomorph_eventuallyEq (isOpen_planesNhd ε) hP
    (mem_planesNhd_of_apply_eq hε (i := 0) 0 (by simp))
  obtain ⟨ρ, hρ, hHball⟩ := Metric.eventually_nhds_iff.1 hH
  have hcos : ∀ᶠ a in 𝓝 (0 : ℝ), 2 * (1 - cos (2 * π * a)) < ε :=
    (by fun_prop : Continuous fun a : ℝ => 2 * (1 - cos (2 * π * a))).continuousAt
      |>.eventually_lt_const (by simpa using hε)
  obtain ⟨δ, hδ, hcos⟩ := Metric.eventually_nhds_iff.1 hcos
  obtain ⟨l, hl, hl1, hsq⟩ := exists_lineSqueeze (lt_min hδ (half_pos hρ))
  let s := lineSqueeze l
  let A : E2 → E2 := fun y => gridCoord (y - gridCentre 0)
  let S : E2 → E2 := fun x => WithLp.toLp 2 fun i => s (x i)
  let Q : E2 → E2 := S ∘ A
  have hS : ContDiff ℝ ∞ S := contDiff_euclidean.2 fun i =>
    (contDiff_lineSqueeze hl hl1).comp (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff
  have hA : ContDiff ℝ ∞ A := gridCoord.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQb : Bijective Q := by
    refine Bijective.comp ⟨fun a b h => PiLp.ext fun i =>
      (lineSqueeze_bijective hl hl1).1 (congrArg (fun v : E2 => v i) h), fun b => ?_⟩
      (gridCoord.bijective.comp (Equiv.subRight (gridCentre 0)).bijective)
    choose a ha using fun i => (lineSqueeze_bijective hl hl1).2 (b i)
    exact ⟨WithLp.toLp 2 a, PiLp.ext fun i => ha i⟩
  have hQinj : ∀ y, Injective (fderiv ℝ Q y) := fun y => by
    rw [fderiv_comp y (hS.differentiable (by simp) _) (hA.differentiable (by simp) y)]
    refine Injective.comp (g := fderiv ℝ S (A y))
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_) ?_
    · refine PiLp.ext fun i => ?_
      have h1 : HasFDerivAt (fun x => S x i)
          ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).comp (fderiv ℝ S (A y))) (A y) :=
        (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt.comp (A y)
          (hS.differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun x => S x i) ((l / (cos (π * A y i) ^ 2 +
          l ^ 2 * sin (π * A y i) ^ 2)) • (EuclideanSpace.proj i : E2 →L[ℝ] ℝ)) (A y) :=
        (hasDerivAt_lineSqueeze hl hl1
          ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ) (A y))).comp_hasFDerivAt
          (A y)
          (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
      have h3 := congrArg (fun D : E2 →L[ℝ] ℝ => D v) (h1.unique h2)
      have hne : l / (cos (π * A y i) ^ 2 + l ^ 2 * sin (π * A y i) ^ 2) ≠ 0 :=
        div_ne_zero hl.ne' (lineSqueeze_denom_pos (pow_pos hl 2) (pow_le_one₀ hl.le hl1) _).ne'
      simpa [hv, hne] using h3
    · have hd : HasFDerivAt A (gridCoord : E2 →L[ℝ] E2) y := by
        have h := (gridCoord : E2 →L[ℝ] E2).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const (gridCentre 0))
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      rw [hd.fderiv]
      exact gridCoord.injective
  have hQl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Q := fun y =>
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (hS.comp hA).contMDiff.contMDiffOn (mem_univ y) <| by
        rw [mfderiv_eq_fderiv]
        exact ⟨hQinj y, LinearMap.surjective_of_injective (f := (fderiv ℝ Q y).toLinearMap)
          (hQinj y)⟩
  let Qd := hQl.diffeomorphOfBijective hQb
  have hQd : ∀ y, Qd y = Q y := fun _ => rfl
  have hA' : ∀ y, (A y 0 = ((y 0 + 3 / 2) + y 1) / 10) ∧ A y 1 = ((y 0 + 3 / 2) - y 1) / 10 :=
    fun y => by constructor <;> simp [A, gridCoord, gridCentre] <;> ring
  -- points off the holes go near the lines
  have hnear : ∀ y : E2, ∀ i : Fin 2, (∃ n : ℤ, |A y i - n| ≤ 2 / 5) →
      Q y ∈ planesNhd 2 ε := fun y i ⟨n, hn⟩ => by
    have h1 : 2 * (1 - cos (2 * π * Q y i)) < ε := by
      have := hcos (y := s (A y i) - n) (by
        rw [Real.dist_eq, sub_zero]; exact (hsq _ n hn).trans_le (min_le_left _ _))
      rwa [show 2 * π * (s (A y i) - n) = 2 * π * Q y i - n * (2 * π) by simp [Q, S]; ring,
        cos_sub_int_mul_two_pi] at this
    refine lt_of_le_of_lt ?_ h1
    have hb : ∀ j, 0 ≤ 1 - cos (2 * π * Q y j) ∧ 1 - cos (2 * π * Q y j) ≤ 2 := fun j =>
      ⟨by linarith [cos_le_one (2 * π * Q y j)], by linarith [neg_one_le_cos (2 * π * Q y j)]⟩
    rw [Fin.prod_univ_two]
    fin_cases i
    · exact (mul_le_mul_of_nonneg_left (hb 1).2 (hb 0).1).trans_eq (mul_comm _ _)
    · exact mul_le_mul_of_nonneg_right (hb 0).2 (hb 1).1
  refine ⟨fun y => Qd.symm (H.symm (P (Q y))), fun y k hk => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨m, hm⟩ := hk
    have hQk : Q (y + WithLp.toLp 2 fun i => 5 * (k i : ℝ)) = Q y + latticeVec ![m, m - k 1] := by
      have hk0 : (k 0 : ℝ) = 2 * (m : ℝ) - k 1 := by
        have : ((k 0 + k 1 : ℤ) : ℝ) = ((m + m : ℤ) : ℝ) := by rw [hm]
        push_cast at this
        linarith
      have h0 : A (y + WithLp.toLp 2 fun i => 5 * (k i : ℝ)) 0 = A y 0 + (m : ℤ) := by
        simp [hA', hk0]; ring
      have h1 : A (y + WithLp.toLp 2 fun i => 5 * (k i : ℝ)) 1 = A y 1 + (m - k 1 : ℤ) := by
        simp [hA', hk0]; ring
      ext i
      show s (A _ i) = s (A y i) + (![m, m - k 1] i : ℤ)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · rw [h0]; exact lineSqueeze_add_int l _ _
      · rw [h1]; exact lineSqueeze_add_int l _ _
    simp only [hQk, hPper]
  · have hmem : Q y ∈ planesNhd 2 ε := by
      set n := ⌊A y 0⌋
      set m := ⌊A y 1⌋
      by_contra hc
      have hcases : ∀ i : Fin 2, |A y i - (⌊A y i⌋ + 1 / 2)| < 1 / 10 := fun i => by
        have h1 : ¬ |A y i - ⌊A y i⌋| ≤ 2 / 5 := fun h => hc (hnear y i ⟨_, h⟩)
        have h2 : ¬ |A y i - ((⌊A y i⌋ + 1 : ℤ) : ℝ)| ≤ 2 / 5 := fun h => hc (hnear y i ⟨_, h⟩)
        push_cast at h2
        have h3 := Int.floor_le (A y i)
        have h4 := Int.lt_floor_add_one (A y i)
        rw [abs_of_nonneg (by linarith), not_le] at h1
        rw [abs_of_nonpos (by linarith), not_le] at h2
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have hk := hy ![n + m + 1, n - m] ⟨n, by simp; ring⟩
      have hsq' : ‖y - gridCentre ![n + m + 1, n - m]‖ ^ 2 =
          50 * (A y 0 - (n + 1 / 2)) ^ 2 + 50 * (A y 1 - (m + 1 / 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        simp [hA', gridCentre]
        ring
      have b0 := abs_lt.1 (hcases 0)
      have b1 := abs_lt.1 (hcases 1)
      nlinarith
    exact ((hQl y).comp (g := P) (hg := hP _ hmem)).comp (g := fun z => Qd.symm (H.symm z))
      (hg := (H.symm.trans Qd.symm).isLocalDiffeomorph _)
  · have hyn : ‖y - gridCentre 0‖ < 11 / 5 := by rw [← dist_eq_norm]; exact mem_ball.1 hy
    have hsq' : (y 0 + 3 / 2) ^ 2 + y 1 ^ 2 = ‖y - gridCentre 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      simp [gridCentre]
      ring
    have hA2 : ∀ i, |A y i - ((0 : ℤ) : ℝ)| ≤ 2 / 5 := fun i => by
      have h2 : (y 0 + 3 / 2) ^ 2 + y 1 ^ 2 < (11 / 5) ^ 2 :=
        hsq' ▸ pow_lt_pow_left₀ hyn (norm_nonneg _) two_ne_zero
      rw [Int.cast_zero, sub_zero, abs_le]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hA'] <;>
        constructor <;>
        nlinarith [sq_nonneg (y 0 + 3 / 2 - y 1), sq_nonneg (y 0 + 3 / 2 + y 1)]
    have hb : ∀ i, |Q y i| < ρ / 2 := fun i => by
      simpa [Q, S] using (hsq _ 0 (hA2 i)).trans_le (min_le_right _ _)
    have hQρ : ‖Q y‖ < ρ := by
      have h2 : ‖Q y‖ ^ 2 < ρ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [hb 0, hb 1, abs_nonneg (Q y 0), abs_nonneg (Q y 1)]
      exact lt_of_pow_lt_pow_left₀ 2 hρ.le h2
    show Qd.symm (H.symm (P (Q y))) = y
    rw [← hHball (y := Q y) (by simpa using hQρ), H.symm_apply_apply, ← hQd y,
      Qd.symm_apply_apply]

end Canon.Smoothing

end
