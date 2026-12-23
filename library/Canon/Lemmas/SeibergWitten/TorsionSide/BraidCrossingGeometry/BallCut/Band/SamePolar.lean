/-
Polar coordinates on the band of a sum at two balls on one component.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.AnnulusBase
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.DistinctBand
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.PlaneNormal
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.SameChart

/-!
# The band of one component in polar coordinates

When the two balls are on one component, the band is the circle times an annulus less one point.
The far part of the solid torus lies about the point, through a Moebius map of the disc to the
half plane, and the two half axes are the cores at the two rims.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.halfPlaneMoebius`: the Moebius map.
* `SeibergWitten.TorsionSide.BallCut.halfAxisMap`: a half axis as a core.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_samePolar`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

/-- The Moebius map of the disc to the half plane under the toroidal chart. -/
def halfPlaneMoebius (c s : ℝ) (u : ℂ) : ℂ :=
  (u - 1) / ((⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * u)

variable {c s : ℝ} {u : ℂ}

theorem halfPlaneMoebius_den_ne_zero (hcs : c ^ 2 + s ^ 2 = 1) (hu : ‖u‖ < 1) :
    (⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * u ≠ 0 := fun h => by
  have h1 : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    rw [show c * c + s * s = 1 by linarith [sq c, sq s], Real.sqrt_one]
  have h2 : ‖(⟨c, -s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    rw [show c * c + -s * -s = 1 by linarith [sq c, sq s], Real.sqrt_one]
  have h3 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_mul, h1, h2, one_mul] at h3
  linarith

theorem halfPlaneMoebius_zero (hcs : c ^ 2 + s ^ 2 = 1) :
    halfPlaneMoebius c s 0 = ⟨-c, s⟩ := by
  have hne := halfPlaneMoebius_den_ne_zero (c := c) (s := s) (u := 0) hcs (by simp)
  rw [halfPlaneMoebius, div_eq_iff hne]
  refine Complex.ext ?_ ?_ <;> simp <;> linarith [sq c, sq s]

theorem im_halfPlaneMoebius_pos (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hu : ‖u‖ < 1) :
    0 < (halfPlaneMoebius c s u).im := by
  have hne := halfPlaneMoebius_den_ne_zero hcs hu
  have h1 : u.re * u.re + u.im * u.im < 1 := by
    have h2 : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg u]
    rwa [Complex.normSq_apply] at h2
  rw [halfPlaneMoebius, Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hne)
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im]
  nlinarith [mul_pos hs (sub_pos.2 h1)]

theorem hasDerivAt_halfPlaneMoebius (hcs : c ^ 2 + s ^ 2 = 1) (hu : ‖u‖ < 1) :
    HasDerivAt (halfPlaneMoebius c s)
      (2 * s * Complex.I / ((⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * u) ^ 2) u := by
  have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have h2 : HasDerivAt (fun z : ℂ => (⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * z) (-⟨c, -s⟩) u := by
    simpa using ((hasDerivAt_id u).const_mul (⟨c, -s⟩ : ℂ)).const_sub (⟨c, s⟩ : ℂ)
  refine (h1.div h2 (halfPlaneMoebius_den_ne_zero hcs hu)).congr_deriv ?_
  congr 1
  refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- The point of the half plane under the far part of the chart. -/
theorem torusChartMap_eq_halfPlaneMoebius (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    torusChartMap c s p = ((halfPlaneMoebius c s (discPoint p)).re,
      (halfPlaneMoebius c s (discPoint p)).im • (Pants.direction p.2 : ℂ)) := by
  have hd : 0 < torusChartDen c s p :=
    (torusChartDen_eq_zero_iff hcs p).1.lt_of_ne' fun e =>
      hp ((torusChartDen_eq_zero_iff hcs p).2.1 e).1
  have h := complex_torusChartMap hs hcs hd
  have hξ : halfPlaneMoebius c s (discPoint p) =
      ⟨(torusChartMap c s p).1, ‖(torusChartMap c s p).2‖⟩ := by
    rw [halfPlaneMoebius, div_eq_iff (halfPlaneMoebius_den_ne_zero hcs (norm_discPoint_lt_one hp))]
    exact h.symm
  rw [hξ]
  refine Prod.ext rfl ?_
  show (torusChartMap c s p).2 = ‖(torusChartMap c s p).2‖ • (Pants.direction p.2 : ℂ)
  rw [torusChartMap, norm_smul, Real.norm_of_nonneg (div_pos hs hd).le, mul_smul,
    Pants.norm_smul_direction]

/-- The two half axes as cores: `halfAxisMap L σ (t, v)` is the point of the sphere of radius
`exp (L t)` over `v`, on the side `σ`. -/
def halfAxisMap (L σ : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  Real.exp (L * p.1) • (σ * √(1 - ‖p.2‖ ^ 2), p.2)

theorem sizeSq_halfAxisMap {L σ : ℝ} (hσ : σ ^ 2 = 1) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    sizeSq (halfAxisMap L σ p) = Real.exp (L * p.1) ^ 2 := by
  rw [halfAxisMap, sizeSq_smul, sizeSq, mul_pow, hσ,
    Real.sq_sqrt (by nlinarith [norm_nonneg p.2])]
  ring

theorem isLocalDiffeomorphAt_halfAxisMap {L σ : ℝ} (hL : L ≠ 0) (hσ : σ ^ 2 = 1) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (halfAxisMap L σ) p := by
  have hroot : ∀ {p : ℝ × ℂ}, ‖p.2‖ < 1 → 0 < 1 - ‖p.2‖ ^ 2 := fun {p} h => by
    nlinarith [norm_nonneg p.2]
  have hnorm : ∀ {X : ℝ × ℂ}, 0 < σ * X.1 → 0 < sizeSq X := fun {X} h =>
    (sizeSq_nonneg X).lt_of_ne' fun e => by simp [sizeSq_eq_zero_iff.1 e] at h
  let e : PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
  { toFun := halfAxisMap L σ
    invFun := fun X => (Real.log √(sizeSq X) / L, (√(sizeSq X))⁻¹ • X.2)
    source := {p | ‖p.2‖ < 1}
    target := {X | 0 < σ * X.1}
    map_source' := fun p hp => by
      show 0 < σ * (Real.exp (L * p.1) * (σ * √(1 - ‖p.2‖ ^ 2)))
      rw [show σ * (Real.exp (L * p.1) * (σ * √(1 - ‖p.2‖ ^ 2))) =
        σ ^ 2 * (Real.exp (L * p.1) * √(1 - ‖p.2‖ ^ 2)) by ring, hσ, one_mul]
      exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (hroot hp))
    map_target' := fun X hX => by
      show ‖(√(sizeSq X))⁻¹ • X.2‖ < 1
      have h := hnorm hX
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_mul_lt_one₀ (Real.sqrt_pos.2 h), Real.lt_sqrt (norm_nonneg _), sizeSq]
      have : X.1 ≠ 0 := fun e => by simp [e] at hX
      linarith [show 0 < X.1 ^ 2 by positivity]
    left_inv' := fun p hp => by
      show (Real.log √(sizeSq (halfAxisMap L σ p)) / L,
        (√(sizeSq (halfAxisMap L σ p)))⁻¹ • (halfAxisMap L σ p).2) = p
      rw [sizeSq_halfAxisMap hσ (le_of_lt hp), Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp,
        mul_div_cancel_left₀ _ hL]
      refine Prod.ext rfl ?_
      show (Real.exp (L * p.1))⁻¹ • Real.exp (L * p.1) • p.2 = p.2
      rw [inv_smul_smul₀ (Real.exp_pos _).ne']
    right_inv' := fun X hX => by
      have h := Real.sqrt_pos.2 (hnorm hX)
      show Real.exp (L * (Real.log √(sizeSq X) / L)) •
        ((σ * √(1 - ‖(√(sizeSq X))⁻¹ • X.2‖ ^ 2), (√(sizeSq X))⁻¹ • X.2) : ℝ × ℂ) = X
      rw [mul_div_cancel₀ _ hL, Real.exp_log h]
      refine Prod.ext ?_ (smul_inv_smul₀ h.ne' _)
      show √(sizeSq X) * (σ * √(1 - ‖(√(sizeSq X))⁻¹ • X.2‖ ^ 2)) = X.1
      have h1 : 1 - ‖(√(sizeSq X))⁻¹ • X.2‖ ^ 2 = (σ * X.1 / √(sizeSq X)) ^ 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, div_pow, mul_pow σ, hσ, mul_pow, inv_pow,
          Real.sq_sqrt (sizeSq_nonneg X)]
        have : sizeSq X ≠ 0 := (hnorm hX).ne'
        field_simp
        rw [sizeSq]
        ring
      rw [h1, Real.sqrt_sq (div_pos hX h).le]
      field_simp
      linear_combination X.1 * hσ
    open_source := isOpen_lt continuous_snd.norm continuous_const
    open_target := isOpen_lt continuous_const (continuous_const.mul continuous_fst)
    contMDiffOn_toFun := fun p hp => by
      refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
      exact (Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.mul contDiffAt_fst)).smul
        ((contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt
          (hroot hp).ne')).prodMk contDiffAt_snd)
    contMDiffOn_invFun := fun X hX => by
      refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
      have h := hnorm hX
      have hs : ContDiffAt ℝ ∞ (fun X : ℝ × ℂ => √(sizeSq X)) X :=
        ((contDiffAt_fst.pow 2).add (contDiffAt_snd.norm_sq ℝ)).sqrt h.ne'
      exact ((hs.log (Real.sqrt_pos.2 h).ne').div_const L).prodMk
        ((hs.inv (Real.sqrt_pos.2 h).ne').smul contDiffAt_snd) }
  exact ⟨e, hp, fun _ _ => rfl⟩

variable {q : ℝ}

/-- On a ray through the unit circle the coordinate turns with the logarithm of the distance. -/
theorem annulusCoord_exp_mul (hq : 1 < q) (t : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    annulusCoord q ((Real.exp (Real.log q / (2 * Real.pi) * t) : ℝ) * ξ) =
      ‖annulusCoord q ξ‖ • (Circle.exp t : ℂ) := by
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [norm_annulusCoord, annulusCoord,
    Complex.log_ofReal_mul (Real.exp_pos _) (norm_ne_zero_iff.1 (by rw [hξ]; exact one_ne_zero)),
    Real.log_exp,
    show Complex.log ξ = (ξ.arg : ℂ) * Complex.I from
      Complex.ext (by simp [Complex.log_re, hξ]) (by simp [Complex.log_im]),
    Complex.real_smul, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  linear_combination (2 * (Real.pi : ℂ) * ξ.arg) * Complex.I_sq

/-- The coordinates of the two sides of a sphere are reflected in the middle of the annulus. -/
theorem norm_annulusCoord_neg_mul {x y : ℝ} (hy : 0 < y) :
    ‖annulusCoord q ⟨-x, y⟩‖ * ‖annulusCoord q ⟨x, y⟩‖ =
      Real.exp (-(2 * Real.pi ^ 2) / Real.log q) := by
  have h : (⟨-x, y⟩ : ℂ).arg + (⟨x, y⟩ : ℂ).arg = Real.pi := by
    have h1 := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := ⟨x, -y⟩) (neg_lt_zero.2 hy)
    have h2 : (⟨x, -y⟩ : ℂ).arg = -(⟨x, y⟩ : ℂ).arg := by
      rw [show (⟨x, -y⟩ : ℂ) = starRingEnd ℂ ⟨x, y⟩ from rfl, Complex.arg_conj, if_neg]
      exact fun e => hy.ne' (Complex.arg_eq_pi_iff.1 e).2
    rw [show (⟨-x, y⟩ : ℂ) = -⟨x, -y⟩ from Complex.ext rfl (neg_neg y).symm, h1, h2]
    ring
  rw [norm_annulusCoord, norm_annulusCoord, ← Real.exp_add]
  congr 1
  rw [← add_div, show (2 * Real.pi ^ 2) = 2 * Real.pi * Real.pi by ring, ← h]
  ring

/-- A map unchanged by a homothety is unchanged by its powers. -/
private theorem apply_zpow_smul {Y : Type*} {J : ℝ × ℂ → Y} (hq : q ≠ 0)
    (hper : ∀ X, J (q • X) = J X) (k : ℤ) (X : ℝ × ℂ) : J (q ^ k • X) = J X := by
  induction k using Int.induction_on generalizing X with
  | zero => simp
  | succ i ih => rw [zpow_add_one₀ hq, ← smul_smul, ih, hper]
  | pred i ih => rw [zpow_sub_one₀ hq, ← smul_smul, ih, ← hper (q⁻¹ • X), smul_inv_smul₀ hq]

/-- **A half axis as the core of a solid torus in the quotient by a homothety**: near the core the
solid torus is a local diffeomorphism, and those of the two half axes are embedded and apart. -/
theorem exists_halfAxisTubes {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {J : ℝ × ℂ → Y} {Ω : Set (ℝ × ℂ)} (hq : 1 < q)
    (hcs : c ^ 2 + s ^ 2 = 1)
    (hΩ : ∀ X, X ∈ Ω ↔ X ≠ 0 ∧ ∀ k : ℤ, ¬ (X.1 = q ^ k * -c ∧ ‖X.2‖ = q ^ k * s))
    (hJd : ∀ X ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J X)
    (hper : ∀ X, J (q • X) = J X)
    (hJi : ∀ X ∈ Ω, ∀ X' ∈ Ω, J X = J X' → ∃ k : ℤ, X' = q ^ k • X) :
    ∃ V : ℝ → Circle × ℂ → Y,
      (∀ σ t v, V σ (Circle.exp t, v) = J (halfAxisMap (Real.log q / (2 * Real.pi)) σ (t, v))) ∧
      ∀ σ : ℝ, σ ^ 2 = 1 →
        (∀ t (v : ℂ), ‖v‖ < min s 1 →
          halfAxisMap (Real.log q / (2 * Real.pi)) σ (t, v) ∈ Ω) ∧
        (∀ p : Circle × ℂ, ‖p.2‖ < min s 1 →
          IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V σ) p) ∧
        ∀ σ' : ℝ, σ' ^ 2 = 1 → ∀ p p' : Circle × ℂ, ‖p.2‖ < min s 1 → ‖p'.2‖ < min s 1 →
          V σ p = V σ' p' → σ = σ' ∧ p = p' := by
  have hq0 : 0 < q := one_pos.trans hq
  set L := Real.log q / (2 * Real.pi) with hL_def
  have hL : 0 < L := div_pos (Real.log_pos hq) (by positivity)
  let V : ℝ → Circle × ℂ → Y := fun σ p => J (halfAxisMap L σ (Complex.arg p.1, p.2))
  have hV : ∀ σ (t : ℝ) (v : ℂ), V σ (Circle.exp t, v) = J (halfAxisMap L σ (t, v)) := by
    intro σ t v
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    show J (halfAxisMap L σ (Complex.arg (Circle.exp t : ℂ), v)) = _
    rw [hk, halfAxisMap, show L * (t + (k : ℝ) * (2 * Real.pi)) = L * t + k * Real.log q by
      rw [hL_def]; field_simp, Real.exp_add, mul_comm, ← smul_smul,
      show Real.exp ((k : ℝ) * Real.log q) = q ^ k by
        rw [← Real.log_zpow, Real.exp_log (zpow_pos hq0 k)], (apply_zpow_smul hq0.ne' hper)]
    rfl
  have hpos : ∀ {v : ℂ}, ‖v‖ < 1 → 0 < √(1 - ‖v‖ ^ 2) := fun {v} hv =>
    Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  have hsame : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ (t : ℝ) (v : ℂ), ‖v‖ < min s 1 →
      halfAxisMap L σ (t, v) ∈ Ω := by
    intro σ hσ t v hv
    have hv1 := hv.trans_le (min_le_right _ _)
    refine (hΩ _).2 ⟨fun h => ?_, fun k ⟨h1, h2⟩ => ?_⟩
    · have h' := sizeSq_halfAxisMap (L := L) hσ (p := (t, v)) hv1.le
      rw [h, sizeSq_eq_zero_iff.2 rfl] at h'
      exact (pow_pos (Real.exp_pos (L * t)) 2).ne h'
    · have h' := sizeSq_halfAxisMap (L := L) hσ (p := (t, v)) hv1.le
      rw [sizeSq, h1, h2] at h'
      have h3 : q ^ k = Real.exp (L * t) :=
        (pow_left_inj₀ (zpow_pos hq0 k).le (Real.exp_pos _).le two_ne_zero).1 (by
          linear_combination h' - (q ^ k) ^ 2 * hcs)
      rw [halfAxisMap, Prod.smul_snd, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        h3] at h2
      exact (hv.trans_le (min_le_left _ _)).ne (mul_left_cancel₀ (Real.exp_pos _).ne' h2)
  have hapart : ∀ σ σ' : ℝ, σ ^ 2 = 1 → σ' ^ 2 = 1 → ∀ p p' : Circle × ℂ, ‖p.2‖ < min s 1 →
      ‖p'.2‖ < min s 1 →
      V σ p = V σ' p' → σ = σ' ∧ p = p' := by
    rintro σ σ' hσ hσ' ⟨a, v⟩ ⟨a', v'⟩ hv hv' he
    obtain ⟨k, hk⟩ := hJi _ (hsame σ hσ _ v hv) _ (hsame σ' hσ' _ v' hv') he
    have hsz := congrArg sizeSq hk
    rw [sizeSq_smul, sizeSq_halfAxisMap hσ (hv.trans_le (min_le_right _ _)).le,
      sizeSq_halfAxisMap hσ' (hv'.trans_le (min_le_right _ _)).le, ← mul_pow] at hsz
    have hexp := (pow_left_inj₀ (Real.exp_pos _).le (mul_pos (zpow_pos hq0 k)
      (Real.exp_pos _)).le two_ne_zero).1 hsz
    simp only [halfAxisMap] at hk
    rw [hexp, ← smul_smul] at hk
    have h2 := smul_right_injective (ℝ × ℂ) (zpow_ne_zero k hq0.ne') hk
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (smul_right_injective (ℝ × ℂ) (Real.exp_pos _).ne' h2)
    rw [show v' = v from h4] at h3
    refine ⟨(mul_right_cancel₀ (hpos (hv.trans_le (min_le_right _ _))).ne' h3).symm,
      Prod.ext ?_ h4.symm⟩
    have hlog := congrArg Real.log hexp
    rw [Real.log_mul (zpow_pos hq0 k).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_zpow] at hlog
    have hturn : Complex.arg (a' : ℂ) = Complex.arg (a : ℂ) + k * (2 * Real.pi) := by
      refine mul_left_cancel₀ hL.ne' (hlog.trans ?_)
      rw [hL_def]
      field_simp
      ring
    show a = a'
    rw [← Circle.exp_arg a, ← Circle.exp_arg a']
    exact (Circle.exp_eq_exp.2 ⟨k, hturn⟩).symm
  refine ⟨V, hV, fun σ hσ => ⟨hsame σ hσ, fun p hp => ?_, fun σ' hσ' => hapart σ σ' hσ hσ'⟩⟩
  obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = p.1 := ⟨_, Circle.exp_arg p.1⟩
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun X : ℝ × ℂ => X) (t, p.2) := by
    simp only [← modelWithCornersSelf_prod]
    erw [chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞).isLocalDiffeomorph _
  have hexp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun X : ℝ × ℂ => (Circle.exp X.1, X.2)) (t, p.2) :=
    IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) hid
      ((Manifold.isLocalDiffeomorph_circleExp.prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _)
  rw [show p = (Circle.exp t, p.2) from Prod.ext ht.symm rfl]
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hexp
    (j' := J ∘ halfAxisMap L σ) ?_ (Eventually.of_forall fun X => hV σ X.1 X.2)
  exact IsLocalDiffeomorphAt.comp (𝓡 3) Y (isLocalDiffeomorphAt_halfAxisMap hL.ne' hσ
    (p := (t, p.2)) (hp.trans_le (min_le_right _ _))) (hJd _ (hsame σ hσ t _ hp))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The band of one component in polar coordinates.** -/
theorem BallSum.exists_samePolar (S : BallSum T o L' oY) (heq : S.comp 0 = S.comp 1) :
    ∃ (Φ : Circle × ℂ → Y) (γ : Fin 3 → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (ρ : Fin 3 → ℝ → ℝ)
      (V : Fin 3 → Circle × ℂ → Y) (η : ℝ), 0 < η ∧
      (∀ p : Circle × ℂ, p.2 ≠ 0 → p.2 ≠ 1 →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ p) ∧
      InjOn Φ {p | p.2 ≠ 0 ∧ p.2 ≠ 1} ∧
      Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = S.toFun '' S.band ∧
      (∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
        S.toFun (tubeMap T (S.comp 1) 0 (a, w)) =
          Φ (Pants.direction w, 1 + ρ 0 ‖w‖ • (γ 0 a : ℂ)) ∧
        0 < ρ 0 ‖w‖ ∧ ρ 0 ‖w‖ < 1 / 4) ∧
      (∀ e, e ≠ 0 →
        (∀ p : Circle × ℂ, ‖p.2‖ < η →
          IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V e) p) ∧
        InjOn (V e) {p | ‖p.2‖ < η} ∧
        (∀ a : Circle, V e (a, 0) ∈ L'.carrier ∧
          V e (a, 0) ∈ S.toFun '' ((⋃ k, range (T (S.comp k))) \ S.openBalls)) ∧
        ∀ (a : Circle) (w : ℂ), w ≠ 0 → ‖w‖ < η →
          V e (a, w) = Φ (Pants.direction w, 0 + ρ e ‖w‖ • (γ e a : ℂ)) ∧
          0 < ρ e ‖w‖ ∧ (e = 1 → ρ e ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < ρ e ‖w‖)) ∧
      S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
        (range fun a : Circle => V 1 (a, 0)) ∪ range (fun a : Circle => V 2 (a, 0)) ∧
      Disjoint (range fun a : Circle => V 1 (a, 0)) (range fun a : Circle => V 2 (a, 0)) := by
  obtain ⟨J, Ω, q, c, s, hq, hs, hcs, hΩ, hΩopen, hJd, hper, hJi, himg, haxis, hcov, hfar⟩ :=
    S.exists_sameChart heq
  have hq0 : 0 < q := one_pos.trans hq
  have hinvΩ : ∀ X, q • X ∈ Ω ↔ X ∈ Ω := fun X => by
    rw [hΩ, hΩ, Ne, Ne, smul_eq_zero_iff_right hq0.ne']
    refine and_congr_right fun _ => ((Equiv.addRight (1 : ℤ)).forall_congr fun k => ?_).symm
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_of_nonneg hq0.le,
      Equiv.coe_addRight, zpow_add_one₀ hq0.ne', mul_comm _ q, mul_assoc, mul_assoc,
      mul_right_inj' hq0.ne', mul_right_inj' hq0.ne']
  obtain ⟨J', D, -, hJ'i, hJ'D, hJ'img, hJ'⟩ := exists_annulusBase hq hΩopen hinvΩ hper hJi hJd
  set R₀ := Real.exp (-(2 * Real.pi ^ 2) / Real.log q) with hR₀
  set ξ₀ : ℂ := ⟨-c, s⟩ with hξ₀
  set z₀ := annulusCoord q ξ₀
  have hξ₀0 : ξ₀ ≠ 0 := fun e => hs.ne' (congrArg Complex.im e)
  -- the domain
  have hDz : ∀ (b : Circle) (z : ℂ), (b, z) ∈ D ↔ R₀ < ‖z‖ ∧ ‖z‖ < 1 ∧ z ≠ z₀ := by
    intro b z
    suffices h : R₀ < ‖z‖ → ‖z‖ < 1 → ((b, z) ∈ D ↔ z ≠ z₀) from
      ⟨fun h' => ⟨(hJ'D _ h').2.1, (hJ'D _ h').2.2, (h (hJ'D _ h').2.1 (hJ'D _ h').2.2).1 h'⟩,
        fun h' => (h h'.1 h'.2.1).2 h'.2.2⟩
    intro h1 h2
    obtain ⟨ξ, hξ, rfl⟩ := exists_annulusCoord_eq hq h1 h2
    rw [(hJ' b ξ hξ).1, hΩ, ne_comm (b := z₀), Ne, Ne,
      annulusCoord_eq_iff hq hξ₀0 (fun e => by simp [e] at hξ), not_exists]
    refine ⟨fun h k e => h.2 k ⟨?_, ?_⟩, fun h => ⟨fun e => ?_, fun k e => h k ?_⟩⟩
    · show ξ.re = _
      rw [e, Complex.re_ofReal_mul]
    · rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hξ.le, e,
        Complex.im_ofReal_mul]
    · exact smul_ne_zero hξ.ne' (Circle.coe_ne_zero b) (congrArg Prod.snd e)
    · have h3 := e.2
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hξ.le] at h3
      refine Complex.ext ?_ ?_
      · rw [Complex.re_ofReal_mul]
        exact e.1
      · rw [Complex.im_ofReal_mul]
        exact h3
  -- the far part of the solid torus
  have hfar' : ∀ (a : Circle) (w : ℂ), 1 / 2 < ‖w‖ →
      (Pants.direction w, annulusCoord q (halfPlaneMoebius c s (discPoint (a, w)))) ∈ D ∧
      J' (Pants.direction w, annulusCoord q (halfPlaneMoebius c s (discPoint (a, w)))) =
        S.toFun (tubeMap T (S.comp 1) (S.base 1) (a, w)) := fun a w hw => by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨h1, h2⟩ := hfar a w hw
    rw [torusChartMap_eq_halfPlaneMoebius hs hcs (p := (a, w)) hw0] at h1 h2
    obtain ⟨h3, h4⟩ := hJ' (Pants.direction w) _
      (im_halfPlaneMoebius_pos hs hcs (norm_discPoint_lt_one (q := (a, w)) hw0))
    exact ⟨h3.2 h1, h4.trans h2⟩
  set μ : ℂ → ℂ := fun x => annulusCoord q (halfPlaneMoebius c s x)
  have hμ0 : μ 0 = z₀ := by
    show annulusCoord q (halfPlaneMoebius c s 0) = _
    rw [halfPlaneMoebius_zero hcs]
  have hμd : ∀ x : ℂ, ‖x‖ < 1 → HasDerivAt μ
      (μ x * (2 * Real.pi * Complex.I * (halfPlaneMoebius c s x)⁻¹ / Real.log q) *
        (2 * s * Complex.I / ((⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * x) ^ 2)) x := fun x hx =>
    (hasDerivAt_annulusCoord q (im_halfPlaneMoebius_pos hs hcs hx)).comp x
      (hasDerivAt_halfPlaneMoebius hcs hx)
  have hμne : ∀ x : ℂ, ‖x‖ < 1 →
      μ x * (2 * Real.pi * Complex.I * (halfPlaneMoebius c s x)⁻¹ / Real.log q) *
        (2 * s * Complex.I / ((⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * x) ^ 2) ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      (div_ne_zero (by simp [hs.ne']) (pow_ne_zero 2 (halfPlaneMoebius_den_ne_zero hcs hx)))
    refine div_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) (inv_ne_zero fun e => ?_))
      (Complex.ofReal_ne_zero.2 (Real.log_pos hq).ne')
    have h := im_halfPlaneMoebius_pos hs hcs hx
    rw [e] at h
    exact lt_irrefl _ h
  have hlift : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 1 / 2 →
      ∃ (a : Circle) (w : ℂ), 1 / 2 < ‖w‖ ∧ Pants.direction w = 1 ∧ discPoint (a, w) = x := by
    intro x hx hx1
    have hn := norm_pos_iff.2 hx
    have hx2 : x ≠ 0 ∧ ‖x‖ < 1 := ⟨hx, by linarith⟩
    have hr : 1 / 2 < (1 - ‖x‖ ^ 2) / (2 * ‖x‖) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    refine ⟨(discFibre (1, x)).1, (discFibre (1, x)).2, ?_, Pants.direction_smul (by linarith) 1,
      congrArg Prod.snd (discChart.left_inv (show ((1 : Circle), x) ∈ discChart.source from hx2))⟩
    show 1 / 2 < ‖((1 - ‖x‖ ^ 2) / (2 * ‖x‖)) • ((1 : Circle) : ℂ)‖
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
    exact hr
  have hdom : ∀ (a : Circle) (w : ℂ), 1 / 2 < ‖w‖ →
      tubeMap T (S.comp 1) (S.base 1) (a, w) ∈
        (ballChart T (S.comp 0) (S.base 0) S.size '' {X | sizeSq X ≤ 1} ∪
          ballChart T (S.comp 1) (S.base 1) S.size '' {X | sizeSq X < 1})ᶜ := by
    intro a w hw h
    have hout : ∀ (k : Fin 2) (X : ℝ × ℂ), sizeSq X ≤ 1 →
        ballChart T (S.comp k) (S.base k) S.size X ≠
          tubeMap T (S.comp 1) (S.base 1) (a, w) := fun k X hX e => by
      obtain ⟨-, e2, -⟩ := T.injective e
      have h1 := norm_snd_le_of_sizeSq_le hX
      have e3 : S.size • X.2 = w := e2
      rw [← e3, norm_smul, Real.norm_of_nonneg S.size_pos.le] at hw
      nlinarith [S.size_le, S.size_pos, norm_nonneg X.2]
    rcases h with ⟨X, hX, e⟩ | ⟨X, hX, e⟩
    · exact hout 0 X hX e
    · exact hout 1 X (show sizeSq X < 1 from hX).le e
  set r₀ : ℝ := √2 - 1 with hr₀
  have hr0 : 0 < r₀ := sub_pos.2 ((Real.lt_sqrt zero_le_one).2 (by norm_num))
  have hr01 : r₀ < 1 / 2 := by
    rw [hr₀, sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt1 : ∀ {x : ℂ}, x ∈ ball (0 : ℂ) (1 / 2) → ‖x‖ < 1 := fun hx =>
    (mem_ball_zero_iff.1 hx).trans (by norm_num)
  have hμD : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 1 / 2 → ((1 : Circle), μ x) ∈ D := fun x hx hx1 => by
    obtain ⟨a, w, hw, hdir, hp⟩ := hlift x hx hx1
    have h := (hfar' a w hw).1
    rwa [hdir, hp] at h
  have hμi : InjOn μ (ball 0 (1 / 2)) := by
    intro x hx y hy e
    rw [mem_ball_zero_iff] at hx hy
    rcases eq_or_ne x 0 with rfl | hx0
    · by_contra hy0
      have h := ((hDz _ _).1 (hμD y (Ne.symm hy0) hy)).2.2
      exact h (by rw [← e, hμ0])
    rcases eq_or_ne y 0 with rfl | hy0
    · exact absurd (e.trans hμ0) ((hDz _ _).1 (hμD x hx0 hx)).2.2
    obtain ⟨a, w, hw, hdir, hp⟩ := hlift x hx0 hx
    obtain ⟨a', w', hw', hdir', hp'⟩ := hlift y hy0 hy
    have h1 := (hfar' a w hw).2
    have h2 := (hfar' a' w' hw').2
    rw [hdir, hp, show annulusCoord q (halfPlaneMoebius c s x) = μ x from rfl, e] at h1
    rw [hdir', hp'] at h2
    rw [← hp, ← hp', ((tubeMap_eq_iff T).1
      (S.injOn (hdom a w hw) (hdom a' w' hw') (h1.symm.trans h2))).2]
  obtain ⟨N, hNs, hNt, k₀, k₁, hk₀, hk₁, hb₁, hN₁, η, hη, σ, hNout, hNin⟩ :=
    exists_annulusNormal (μ := μ) (Real.exp_pos _) hr0 hr01
      (fun x hx => ((isLocalDiffeomorphAt_annulusCoord hq (im_halfPlaneMoebius_pos hs hcs
        (hlt1 hx))).contMDiffAt.contDiffAt).comp x
          (((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_const.sub
            (contDiffAt_const.mul contDiffAt_id))
              (halfPlaneMoebius_den_ne_zero hcs (hlt1 hx))).restrict_scalars ℝ))
      hμi (fun x hx => by
        rw [((hμd x (hlt1 hx)).hasFDerivAt.restrictScalars ℝ).fderiv]
        intro u v e
        exact mul_right_cancel₀ (hμne x (hlt1 hx))
          (show u * _ = v * _ by simpa [ContinuousLinearMap.smulRight_apply] using e))
      (hμd 0 (by simp)) (hμne 0 (by simp)) hμ0 (by
        rintro _ ⟨x, hx, rfl⟩
        exact annulusCoord_mem_annulus hq (im_halfPlaneMoebius_pos hs hcs (hlt1 hx)))
  have hmem : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 → z ∈ N.target ∧ ∀ b, (b, N.symm z) ∈ D := fun h h' => by
    have h1 : _ ∈ N.target := hNt.symm.subset
      (show _ ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1} from ⟨h, h'⟩)
    have h2 := N.map_target h1
    rw [hNs] at h2
    exact ⟨h1, fun b => (hDz b _).2 h2⟩
  let Φ : Circle × ℂ → Y := fun p => J' (p.1, N.symm p.2)
  have hΦ : ∀ (b : Circle) {u : ℂ}, (b, u) ∈ D → J' (b, u) = Φ (b, N u) := fun b u hu => by
    show _ = J' (b, N.symm (N u))
    erw [N.left_inv (hNs.symm.subset ((hDz b u).1 hu))]
  -- the two half axes
  set L := Real.log q / (2 * Real.pi) with hL_def
  have hL : 0 < L := div_pos (Real.log_pos hq) (by positivity)
  let sgn : Fin 3 → ℝ := fun e => if e = 2 then 1 else -1
  have hsgn : ∀ e, sgn e ^ 2 = 1 := fun e => by
    simp only [sgn]
    split_ifs <;> norm_num
  obtain ⟨W, hW, hVσ⟩ := exists_halfAxisTubes hq hcs hΩ hJd hper hJi
  let V : Fin 3 → Circle × ℂ → Y := fun e => W (sgn e)
  have hV : ∀ e (t : ℝ) (v : ℂ), V e (Circle.exp t, v) = J (halfAxisMap L (sgn e) (t, v)) :=
    fun e => hW (sgn e)
  have hsame : ∀ e (t : ℝ) (v : ℂ), ‖v‖ < min s 1 → halfAxisMap L (sgn e) (t, v) ∈ Ω :=
    fun e => (hVσ _ (hsgn e)).1
  have hapart : ∀ e e' (p p' : Circle × ℂ), ‖p.2‖ < min s 1 → ‖p'.2‖ < min s 1 →
      V e p = V e' p' → sgn e = sgn e' ∧ p = p' := fun e e' =>
    (hVσ _ (hsgn e)).2.2 _ (hsgn e')
  -- their distances from the middle of the annulus
  let g : Fin 3 → ℝ → ℝ := fun e t => ‖annulusCoord q ⟨sgn e * √(1 - t ^ 2), t⟩‖
  have hg : ∀ e t, 0 < t → R₀ < g e t ∧ g e t < 1 := fun e t ht =>
    annulusCoord_mem_annulus hq ht
  have hg1 : ∀ t, 0 < t → g 1 t * g 2 t = R₀ := fun t ht => by
    have h := norm_annulusCoord_neg_mul (q := q) (x := √(1 - t ^ 2)) ht
    simpa [g, sgn] using h
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      max (1 - η) (R₀ / (R₀ + η)) < g 2 t := by
    have hc : ContinuousAt (fun t : ℝ => g 2 t) 0 := by
      simp only [g, norm_annulusCoord]
      refine Real.continuous_exp.continuousAt.comp (((continuousAt_const.mul
        ((Complex.continuousAt_arg ?_).comp ?_)).neg).div_const _)
      · simp [sgn, Complex.mem_slitPlane_iff]
      · exact (Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt).prodMk
            continuous_id)).continuousAt
    have h0 : max (1 - η) (R₀ / (R₀ + η)) < g 2 0 := by
      have h : g 2 0 = 1 := by
        simp [g, sgn, norm_annulusCoord, show (⟨1, 0⟩ : ℂ) = 1 from rfl]
      rw [h]
      exact max_lt (by linarith) ((div_lt_one (by positivity)).2 (by linarith))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h0))
    exact ⟨δ, hδ, fun t ht => h (by rwa [Real.dist_0_eq_abs])⟩
  set η' := min δ (min s 1)
  have hη' : ∀ {v : ℂ}, ‖v‖ < η' → ‖v‖ < δ ∧ ‖v‖ < min s 1 := fun hv =>
    ⟨hv.trans_le (min_le_left _ _), hv.trans_le (min_le_right _ _)⟩
  have hcoreVal : ∀ e (a : Circle) (w : ℂ), e ≠ 0 → w ≠ 0 → ‖w‖ < η' →
      V e (a, w) = Φ (Pants.direction w,
        0 + (σ (g e ‖w‖) * g e ‖w‖ * ‖k₀‖) • (circleRot (Pants.direction k₀) a : ℂ)) ∧
      0 < σ (g e ‖w‖) * g e ‖w‖ * ‖k₀‖ ∧
      (e = 1 → σ (g e ‖w‖) * g e ‖w‖ * ‖k₀‖ < 1 / 2) ∧
      (e = 2 → 2 < σ (g e ‖w‖) * g e ‖w‖ * ‖k₀‖) := by
    intro e a w he0 hw0 hw
    obtain ⟨hwδ, hws⟩ := hη' hw
    have hn := norm_pos_iff.2 hw0
    have hw1 : ‖w‖ < 1 := hws.trans_le (min_le_right _ _)
    set t := Complex.arg (a : ℂ)
    set ξ : ℂ := ⟨sgn e * √(1 - ‖w‖ ^ 2), ‖w‖⟩ with hξ_def
    have hξ1 : ‖ξ‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      show √(sgn e * √(1 - ‖w‖ ^ 2) * (sgn e * √(1 - ‖w‖ ^ 2)) + ‖w‖ * ‖w‖) = 1
      rw [show sgn e * √(1 - ‖w‖ ^ 2) * (sgn e * √(1 - ‖w‖ ^ 2)) + ‖w‖ * ‖w‖ =
        sgn e ^ 2 * √(1 - ‖w‖ ^ 2) ^ 2 + ‖w‖ ^ 2 by ring, hsgn,
        Real.sq_sqrt (by nlinarith), one_mul, sub_add_cancel, Real.sqrt_one]
    set ξ' : ℂ := ((Real.exp (L * t) : ℝ) : ℂ) * ξ with hξ'_def
    have hξ'pos : 0 < ξ'.im := by
      rw [hξ'_def, Complex.im_ofReal_mul]
      exact mul_pos (Real.exp_pos _) hn
    have hX : ((ξ'.re, ξ'.im • (Pants.direction w : ℂ)) : ℝ × ℂ) =
        halfAxisMap L (sgn e) (t, w) := by
      rw [hξ'_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_smul]
      refine Prod.ext rfl ?_
      show Real.exp (L * t) • ‖w‖ • (Pants.direction w : ℂ) = Real.exp (L * t) • w
      rw [Pants.norm_smul_direction]
    obtain ⟨h1, h2⟩ := hJ' (Pants.direction w) ξ' hξ'pos
    rw [hX] at h1 h2
    have hz : annulusCoord q ξ' = g e ‖w‖ • (a : ℂ) := by
      rw [hξ'_def, hL_def, annulusCoord_exp_mul hq t hξ1, Circle.exp_arg]
    have hD := h1.2 (hsame e t w hws)
    rw [hz] at hD h2
    have hgpos := (Real.exp_pos _).trans (hg e _ hn).1
    have hzn : ‖g e ‖w‖ • (a : ℂ)‖ = g e ‖w‖ := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hgpos.le]
    have hg2 := max_lt_iff.1 (hδg ‖w‖ (by rwa [abs_norm]))
    have hN : 0 < σ (g e ‖w‖) ∧ N (g e ‖w‖ • (a : ℂ)) =
        σ (g e ‖w‖) • (k₀ * g e ‖w‖ • (a : ℂ)) ∧
        (e = 1 → ‖N (g e ‖w‖ • (a : ℂ))‖ < 1 / 2) ∧
        (e = 2 → 2 < ‖N (g e ‖w‖ • (a : ℂ))‖) := by
      fin_cases e
      · exact absurd rfl he0
      · have hg3 : g 1 ‖w‖ < R₀ + η := by
          have h := hg1 _ hn
          have h3 := (div_lt_iff₀ (by positivity)).1 hg2.2
          rw [← h] at h3
          nlinarith [hg 1 _ hn, hg 2 _ hn, Real.exp_pos (-(2 * Real.pi ^ 2) / Real.log q)]
        obtain ⟨h3, h4, h5⟩ := hNin (g 1 ‖w‖ • (a : ℂ)) (by erw [hzn]; exact (hg 1 _ hn).1)
          (by erw [hzn]; exact hg3)
        erw [hzn] at h3 h4
        exact ⟨h3, h4, fun _ => h5, fun h => absurd h (by decide)⟩
      · obtain ⟨h3, h4, h5⟩ := hNout (g 2 ‖w‖ • (a : ℂ)) (by erw [hzn]; exact hg2.1)
          (by erw [hzn]; exact (hg 2 _ hn).2)
        erw [hzn] at h3 h4
        exact ⟨h3, h4, fun h => absurd h (by decide), fun _ => h5⟩
    obtain ⟨h3, h4, h5, h6⟩ := hN
    have hρ : 0 < σ (g e ‖w‖) * g e ‖w‖ * ‖k₀‖ :=
      mul_pos (mul_pos h3 hgpos) (norm_pos_iff.2 hk₀)
    have h7 : N (g e ‖w‖ • (a : ℂ)) =
        (σ (g e ‖w‖) * g e ‖w‖ * ‖k₀‖) • (circleRot (Pants.direction k₀) a : ℂ) := by
      rw [h4]
      show _ = _ • ((Pants.direction k₀ * a : Circle) : ℂ)
      conv_lhs => rw [← Pants.norm_smul_direction k₀]
      simp only [Complex.real_smul, Circle.coe_mul]
      push_cast
      ring
    rw [h7, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.le] at h5 h6
    refine ⟨?_, hρ, h5, h6⟩
    rw [show V e (a, w) = J (halfAxisMap L (sgn e) (t, w)) by rw [← hV, Circle.exp_arg], ← h2,
      hΦ _ hD, h7, zero_add]
  refine ⟨Φ, ![circleRot (Pants.direction k₁ * (Circle.exp (S.base 1))⁻¹),
      circleRot (Pants.direction k₀), circleRot (Pants.direction k₀)],
    ![fun r => ‖k₁‖ * (√(1 + r ^ 2) - r), fun r => σ (g 1 r) * g 1 r * ‖k₀‖,
      fun r => σ (g 2 r) * g 2 r * ‖k₀‖],
    V, η', lt_min hδ (lt_min hs one_pos), fun p h0 h1 => ?_, ?_, ?_, fun a w hw => ?_,
    fun e he0 => ⟨fun p hp => ?_, ?_, fun a => ?_, fun a w hw0 hw => ?_⟩, ?_, ?_⟩
  · refine IsLocalDiffeomorphAt.comp (𝓡 3) Y ?_ (hJ'D _ ((hmem h0 h1).2 _)).1
    exact ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ N.symm (hmem h0 h1).1)
  · rintro p ⟨h0, h1⟩ p' ⟨h0', h1'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hJ'i ((hmem h0 h1).2 _) ((hmem h0' h1').2 _) e)
    exact Prod.ext e1 (N.symm.injOn (hmem h0 h1).1 (hmem h0' h1').1 e2)
  · rw [← himg, ← hJ'img]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨h0, h1⟩, rfl⟩
      exact ⟨_, (hmem h0 h1).2 _, rfl⟩
    · rintro _ ⟨⟨b, u⟩, hu, rfl⟩
      refine ⟨(b, N u), ?_, (hΦ b hu).symm⟩
      have h := N.map_source (hNs.symm.subset ((hDz b u).1 hu))
      rw [hNt] at h
      exact h
  · have hle := coreRadius_sub_norm_le hw
    set p : Circle × ℂ := ((Circle.exp (S.base 1))⁻¹ * a, w)
    have hn : ‖discPoint p‖ ≤ r₀ := (norm_discPoint p).trans_le hle
    obtain ⟨h1, h2⟩ := hfar' ((Circle.exp (S.base 1))⁻¹ * a) w (by linarith)
    refine ⟨?_, mul_pos (norm_pos_iff.2 hk₁) (coreRadius_sub_norm_pos w),
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt hb₁⟩
    rw [tubeMap_zero _ (S.base 1), ← h2, hΦ _ h1, hN₁ _ hn, mul_discPoint]
    rfl
  · exact (hVσ _ (hsgn e)).2.1 p (hη' hp).2
  · exact fun p hp p' hp' h => (hapart e e p p' (hη' hp).2 (hη' hp').2 h).2
  · have hVa : V e (a, 0) = J (halfAxisMap L (sgn e) (Complex.arg (a : ℂ), 0)) := by
      rw [← hV, Circle.exp_arg]
    have hval : halfAxisMap L (sgn e) (Complex.arg (a : ℂ), (0 : ℂ)) =
        (Real.exp (L * Complex.arg (a : ℂ)) * sgn e, 0) := by
      simp [halfAxisMap]
    obtain ⟨-, h1, h2⟩ := haxis (Real.exp (L * Complex.arg (a : ℂ)) * sgn e)
      (mul_ne_zero (Real.exp_pos _).ne' fun h => by simpa [h] using hsgn e)
    rw [← hval] at h1 h2
    rw [hVa]
    refine ⟨h1, image_mono ?_ h2⟩
    exact sdiff_subset_sdiff_left (subset_iUnion (fun k => range (T (S.comp k))) 1)
  · obtain ⟨h1, h2, h3, h4⟩ := hcoreVal e a w he0 hw0 hw
    fin_cases e
    · exact absurd rfl he0
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  · rw [show (⋃ k, range (T (S.comp k))) = range (T (S.comp 1)) from Subset.antisymm
      (iUnion_subset fun k => by fin_cases k <;> simp [heq])
      (subset_iUnion (fun k => range (T (S.comp k))) 1)]
    refine hcov.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    have h : ∀ e, 0 < sgn e * x → V e (Circle.exp (Real.log (sgn e * x) / L), 0) = J (x, 0) :=
      fun e he => by
      rw [hV, halfAxisMap, mul_div_cancel₀ _ hL.ne', Real.exp_log he]
      congr 1
      refine Prod.ext ?_ (smul_zero _)
      show sgn e * x * (sgn e * √(1 - ‖(0 : ℂ)‖ ^ 2)) = x
      rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
      linear_combination x * hsgn e
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact Or.inl ⟨_, h 1 (by simp [sgn]; exact hx)⟩
    · exact Or.inr ⟨_, h 2 (by simp [sgn]; exact hx)⟩
  · rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨a', h⟩
    have h' := (hapart 2 1 (a', 0) (a, 0) (by simp [hs]) (by simp [hs]) h).1
    simp only [sgn, if_true, if_neg (show (1 : Fin 3) ≠ 2 by decide)] at h'
    norm_num at h'

end SeibergWitten.TorsionSide.BallCut

end
