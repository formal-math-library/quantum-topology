import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Doubles of discs with round holes

For a round disc in the plane less finitely many round holes, the product `Φ` of the squared
distances to the circles, signed to be positive on the domain, gives the function `z² / 2 - Φ` on
space. It has no critical zero, and its zero set is the double of the domain: a compact surface
with one handle for each hole.

## Main definitions

* `HoledDisc g`: a disc with `g` holes and a direction in which the holes do not overlap;
* `HoledDisc.potential`, `HoledDisc.regularFunction`.

## Main results

* `HoledDisc.potential_pos_iff`, `HoledDisc.potential_nonneg_iff`;
* `HoledDisc.isBounded_zeroSet`.
-/

noncomputable section

open Set Function Metric
open scoped ContDiff ComplexConjugate

namespace Canon

/-- A round disc about the origin, `g` round holes strictly inside it and a direction in which
the shadows of the holes are disjoint. -/
structure HoledDisc (g : ℕ) where
  /-- The radius of the disc. -/
  radius : ℝ
  /-- The centres of the holes. -/
  centre : Fin g → ℂ
  /-- The radii of the holes. -/
  holeRadius : Fin g → ℝ
  /-- The direction. -/
  dir : ℂ
  radius_pos : 0 < radius
  norm_dir : ‖dir‖ = 1
  holeRadius_pos : ∀ k, 0 < holeRadius k
  norm_centre_add_lt : ∀ k, ‖centre k‖ + holeRadius k < radius
  spread : ∀ k l, k ≠ l →
    holeRadius k + holeRadius l < |((centre k - centre l) * conj dir).im|

namespace HoledDisc

/-- The vertical projection to the complex plane. -/
def planar : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

/-- The point over `p` at height `z`. -/
def spacePoint (p : ℂ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.re, p.im, z]

/-- The real part of the projection is the first coordinate. -/
@[simp] theorem planar_re (x : EuclideanSpace ℝ (Fin 3)) : (planar x).re = x 0 := by
  simp [planar]

/-- The imaginary part of the projection is the second coordinate. -/
@[simp] theorem planar_im (x : EuclideanSpace ℝ (Fin 3)) : (planar x).im = x 1 := by
  simp [planar]

/-- The point over `p` projects to `p`. -/
@[simp] theorem planar_spacePoint (p : ℂ) (z : ℝ) : planar (spacePoint p z) = p := by
  apply Complex.ext <;> simp [spacePoint]

/-- The point over `p` at height `z` has height `z`. -/
@[simp] theorem spacePoint_two (p : ℂ) (z : ℝ) : spacePoint p z 2 = z := by
  simp [spacePoint]

/-- A point lies over its projection at its height. -/
@[simp] theorem spacePoint_planar (x : EuclideanSpace ℝ (Fin 3)) :
    spacePoint (planar x) (x 2) = x := by
  ext i
  fin_cases i <;> simp [spacePoint]

/-- Lifting is smooth. -/
theorem contDiff_spacePoint : ContDiff ℝ ∞ fun q : ℂ × ℝ => spacePoint q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [spacePoint]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact contDiff_snd

variable {g : ℕ} (D : HoledDisc g)

/-- The holes are apart. -/
theorem holeRadius_add_lt_norm {k l : Fin g} (h : k ≠ l) :
    D.holeRadius k + D.holeRadius l < ‖D.centre k - D.centre l‖ :=
  (D.spread k l h).trans_le <| (Complex.abs_im_le_norm _).trans_eq <| by
    rw [norm_mul, RCLike.norm_conj, D.norm_dir, mul_one]

/-- The factor of the outer circle (`none`) or of a hole. -/
def factor : Option (Fin g) → ℂ → ℝ
  | none, p => D.radius ^ 2 - ‖p‖ ^ 2
  | some k, p => ‖p - D.centre k‖ ^ 2 - D.holeRadius k ^ 2

/-- The product of the factors, positive exactly inside the domain. -/
def potential (p : ℂ) : ℝ := ∏ o, D.factor o p

/-- Each factor is smooth. -/
theorem contDiff_factor (o : Option (Fin g)) : ContDiff ℝ ∞ (D.factor o) := by
  rcases o with _ | k
  · exact contDiff_const.sub (contDiff_norm_sq ℝ)
  · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const

/-- The potential is smooth. -/
theorem contDiff_potential : ContDiff ℝ ∞ D.potential :=
  contDiff_prod fun o _ => D.contDiff_factor o

/-- A point is outside at most one of the circles. -/
theorem factor_pos_of_nonpos {o o' : Option (Fin g)} (h : o ≠ o') {p : ℂ}
    (hp : D.factor o p ≤ 0) : 0 < D.factor o' p := by
  rcases o with _ | k <;> rcases o' with _ | l
  · exact absurd rfl h
  · have h0 : D.radius ≤ ‖p‖ := by
      have := D.radius_pos
      simp only [factor] at hp
      nlinarith [norm_nonneg p]
    have h1 : D.holeRadius l < ‖p - D.centre l‖ := by
      linarith [norm_sub_norm_le p (D.centre l), D.norm_centre_add_lt l]
    simp only [factor]
    nlinarith [D.holeRadius_pos l]
  · have h0 : ‖p - D.centre k‖ ≤ D.holeRadius k := by
      have := D.holeRadius_pos k
      simp only [factor] at hp
      nlinarith [norm_nonneg (p - D.centre k)]
    have h1 : ‖p‖ < D.radius := by
      linarith [norm_sub_norm_le p (D.centre k), D.norm_centre_add_lt k]
    simp only [factor]
    nlinarith [norm_nonneg p]
  · have hkl : k ≠ l := fun e => h (congrArg some e)
    have h0 : ‖p - D.centre k‖ ≤ D.holeRadius k := by
      have := D.holeRadius_pos k
      simp only [factor] at hp
      nlinarith [norm_nonneg (p - D.centre k)]
    have h1 : D.holeRadius l < ‖p - D.centre l‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (D.centre k) p (D.centre l)
      rw [norm_sub_rev (D.centre k) p] at this
      linarith [D.holeRadius_add_lt_norm hkl]
    simp only [factor]
    nlinarith [D.holeRadius_pos l]

/-- The factor left when one is split off is positive where that one is not. -/
theorem prod_erase_pos [DecidableEq (Option (Fin g))] {o : Option (Fin g)} {p : ℂ}
    (hp : D.factor o p ≤ 0) : 0 < ∏ o' ∈ Finset.univ.erase o, D.factor o' p :=
  Finset.prod_pos fun _ ho => D.factor_pos_of_nonpos (Finset.ne_of_mem_erase ho).symm hp

/-- The potential is positive where all factors are. -/
theorem potential_pos_iff_factor {p : ℂ} : 0 < D.potential p ↔ ∀ o, 0 < D.factor o p := by
  classical
  refine ⟨fun h o => ?_, fun h => Finset.prod_pos fun o _ => h o⟩
  by_contra ho
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ho) (D.prod_erase_pos (not_lt.1 ho)).le
  rw [Finset.mul_prod_erase _ (fun o' => D.factor o' p) (Finset.mem_univ o)] at this
  exact this.not_gt h

/-- The potential is not negative where no factor is. -/
theorem potential_nonneg_iff_factor {p : ℂ} : 0 ≤ D.potential p ↔ ∀ o, 0 ≤ D.factor o p := by
  classical
  refine ⟨fun h o => ?_, fun h => Finset.prod_nonneg fun o _ => h o⟩
  by_contra ho
  have := mul_neg_of_neg_of_pos (not_le.1 ho) (D.prod_erase_pos (not_le.1 ho).le)
  rw [Finset.mul_prod_erase _ (fun o' => D.factor o' p) (Finset.mem_univ o)] at this
  exact this.not_ge h

/-- The potential is positive inside the domain. -/
theorem potential_pos_iff {p : ℂ} :
    0 < D.potential p ↔ ‖p‖ < D.radius ∧ ∀ k, D.holeRadius k < ‖p - D.centre k‖ := by
  rw [D.potential_pos_iff_factor, Option.forall]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · simp only [factor, sub_pos]
    exact pow_lt_pow_iff_left₀ (norm_nonneg p) D.radius_pos.le two_ne_zero
  · simp only [factor, sub_pos]
    exact pow_lt_pow_iff_left₀ (D.holeRadius_pos k).le (norm_nonneg _) two_ne_zero

/-- The potential is not negative on the domain. -/
theorem potential_nonneg_iff {p : ℂ} :
    0 ≤ D.potential p ↔ ‖p‖ ≤ D.radius ∧ ∀ k, D.holeRadius k ≤ ‖p - D.centre k‖ := by
  rw [D.potential_nonneg_iff_factor, Option.forall]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · simp only [factor, sub_nonneg]
    exact pow_le_pow_iff_left₀ (norm_nonneg p) D.radius_pos.le two_ne_zero
  · simp only [factor, sub_nonneg]
    exact pow_le_pow_iff_left₀ (D.holeRadius_pos k).le (norm_nonneg _) two_ne_zero

/-- The function whose zero set is the double of the domain. -/
def height (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 2 ^ 2 / 2 - D.potential (planar x)

/-- The function is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ D.height :=
  (((EuclideanSpace.proj (2 : Fin 3)).contDiff.pow 2).div_const 2).sub
    (D.contDiff_potential.comp planar.contDiff)

/-- The value at the point over `p` at height `z`. -/
@[simp] theorem height_spacePoint (p : ℂ) (z : ℝ) :
    D.height (spacePoint p z) = z ^ 2 / 2 - D.potential p := by
  simp [height]

/-- At a zero of the potential it changes to first order. -/
theorem exists_hasDerivAt_potential_ne_zero {p : ℂ} (hp : D.potential p = 0) :
    ∃ v : ℂ, ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (fun s : ℝ => D.potential (p + s • v)) a 0 := by
  classical
  obtain ⟨o, -, ho⟩ := Finset.prod_eq_zero_iff.1 hp
  obtain ⟨v, c, hc, hd⟩ : ∃ v : ℂ, ∃ c : ℝ, c ≠ 0 ∧
      HasDerivAt (fun s : ℝ => D.factor o (p + s • v)) c 0 := by
    rcases o with _ | k
    · have hne : p ≠ 0 := fun h => by
        simp [factor, h, D.radius_pos.ne'] at ho
      refine ⟨p, -(2 * ‖p‖ ^ 2), by simpa using hne, ?_⟩
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p).norm_sq.const_sub
        (D.radius ^ 2)
      simpa [factor] using h
    · have hne : p - D.centre k ≠ 0 := fun h => by
        simp [factor, h, (D.holeRadius_pos k).ne'] at ho
      refine ⟨p - D.centre k, 2 * ‖p - D.centre k‖ ^ 2, by simpa using hne, ?_⟩
      have h := ((((hasDerivAt_id (0 : ℝ)).smul_const (p - D.centre k)).const_add p).sub_const
        (D.centre k)).norm_sq.sub_const (D.holeRadius k ^ 2)
      simpa [factor] using h
  have hw : Differentiable ℝ fun s : ℝ => ∏ o' ∈ Finset.univ.erase o, D.factor o' (p + s • v) :=
    ((contDiff_prod fun o' _ => D.contDiff_factor o').comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable (by simp)
  refine ⟨v, c * ∏ o' ∈ Finset.univ.erase o, D.factor o' p,
    mul_ne_zero hc (D.prod_erase_pos ho.le).ne', ?_⟩
  have h := hd.mul (hw 0).hasDerivAt
  simp only [zero_smul, add_zero, ho, zero_mul] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ o)).symm

/-- The function has no critical zero. -/
theorem fderiv_height_ne_zero (x : EuclideanSpace ℝ (Fin 3)) (hx : D.height x = 0) :
    fderiv ℝ D.height x ≠ 0 := by
  intro h0
  have hline : ∀ v, ∀ a : ℝ, HasDerivAt (fun s : ℝ => D.height (x + s • v)) a 0 → a = 0 :=
    fun v a ha => by
      have h := ((D.contDiff_height.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x) (by simp))
      rw [h0] at h
      simpa using ha.unique h
  by_cases hz : x 2 = 0
  · have hp : D.potential (planar x) = 0 := by
      simp [height, hz] at hx
      linarith
    obtain ⟨v, a, ha, hd⟩ := D.exists_hasDerivAt_potential_ne_zero hp
    refine ha (neg_eq_zero.1 (hline (spacePoint v 0) (-a) ?_))
    have h := hd.const_sub (0 : ℝ)
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [height, hz, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]
  · refine hz (hline (spacePoint 0 1) (x 2) ?_)
    have h := (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2).div_const 2 |>.sub_const
      (D.potential (planar x))
    refine (h.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (by simp)
    simp [height, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]

/-- The function as a regular function. -/
def regularFunction : RegularFunction := ⟨D.height, D.contDiff_height, D.fderiv_height_ne_zero⟩

/-- The surface: the double of the domain. -/
abbrev Surface : Type := D.regularFunction.ZeroSet

/-- On the surface half the square of the height is the potential. -/
theorem potential_planar {x : EuclideanSpace ℝ (Fin 3)} (hx : D.height x = 0) :
    D.potential (planar x) = x 2 ^ 2 / 2 := (sub_eq_zero.1 hx).symm

/-- The surface is bounded. -/
theorem isBounded_zeroSet : Bornology.IsBounded {x | D.regularFunction.toFun x = 0} := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) D.radius).exists_bound_of_continuousOn
    D.contDiff_potential.continuous.continuousOn
  refine ((isCompact_closedBall (0 : ℂ) D.radius).prod (isCompact_Icc
    (a := -(|C| + 1)) (b := |C| + 1)) |>.image contDiff_spacePoint.continuous).isBounded.subset ?_
  intro x (hx : D.height x = 0)
  have hΦ := D.potential_planar hx
  have hp : ‖planar x‖ ≤ D.radius := (D.potential_nonneg_iff.1 (by rw [hΦ]; positivity)).1
  refine ⟨(planar x, x 2), ⟨mem_closedBall_zero_iff.2 hp, ?_⟩, spacePoint_planar x⟩
  have hb := hC _ (mem_closedBall_zero_iff.2 hp)
  rw [hΦ, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
  exact abs_le.1 (by nlinarith [sq_abs (x 2), abs_nonneg (x 2), le_abs_self C])

end HoledDisc

end Canon
