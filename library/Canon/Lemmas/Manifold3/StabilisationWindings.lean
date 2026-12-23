/-
Iterated stabilisations of the hemispheres with independent windings on the common surface.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Manifold3.Stabilisation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stabilising the hemispheres at separate places

The hemispheres of the three-sphere are stabilised at the places `(3 i, 0, 0)` of the equator, one
after the other.  The affine function `f i` of the ambient space vanishes on the circle through
the core of the `i`-th tube only, which lies inside the first piece, and on the meridians of the
tubes the functions wind independently.  So after `g` steps the common surface carries `g`
independent classes that come from the second piece.

## Main results

* `Manifold3.eq_zero_of_windings`: functions that wind independently on loops have no non-trivial
  monomial with a continuous logarithm.
* `Manifold3.exists_stabilisations_windings`: the stabilisations of the hemispheres and the
  functions.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

/-- If the functions `f i` have logarithms along loops `γ j`, closing up for `i ≠ j` and changing
by `2πi` for `i = j`, then only the trivial monomial in them has a continuous logarithm on a set
containing the loops. -/
theorem eq_zero_of_windings {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {S : Set X} {f : ι → X → ℂ} {γ : ι → ℝ → X} (hγ : ∀ j, Continuous (γ j))
    (hS : ∀ j t, γ j t ∈ S) (hloop : ∀ j, γ j (2 * Real.pi) = γ j 0) {L : ι → ι → ℝ → ℂ}
    (hL : ∀ j i, Continuous (L j i)) (hexp : ∀ j i t, Complex.exp (L j i t) = f i (γ j t))
    (hend : ∀ j i, L j i (2 * Real.pi) - L j i 0 =
      if i = j then 2 * Real.pi * Complex.I else 0)
    {n : ι → ℤ} {l : X → ℂ} (hl : ContinuousOn l S)
    (hle : ∀ x ∈ S, Complex.exp (l x) = ∏ i, f i x ^ n i) : n = 0 := by
  funext j
  set d : ℝ → ℂ := fun t => (l (γ j t) - ∑ i, (n i : ℂ) * L j i t) / (2 * Real.pi * Complex.I)
    with hd
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hdc : Continuous d :=
    ((hl.comp_continuous (hγ j) (hS j)).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hL j i))).div_const _
  have hint : ∀ t, ∃ m : ℤ, d t = m := fun t => by
    have h : Complex.exp (l (γ j t)) = Complex.exp (∑ i, (n i : ℂ) * L j i t) := by
      rw [hle _ (hS j t), Complex.exp_sum]
      simp only [Complex.exp_int_mul, hexp]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    exact ⟨m, by simp only [hd]; rw [hm, add_sub_cancel_left, mul_div_cancel_right₀ _ hI]⟩
  have hconst : d (2 * Real.pi) = d 0 := by
    set k : ℝ → ℤ := fun t => (hint t).choose
    have hk : ∀ t, d t = k t := fun t => (hint t).choose_spec
    have hkc : Continuous k := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      convert Complex.continuous_re.comp hdc using 1
      funext t
      simp [hk t]
    rw [hk, hk, PreconnectedSpace.constant inferInstance hkc (x := 2 * Real.pi) (y := 0)]
  simp only [hd, div_left_inj' hI, hloop, sub_right_inj] at hconst
  have h2 := sub_eq_zero.2 hconst
  rw [← Finset.sum_sub_distrib] at h2
  simp only [← mul_sub, hend, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_eq_zero, Int.cast_eq_zero] at h2
  exact h2.resolve_right (by simp [Real.pi_ne_zero])

/-- Four-dimensional Euclidean space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The quarter turn of the last two coordinates. -/
private def backTurn : Circle := ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The quarter turn as an isometry. -/
private def turn : E4 ≃ₗᵢ[ℝ] E4 :=
  Manifold.rotLastTwo backTurn

/-- Space inside the unit ball about `(3 i, 0, 0)`, seen on the equator of the sphere. -/
private def place (i : ℕ) (q : E3) : S3 :=
  Manifold.sphereEquiv turn (Knot.stereoInv
    (OpenPartialHomeomorph.univBall (!₂[3 * (i : ℝ), 0, 0] : E3) 1 q))

/-- The coordinates of the image of space before it is shrunk. -/
private theorem turn_stereoInv (x : E3) :
    (Manifold.sphereEquiv turn (Knot.stereoInv x) : E4) =
      !₂[2 * x 0 / (‖x‖ ^ 2 + 1), 2 * x 1 / (‖x‖ ^ 2 + 1), (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1),
        -(2 * x 2 / (‖x‖ ^ 2 + 1))] := by
  ext k
  simp only [turn, Manifold.coe_sphereEquiv]
  fin_cases k
  · show Manifold.rotLastTwo _ _ 0 = _
    rw [Manifold.rotLastTwo_apply_zero, Knot.stereoInv_apply]
    simp
  · show Manifold.rotLastTwo _ _ 1 = _
    rw [Manifold.rotLastTwo_apply_one, Knot.stereoInv_apply]
    simp
  · show Manifold.rotLastTwo _ _ 2 = _
    rw [Manifold.rotLastTwo_apply_two, Knot.stereoInv_apply]
    simp [backTurn]
  · show Manifold.rotLastTwo _ _ 3 = _
    rw [Manifold.rotLastTwo_apply_three, Knot.stereoInv_apply]
    simp [backTurn]

/-- The point of space that a point of a chart comes from, in coordinates. -/
private theorem univBall_apply_coord (i : ℕ) (q : E3) :
    OpenPartialHomeomorph.univBall (!₂[3 * (i : ℝ), 0, 0] : E3) 1 q =
      !₂[3 * (i : ℝ) + (√(1 + ‖q‖ ^ 2))⁻¹ * q 0, (√(1 + ‖q‖ ^ 2))⁻¹ * q 1,
        (√(1 + ‖q‖ ^ 2))⁻¹ * q 2] := by
  ext k
  fin_cases k <;> simp [OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall_apply, add_comm]

/-- The charts at the places are open smooth charts. -/
private theorem place_spec (i : ℕ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (place i) ∧ Function.Injective (place i) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  set b := OpenPartialHomeomorph.univBall (!₂[3 * (i : ℝ), 0, 0] : E3) 1
  have hs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨fun q => ?_, fun a c h => b.injOn (hs ▸ mem_univ a) (hs ▸ mem_univ c)
    (Knot.stereoInv_injective ((Manifold.sphereEquiv turn).injective h))⟩
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b q :=
    ⟨{ toPartialEquiv := b.toPartialEquiv
       open_source := b.open_source
       open_target := b.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := (OpenPartialHomeomorph.univBall_target
         (!₂[3 * (i : ℝ), 0, 0] : E3) one_pos) ▸
           OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      hs ▸ mem_univ q, fun _ _ => rfl⟩
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Knot.stereoInv (b q) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
      (Knot.mfderiv_stereoInv_bijective _)
  let d : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := Manifold.sphereEquiv turn
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  exact IsLocalDiffeomorphAt.comp (𝓡 3) S3 (IsLocalDiffeomorphAt.comp (𝓡 3) S3 h1 h2)
    (d.isLocalDiffeomorph _)

/-- At each place the upper hemisphere is the lower half-space. -/
private theorem place_mem_upper (i : ℕ) (q : E3) :
    0 ≤ (place i q : E4) 3 ↔ q 2 ≤ 0 := by
  rw [place, turn_stereoInv, univBall_apply_coord]
  simp only [Matrix.cons_val]
  rw [← neg_div, le_div_iff₀ (by positivity), zero_mul]
  have hp : 0 < (√(1 + ‖q‖ ^ 2))⁻¹ := by positivity
  constructor <;> intro h <;> nlinarith

/-- Different places are disjoint. -/
private theorem place_ne {i j : ℕ} (hij : i ≠ j) (p q : E3) : place i p ≠ place j q := by
  intro h
  have e := Knot.stereoInv_injective ((Manifold.sphereEquiv turn).injective h)
  rw [univBall_apply_coord, univBall_apply_coord] at e
  have h0 := congrArg (fun v : E3 => v 0) e
  simp at h0
  have hb : ∀ v : E3, |(√(1 + ‖v‖ ^ 2))⁻¹ * v 0| < 1 := fun v => by
    have hr : (0 : ℝ) < √(1 + ‖v‖ ^ 2) := by positivity
    rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq_abs, Knot.norm_sq_eq_sum_three]
    nlinarith
  have hp := abs_lt.1 (hb p)
  have hq := abs_lt.1 (hb q)
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
    linarith [hp.1, hp.2, hq.1, hq.2]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
    linarith [hp.1, hp.2, hq.1, hq.2]

/-- The affine function vanishing on the circle through the core of the `i`-th tube. -/
private def wind (i : ℕ) (x : S3) : ℂ :=
  (((1 + (x : E4) 2) / 2 - 3 * (i : ℝ) * (x : E4) 0 +
      ((3 * (i : ℝ)) ^ 2 - 1 / 2) * (1 - (x : E4) 2) / 2 : ℝ) : ℂ) +
    (((x : E4) 1 / 2 : ℝ) : ℂ) * Complex.I

/-- The function on the chart before it is shrunk. -/
private theorem wind_turn_stereoInv (i : ℕ) (x : E3) :
    wind i (Manifold.sphereEquiv turn (Knot.stereoInv x)) =
      ((((x 0 - 3 * (i : ℝ)) ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 / 2) / (‖x‖ ^ 2 + 1) : ℝ) : ℂ) +
        ((x 1 / (‖x‖ ^ 2 + 1) : ℝ) : ℂ) * Complex.I := by
  have hn := Knot.norm_sq_eq_sum_three x
  have hD : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [wind, turn_stereoInv]
  simp only [Matrix.cons_val]
  congr 2
  · field_simp
    linear_combination 4 * hn
  · congr 1
    ring

/-- A meridian of the standard tube, pushed out by `e`. -/
private def meridian (e t : ℝ) : E3 :=
  !₂[0, (1 + e) * Real.sin t / 4, √(1 + (1 + e) * Real.cos t / 4)]

/-- The meridians lie high and on a level set of the tube function. -/
private theorem meridian_spec {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    1 / 16 ≤ meridian e t 2 ∧ stabilisationTube (meridian e t) = ((1 + e) ^ 2 - 1) / 16 := by
  obtain ⟨h0, h1⟩ := he
  have hb : 1 / 2 ≤ 1 + (1 + e) * Real.cos t / 4 := by
    nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]
  constructor
  · simp [meridian]
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  · simp [meridian, stabilisationTube]
    rw [Real.sq_sqrt (by linarith)]
    linear_combination ((1 + e) ^ 2 / 16) * Real.sin_sq_add_cos_sq t

/-- On the meridian of its own tube the function winds once, on the others not at all. -/
private theorem exists_log (i j : ℕ) : ∃ L : ℝ → ℂ, Continuous L ∧
    (∀ t, Complex.exp (L t) = wind i (place j (meridian 0 t))) ∧
    L (2 * Real.pi) - L 0 = if i = j then 2 * Real.pi * Complex.I else 0 := by
  set F : ℝ → ℂ := fun t => wind i (place j (meridian 0 t)) with hF
  have hFc : Continuous F := by
    have hw : Continuous (wind i) := by unfold wind; fun_prop
    refine hw.comp ((place_spec j).1.contMDiff.continuous.comp ?_)
    unfold meridian
    fun_prop
  have hper : F (2 * Real.pi) = F 0 := by simp [hF, meridian]
  suffices h : ∀ k : ℂ, (k = if i = j then Complex.I else 0) →
      ∀ t, F t * Complex.exp (-(k * t)) ∈ Complex.slitPlane by
    set k : ℂ := if i = j then Complex.I else 0 with hk
    have hs := h k hk
    refine ⟨fun t => k * t + Complex.log (F t * Complex.exp (-(k * t))),
      (continuous_const.mul Complex.continuous_ofReal).add ((hFc.mul (by fun_prop)).clog hs),
      fun t => ?_, ?_⟩
    · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs t)), mul_left_comm,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · have hp : Complex.exp (-(k * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
        rw [hk]
        split_ifs
        · rw [Complex.exp_neg, inv_eq_one]
          convert Complex.exp_two_pi_mul_I using 2
          push_cast
          ring
        · simp
      simp only [hper, hp, mul_one, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
      rw [hk]
      split_ifs <;> push_cast <;> ring
  intro k hk t
  refine Or.inl ?_
  set q := meridian 0 t with hq
  have hb : (0 : ℝ) ≤ 1 + 1 * Real.cos t / 4 := by linarith [Real.neg_one_le_cos t]
  have hqn : ‖q‖ ^ 2 = 1 + Real.cos t / 4 + Real.sin t ^ 2 / 16 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp [hq, meridian]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hq0 : q 0 = 0 := by simp [hq, meridian]
  have hq1 : q 1 = Real.sin t / 4 := by simp [hq, meridian]
  have hq2 : q 2 ^ 2 = 1 + Real.cos t / 4 := by
    simp [hq, meridian]
    rw [Real.sq_sqrt (by linarith)]
  have hFt : F t = _ := wind_turn_stereoInv i _
  rw [hFt, univBall_apply_coord, ← hq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hq0, mul_zero, add_zero]
  set s := (√(1 + ‖q‖ ^ 2))⁻¹ with hs
  have hspos : 0 < s := by positivity
  have hs2 : s ^ 2 * (1 + ‖q‖ ^ 2) = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hsle : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [norm_nonneg q]))
  set D := ‖(!₂[3 * (j : ℝ), s * q 1, s * q 2] : E3)‖ ^ 2 + 1
  have hD : 0 < D := by positivity
  by_cases hij : i = j
  · rw [if_pos hij] at hk
    subst hk hij
    have he : (Complex.exp (-(Complex.I * t))) =
        ((Real.cos t : ℝ) : ℂ) - ((Real.sin t : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * t) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [sub_eq_add_neg]
    simp only [he, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    have key : 0 < (s * q 1) ^ 2 * Real.cos t + (s * q 2) ^ 2 * Real.cos t -
        Real.cos t / 2 + s * q 1 * Real.sin t := by
      have e : (s * q 1) ^ 2 + (s * q 2) ^ 2 - 1 / 2 =
          s ^ 2 * ((Real.cos t / 4 + Real.sin t ^ 2 / 16) / 2) := by
        have hs3 := hs2
        rw [hqn] at hs3
        rw [mul_pow, mul_pow, hq1, hq2]
        linear_combination (1 / 2 : ℝ) * hs3
      have : 0 < s ^ 2 * ((Real.cos t / 4 + Real.sin t ^ 2 / 16) / 2 * Real.cos t +
          Real.sin t ^ 2 / 4) := by
        refine mul_pos (by positivity) ?_
        nlinarith [Real.sin_sq_add_cos_sq t, Real.neg_one_le_cos t, sq_nonneg (Real.sin t)]
      have hid : (s * q 1) ^ 2 * Real.cos t + (s * q 2) ^ 2 * Real.cos t - Real.cos t / 2 +
          s * q 1 * Real.sin t =
          s ^ 2 * ((Real.cos t / 4 + Real.sin t ^ 2 / 16) / 2 * Real.cos t +
            Real.sin t ^ 2 / 4) + s * (1 - s) * (Real.sin t ^ 2 / 4) := by
        linear_combination Real.cos t * e + s * Real.sin t * hq1
      have : 0 ≤ s * (1 - s) * (Real.sin t ^ 2 / 4) :=
        mul_nonneg (mul_nonneg hspos.le (sub_nonneg.2 hsle)) (by positivity)
      linarith
    refine lt_of_lt_of_eq (div_pos key hD) ?_
    simp only [D]
    ring
  · rw [if_neg hij] at hk
    subst hk
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero]
    refine div_pos ?_ hD
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      exact_mod_cast Int.one_le_abs (z := (i : ℤ) - j) (sub_ne_zero.2 (Int.natCast_inj.not.2 hij))
    nlinarith [sq_abs ((i : ℝ) - j), sq_nonneg (s * q 1), sq_nonneg (s * q 2)]

/-- There are an infinite sequence of stabilisations of the hemispheres and complex functions `f i`
on the sphere such that, after `g` steps, the first `g` functions have no zero on the second piece
and no non-trivial monomial in them has a continuous logarithm on the common surface: the surface
has at least `g` independent one-dimensional classes coming from the second piece. -/
theorem exists_stabilisations_windings :
    ∃ (K₁ K₂ : ℕ → Set S3) (f : ℕ → S3 → ℂ),
      K₁ 0 = {x : S3 | 0 ≤ (x : E4) 3} ∧ K₂ 0 = {x : S3 | (x : E4) 3 ≤ 0} ∧
      (∀ n, IsStabilisation (K₁ n) (K₂ n) (K₁ (n + 1)) (K₂ (n + 1))) ∧
      (∀ i, Continuous (f i)) ∧ ∀ g,
        (∀ i < g, ∀ x ∈ K₂ g, f i x ≠ 0) ∧
        ∀ n : Fin g → ℤ, (∃ l : S3 → ℂ, ContinuousOn l (K₁ g ∩ K₂ g) ∧
          ∀ x ∈ K₁ g ∩ K₂ g, Complex.exp (l x) = ∏ i : Fin g, f i x ^ n i) → n = 0 := by
  set χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (16 * s) with hχdef
  have hχ : ∀ s, 1 / 16 ≤ s → χ s = 0 := fun s hs => by
    simp [hχdef, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 16 * s by linarith)]
  set U : Set S3 := {x | 0 ≤ (x : E4) 3}
  set K : ℕ → Set S3 := fun n => U ∪ ⋃ i < n, place i '' stabilisationModel χ with hK
  have hU : ∀ i, place i ⁻¹' U = {q | q 2 ≤ 0} := fun i => ext fun q => place_mem_upper i q
  have h0 : closure Uᶜ = {x : S3 | (x : E4) 3 ≤ 0} := by
    have hs : IsSmoothHeegaardSplitting 0 U {x : S3 | (x : E4) 3 ≤ 0} := by
      simpa [U, EuclideanSpace.inner_single_right] using
        isSmoothHeegaardSplitting_hemispheres
          (⟨EuclideanSpace.single 3 1, by simp⟩ : S3)
    have hUc : IsClosed U := isClosed_le continuous_const (by fun_prop)
    refine Subset.antisymm (closure_minimal (fun x (hx : ¬ 0 ≤ (x : E4) 3) => (not_le.1 hx).le)
      (isClosed_le (by fun_prop) continuous_const)) fun x hx => ?_
    by_cases hxU : x ∈ U
    · have : x ∈ frontier U := hs.inter_eq_frontier_fst ▸ ⟨hxU, hx⟩
      rw [closure_compl]
      exact this.2
    · exact subset_closure hxU
  have hsucc : ∀ n, K (n + 1) = K n ∪ place n '' stabilisationModel χ := fun n => by
    rw [hK]
    simp only [biUnion_lt_succ, union_assoc]
  have hfree : ∀ n, place n ⁻¹' K n = {q | q 2 ≤ 0} ∧
      place n ⁻¹' closure (K n)ᶜ = {q | 0 ≤ q 2} := fun n => by
    have h1 : place n ⁻¹' K n = {q | q 2 ≤ 0} := by
      rw [← hU n]
      ext q
      refine ⟨?_, Or.inl⟩
      rintro (h | h)
      · exact h
      · obtain ⟨i, hi, r, -, hr⟩ := mem_iUnion₂.1 h
        exact absurd hr (place_ne hi.ne r q)
    refine ⟨h1, ?_⟩
    rw [(place_spec n).1.isOpenMap.preimage_closure_eq_closure_preimage
      (place_spec n).1.contMDiff.continuous, preimage_compl, h1]
    have ho : IsOpenMap fun q : E3 => q 2 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).isOpenMap fun z =>
        ⟨EuclideanSpace.single 2 z, by simp⟩
    have hc : {q : E3 | q 2 ≤ 0}ᶜ = (fun q : E3 => q 2) ⁻¹' Ioi 0 := by
      ext q
      simp
    rw [hc, ← ho.preimage_closure_eq_closure_preimage (by fun_prop), closure_Ioi]
    rfl
  refine ⟨K, fun n => closure (K n)ᶜ, wind, by simp [hK], by simp [hK, h0], fun n =>
    ⟨place n, χ, contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)), fun a b hab =>
        sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _,
      by simp [hχdef], hχ, (place_spec n).1, (place_spec n).2, (hfree n).1, (hfree n).2,
      hsucc n, rfl⟩,
    fun i => by unfold wind; fun_prop, fun g => ⟨fun i hi x hx hw => ?_, ?_⟩⟩
  · -- the zero circle of `wind i` lies in the interior of the first piece
    dsimp only at hx
    rw [closure_compl] at hx
    refine hx ?_
    rcases lt_or_ge 0 ((x : E4) 3) with h3 | h3
    · exact interior_maximal (t := {y : S3 | 0 < (y : E4) 3})
        (fun y hy => Or.inl (show 0 ≤ (y : E4) 3 from le_of_lt hy))
        (isOpen_lt continuous_const (by fun_prop)) h3
    obtain ⟨y, rfl⟩ := (Manifold.sphereEquiv turn).surjective x
    have hy : (y : E4) 3 ≠ 1 := by
      intro hy1
      have hn := Knot.norm_sq_eq_sum_four (y : E4)
      rw [norm_eq_of_mem_sphere y, hy1] at hn
      have h0' : (y : E4) 0 = 0 := by nlinarith
      have h1' : (y : E4) 1 = 0 := by nlinarith
      have h2' : (y : E4) 2 = 0 := by nlinarith
      have := congrArg Complex.re hw
      simp only [wind, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re] at this
      simp [turn] at this
      simp [backTurn, hy1, h0', h2'] at this
    obtain ⟨z, rfl⟩ := (Knot.range_stereoInv ▸ hy : y ∈ range Knot.stereoInv)
    rw [wind_turn_stereoInv] at hw
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    have hD : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
      sub_zero, add_zero, zero_add, mul_one, div_eq_zero_iff, hD, or_false] at hre him
    have hz2 : 0 ≤ z 2 := by
      rw [turn_stereoInv] at h3
      simp at h3
      have := div_nonneg_iff.1 h3
      rcases this with ⟨a, -⟩ | ⟨-, b⟩
      · linarith
      · nlinarith [norm_nonneg z]
    set q : E3 := √2 • !₂[z 0 - 3 * (i : ℝ), z 1, z 2]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hq : ‖q‖ ^ 2 = 1 := by
      rw [Knot.norm_sq_eq_sum_three]
      simp [q]
      rw [him]
      rw [him] at hre
      linear_combination ((z 0 - 3 * (i : ℝ)) ^ 2 + z 2 ^ 2) * h2 + 2 * hre
    have hqz : place i q = Manifold.sphereEquiv turn (Knot.stereoInv z) := by
      rw [place, univBall_apply_coord, hq]
      congr 2
      ext k
      fin_cases k <;> simp [q, one_add_one_eq_two]
    refine interior_mono (s := place i '' stabilisationModel χ)
      (subset_union_of_subset_right (subset_biUnion_of_mem (u := fun i =>
        place i '' stabilisationModel χ) (show i ∈ {k | k < g} from hi)) _)
      ((place_spec i).1.isOpenMap.image_interior_subset _ ⟨q, ?_, hqz⟩)
    refine interior_maximal (fun p (hp : stabilisationTube p < 0) => Or.inr (Or.inl hp.le))
      (isOpen_lt (show Continuous stabilisationTube by unfold stabilisationTube; fun_prop)
        continuous_const) ?_
    show stabilisationTube q < 0
    have hq1 : q 1 = 0 := by simp [q, him]
    rw [Knot.norm_sq_eq_sum_three, hq1] at hq
    simp [stabilisationTube, hq1]
    rw [show q 0 ^ 2 + q 2 ^ 2 = 1 by linarith]
    norm_num
  · -- the meridians of the first `g` tubes lie on the common surface
    rintro n ⟨l, hl, hle⟩
    choose L hLc hLe hLend using exists_log
    refine eq_zero_of_windings (γ := fun j : Fin g => fun t => place j (meridian 0 t))
      (fun j => (place_spec j).1.contMDiff.continuous.comp (by unfold meridian; fun_prop))
      (fun j t => ?_) (fun j => by simp [meridian]) (L := fun j i => L i j) (fun j i => hLc _ _)
      (fun j i t => hLe _ _ t) (fun j i => ?_) hl hle
    · have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      refine ⟨Or.inr (mem_biUnion j.isLt ⟨_, Or.inr (Or.inl ?_), rfl⟩), ?_⟩
      · rw [(meridian_spec h01 t).2]
        norm_num
      refine mem_closure_of_tendsto (b := Filter.atTop)
        (f := fun m : ℕ => place j (meridian (1 / ((m : ℝ) + 1)) t)) ?_ ?_
      · have hgc : Continuous fun e : ℝ => place j (meridian e t) :=
          (place_spec j).1.contMDiff.continuous.comp (by unfold meridian; fun_prop)
        exact (hgc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine Filter.Eventually.of_forall fun m => ?_
      have he0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have he1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      generalize 1 / ((m : ℝ) + 1) = e at he0 he1 ⊢
      obtain ⟨hz, ht⟩ := meridian_spec ⟨he0.le, he1⟩ t
      have hv : 0 < stabilisationTube (meridian e t) := by rw [ht]; nlinarith
      rintro (h | h)
      · have : meridian e t ∈ place j ⁻¹' U := h
        rw [hU, mem_ofPred_eq] at this
        linarith
      obtain ⟨i, -, r, hr, hre⟩ := mem_iUnion₂.1 h
      obtain rfl : i = j := by_contra fun hne => place_ne hne _ _ hre
      rw [(place_spec _).2 hre] at hr
      rcases hr with e' | e' | e'
      · linarith
      · linarith
      · rw [hχ _ (by linarith)] at e'
        nlinarith
    · simpa [Fin.val_inj] using hLend i j

end Manifold3

end
