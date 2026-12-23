/-
Plane diagrams of the left- and right-handed trefoil, drawn from a `(2, 3)` torus curve.
-/
import Canon.Lemmas.Khovanov.PlaneCrossing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trefoils as torus curves

Fix a real number `c ≠ 0` and consider `t ↦ ((2 + cos 6πt) (cos 4πt, sin 4πt), c sin 6πt)`, a
closed curve of period `1` that goes round the origin twice.  Its projection to the plane has three
double points, `(1, √3)`, `(-2, 0)` and `(1, -√3)`.  They are reached at the parameters
`sP m = (2m + 1) / 12`, and the two parameters over one double point are half a period apart.  All
three crossings have the same sign, namely the opposite of the sign of `c`.

## Main definitions

* `Khovanov.PlaneDiagram.CableModelsLift.torFun`, `torus`: the parametrised curve, and the plane
  diagram it gives.
* `Khovanov.PlaneDiagram.CableModelsLift.negTrefoil`, `posTrefoil`: the cases `c = 1` and `c = -1`.

## Main results

* `Khovanov.PlaneDiagram.CableModelsLift.torus_crossings`, `torus_hasSign_iff`: where the crossings
  are, and which signs they carry.
-/

noncomputable section

namespace Khovanov.PlaneDiagram.CableModelsLift

open Set Real
open scoped ContDiff

/-! ### The parametrised curve -/

/-- The torus curve of type `(2, 3)`, with period `1` and its height scaled by `a`. -/
def torFun (a u : ℝ) : (ℝ × ℝ) × ℝ :=
  ⟨⟨(2 + cos (6 * π * u)) * cos (4 * π * u),
      (2 + cos (6 * π * u)) * sin (4 * π * u)⟩,
    a * sin (6 * π * u)⟩

/-- The parameters `(2k + 1) / 12`, at which the curve runs through its crossings one after
another. -/
def sP (k : ℕ) : ℝ :=
  (2 * k + 1) / 12

/-- The plane projection of the curve is continuous. -/
theorem continuous_torFun_fst (a : ℝ) :
    Continuous (fun u => (torFun a u).1) := by
  simp only [torFun]
  fun_prop

/-- The curve is invariant under integer shifts of the parameter. -/
theorem torFun_add_int (a u : ℝ) (n : ℤ) :
    torFun a (u + n) = torFun a u := by
  have hfour : 4 * π * (u + n) = 4 * π * u + ((2 * n : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  have hsix : 6 * π * (u + n) = 6 * π * u + ((3 * n : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  simp only [torFun, hfour, hsix, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- A shift by a half-integer negates `cos 6πu`. -/
theorem cos6_half (u : ℝ) (n : ℤ) :
    cos (6 * π * (u + 1 / 2 + n)) = -cos (6 * π * u) := by
  calc cos (6 * π * (u + 1 / 2 + n))
      = cos (6 * π * u + π + ((3 * n + 1 : ℤ) : ℝ) * (2 * π)) := by
        congr 1
        push_cast
        ring
    _ = -cos (6 * π * u) := by rw [cos_add_int_mul_two_pi, cos_add_pi]

/-- A shift by a half-integer negates `sin 6πu`, and with it the height. -/
theorem sin6_half (u : ℝ) (n : ℤ) :
    sin (6 * π * (u + 1 / 2 + n)) = -sin (6 * π * u) := by
  calc sin (6 * π * (u + 1 / 2 + n))
      = sin (6 * π * u + π + ((3 * n + 1 : ℤ) : ℝ) * (2 * π)) := by
        congr 1
        push_cast
        ring
    _ = -sin (6 * π * u) := by rw [sin_add_int_mul_two_pi, sin_add_pi]

/-- A shift by a half-integer does not change the direction of the polar angle `4πu`. -/
theorem angle_half (u : ℝ) (n : ℤ) :
    cos (4 * π * (u + 1 / 2 + n)) = cos (4 * π * u) ∧
      sin (4 * π * (u + 1 / 2 + n)) = sin (4 * π * u) := by
  have hturn : 4 * π * (u + 1 / 2 + n) = 4 * π * u + ((2 * n + 1 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  simp only [hturn, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, and_self]

/-- If two parameters project to the same point, their difference is an integer, or else it is a
half-integer and `cos 6πu` vanishes. -/
theorem torFun_proj_eq {c u v : ℝ}
    (huv : (torFun c u).1 = (torFun c v).1) :
    (∃ n : ℤ, v = u + n) ∨
      (cos (6 * π * u) = 0 ∧ ∃ n : ℤ, v = u + 1 / 2 + n) := by
  simp only [torFun, Prod.mk.injEq] at huv
  obtain ⟨hx, hy⟩ := huv
  have hradius : ∀ x : ℝ, 0 < 2 + cos x := fun x => by linarith [neg_one_le_cos x]
  have hu := hradius (6 * π * u)
  have hv := hradius (6 * π * v)
  -- the distances from the origin agree, first squared and then as they stand
  have hsq : (2 + cos (6 * π * u)) ^ 2 = (2 + cos (6 * π * v)) ^ 2 := by
    linear_combination
      ((2 + cos (6 * π * u)) * cos (4 * π * u) + (2 + cos (6 * π * v)) * cos (4 * π * v)) * hx +
      ((2 + cos (6 * π * u)) * sin (4 * π * u) + (2 + cos (6 * π * v)) * sin (4 * π * v)) * hy -
      (2 + cos (6 * π * u)) ^ 2 * sin_sq_add_cos_sq (4 * π * u) +
      (2 + cos (6 * π * v)) ^ 2 * sin_sq_add_cos_sq (4 * π * v)
  have hr : 2 + cos (6 * π * u) = 2 + cos (6 * π * v) :=
    (pow_left_inj₀ hu.le hv.le two_ne_zero).1 hsq
  rw [← hr] at hx hy
  -- hence the polar angles agree up to full turns
  have hcos : cos (4 * π * v) = cos (4 * π * u) := (mul_left_cancel₀ hu.ne' hx).symm
  have hsin : sin (4 * π * v) = sin (4 * π * u) := (mul_left_cancel₀ hu.ne' hy).symm
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have h4 : (4 : ℝ) * π ≠ 0 := by positivity
  have hdiff : v = u + j / 2 := mul_left_cancel₀ h4 (by linear_combination hj)
  rcases Int.even_or_odd' j with ⟨n, rfl | rfl⟩
  · left
    refine ⟨n, ?_⟩
    push_cast at hdiff
    linear_combination hdiff
  · right
    have hvn : v = u + 1 / 2 + n := by
      push_cast at hdiff
      linear_combination hdiff
    rw [hvn, cos6_half] at hr
    exact ⟨by linarith, n, hvn⟩

/-- A formula for the derivative of the plane projection. -/
theorem torFun_velocity (a v : ℝ) :
    deriv (fun w => (torFun a w).1) v =
      (-(6 * π) * sin (6 * π * v) * cos (4 * π * v)
          - (2 + cos (6 * π * v)) * (4 * π) * sin (4 * π * v),
        -(6 * π) * sin (6 * π * v) * sin (4 * π * v)
          + (2 + cos (6 * π * v)) * (4 * π) * cos (4 * π * v)) := by
  have hlin : ∀ b : ℝ, HasDerivAt (fun x : ℝ => b * x) b v := by
    intro b
    simpa using (hasDerivAt_id v).const_mul b
  have hrad := (hlin (6 * π)).cos.const_add 2
  have hcurve : HasDerivAt (fun w => (torFun a w).1) (_ : ℝ × ℝ) v :=
    HasDerivAt.prodMk (hrad.mul (hlin (4 * π)).cos) (hrad.mul (hlin (4 * π)).sin)
  rw [hcurve.deriv]
  ext <;> simp only <;> ring

/-- At a double point, the determinant formed by the two velocities is `-96π² sin 6πu`. -/
theorem torFun_det {c u : ℝ} (hu : cos (6 * π * u) = 0) (n : ℤ) :
    (deriv (fun w => (torFun c w).1) u).1 *
          (deriv (fun w => (torFun c w).1) (u + 1 / 2 + n)).2 -
        (deriv (fun w => (torFun c w).1) u).2 *
          (deriv (fun w => (torFun c w).1) (u + 1 / 2 + n)).1 =
      -96 * π ^ 2 * sin (6 * π * u) := by
  obtain ⟨hcos, hsin⟩ := angle_half u n
  simp only [torFun_velocity, cos6_half, sin6_half, hcos, hsin, hu]
  linear_combination
    -(96 * π ^ 2 * sin (6 * π * u)) * sin_sq_add_cos_sq (4 * π * u)

/-- Sine and cosine have no common zero. -/
theorem sin_ne_zero_of_cos_eq_zero {x : ℝ} (hx : cos x = 0) : sin x ≠ 0 := by
  intro hsin
  have hone := sin_sq_add_cos_sq x
  rw [hsin, hx] at hone
  norm_num at hone

/-- The two strands through a double point have different heights there. -/
theorem height_half_ne {a u : ℝ} (ha : a ≠ 0)
    (hu : cos (6 * π * u) = 0) (n : ℤ) :
    (torFun a u).2 ≠ (torFun a (u + 1 / 2 + n)).2 := by
  intro heq
  simp only [torFun, sin6_half] at heq
  have hzero : a * sin (6 * π * u) = 0 := by linarith
  exact mul_ne_zero ha (sin_ne_zero_of_cos_eq_zero hu) hzero

/-! ### The double points -/

/-- The set of the three double points of the projection. -/
def pts : Set (ℝ × ℝ) :=
  {(1, √3), (-2, 0), (1, -√3)}

/-- Each `sP k` is a zero of `cos 6πu`. -/
theorem cos_sP (k : ℕ) : cos (6 * π * sP k) = 0 := by
  rw [cos_eq_zero_iff]
  refine ⟨(k : ℤ), ?_⟩
  unfold sP
  push_cast
  ring

/-- At `sP k` the function `sin 6πu` takes the value `(-1) ^ k`. -/
theorem sin_sP (k : ℕ) :
    sin (6 * π * sP k) = (-1) ^ k := by
  have harg : 6 * π * sP k = π / 2 + k * π := by
    unfold sP
    ring
  rw [harg, sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

/-- Raising the index by three moves the parameter by half a period. -/
theorem sP_add_three (k : ℕ) :
    sP (k + 3) = sP k + 1 / 2 := by
  unfold sP
  push_cast
  ring

/-- Modulo integers, the zeros of `cos 6πu` are `sP 0, …, sP 5`. -/
theorem exists_eq_sP_add_int {u : ℝ}
    (hu : cos (6 * π * u) = 0) : ∃ k < 6, ∃ n : ℤ, u = sP k + n := by
  rcases cos_eq_zero_iff.mp hu with ⟨j, hj⟩
  have h6 : (6 : ℝ) * π ≠ 0 := by positivity
  have huj : u = (2 * j + 1) / 12 := mul_left_cancel₀ h6 (by linear_combination hj)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j (by norm_num : (6 : ℤ) ≠ 0))
  have hdiv : (j : ℝ) = 6 * ((j / 6 : ℤ) : ℝ) + r := by
    exact_mod_cast (by omega : j = 6 * (j / 6) + (r : ℤ))
  refine ⟨r, by omega, j / 6, ?_⟩
  unfold sP
  linear_combination huj + hdiv / 6

/-- From a zero of `cos 6πu`, half a period brings the projection back to the same point. -/
theorem torFun_fst_half {c u : ℝ}
    (hu : cos (6 * π * u) = 0) : (torFun c (u + 1 / 2)).1 = (torFun c u).1 := by
  have hrad := cos6_half u 0
  obtain ⟨hcos, hsin⟩ := angle_half u 0
  simp only [Int.cast_zero, add_zero] at hrad hcos hsin
  simp only [torFun, hrad, hcos, hsin, hu, neg_zero]

/-- For `k < 6`, the double point at `sP k` depends only on `k` modulo three. -/
theorem torFun_sP_mod (a : ℝ) {k : ℕ} (hk : k < 6) :
    (torFun a (sP k)).1 = (torFun a (sP (k % 3))).1 := by
  by_cases hlt : k < 3
  · rw [Nat.mod_eq_of_lt hlt]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hmod : (j + 3) % 3 = j := by omega
    rw [hmod, sP_add_three, torFun_fst_half (cos_sP j)]

/-- The parameter `sP 0` lies over `(1, √3)`. -/
theorem torFun_sP_zero (a : ℝ) :
    (torFun a (sP 0)).1 = (1, √3) := by
  have harg : 4 * π * sP 0 = π / 3 := by
    unfold sP
    push_cast
    ring
  simp only [torFun, cos_sP, harg, cos_pi_div_three, sin_pi_div_three, Prod.mk.injEq]
  constructor <;> ring

/-- The parameter `sP 1` lies over `(-2, 0)`. -/
theorem torFun_sP_one (a : ℝ) :
    (torFun a (sP 1)).1 = (-2, 0) := by
  have harg : 4 * π * sP 1 = π := by
    unfold sP
    push_cast
    ring
  simp only [torFun, cos_sP, harg, cos_pi, sin_pi, Prod.mk.injEq]
  constructor <;> norm_num

/-- The parameter `sP 2` lies over `(1, -√3)`. -/
theorem torFun_sP_two (a : ℝ) :
    (torFun a (sP 2)).1 = (1, -√3) := by
  have harg : 4 * π * sP 2 = 2 * π - π / 3 := by
    unfold sP
    push_cast
    ring
  simp only [torFun, cos_sP, harg, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three,
    sin_pi_div_three, Prod.mk.injEq]
  constructor <;> ring

/-- Every zero of `cos 6πu` projects into `pts`. -/
theorem torFun_mem_pts {c u : ℝ}
    (hu : cos (6 * π * u) = 0) : (torFun c u).1 ∈ pts := by
  rcases exists_eq_sP_add_int hu with ⟨k, hk, n, rfl⟩
  rw [torFun_add_int, torFun_sP_mod c hk]
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with hr | hr | hr
  · simp [hr, pts, torFun_sP_zero]
  · simp [hr, pts, torFun_sP_one]
  · simp [hr, pts, torFun_sP_two]

/-! ### The plane diagram -/

/-- The one-component plane diagram traced by `torFun a`. -/
def torus (a : ℝ) (ha : a ≠ 0) : PlaneDiagram where
  n := 1
  toFun _ := torFun a
  smooth _ := by
    unfold torFun
    fun_prop
  periodic _ u := by
    simpa using torFun_add_int a u 1
  eq i j u v huv := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    rcases torFun_proj_eq (congrArg Prod.fst huv) with hint | ⟨hzero, n, rfl⟩
    · exact hint
    · exact (height_half_ne ha hzero n (congrArg Prod.snd huv)).elim
  deriv_ne_zero _ u hu := by
    simp only [torFun_velocity, Prod.mk_eq_zero] at hu
    obtain ⟨hx, hy⟩ := hu
    have hpos : 0 < (2 + cos (6 * π * u)) * (4 * π) :=
      mul_pos (by linarith [neg_one_le_cos (6 * π * u)]) (by positivity)
    refine hpos.ne' ?_
    linear_combination cos (4 * π * u) * hy - sin (4 * π * u) * hx -
      (2 + cos (6 * π * u)) * (4 * π) * sin_sq_add_cos_sq (4 * π * u)
  no_triple _ _ _ u v w huv huw := by
    rcases torFun_proj_eq huv with ⟨m, rfl⟩ | ⟨-, m, rfl⟩
    · exact .inl (torFun_add_int a u m).symm
    · rcases torFun_proj_eq huw with ⟨n, rfl⟩ | ⟨-, n, rfl⟩
      · exact .inr (.inl (torFun_add_int a u n).symm)
      · exact .inr (.inr ((torFun_add_int a _ m).trans (torFun_add_int a _ n).symm))
  transverse _ _ u v huv hne := by
    rcases torFun_proj_eq huv with ⟨n, rfl⟩ | ⟨hzero, n, rfl⟩
    · exact (hne (torFun_add_int a u n).symm).elim
    · have hconst : -96 * π ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne_zero)
      rw [torFun_det hzero]
      exact mul_ne_zero hconst (sin_ne_zero_of_cos_eq_zero hzero)
  finite := by
    have hfin : pts.Finite := ((finite_singleton _).insert _).insert _
    refine hfin.subset ?_
    rintro y ⟨i, j, u, v, hu, hv, hne⟩
    rcases torFun_proj_eq (hu.trans hv.symm) with ⟨n, rfl⟩ | ⟨hzero, -⟩
    · exact absurd (torFun_add_int a u n).symm hne
    · exact hu ▸ torFun_mem_pts hzero

/-- The crossings of the diagram are the projections of the zeros of `cos 6πu`. -/
theorem mem_crossings_torus {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ} :
    z ∈ (torus a ha).crossings ↔
      ∃ u, cos (6 * π * u) = 0 ∧ (torFun a u).1 = z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, u, v, hu, hv, hne⟩
    rcases torFun_proj_eq (hu.trans hv.symm) with ⟨n, rfl⟩ | ⟨hzero, -⟩
    · exact absurd (torFun_add_int a u n).symm hne
    · exact ⟨u, hzero, hu⟩
  · rintro ⟨u, hzero, rfl⟩
    refine ⟨(0 : Fin 1), (0 : Fin 1), u, u + 1 / 2, rfl, torFun_fst_half hzero, fun heq => ?_⟩
    have hheight : (torFun a u).2 = (torFun a (u + 1 / 2)).2 := congrArg Prod.snd heq
    exact height_half_ne ha hzero 0 (by simpa using hheight)

/-- The diagram has exactly the crossings listed in `pts`. -/
theorem torus_crossings {c : ℝ} (ha : c ≠ 0) :
    (torus c ha).crossings = pts := by
  refine Set.ext fun z => (mem_crossings_torus ha).trans ⟨?_, ?_⟩
  · rintro ⟨u, hzero, rfl⟩
    exact torFun_mem_pts hzero
  · rintro (rfl | rfl | rfl)
    exacts [⟨sP 0, cos_sP 0, torFun_sP_zero _⟩, ⟨sP 1, cos_sP 1, torFun_sP_one _⟩,
      ⟨sP 2, cos_sP 2, torFun_sP_two _⟩]

/-- If `IsCrossing` holds at a point, that point belongs to the crossings of the diagram. -/
theorem isCrossing_mem_crossings (P : PlaneDiagram) {z : ℝ × ℝ}
    {k l : Fin P.n} {u v : ℝ} (hz : P.IsCrossing z k u l v) :
    z ∈ P.crossings := by
  obtain ⟨hu, hv, hlt⟩ := hz
  exact ⟨k, l, u, v, hu, hv, fun heq => hlt.ne (congrArg Prod.snd heq).symm⟩

/-- At a double point, the strand at `u` is the upper one if its height is positive, and the strand
at `u + 1 / 2` is then the lower one. -/
theorem torus_isCrossing {a : ℝ} (ha : a ≠ 0) {u : ℝ}
    (hu : cos (6 * π * u) = 0) (hpos : 0 < a * sin (6 * π * u)) :
    (torus a ha).IsCrossing (torFun a u).1
      (0 : Fin 1) u (0 : Fin 1) (u + 1 / 2) := by
  have hneg : sin (6 * π * (u + 1 / 2)) = -sin (6 * π * u) := by
    simpa only [Int.cast_zero, add_zero] using sin6_half u 0
  have hlow : a * sin (6 * π * (u + 1 / 2)) < a * sin (6 * π * u) := by
    rw [hneg, mul_neg]
    linarith
  exact ⟨rfl, torFun_fst_half hu, hlow⟩

variable {c : ℝ} (hc : c ≠ 0)

/-- Each crossing of the torus diagram carries the sign opposite to that of `c`. -/
theorem torus_crossingSign {z : ℝ × ℝ} {k l : Fin (torus c hc).n}
    {u v : ℝ} (hz : (torus c hc).IsCrossing z k u l v) :
    (torus c hc).crossingSign k u l v = -SignType.sign c := by
  obtain ⟨hu, hv, hheight⟩ := hz
  have hlow : (torFun c v).2 < (torFun c u).2 := hheight
  have hproj : (torFun c u).1 = (torFun c v).1 := hu.trans hv.symm
  rcases torFun_proj_eq hproj with ⟨n, rfl⟩ | ⟨hzero, n, rfl⟩
  · exact absurd hlow (by rw [torFun_add_int]; exact lt_irrefl _)
  · have hprod : 0 < c * sin (6 * π * u) := by
      simp only [torFun, sin6_half] at hlow
      linarith
    have hconst : -96 * π ^ 2 < 0 := by nlinarith [pow_pos pi_pos 2]
    have hdet := congrArg (fun y : ℝ => SignType.sign y) (torFun_det (c := c) hzero n)
    calc (torus c hc).crossingSign k u l (u + 1 / 2 + n)
        = SignType.sign (-96 * π ^ 2 * sin (6 * π * u)) := hdet
      _ = -SignType.sign c := by
        obtain hminus | hplus := hc.lt_or_gt
        · have hsin : sin (6 * π * u) < 0 := neg_of_mul_pos_right hprod hminus.le
          rw [sign_neg hminus, sign_pos (mul_pos_of_neg_of_neg hconst hsin), neg_neg]
        · have hsin : 0 < sin (6 * π * u) := pos_of_mul_pos_right hprod hplus.le
          rw [sign_pos hplus, sign_neg (mul_neg_of_neg_of_pos hconst hsin)]

/-- A point has a sign exactly when it is one of the three crossings, and the sign is then opposite
to that of `c`. -/
theorem torus_hasSign_iff {z : ℝ × ℝ} {s : SignType} :
    (torus c hc).HasSign z s ↔
      z ∈ pts ∧ s = -SignType.sign c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, u, l, v, hcross, rfl⟩
    refine ⟨?_, torus_crossingSign hc hcross⟩
    rw [← torus_crossings hc]
    exact isCrossing_mem_crossings _ hcross
  · rintro ⟨hz, rfl⟩
    rw [← torus_crossings hc] at hz
    obtain ⟨k, l, u, v, hu, hv, hne⟩ := hz
    have hheight : (torFun c u).2 ≠ (torFun c v).2 := fun heq =>
      hne (Prod.ext (hu.trans hv.symm) heq)
    rcases hheight.lt_or_gt with hlt | hgt
    · have hcross : (torus c hc).IsCrossing z l v k u := ⟨hv, hu, hlt⟩
      exact ⟨l, v, k, u, hcross, torus_crossingSign hc hcross⟩
    · have hcross : (torus c hc).IsCrossing z k u l v := ⟨hu, hv, hgt⟩
      exact ⟨k, u, l, v, hcross, torus_crossingSign hc hcross⟩

/-- The finite set of crossings has the same members as the set of crossings. -/
theorem mem_crossingFinset' (P : PlaneDiagram) {z : ℝ × ℝ} :
    z ∈ P.crossingFinset ↔ z ∈ P.crossings :=
  Set.Finite.mem_toFinset P.finite

/-- The crossings of the torus diagram, listed as a finite set. -/
theorem torus_crossingFinset : (torus c hc).crossingFinset =
    {((1 : ℝ), √3), (-2, 0), (1, -√3)} := by
  ext z
  rw [mem_crossingFinset', torus_crossings]
  simp [pts]

/-- There are exactly three crossings in the torus diagram. -/
theorem torus_card :
    (torus c hc).crossingFinset.card = 3 := by
  have hroot : 0 < √3 := by positivity
  have hne : √3 ≠ -√3 := fun heq => by linarith
  exact Finset.card_eq_three.2 ⟨(1, √3), (-2, 0), (1, -√3), by simp, by simp [hne], by simp,
    torus_crossingFinset hc⟩

open Classical in
/-- The count of crossings with a given sign: all three or none. -/
theorem torus_numX (s : SignType) :
    ((torus c hc).crossingFinset.filter fun z => (torus c hc).HasSign z s).card =
      if s = -SignType.sign c then 3 else 0 := by
  by_cases hs : s = -SignType.sign c
  · have hall : ∀ z ∈ (torus c hc).crossingFinset, (torus c hc).HasSign z s := by
      intro z hz
      rw [mem_crossingFinset', torus_crossings] at hz
      exact (torus_hasSign_iff hc).2 ⟨hz, hs⟩
    rw [if_pos hs, Finset.filter_true_of_mem hall, torus_card]
  · rw [if_neg hs, Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.2 fun z _ hz => hs ((torus_hasSign_iff hc).1 hz).2

/-- The trefoil diagram all of whose three crossings are negative. -/
def negTrefoil : PlaneDiagram :=
  torus 1 one_ne_zero

/-- The trefoil diagram all of whose three crossings are positive. -/
def posTrefoil : PlaneDiagram :=
  torus (-1) (by norm_num)

/-- The negative trefoil diagram crosses itself at the three listed points. -/
theorem negTrefoil_crossingFinset : negTrefoil.crossingFinset =
    {((1 : ℝ), √3), (-2, 0), (1, -√3)} :=
  torus_crossingFinset _

/-- The positive trefoil diagram crosses itself at the three listed points. -/
theorem posTrefoil_crossingFinset : posTrefoil.crossingFinset =
    {((1 : ℝ), √3), (-2, 0), (1, -√3)} :=
  torus_crossingFinset _

/-- The number of crossings of the negative trefoil diagram is three. -/
theorem negTrefoil_card : negTrefoil.crossingFinset.card = 3 :=
  torus_card _

/-- The number of crossings of the positive trefoil diagram is three. -/
theorem posTrefoil_card : posTrefoil.crossingFinset.card = 3 :=
  torus_card _

/-- The crossings of the negative trefoil diagram all have sign `-1`. -/
theorem negTrefoil_hasSign {z : ℝ × ℝ}
    (hz : z ∈ negTrefoil.crossings) : negTrefoil.HasSign z (-1) := by
  have hone : (1 : ℝ) ≠ 0 := one_ne_zero
  refine (torus_hasSign_iff hone).2 ⟨?_, by simp⟩
  rw [← torus_crossings hone]
  exact hz

/-- The crossings of the positive trefoil diagram all have sign `1`. -/
theorem posTrefoil_hasSign {z : ℝ × ℝ}
    (hz : z ∈ posTrefoil.crossings) : posTrefoil.HasSign z 1 := by
  have hone : (-1 : ℝ) ≠ 0 := by norm_num
  refine (torus_hasSign_iff hone).2 ⟨?_, by simp⟩
  rw [← torus_crossings hone]
  exact hz

/-- No crossing of the negative trefoil diagram is positive. -/
theorem negTrefoil_numPos :
    negTrefoil.numPos = 0 := by
  have hsign : ¬ (1 : SignType) = -SignType.sign (1 : ℝ) := by simp
  rw [numPos, negTrefoil, torus_numX, if_neg hsign]

/-- The negative trefoil diagram has its three crossings negative. -/
theorem negTrefoil_numNeg :
    negTrefoil.numNeg = 3 := by
  have hsign : (-1 : SignType) = -SignType.sign (1 : ℝ) := by simp
  rw [numNeg, negTrefoil, torus_numX, if_pos hsign]

/-- The positive trefoil diagram has its three crossings positive. -/
theorem posTrefoil_numPos :
    posTrefoil.numPos = 3 := by
  have hsign : (1 : SignType) = -SignType.sign (-1 : ℝ) := by simp
  rw [numPos, posTrefoil, torus_numX, if_pos hsign]

/-- No crossing of the positive trefoil diagram is negative. -/
theorem posTrefoil_numNeg :
    posTrefoil.numNeg = 0 := by
  have hsign : ¬ (-1 : SignType) = -SignType.sign (-1 : ℝ) := by simp
  rw [numNeg, posTrefoil, torus_numX, if_neg hsign]

end CableModelsLift

end Khovanov.PlaneDiagram

end
