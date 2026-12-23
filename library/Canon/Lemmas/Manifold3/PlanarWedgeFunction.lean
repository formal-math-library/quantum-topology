/-
A polynomial function cutting out a wedge of round circles in a plane of three-space.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The defining function of a planar wedge of circles

Finitely many circles of the plane `z = 0` through one point `p` meet pairwise in `p` alone only
if their centres lie on one line through `p`.  Along the field `(2xy, y² - x²)` every equation
`x² + y² - 2ax` of a circle tangent to the axis at the origin is multiplied by `2y`, so their
product has only finitely many critical points off its zeros.  Hence `z²` plus the square of the
product is proper and has no small positive critical value.

## Main results

* `PlanarWedge.centres_collinear`: the centres are collinear with the common point.
* `PlanarWedge.exists_function`: a proper smooth function with zero set the wedge and no
  critical points in a compact sublevel set off the wedge.
-/

open scoped ContDiff
open Finset

noncomputable section

namespace PlanarWedge

variable {g : ℕ}

/-- The squared distance in the horizontal plane. -/
def planeSq (x : (EuclideanSpace ℝ (Fin 3))) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The circle of the plane `z = 0` about `c` through `p`. -/
def circle (p c : (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧
    dist x c = dist p c}

/-- For `p` and `c` in the plane, membership in the circle is a quadratic equation. -/
theorem mem_circle_iff {p c x : (EuclideanSpace ℝ (Fin 3))} (hp : p 2 = 0) :
    x ∈ circle p c ↔ x 2 = 0 ∧
      planeSq (x - p) = 2 * ((c 0 - p 0) * (x 0 - p 0) + (c 1 - p 1) * (x 1 - p 1)) := by
  refine and_congr_right fun hx => ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, planeSq, PiLp.sub_apply, hp, hx]
  constructor <;> intro h <;> linarith

/-- Two circles through `p` meeting in `p` alone have centres collinear with `p`. -/
theorem centres_collinear {p c d : (EuclideanSpace ℝ (Fin 3))} (hp : p 2 = 0)
    (h : circle p c ∩ circle p d = {p}) :
    (c 0 - p 0) * (d 1 - p 1) = (c 1 - p 1) * (d 0 - p 0) := by
  by_contra hne
  set A0 := c 0 - p 0 with hA0
  set A1 := c 1 - p 1 with hA1
  set B0 := d 0 - p 0 with hB0
  set B1 := d 1 - p 1 with hB1
  have hD : 0 < (B0 - A0) ^ 2 + (B1 - A1) ^ 2 := by
    by_contra hD
    have h0 : B0 - A0 = 0 := by nlinarith [sq_nonneg (B0 - A0), sq_nonneg (B1 - A1)]
    have h1 : B1 - A1 = 0 := by nlinarith [sq_nonneg (B0 - A0), sq_nonneg (B1 - A1)]
    exact hne (by rw [show B1 = A1 by linarith, show B0 = A0 by linarith]; ring)
  set t := 2 * (A1 * B0 - A0 * B1) / ((B0 - A0) ^ 2 + (B1 - A1) ^ 2) with ht
  have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero fun h0 => hne (by linarith)) hD.ne'
  have htD : t * ((B0 - A0) ^ 2 + (B1 - A1) ^ 2) = 2 * (A1 * B0 - A0 * B1) :=
    div_mul_cancel₀ _ hD.ne'
  let x : (EuclideanSpace ℝ (Fin 3)) := !₂[p 0 - t * (B1 - A1), p 1 + t * (B0 - A0), 0]
  have hx0 : x 0 = p 0 - t * (B1 - A1) := rfl
  have hx1 : x 1 = p 1 + t * (B0 - A0) := rfl
  have hx2 : x 2 = 0 := rfl
  have hmem : x ∈ circle p c ∩ circle p d := by
    refine ⟨(mem_circle_iff hp).2 ⟨hx2, ?_⟩, (mem_circle_iff hp).2 ⟨hx2, ?_⟩⟩ <;>
      · simp only [planeSq, PiLp.sub_apply, hx0, hx1, ← hA0, ← hA1, ← hB0, ← hB1]
        linear_combination t * htD
  rw [h, Set.mem_singleton_iff] at hmem
  have e0 : t * (B1 - A1) = 0 := by
    have := congrArg (fun y : (EuclideanSpace ℝ (Fin 3)) => y 0) hmem
    simp only [hx0] at this; linarith
  have e1 : t * (B0 - A0) = 0 := by
    have := congrArg (fun y : (EuclideanSpace ℝ (Fin 3)) => y 1) hmem
    simp only [hx1] at this; linarith
  rcases mul_eq_zero.1 e0 with h0 | h0
  · exact ht0 h0
  rcases mul_eq_zero.1 e1 with h1 | h1
  · exact ht0 h1
  nlinarith

/-- The equation of a circle tangent to the second axis at the origin. -/
def tangentEq (a : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : ℝ := planeSq x - 2 * a * x 0

/-- The product of the equations of the circles. -/
def wedgeEq (a : Fin g → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : ℝ := ∏ i, tangentEq (a i) x

/-- The function `z² + G²` cutting out the wedge, `G` being the product of the equations. -/
def wedgeFun (a : Fin g → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : ℝ := x 2 ^ 2 + wedgeEq a x ^ 2

/-- The product of the equations is smooth. -/
theorem contDiff_wedgeEq (a : Fin g → ℝ) : ContDiff ℝ ∞ (wedgeEq a) := by
  refine contDiff_prod fun i _ => ?_
  unfold tangentEq planeSq
  fun_prop

/-- The defining function of the wedge is smooth. -/
theorem contDiff_wedgeFun (a : Fin g → ℝ) : ContDiff ℝ ∞ (wedgeFun a) := by
  have := contDiff_wedgeEq a
  unfold wedgeFun
  fun_prop

/-- Along `(2xy, y² - x²)` the product of the equations is multiplied by `2gy`. -/
theorem fderiv_wedgeEq_field (a : Fin g → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) :
    fderiv ℝ (wedgeEq a) x !₂[2 * x 0 * x 1, x 1 ^ 2 - x 0 ^ 2, 0] =
      2 * g * x 1 * wedgeEq a x := by
  classical
  set v : (EuclideanSpace ℝ (Fin 3)) := !₂[2 * x 0 * x 1, x 1 ^ 2 - x 0 ^ 2, 0]
  have hc : ∀ i : Fin 3,
      HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => y i) (EuclideanSpace.proj (𝕜 := ℝ) i :
          (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hq : ∀ i, ∃ L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ, HasFDerivAt (tangentEq (a i)) L x ∧
      L v = 2 * x 1 * tangentEq (a i) x := fun i => by
    refine ⟨_, (((hc 0).pow 2).add ((hc 1).pow 2)).sub ((hc 0).const_mul (2 * a i)), ?_⟩
    have h0 : v 0 = 2 * x 0 * x 1 := rfl
    have h1 : v 1 = x 1 ^ 2 - x 0 ^ 2 := rfl
    simp [tangentEq, planeSq, h0, h1]
    ring
  choose L hL hLv using hq
  have hG : HasFDerivAt (wedgeEq a) _ x := HasFDerivAt.finsetProd fun i (_ : i ∈ univ) => hL i
  rw [hG.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, hLv, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => show
      (∏ j ∈ univ.erase i, tangentEq (a j) x) * (2 * x 1 * tangentEq (a i) x) =
        2 * x 1 * wedgeEq a x by
    rw [wedgeEq, ← Finset.mul_prod_erase univ _ (mem_univ i)]; ring]
  simp
  ring

/-- A critical point of the defining function off the wedge lies on the first axis, at a critical
point of a fixed nonconstant polynomial. -/
theorem critical_of_fderiv_eq_zero (a : Fin g → ℝ) (hg : g ≠ 0) {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : fderiv ℝ (wedgeFun a) x = 0) (h0 : wedgeFun a x ≠ 0) :
    x 1 = 0 ∧ x 2 = 0 ∧
      (∏ i, (Polynomial.X ^ 2 - Polynomial.C (2 * a i) * Polynomial.X)).derivative.eval (x 0) =
        0 := by
  have hG : HasFDerivAt (wedgeEq a) (fderiv ℝ (wedgeEq a) x) x :=
    ((contDiff_wedgeEq a).differentiable (by simp) x).hasFDerivAt
  have hz : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hF : HasFDerivAt (wedgeFun a) _ x := (hz.pow 2).add (hG.pow 2)
  have h2 := DFunLike.congr_fun (hF.fderiv.symm.trans hx) !₂[0, 0, 1]
  have hv2 : (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3))) 2 = 1 := rfl
  have hGz : fderiv ℝ (wedgeEq a) x !₂[0, 0, 1] = 0 := by
    have hcurve : HasDerivAt (fun s : ℝ => x + s • (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3))))
        !₂[0, 0, 1] 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3)))).const_add x
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hG hcurve (by simp)
    have hconst : (wedgeEq a ∘ fun s : ℝ => x + s • (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3)))) =
        fun _ => wedgeEq a x := by
      funext s
      simp [wedgeEq, tangentEq, planeSq]
    rw [hconst] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) _)
  have hx2 : x 2 = 0 := by simpa [hv2, hGz] using h2
  have hGne : wedgeEq a x ≠ 0 := fun h => h0 (by simp [wedgeFun, hx2, h])
  have hGd : ∀ v, v 2 = 0 → fderiv ℝ (wedgeEq a) x v = 0 := fun v hv => by
    have h := DFunLike.congr_fun (hF.fderiv.symm.trans hx) v
    simpa [hv, hx2, hGne] using h
  have hx1 : x 1 = 0 := by
    have h := fderiv_wedgeEq_field a x
    rw [hGd _ rfl] at h
    simpa [hg, hGne] using h.symm
  refine ⟨hx1, hx2, ?_⟩
  set P : Polynomial ℝ := ∏ i, (Polynomial.X ^ 2 - Polynomial.C (2 * a i) * Polynomial.X) with hP
  have hcurve : HasDerivAt (fun s : ℝ => (!₂[s, 0, 0] : (EuclideanSpace ℝ (Fin 3)))) !₂[1, 0, 0]
      (x 0) := by
    have : (fun s : ℝ => (!₂[s, 0, 0] : (EuclideanSpace ℝ (Fin 3)))) = fun s => s • !₂[1, 0, 0]
        := by
      funext s; ext j; fin_cases j <;> simp
    simpa [this] using (hasDerivAt_id (x 0)).smul_const (!₂[1, 0, 0] : (EuclideanSpace ℝ (Fin 3)))
  have hxe : x = !₂[x 0, 0, 0] := by ext j; fin_cases j <;> simp [hx1, hx2]
  have h := HasFDerivAt.comp_hasDerivAt_of_eq (x := x 0) hG hcurve hxe
  have hcomp : (wedgeEq a ∘ fun s : ℝ => (!₂[s, 0, 0] : (EuclideanSpace ℝ (Fin 3)))) = fun s =>
      P.eval s := by
    funext s
    simp [P, Polynomial.eval_prod, wedgeEq, tangentEq, planeSq]
  rw [hcomp, hGd _ rfl] at h
  exact (P.hasDerivAt (x 0)).unique h

/-- The defining function has finitely many critical values off its zeros. -/
theorem exists_no_small_critical (a : Fin g → ℝ) (hg : g ≠ 0) :
    ∃ ε > 0, ∀ x, 0 < wedgeFun a x → wedgeFun a x ≤ ε → fderiv ℝ (wedgeFun a) x ≠ 0 := by
  classical
  set P : Polynomial ℝ := ∏ i, (Polynomial.X ^ 2 - Polynomial.C (2 * a i) * Polynomial.X) with hP
  have hd : P.derivative ≠ 0 := by
    intro h
    have hm : ∀ i, (Polynomial.X ^ 2 - Polynomial.C (2 * a i) * Polynomial.X).natDegree = 2 ∧
        (Polynomial.X ^ 2 - Polynomial.C (2 * a i) * Polynomial.X).Monic := fun i =>
      ⟨by compute_degree!, by monicity!⟩
    have hdeg : P.natDegree = 2 * g := by
      rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun i _ => (hm i).2,
        Finset.sum_congr rfl fun i _ => (hm i).1]
      simp [mul_comm]
    have := Polynomial.derivative_eq_zero.1 h
    omega
  let V : Finset ℝ := (P.derivative.roots.toFinset.image fun s => wedgeFun a !₂[s, 0, 0]).filter
    fun v => 0 < v
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ v ∈ V, ε < v := by
    rcases V.eq_empty_or_nonempty with hV | hV
    · exact ⟨1, one_pos, by simp [hV]⟩
    · have hpos : 0 < V.min' hV := (mem_filter.1 (V.min'_mem hV)).2
      exact ⟨V.min' hV / 2, half_pos hpos, fun v hv => by linarith [V.min'_le v hv]⟩
  refine ⟨ε, hε, fun x hpos hle hx => ?_⟩
  obtain ⟨h1, h2, hroot⟩ := critical_of_fderiv_eq_zero a hg hx hpos.ne'
  have hxe : x = !₂[x 0, 0, 0] := by ext j; fin_cases j <;> simp [h1, h2]
  have : wedgeFun a x ∈ V := mem_filter.2 ⟨mem_image.2 ⟨x 0,
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hd).2 hroot), by rw [← hxe]⟩, hpos⟩
  linarith [hεV _ this]

/-- The sublevel sets of the defining function are compact. -/
theorem isCompact_sublevel (a : Fin g → ℝ) (hg : g ≠ 0) (ε : ℝ) :
    IsCompact {x | wedgeFun a x ≤ ε} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_wedgeFun a).continuous continuous_const) ?_
  set A := ∑ i, |a i|
  refine (isBounded_iff_forall_norm_le).2 ⟨2 * A + 2 + 2 * |ε|, fun x (hx : wedgeFun a x ≤ ε) => ?_⟩
  set R := Real.sqrt (planeSq x)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hs : planeSq x = R ^ 2 := (Real.sq_sqrt (by unfold planeSq; positivity)).symm
  have hx0 : |x 0| ≤ R := Real.abs_le_sqrt (by unfold planeSq; nlinarith [sq_nonneg (x 1)])
  have hA : 0 ≤ A := sum_nonneg fun i _ => abs_nonneg _
  have hR : R ≤ 2 * A + 1 + |ε| := by
    by_contra hR
    push Not at hR
    have hq : ∀ i, R ≤ tangentEq (a i) x := fun i => by
      have hai : |a i| ≤ A := single_le_sum (fun j _ => abs_nonneg (a j)) (mem_univ i)
      have : a i * x 0 ≤ A * R := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul hai hx0 (abs_nonneg _) hA)
      simp only [tangentEq, hs]
      nlinarith [abs_nonneg ε]
    have hG : R ≤ wedgeEq a x := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ g := pow_le_pow_right₀ (by nlinarith [abs_nonneg ε]) (Nat.one_le_iff_ne_zero.2 hg)
        _ = ∏ _i : Fin g, R := by simp
        _ ≤ wedgeEq a x := prod_le_prod (fun i _ => hR0) fun i _ => hq i
    have : wedgeEq a x ^ 2 ≤ ε := le_trans (by simp [wedgeFun]; positivity) hx
    nlinarith [le_abs_self ε, abs_nonneg ε]
  have hz : x 2 ^ 2 ≤ ε := le_trans (by simp [wedgeFun]; positivity) hx
  have hn : ‖x‖ ^ 2 = planeSq x + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [planeSq]
  nlinarith [norm_nonneg x, le_abs_self ε, abs_nonneg ε, sq_nonneg (x 2)]

/-- The zero set of the defining function is the union of the circles. -/
theorem wedgeFun_eq_zero_iff (a : Fin g → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) :
    wedgeFun a x = 0 ↔ x 2 = 0 ∧ ∃ i, tangentEq (a i) x = 0 := by
  rw [wedgeFun, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [wedgeEq, prod_eq_zero_iff]

/-- The coordinates about `p` with first axis along the unit vector `(u₀, u₁)` of the plane. -/
def planeFrame (u₀ u₁ : ℝ) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[u₀ * x 0 + u₁ * x 1, -u₁ * x 0 + u₀ * x 1, x 2]
      map_add' := fun x y => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r x => by ext j; fin_cases j <;> simp <;> ring }

/-- The inverse of a frame of unit length is the conjugate frame. -/
theorem planeFrame_comp {u₀ u₁ : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (x : (EuclideanSpace ℝ (Fin 3))) :
    planeFrame u₀ u₁ (planeFrame u₀ (-u₁) x) = x := by
  ext j
  fin_cases j <;> simp [planeFrame]
  · linear_combination x 0 * hu
  · linear_combination x 1 * hu

/-- A unit vector spans the line of centres of circles meeting only in `p`. -/
theorem exists_axis {p : (EuclideanSpace ℝ (Fin 3))} {c : Fin g → (EuclideanSpace ℝ (Fin 3))} (hg
    : g ≠ 0) (hp : p 2 = 0)
    (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p}) :
    ∃ (u₀ u₁ : ℝ) (a : Fin g → ℝ), u₀ ^ 2 + u₁ ^ 2 = 1 ∧ (∀ i, a i ≠ 0) ∧
      ∀ i, c i 0 - p 0 = a i * u₀ ∧ c i 1 - p 1 = a i * u₁ := by
  let i₀ : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
  set A0 := c i₀ 0 - p 0 with hA0
  set A1 := c i₀ 1 - p 1 with hA1
  have hpos : 0 < A0 ^ 2 + A1 ^ 2 := by
    by_contra h
    refine (hc i₀).2 ?_
    have h0 : A0 = 0 := by nlinarith [sq_nonneg A0, sq_nonneg A1]
    have h1 : A1 = 0 := by nlinarith [sq_nonneg A0, sq_nonneg A1]
    ext j
    fin_cases j <;> simp <;> linarith [(hc i₀).1]
  set n := Real.sqrt (A0 ^ 2 + A1 ^ 2) with hn
  have hn0 : n ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hn2 : n ^ 2 = A0 ^ 2 + A1 ^ 2 := Real.sq_sqrt hpos.le
  let a : Fin g → ℝ := fun i => ((c i 0 - p 0) * A0 + (c i 1 - p 1) * A1) / n
  have hcol : ∀ i, c i 0 - p 0 = a i * (A0 / n) ∧ c i 1 - p 1 = a i * (A1 / n) := fun i => by
    have hd : (c i 0 - p 0) * A1 = (c i 1 - p 1) * A0 := by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [hA0, hA1, mul_comm]
      · exact centres_collinear hp (hcc i i₀ hi)
    constructor <;> simp only [a] <;> field_simp
    · linear_combination (c i 0 - p 0) * hn2 + A1 * hd
    · linear_combination (c i 1 - p 1) * hn2 - A0 * hd
  refine ⟨A0 / n, A1 / n, a, by field_simp; linarith, fun i hi => (hc i).2 ?_, hcol⟩
  obtain ⟨h0, h1⟩ := hcol i
  rw [hi, zero_mul] at h0 h1
  ext j
  fin_cases j <;> simp <;> linarith [(hc i).1]

/-- A planar wedge of circles is the zero set of a nonnegative smooth function with a compact
sublevel set at a positive value, free of critical points off the wedge; the function is even in
the coordinate normal to the plane. -/
theorem exists_function {p : (EuclideanSpace ℝ (Fin 3))} {c : Fin g → (EuclideanSpace ℝ (Fin 3))}
    (hp : p 2 = 0) (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p}) :
    ∃ (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x, ρ x = 0 ↔ x ∈ insert p (⋃ i, circle p (c i))) ∧ IsCompact {x | ρ x ≤ ε} ∧
      (∀ x, ρ x ≤ ε → x ∉ insert p (⋃ i, circle p (c i)) → fderiv ℝ ρ x ≠ 0) ∧
      ∀ x x', x 0 = x' 0 → x 1 = x' 1 → x 2 ^ 2 = x' 2 ^ 2 → ρ x = ρ x' := by
  rcases eq_or_ne g 0 with rfl | hg
  · refine ⟨fun x => ‖x - p‖ ^ 2, 1, one_pos, (contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const), fun x => sq_nonneg _, fun x => by simp [sub_eq_zero], ?_,
      fun x _ hx h => ?_, fun x x' h0 h1 h2 => ?_⟩
    · have : {x : (EuclideanSpace ℝ (Fin 3)) | ‖x - p‖ ^ 2 ≤ 1} = Metric.closedBall p 1 := by
        ext x; simp [dist_eq_norm]
      rw [this]; exact isCompact_closedBall _ _
    · have hd := (hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const p)
      have h' := DFunLike.congr_fun (hd.fderiv.symm.trans h) (x - p)
      simp at hx
      simp [sub_eq_zero] at h'
      refine hx (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
      rw [inner_sub_left, h', sub_self]
    · simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, hp, sub_zero, h0, h1, h2]
  obtain ⟨u₀, u₁, a, hu, -, ha⟩ := exists_axis hg hp hc hcc
  let L := planeFrame u₀ u₁
  let ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => wedgeFun a (L (x - p))
  have hL0 : ∀ x, L x 0 = u₀ * x 0 + u₁ * x 1 := fun _ => rfl
  have hL1 : ∀ x, L x 1 = -u₁ * x 0 + u₀ * x 1 := fun _ => rfl
  have hL2 : ∀ x, L x 2 = x 2 := fun _ => rfl
  have hzero : ∀ x, ρ x = 0 ↔ x ∈ insert p (⋃ i, circle p (c i)) := fun x => by
    have hpi : p ∈ circle p (c ⟨0, Nat.pos_of_ne_zero hg⟩) := ⟨hp, rfl⟩
    have hmem : p ∈ ⋃ i, circle p (c i) := Set.mem_iUnion.2 ⟨_, hpi⟩
    rw [Set.insert_eq_of_mem hmem, wedgeFun_eq_zero_iff, Set.mem_iUnion]
    simp only [mem_circle_iff hp, hL2, PiLp.sub_apply, hp, sub_zero, exists_and_left]
    refine and_congr_right fun _ => exists_congr fun i => ?_
    obtain ⟨h0, h1⟩ := ha i
    simp only [tangentEq, planeSq, hL0, hL1, PiLp.sub_apply, h0, h1]
    constructor <;> intro h
    · linear_combination h - ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * hu
    · linear_combination h + ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * hu
  obtain ⟨ε, hε, hcrit⟩ := exists_no_small_critical a hg
  have hinv : ∀ x, L (planeFrame u₀ (-u₁) x) = x := planeFrame_comp hu
  have hinv' : ∀ x, planeFrame u₀ (-u₁) (L x) = x := fun x => by
    simpa using planeFrame_comp (u₁ := -u₁) (by rw [neg_sq]; exact hu) x
  have hnn : ∀ y, 0 ≤ wedgeFun a y := fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨ρ, ε, hε, (contDiff_wedgeFun a).comp (L.contDiff.comp (contDiff_id.sub contDiff_const)),
    fun x => hnn _, hzero, ?_, fun x hle hx h => ?_, fun x x' h0 h1 h2 => ?_⟩
  · have : {x | ρ x ≤ ε} = (fun y => planeFrame u₀ (-u₁) y + p) '' {y | wedgeFun a y ≤ ε} := by
      ext x
      refine ⟨fun hx => ⟨L (x - p), hx, by simp [hinv']⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      simpa [ρ, hinv] using hy
    rw [this]
    exact (isCompact_sublevel a hg ε).image ((planeFrame u₀ (-u₁)).continuous.add continuous_const)
  · refine hcrit (L (x - p)) (lt_of_le_of_ne (hnn _) fun h0 => hx ((hzero x).1 h0.symm)) hle ?_
    have hd : HasFDerivAt ρ ((fderiv ℝ (wedgeFun a) (L (x - p))).comp L) x := by
      have h1 : HasFDerivAt (fun y => L (y - p)) L x := by
        exact L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
      exact ((contDiff_wedgeFun a).differentiable (by simp) _).hasFDerivAt.comp x h1
    ext v
    have h' := DFunLike.congr_fun (hd.fderiv.symm.trans h) (planeFrame u₀ (-u₁) v)
    simpa [hinv] using h'
  · simp only [ρ, wedgeFun, wedgeEq, tangentEq, planeSq, hL0, hL1, hL2, PiLp.sub_apply, hp,
      sub_zero, h0, h1, h2]

end PlanarWedge
