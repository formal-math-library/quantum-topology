/-
Four great circles on the Riemann sphere in general position, with the regions they cut out.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Compactification.OnePoint.Basic
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Canon.Models.RiemannSphereOnePoint
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# Four great circles on the Riemann sphere

The four great circles `‖v + a‖ = √2`, `a ∈ {1, i, -1, -i}`, of the Riemann sphere cross in pairs
at twelve points, no three at one point, and cut the sphere into fourteen regions.  The antipodal
map exchanges the two sides of every circle, so opposite regions have opposite signs.  These facts
serve as an example for multi-diagrams and their multi-periodic domains.

## Main results

* `FloerAnalysis.FourCircles.regionOf`: the signs of a point off the circles.
* `FloerAnalysis.FourCircles.isPreconnected_region`: the points with given signs are preconnected,
  so a region is the set of the points with its signs.
-/

open Set Topology Complex OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

namespace FloerAnalysis

namespace FourCircles

noncomputable section

/-- The four directions `1`, `i`, `-1`, `-i`. -/
def dir : Fin 4 → ℂ := ![1, I, -1, -I]

/-- The linear form of the `i`-th great circle, on `ℂ × ℝ`, in which the sphere is the unit
sphere. -/
def form (i : Fin 4) (X : ℂ × ℝ) : ℝ := (starRingEnd ℂ (dir i) * X.1).re + X.2

/-- The equation of the `i`-th circle in the plane: `‖v + a‖ ^ 2 - 2`. -/
def side (i : Fin 4) (v : ℂ) : ℝ := normSq v + 2 * (starRingEnd ℂ (dir i) * v).re - 1

/-- The direction of the point over `v`. -/
def lift (v : ℂ) : ℂ × ℝ := (2 * v, normSq v - 1)

/-- The point of the plane under a direction other than the north pole. -/
def project (X : ℂ × ℝ) : ℂ := X.1 / ((Real.sqrt (normSq X.1 + X.2 ^ 2) - X.2 : ℝ) : ℂ)

theorem form_lift (i : Fin 4) (v : ℂ) : form i (lift v) = side i v := by
  simp only [form, lift, side, mul_re, mul_im, re_ofNat, im_ofNat]
  ring

theorem project_lift (v : ℂ) : project (lift v) = v := by
  have h : normSq (2 * v) + (normSq v - 1) ^ 2 = (normSq v + 1) ^ 2 := by
    rw [normSq_mul, normSq_ofNat]; ring
  have h0 : 0 ≤ normSq v + 1 := by positivity [normSq_nonneg v]
  simp only [project, lift, h, Real.sqrt_sq h0]
  push_cast
  field_simp
  ring

/-- The common radius of the directions other than the north pole is positive. -/
theorem sub_pos_of_ne_north {X : ℂ × ℝ} (h : ¬ (X.1 = 0 ∧ 0 ≤ X.2)) :
    0 < Real.sqrt (normSq X.1 + X.2 ^ 2) - X.2 := by
  rcases lt_or_ge X.2 0 with ht | ht
  · linarith [Real.sqrt_nonneg (normSq X.1 + X.2 ^ 2)]
  · have hX : 0 < normSq X.1 := normSq_pos.2 fun h0 => h ⟨h0, ht⟩
    have := Real.lt_sqrt_of_sq_lt (x := X.2) (y := normSq X.1 + X.2 ^ 2) (by linarith)
    linarith

theorem continuousAt_project {X : ℂ × ℝ} (h : ¬ (X.1 = 0 ∧ 0 ≤ X.2)) :
    ContinuousAt project X := by
  unfold project
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  exact_mod_cast (sub_pos_of_ne_north h).ne'

theorem side_project {X : ℂ × ℝ} (h : ¬ (X.1 = 0 ∧ 0 ≤ X.2)) (i : Fin 4) :
    side i (project X) =
      2 * form i X / (Real.sqrt (normSq X.1 + X.2 ^ 2) - X.2) := by
  have hp := sub_pos_of_ne_north h
  set r := Real.sqrt (normSq X.1 + X.2 ^ 2) with hr
  have hr2 : r ^ 2 = normSq X.1 + X.2 ^ 2 :=
    Real.sq_sqrt (by positivity [normSq_nonneg X.1])
  simp only [side, form, project, ← hr, mul_div_assoc', div_ofReal_re, normSq_div, normSq_ofReal]
  field_simp
  linear_combination -hr2

/-- The circle of index `i` on the sphere. -/
def circle (i : Fin 4) : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {v | side i v = 0}

/-- The sign pattern of a point of the sphere: `true` outside the circle, at infinity for every
circle. -/
def regionOf (i : Fin 4) (x : OnePoint ℂ) : Bool :=
  OnePoint.elim x true fun v => decide (0 < side i v)

theorem regionOf_coe (i : Fin 4) (v : ℂ) :
    regionOf i (v : OnePoint ℂ) = decide (0 < side i v) := rfl

theorem regionOf_infty (i : Fin 4) : regionOf i (∞ : OnePoint ℂ) = true := rfl

/-- The points off all four circles with the signs `s`. -/
def region (s : Fin 4 → Bool) : Set (OnePoint ℂ) :=
  {x | x ∉ ⋃ i, circle i ∧ ∀ i, regionOf i x = s i}

/-- The directions with the signs `s`. -/
def cone (s : Fin 4 → Bool) : Set (ℂ × ℝ) :=
  {X | ∀ i, if s i then 0 < form i X else form i X < 0}

theorem convex_cone (s : Fin 4 → Bool) : Convex ℝ (cone s) := by
  have hl : ∀ i, IsLinearMap ℝ (form i) := fun i =>
    ⟨fun X Y => by simp [form, mul_add]; ring, fun c X => by
      simp [form]; ring⟩
  rw [show cone s = ⋂ i, {X | if s i then 0 < form i X else form i X < 0} by ext X; simp [cone]]
  refine convex_iInter fun i => ?_
  cases s i
  · simpa using convex_halfSpace_lt (hl i) 0
  · simpa using convex_halfSpace_gt (hl i) 0

theorem north_mem_cone_iff {s : Fin 4 → Bool} {X : ℂ × ℝ} (hX : X ∈ cone s)
    (h : X.1 = 0 ∧ 0 ≤ X.2) : ∀ i, s i = true := by
  intro i
  by_contra hi
  have := hX i
  simp [Bool.eq_false_iff.2 hi, form, h.1] at this
  linarith [h.2]

theorem coe_mem_region {s : Fin 4 → Bool} {v : ℂ} :
    (v : OnePoint ℂ) ∈ region s ↔ lift v ∈ cone s := by
  simp only [region, cone, mem_ofPred_eq, mem_iUnion, not_exists, form_lift, regionOf_coe, circle,
    OnePoint.coe_injective.mem_set_image, ← forall_and]
  refine forall_congr' fun i => ?_
  cases s i <;> simp only [Bool.false_eq_true, if_false, if_true, decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  · exact ⟨fun h => h.2.lt_of_ne fun e => h.1 e, fun h => ⟨h.ne, h.le⟩⟩
  · exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩

theorem infty_mem_region_iff {s : Fin 4 → Bool} :
    (∞ : OnePoint ℂ) ∈ region s ↔ ∀ i, s i = true := by
  simp only [region, circle, regionOf_infty, mem_ofPred_eq, mem_iUnion, mem_image, not_exists,
    not_and]
  exact ⟨fun h i => (h.2 i).symm, fun h => ⟨fun _ v _ => OnePoint.coe_ne_infty v,
    fun i => (h i).symm⟩⟩

/-- A ray away from the circles keeps the sign `+`. -/
theorem side_smul_pos {i : Fin 4} {v : ℂ} (h : 0 < side i v) {c : ℝ} (hc : 1 ≤ c) :
    0 < side i (c * v) := by
  simp only [side, normSq_mul, normSq_ofReal, mul_left_comm _ (c : ℂ) v, re_ofReal_mul] at h ⊢
  nlinarith [normSq_nonneg v, mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (by linarith : (0:ℝ) ≤ c)
    (normSq_nonneg v)), mul_le_mul_of_nonneg_left h.le (by linarith : (0:ℝ) ≤ c)]

/-- The points with given signs form a preconnected set. -/
theorem isPreconnected_region (s : Fin 4 → Bool) : IsPreconnected (region s) := by
  by_cases hs : ∀ i, s i = true
  · refine isPreconnected_of_forall (∞ : OnePoint ℂ) fun x hx => ?_
    induction x using OnePoint.rec with
    | infty => exact ⟨{(∞ : OnePoint ℂ)}, by simpa using hx, rfl, rfl, isPreconnected_singleton⟩
    | coe v =>
      have hv := coe_mem_region.1 hx
      set R := (fun c : ℝ => ((c * v : ℂ) : OnePoint ℂ)) '' Ici (1 : ℝ) with hR
      have hv0 : v ≠ 0 := by
        rintro rfl
        have := hv 0
        simp [hs 0, form, lift] at this
        linarith
      have hRc : IsPreconnected R :=
        isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
      have hinf : (∞ : OnePoint ℂ) ∈ closure R := by
        have ht : Filter.Tendsto (fun c : ℝ => ((c * v : ℂ) : OnePoint ℂ)) Filter.atTop (𝓝 (∞ : OnePoint ℂ)) := by
          refine OnePoint.tendsto_coe_infty.comp ?_
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
            ← tendsto_norm_atTop_iff_cobounded]
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (Filter.tendsto_abs_atTop_atTop).atTop_mul_const (norm_pos_iff.2 hv0)
        exact mem_closure_of_tendsto ht
          (Filter.eventually_atTop.2 ⟨1, fun c hc => ⟨c, hc, rfl⟩⟩)
      refine ⟨insert (∞ : OnePoint ℂ) R, insert_subset (infty_mem_region_iff.2 hs) ?_, mem_insert _ _, ?_,
        hRc.subset_closure (subset_insert _ _) (insert_subset hinf subset_closure)⟩
      · rintro _ ⟨c, hc, rfl⟩
        refine coe_mem_region.2 fun i => ?_
        have := hv i
        simp only [hs i, if_true, form_lift] at this ⊢
        exact side_smul_pos this hc
      · exact mem_insert_of_mem _ ⟨1, mem_Ici.2 le_rfl, by simp⟩
  · have hne : ∀ X ∈ cone s, ¬ (X.1 = 0 ∧ 0 ≤ X.2) := fun X hX h =>
      hs (north_mem_cone_iff hX h)
    have himg : region s = (fun X => ((project X : ℂ) : OnePoint ℂ)) '' cone s := by
      ext x
      constructor
      · intro hx
        induction x using OnePoint.rec with
        | infty => exact absurd (infty_mem_region_iff.1 hx) hs
        | coe v => exact ⟨lift v, coe_mem_region.1 hx, by simp [project_lift]⟩
      · rintro ⟨X, hX, rfl⟩
        refine coe_mem_region.2 fun i => ?_
        have := hX i
        have hp := sub_pos_of_ne_north (hne X hX)
        simp only [form_lift, side_project (hne X hX)]
        cases hi : s i
        · simp only [hi, Bool.false_eq_true, if_false] at this ⊢
          exact div_neg_of_neg_of_pos (by linarith) hp
        · simp only [hi, if_true] at this ⊢
          exact div_pos (by linarith) hp
    rw [himg]
    exact (convex_cone s).isPreconnected.image _ fun X hX =>
      (OnePoint.continuous_coe.continuousAt.comp (continuousAt_project (hne X hX))).continuousWithinAt

/-- The point of the `i`-th circle in the plane at the parameter `u`. -/
def point (i : Fin 4) (u : Circle) : ℂ := -dir i + Real.sqrt 2 * (u : ℂ)

/-- The `i`-th circle on the sphere. -/
def curve (i : Fin 4) (u : Circle) : OnePoint ℂ := (point i u : OnePoint ℂ)

theorem normSq_dir (i : Fin 4) : normSq (dir i) = 1 := by
  fin_cases i <;> simp [dir]

theorem side_eq (i : Fin 4) (v : ℂ) : side i v = normSq (v + dir i) - 2 := by
  rw [normSq_add, normSq_dir, side]
  simp only [mul_re, conj_re, conj_im]
  ring

theorem range_curve (i : Fin 4) : range (curve i) = circle i := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨point i u, by simp [side_eq, point, normSq_mul, Real.mul_self_sqrt], rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ofPred_eq, side_eq, sub_eq_zero] at hv
    refine ⟨⟨(v + dir i) / (Real.sqrt 2 : ℝ), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [Complex.norm_def, normSq_div, hv, normSq_ofReal, Real.mul_self_sqrt zero_le_two]
      norm_num
    · have : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
      simp [curve, point, mul_div_cancel₀ _ this]

/-- The round circle of the plane with centre `m` and radius `R`, on the sphere. -/
def roundCurve (m : ℂ) (R : ℝ) (u : Circle) : OnePoint ℂ := ((m + R * (u : ℂ) : ℂ) : OnePoint ℂ)

/-- The velocity of a round circle. -/
theorem velocity_roundCurve (m : ℂ) (R : ℝ) (u : Circle) :
    HeegaardFloer.velocity (roundCurve m R) u = R * u * I := by
  have h : (fun θ : ℝ => chartAt ℂ (roundCurve m R u) (roundCurve m R (u * Circle.exp θ))) =
      fun θ : ℝ => m + R * ((u : ℂ) * Complex.exp (θ * I)) := by
    funext θ
    simp [roundCurve, chartAt, ChartedSpace.chartAt]
  have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * I)) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
  rw [HeegaardFloer.velocity, h]
  refine HasDerivAt.deriv (((h1.const_mul (u : ℂ)).const_mul (R : ℂ)).const_add
    m |>.congr_deriv ?_)
  ring

/-- The inclusion of the plane in the sphere is smooth. -/
theorem contMDiff_toSphere :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ((↑) : ℂ → OnePoint ℂ) := by
  intro v
  refine contMDiffAt_iff.2 ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  have h : (extChartAt 𝓘(ℝ, ℂ) (v : OnePoint ℂ)) ∘ ((↑) : ℂ → OnePoint ℂ) ∘
      (extChartAt 𝓘(ℝ, ℂ) v).symm = id := by
    funext z
    simp [chartAt, ChartedSpace.chartAt]
  rw [h]
  exact contDiffWithinAt_id

/-- A round circle of positive radius is a smoothly embedded circle. -/
theorem isSmoothEmbedding_roundCurve (m : ℂ) {R : ℝ} (hR : 0 < R) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (roundCurve m R) := by
  have h2 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine HeegaardFloer.SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) ?_ ?_ fun u => ?_
  · intro u u' h
    have := OnePoint.coe_eq_coe.1 h
    simp only [add_right_inj, mul_right_inj' h2] at this
    exact Subtype.ext this
  · exact contMDiff_toSphere.comp (contMDiff_iff_contDiff.2 (by
      simp only [Circle.coe_exp]
      exact contDiff_const.add (contDiff_const.mul
        ((ofRealCLM.contDiff.mul contDiff_const).cexp))))
  · change HeegaardFloer.velocity (roundCurve m R) u ≠ 0
    rw [velocity_roundCurve]
    exact mul_ne_zero (mul_ne_zero h2 (Circle.coe_ne_zero u)) I_ne_zero

theorem velocity_curve (i : Fin 4) (u : Circle) :
    HeegaardFloer.velocity (curve i) u = Real.sqrt 2 * u * I :=
  velocity_roundCurve _ _ u

theorem isSmoothEmbedding_curve (i : Fin 4) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (curve i) :=
  isSmoothEmbedding_roundCurve _ (Real.sqrt_pos.2 two_pos)

theorem transverse {i j : Fin 4} (hij : i ≠ j) {s t : Circle} (h : curve i s = curve j t) :
    (starRingEnd ℂ (HeegaardFloer.velocity (curve i) s) *
      HeegaardFloer.velocity (curve j) t).im ≠ 0 := by
  have hp := OnePoint.coe_eq_coe.1 h
  have hs : normSq (s : ℂ) = 1 := by simp
  have ht : normSq (t : ℂ) = 1 := by simp
  rw [velocity_curve, velocity_curve]
  intro h0
  have h0' : (starRingEnd ℂ (s : ℂ) * t).im = 0 := by
    have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = ((2 : ℝ) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two]
    have e : starRingEnd ℂ (Real.sqrt 2 * (s : ℂ) * I) * (Real.sqrt 2 * (t : ℂ) * I) =
        ((2 : ℝ) : ℂ) * (starRingEnd ℂ (s : ℂ) * t) := by
      rw [map_mul, map_mul, conj_ofReal, conj_I, ← h2]
      linear_combination (-((Real.sqrt 2 : ℂ) * Real.sqrt 2 * starRingEnd ℂ (s : ℂ) * t)) * I_sq
    rw [e, im_ofReal_mul] at h0
    linarith
  have hne : dir i ≠ dir j := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [dir, Complex.ext_iff]
  have hd : normSq (dir i - dir j) = 2 * normSq ((s : ℂ) - t) := by
    have : dir i - dir j = Real.sqrt 2 * ((s : ℂ) - t) := by
      simp only [point] at hp; linear_combination -hp
    rw [this, normSq_mul, normSq_ofReal, Real.mul_self_sqrt zero_le_two]
  rw [normSq_apply] at hs ht
  rw [normSq_apply ((s : ℂ) - t)] at hd
  simp only [mul_im, conj_re, conj_im, sub_re, sub_im] at h0' hd
  set a := (s : ℂ).re * (t : ℂ).re + (s : ℂ).im * (t : ℂ).im with ha
  have hsq : a ^ 2 = 1 := by
    have := congrArg₂ (· * ·) hs ht
    rw [ha]; nlinarith
  have hbound : normSq (dir i - dir j) ≤ 4 := by
    fin_cases i <;> fin_cases j <;> norm_num [dir, normSq_apply]
  have hpos : 0 < normSq (dir i - dir j) := normSq_pos.2 (sub_ne_zero.2 hne)
  rcases sq_eq_one_iff.1 hsq with h1 | h1 <;> rw [ha] at h1 <;> nlinarith

theorem no_triple {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : OnePoint ℂ) :
    ¬ (x ∈ circle i ∧ x ∈ circle j ∧ x ∈ circle l) := by
  rintro ⟨⟨v, h1, rfl⟩, ⟨v', h2, e2⟩, ⟨v'', h3, e3⟩⟩
  obtain rfl := OnePoint.coe_eq_coe.1 e2
  obtain rfl := OnePoint.coe_eq_coe.1 e3
  simp only [mem_ofPred_eq, side, normSq_apply, mul_re, conj_re, conj_im] at h1 h2 h3
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first
    | exact absurd rfl hij
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | (simp [dir] at h1 h2 h3; nlinarith)

theorem mem_iUnion_circle_iff {x : OnePoint ℂ} :
    x ∈ ⋃ i, circle i ↔ ∃ i, x ∈ circle i := mem_iUnion

theorem isOpen_region (s : Fin 4 → Bool) (h : ¬ ∀ i, s i = true) : IsOpen (region s) := by
  have himg : region s = ((↑) : ℂ → OnePoint ℂ) '' (lift ⁻¹' cone s) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simpa using fun h' => h (infty_mem_region_iff.1 h')
    | coe v => simp [coe_mem_region, OnePoint.coe_injective.mem_set_image]
  rw [himg]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (IsOpen.preimage ?_ ?_)
  · exact continuous_prodMk.2 ⟨by fun_prop, by fun_prop⟩
  · rw [show cone s = ⋂ i, {X | if s i then 0 < form i X else form i X < 0} by ext X; simp [cone]]
    refine isOpen_iInter_of_finite fun i => ?_
    have hc : Continuous (form i) := by unfold form; fun_prop
    cases s i
    · simpa using isOpen_lt hc continuous_const
    · simpa using isOpen_lt continuous_const hc

/-- The circles other than the `i`-th. -/
def others (i : Fin 4) : Set (OnePoint ℂ) := ⋃ l ∈ {l | l ≠ i}, circle l

/-- At a point where the `i`-th and the `j`-th equations vanish, with independent differentials,
every function with a boundary without end points along the `i`-th circle has equal sums on the
two pairs of opposite quarters: there are points of the four regions around it whose values
satisfy this relation. -/
theorem crossing_relation {i j : Fin 4} {v : ℂ} (hi : side i v = 0)
    (hj : side j v = 0) (hd : (starRingEnd ℂ (v + dir j) * (v + dir i)).im ≠ 0)
    (hl : ∀ l, l ≠ i → l ≠ j → side l v ≠ 0) {φ : OnePoint ℂ → ℤ} {b : Set (OnePoint ℂ)}
    (hφ : Manifold3.IsPeriodicDomain univ (circle i) (others i) b φ) :
    ∃ P : Bool → Bool → ℂ, (∀ p p', 0 < (if p then side i (P p p') else -side i (P p p')) ∧
        0 < (if p' then side j (P p p') else -side j (P p p')) ∧
        ∀ l, l ≠ i → l ≠ j → (0 < side l (P p p') ↔ 0 < side l v) ∧ side l (P p p') ≠ 0) ∧
      φ (P true true) + φ (P false false) = φ (P true false) + φ (P false true) := by
  have hij : i ≠ j := by
    rintro rfl
    simp at hd
    ring_nf at hd
    simp at hd
  set F : ℂ → ℂ := fun u => (side j u : ℂ) + (side i u : ℂ) * I with hF
  have hside : ∀ k (u : ℂ), side k u = u.re * u.re + u.im * u.im +
      2 * ((dir k).re * u.re + (dir k).im * u.im) - 1 := fun k u => by
    simp [side, normSq_apply]
  have hsmooth : ContDiff ℝ 1 F := by
    simp only [hF, hside]
    have h1 : ∀ k, ContDiff ℝ 1 fun u : ℂ => (u.re * u.re + u.im * u.im +
        2 * ((dir k).re * u.re + (dir k).im * u.im) - 1 : ℝ) := fun k =>
      ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)).add
        (contDiff_const.mul ((contDiff_const.mul reCLM.contDiff).add
          (contDiff_const.mul imCLM.contDiff))) |>.sub contDiff_const
    exact (ofRealCLM.contDiff.comp (h1 j)).add ((ofRealCLM.contDiff.comp (h1 i)).mul contDiff_const)
  set D : ℂ →L[ℝ] ℂ :=
    ofRealCLM.comp ((2 * (v + dir j).re) • reCLM + (2 * (v + dir j).im) • imCLM) +
      I • ofRealCLM.comp ((2 * (v + dir i).re) • reCLM + (2 * (v + dir i).im) • imCLM) with hD
  have hderiv : HasFDerivAt F D v := by
    have hk : ∀ k, HasFDerivAt (side k) ((2 * (v + dir k).re) • reCLM + (2 * (v + dir k).im) • imCLM) v := by
      intro k
      rw [show side k = fun u : ℂ => u.re * u.re + u.im * u.im +
        2 * ((dir k).re * u.re + (dir k).im * u.im) - 1 from funext (hside k)]
      have hr : HasFDerivAt (fun u : ℂ => u.re) reCLM v := reCLM.hasFDerivAt
      have hm : HasFDerivAt (fun u : ℂ => u.im) imCLM v := imCLM.hasFDerivAt
      refine ((((hr.mul hr).add (hm.mul hm)).add
        (((hr.const_mul (dir k).re).add (hm.const_mul (dir k).im)).const_mul 2)).sub_const 1).congr_fderiv ?_
      ext u
      simp
      ring
    refine ((ofRealCLM.hasFDerivAt.comp v (hk j)).add
      ((ofRealCLM.hasFDerivAt.comp v (hk i)).mul_const I)).congr_fderiv ?_
    ext u
    simp [hD]
  have hker : ∀ u, D u = 0 → u = 0 := by
    intro u hu
    simp [hD, Complex.ext_iff] at hu
    obtain ⟨e1, e2⟩ := hu
    simp only [mul_im, conj_re, conj_im, add_re, add_im] at hd
    have r : u.re = 0 := mul_left_cancel₀ hd (by linear_combination (v.im + (dir i).im) / 2 * e1 - (v.im + (dir j).im) / 2 * e2)
    have m : u.im = 0 := mul_left_cancel₀ hd (by linear_combination (v.re + (dir j).re) / 2 * e2 - (v.re + (dir i).re) / 2 * e1)
    exact Complex.ext r m
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo D.toLinearMap
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hker))).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) v := hderiv.congr_fderiv (by ext u; rfl)
  set Φ := hsmooth.contDiffAt.toOpenPartialHomeomorph F he one_ne_zero with hΦ
  have hvs : v ∈ Φ.source := hsmooth.contDiffAt.mem_toOpenPartialHomeomorph_source he one_ne_zero
  have hcoe : (Φ : ℂ → ℂ) = F := hsmooth.contDiffAt.toOpenPartialHomeomorph_coe he one_ne_zero
  have hFv : F v = 0 := by simp [hF, hi, hj]
  have hgood : ∀ᶠ u in 𝓝 v, ∀ l, l ≠ i → l ≠ j →
      (0 < side l u ↔ 0 < side l v) ∧ side l u ≠ 0 := by
    rw [Filter.eventually_all]
    intro l
    by_cases h : l ≠ i ∧ l ≠ j
    · have hc : Continuous (side l) := by unfold side; fun_prop
      rcases lt_or_gt_of_ne (hl l h.1 h.2) with hlt | hlt
      · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hlt] with u hu _ _
        exact ⟨⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩, hu.ne⟩
      · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hlt] with u hu _ _
        exact ⟨⟨fun _ => hlt, fun _ => hu⟩, hu.ne'⟩
    · exact .of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨N, hN, hNo, hvN⟩ := eventually_nhds_iff.1 hgood
  set Ψ := Φ.restrOpen N hNo with hΨ
  have hvΨ : v ∈ Ψ.source := by rw [hΨ, OpenPartialHomeomorph.restrOpen_source]; exact ⟨hvs, hvN⟩
  have hΨv : Ψ v = 0 := by rw [hΨ]; simpa [hcoe] using hFv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target 0 (hΨv ▸ Ψ.map_source hvΨ)
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * z ∈ Ψ.target := fun z hz => hball (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz))
  have hsrc : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ψ.symm (r * z) ∈ Φ.source ∧ Ψ.symm (r * z) ∈ N := by
    intro z hz
    have := Ψ.map_target (hmem z hz)
    rwa [hΨ, OpenPartialHomeomorph.restrOpen_source] at this
  have hval : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      side j (Ψ.symm (r * z)) = r * z.re ∧ side i (Ψ.symm (r * z)) = r * z.im := by
    intro z hz
    have h1 : F (Ψ.symm (r * z)) = r * z := by
      have := Ψ.right_inv (hmem z hz)
      rwa [show (Ψ : ℂ → ℂ) = F by rw [hΨ]; exact hcoe] at this
    simpa [hF, Complex.ext_iff] using h1
  set r' : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) (ofReal_ne_zero.2 hr.ne') with hr'
  set c₀ : OpenPartialHomeomorph ℂ (OnePoint ℂ) :=
    ((r'.toOpenPartialHomeomorph.trans Ψ.symm).trans
      (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _)).restrOpen (Metric.ball 0 1)
        Metric.isOpen_ball with hc₀
  set c : OpenPartialHomeomorph (univ : Set (OnePoint ℂ)) ℂ :=
    (Homeomorph.Set.univ (OnePoint ℂ)).transOpenPartialHomeomorph c₀.symm with hc
  have hcs : ∀ z, (c.symm z : OnePoint ℂ) = (Ψ.symm (r * z) : OnePoint ℂ) := fun z => rfl
  have hchart : Manifold3.IsCrossingChart univ (circle i) (others i) (v : OnePoint ℂ) c := by
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · show c₀.source = _
      rw [hc₀, OpenPartialHomeomorph.restrOpen_source]
      refine inter_eq_right.2 fun z hz => ?_
      simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
      exact ⟨⟨trivial, hmem z hz⟩, mem_univ _⟩
    · rw [hcs, mul_zero]
      congr 1
      rw [← hΨv]
      exact Ψ.left_inv hvΨ
    · rw [hcs]
      obtain ⟨hzj, hzi⟩ := hval z hz
      obtain ⟨-, hzN⟩ := hsrc z hz
      refine ⟨?_, ?_⟩
      · rw [circle, OnePoint.coe_injective.mem_set_image, mem_ofPred_eq, hzi]
        simp [hr.ne']
      · simp only [others, circle, mem_iUnion, mem_ofPred_eq, exists_prop,
          OnePoint.coe_injective.mem_set_image]
        constructor
        · rintro ⟨l, hli, hl0⟩
          by_cases hlj : l = j
          · subst hlj
            rw [hzj] at hl0
            simpa [hr.ne'] using hl0
          · exact absurd hl0 (hN _ hzN l hli hlj).2
        · intro h
          exact ⟨j, hij.symm, by rw [hzj, h, mul_zero]⟩
  let z : ZMod 4 → ℂ :=
    ![⟨1 / 2, 1 / 2⟩, ⟨-(1 / 2), 1 / 2⟩, ⟨-(1 / 2), -(1 / 2)⟩, ⟨1 / 2, -(1 / 2)⟩]
  have hz : ∀ k, ‖z k‖ < 1 := fun k => by
    have : ‖z k‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      fin_cases k <;> norm_num [z, Complex.normSq_apply]
    nlinarith [norm_nonneg (z k)]
  have hq : ∀ k, (c.symm (z k) : OnePoint ℂ) ∈ HeegaardFloer.cornerSet c k := by
    refine fun k => ⟨z k, ?_, rfl⟩
    fin_cases k
    · exact (Manifold3.mem_sector_zero_iff _).2 ⟨hz 0, by norm_num [z], by norm_num [z]⟩
    · exact (Manifold3.mem_sector_one_iff _).2 ⟨hz 1, by norm_num [z], by norm_num [z]⟩
    · exact (Manifold3.mem_sector_two_iff _).2 ⟨hz 2, by norm_num [z], by norm_num [z]⟩
    · exact (Manifold3.mem_sector_three_iff _).2 ⟨hz 3, by norm_num [z], by norm_num [z]⟩
  have h := hφ.2.2 _ ⟨hchart.mem_lower, hchart.mem_upper⟩ c hchart _ hq
  rw [Manifold3.sum_neg_one_pow_mul_quarter fun k => φ (c.symm (z k) : OnePoint ℂ)] at h
  simp only [hcs] at h
  refine ⟨fun p p' => Ψ.symm (r * z (if p then (if p' then 0 else 1) else (if p' then 3 else 2))),
    fun p p' => ?_, ?_⟩
  · have hm := mem_ball_zero_iff.2 (hz (if p then (if p' then 0 else 1) else (if p' then 3 else 2)))
    obtain ⟨hzj, hzi⟩ := hval _ hm
    refine ⟨?_, ?_, fun l hli hlj => hN _ (hsrc _ hm).2 l hli hlj⟩
    · rw [hzi]; cases p <;> cases p' <;> simp [z, hr]
    · rw [hzj]; cases p <;> cases p' <;> simp [z, hr]
  · simp only [if_true, Bool.false_eq_true, if_false]
    omega

/-- The circle after the `k`-th. -/
def next : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- The circle opposite to the `k`-th. -/
def opp : Fin 4 → Fin 4 := ![2, 3, 0, 1]

/-- The root of `2 x² + 2 x = 1` with the sign `b`. -/
def root (b : Bool) : ℝ := (-1 + (if b then Real.sqrt 3 else -Real.sqrt 3)) / 2

theorem root_eq (b : Bool) : 2 * root b ^ 2 + 2 * root b = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  cases b <;> simp only [root, Bool.false_eq_true, if_false, if_true] <;> nlinarith

theorem root_sign (b : Bool) : if b then 0 < root b else root b < 0 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  cases b <;> simp only [root, Bool.false_eq_true, if_false, if_true] <;> nlinarith

/-- The twelve crossings: the two circles that meet there, the crossing point and the signs of
the other two equations. -/
def crossing : Fin 4 → Bool → ℂ := fun k b => root b * (dir k + dir (next k))

/-- The crossing of two opposite circles. -/
def oppositeCrossing : Fin 4 → ℂ := ![I, -1, -I, 1]

theorem crossing_spec (k : Fin 4) (b : Bool) :
    side k (crossing k b) = 0 ∧ side (next k) (crossing k b) = 0 ∧
      (starRingEnd ℂ (crossing k b + dir (next k)) * (crossing k b + dir k)).im ≠ 0 ∧
      ∀ l, l ≠ k → l ≠ next k →
        side l (crossing k b) ≠ 0 ∧ decide (0 < side l (crossing k b)) = !b := by
  have h := root_eq b
  have hs := root_sign b
  have hne : 1 + 2 * root b ≠ 0 := fun h0 => by nlinarith
  refine ⟨?_, ?_, ?_, fun l h1 h2 => ?_⟩
  · fin_cases k <;> simp [side, crossing, next, dir, normSq_apply] <;> linarith
  · fin_cases k <;> simp [side, crossing, next, dir, normSq_apply] <;> linarith
  · fin_cases k <;> simp [crossing, next, dir] <;> intro h0 <;> apply hne <;> nlinarith
  · have key : side l (crossing k b) = -4 * root b := by
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (simp [side, crossing, next, dir, normSq_apply]; linarith)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;> simp [key] <;>
      constructor <;> linarith

theorem oppositeCrossing_spec (k : Fin 4) :
    side k (oppositeCrossing k) = 0 ∧ side (opp k) (oppositeCrossing k) = 0 ∧
      (starRingEnd ℂ (oppositeCrossing k + dir (opp k)) * (oppositeCrossing k + dir k)).im ≠ 0 ∧
      ∀ l, l ≠ k → l ≠ opp k → side l (oppositeCrossing k) ≠ 0 ∧
        decide (0 < side l (oppositeCrossing k)) = decide (l = next k) := by
  refine ⟨?_, ?_, ?_, fun l h1 h2 => ?_⟩
  · fin_cases k <;> norm_num [side, oppositeCrossing, dir]
  · fin_cases k <;> norm_num [side, oppositeCrossing, opp, Fin.reduceFinMk, show dir 0 = 1 from rfl, show dir 1 = I from rfl, show dir 2 = -1 from rfl, show dir 3 = -I from rfl]
  · fin_cases k <;> norm_num [oppositeCrossing, opp, Fin.reduceFinMk, show dir 0 = 1 from rfl, show dir 1 = I from rfl, show dir 2 = -1 from rfl, show dir 3 = -I from rfl] <;>
      norm_num [dir]
  · fin_cases k <;> fin_cases l <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | norm_num [side, oppositeCrossing, dir, next, opp, Fin.ext_iff]

/-- A function that is constant on the regions, whose boundary along each circle has no end
points and that vanishes at the two poles, is odd under the antipodal map, hence zero if it has
no negative value. -/
theorem eq_zero_of_nonneg {φ : OnePoint ℂ → ℤ} {b : Set (OnePoint ℂ)}
    (hφ : ∀ i, Manifold3.IsPeriodicDomain univ (circle i) (others i) b φ)
    (h0 : φ (0 : ℂ) = 0) (hinf : φ (∞ : OnePoint ℂ) = 0)
    (hpos : ∀ x ∉ ⋃ i, circle i, 0 ≤ φ x) : ∀ x ∉ ⋃ i, circle i, φ x = 0 := by
  classical
  have huniv : circle 0 ∪ others 0 = ⋃ i, circle i := by
    ext x
    simp only [others, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | ⟨l, -, h⟩) <;> exact ⟨_, h⟩
    · rintro ⟨l, h⟩
      by_cases hl : l = 0
      · exact Or.inl (hl ▸ h)
      · exact Or.inr ⟨l, hl, h⟩
  have hconst : ∀ {s : Fin 4 → Bool} {x y : OnePoint ℂ}, x ∈ region s → y ∈ region s →
      φ y = φ x := fun {s x y} hx hy => (hφ 0).1 x (by rw [huniv]; exact ⟨mem_univ _, hx.1⟩) y
    ((isPreconnected_region s).subset_connectedComponentIn hx
      (fun z hz => by rw [huniv]; exact ⟨mem_univ _, hz.1⟩) hy)
  set g : Bool → Bool → Bool → Bool → ℤ := fun p q p' q' =>
    if h : (region ![p, q, p', q']).Nonempty then φ h.some else 0 with hg
  have hval : ∀ x ∉ ⋃ i, circle i,
      φ x = g (regionOf 0 x) (regionOf 1 x) (regionOf 2 x) (regionOf 3 x) := by
    intro x hx
    have hm : x ∈ region ![regionOf 0 x, regionOf 1 x, regionOf 2 x, regionOf 3 x] :=
      ⟨hx, fun i => by fin_cases i <;> rfl⟩
    simp only [hg]
    rw [dif_pos ⟨x, hm⟩]
    exact hconst (Exists.choose_spec ⟨x, hm⟩) hm
  have hnn : ∀ p q p' q', 0 ≤ g p q p' q' := by
    intro p q p' q'
    simp only [hg]
    split_ifs with h
    · exact hpos _ h.some_mem.1
    · exact le_rfl
  have heq : ∀ {i j : Fin 4} {v : ℂ} (f : Fin 4 → Bool), side i v = 0 → side j v = 0 →
      (starRingEnd ℂ (v + dir j) * (v + dir i)).im ≠ 0 →
      (∀ l, l ≠ i → l ≠ j → side l v ≠ 0 ∧ decide (0 < side l v) = f l) →
      let t := fun p p' l => if l = i then p else if l = j then p' else f l
      g (t true true 0) (t true true 1) (t true true 2) (t true true 3) +
          g (t false false 0) (t false false 1) (t false false 2) (t false false 3) =
        g (t true false 0) (t true false 1) (t true false 2) (t true false 3) +
          g (t false true 0) (t false true 1) (t false true 2) (t false true 3) := by
    intro i j v f hi hj hd hl t
    obtain ⟨P, hP, hrel⟩ := crossing_relation hi hj hd (fun l a a' => (hl l a a').1) (hφ i)
    have hPg : ∀ p p', φ (P p p') = g (t p p' 0) (t p p' 1) (t p p' 2) (t p p' 3) := by
      intro p p'
      obtain ⟨hpi, hpj, hpl⟩ := hP p p'
      have hsign : ∀ l, side l (P p p') ≠ 0 ∧ decide (0 < side l (P p p')) = t p p' l := by
        intro l
        by_cases a : l = i
        · subst a
          cases p <;> simp only [Bool.false_eq_true, if_false, if_true, neg_pos] at hpi <;>
            simp [t, hpi, hpi.ne, hpi.ne', hpi.le]
        by_cases a' : l = j
        · subst a'
          cases p' <;> simp only [Bool.false_eq_true, if_false, if_true, neg_pos] at hpj <;>
            simp [t, a, hpj, hpj.ne, hpj.ne', hpj.le]
        refine ⟨(hpl l a a').2, ?_⟩
        simp only [t, if_neg a, if_neg a', ← (hl l a a').2, decide_eq_decide]
        exact (hpl l a a').1
      have hx : (P p p' : OnePoint ℂ) ∉ ⋃ l, circle l := by
        simp [circle, OnePoint.coe_injective.mem_set_image, fun l => (hsign l).1]
      rw [hval _ hx]
      simp only [regionOf_coe, fun l => (hsign l).2]
    rw [hPg, hPg, hPg, hPg] at hrel
    exact hrel
  have E := fun k b => heq (fun _ => !b) (crossing_spec k b).1 (crossing_spec k b).2.1
    (crossing_spec k b).2.2.1 (crossing_spec k b).2.2.2
  have F := fun k => heq (fun l => decide (l = next k)) (oppositeCrossing_spec k).1
    (oppositeCrossing_spec k).2.1 (oppositeCrossing_spec k).2.2.1 (oppositeCrossing_spec k).2.2.2
  have e0 := E 0 true; have e0' := E 0 false
  have e1 := E 1 true; have e1' := E 1 false
  have e2 := E 2 true; have e2' := E 2 false
  have e3 := E 3 true; have e3' := E 3 false
  have f0 := F 0; have f1 := F 1; have f2 := F 2; have f3 := F 3
  simp (config := { decide := true }) at e0 e0' e1 e1' e2 e2' e3 e3' f0 f1 f2 f3
  have hF : g false false false false = 0 := by
    have hx : ((0 : ℂ) : OnePoint ℂ) ∉ ⋃ i, circle i := by
      simp [circle, OnePoint.coe_injective.mem_set_image, side]
    simpa [regionOf_coe, side, h0, show ¬ (1 : ℝ) < 0 by norm_num] using (hval _ hx).symm
  have hT : g true true true true = 0 := by
    have hx : (∞ : OnePoint ℂ) ∉ ⋃ i, circle i := by simp [circle]
    simpa [regionOf_infty, hinf] using (hval _ hx).symm
  intro x hx
  rw [hval x hx]
  have n1 := hnn true true true false; have n2 := hnn true true false true
  have n3 := hnn true false true true; have n4 := hnn false true true true
  have n5 := hnn true true false false; have n6 := hnn false true true false
  have n7 := hnn false false true true; have n8 := hnn true false false true
  have n9 := hnn true false false false; have n10 := hnn false true false false
  have n11 := hnn false false true false; have n12 := hnn false false false true
  have him1 : ¬ (regionOf 0 x = true ∧ regionOf 1 x = false ∧ regionOf 2 x = true ∧
      regionOf 3 x = false) := by
    rintro ⟨a0, a1, a2, a3⟩
    induction x using OnePoint.rec with
    | infty => simp [regionOf_infty] at a1
    | coe v => simp [regionOf_coe, side, dir] at a0 a1 a2 a3; linarith
  have him2 : ¬ (regionOf 0 x = false ∧ regionOf 1 x = true ∧ regionOf 2 x = false ∧
      regionOf 3 x = true) := by
    rintro ⟨a0, a1, a2, a3⟩
    induction x using OnePoint.rec with
    | infty => simp [regionOf_infty] at a0
    | coe v => simp [regionOf_coe, side, dir] at a0 a1 a2 a3; linarith
  clear E F
  cases a0 : regionOf 0 x <;> cases a1 : regionOf 1 x <;> cases a2 : regionOf 2 x <;>
    cases a3 : regionOf 3 x <;> first
      | omega
      | exact (him1 ⟨a0, a1, a2, a3⟩).elim
      | exact (him2 ⟨a0, a1, a2, a3⟩).elim

end

end FourCircles

end FloerAnalysis
