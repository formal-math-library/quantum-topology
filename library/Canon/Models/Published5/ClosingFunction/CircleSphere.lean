/-
A Morse function on the product of a circle and a three-sphere that closes up a solid torus.
-/
import Canon.Models.Published5.ClosingFunction.CircleSphereHeight
import Canon.Models.Published5.OpenHandlebody.Examples
import Canon.Published5.ClosingFunction

/-!
# The product of a circle and a three-sphere closes up one 1-handle

The ball without a neighbourhood of a flat disc is a solid torus `S¹ × D³`.  A chart of the library
maps its interior onto a quarter of `S¹ × S³`, which is opened to the product of the circle and a
hemisphere, the part below the level zero of the function of
`Canon.Models.Published5.ClosingFunction.CircleSphereHeight`.

* `Published5.CircleSphere.exists_isClosingFunction`: the function closes up the handlebody of the
  unknot with a dot.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.CircleSphere

open Kirby.DottedCircle Kirby StandardDiagram
open Manifold3.UnknotSurgery (phase norm_phase)

/-! ### From the quarter to the hemisphere -/

/-- The map `(y₂, y₃) ↦ (y₂ - y₃, √(2 y₂ y₃))` in the last two coordinates. -/
def bend (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 0, y 1, y 2 - y 3, √(2 * y 2 * y 3)]

/-- The inverse of `bend`. -/
def unbend (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 0, y 1, (√(y 2 ^ 2 + 2 * y 3 ^ 2) + y 2) / 2, (√(y 2 ^ 2 + 2 * y 3 ^ 2) - y 2) / 2]

variable {y : EuclideanSpace ℝ (Fin 4)}

theorem norm_sq_fin_four (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- On the quarter the map keeps the norm, goes to the hemisphere and is undone. -/
theorem bend_spec (h2 : 0 < y 2) (h3 : 0 < y 3) :
    ‖bend y‖ = ‖y‖ ∧ 0 < bend y 3 ∧ unbend (bend y) = y := by
  have h : √(2 * y 2 * y 3) ^ 2 = 2 * y 2 * y 3 := Real.sq_sqrt (by positivity)
  refine ⟨?_, Real.sqrt_pos.2 (by positivity), ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin_four, norm_sq_fin_four]
    show y 0 ^ 2 + y 1 ^ 2 + (y 2 - y 3) ^ 2 + √(2 * y 2 * y 3) ^ 2 = _
    rw [h]
    ring
  · have h4 : √((y 2 - y 3) ^ 2 + 2 * √(2 * y 2 * y 3) ^ 2) = y 2 + y 3 := by
      rw [h, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      ring
    ext i
    fin_cases i
    · rfl
    · rfl
    · show (√((y 2 - y 3) ^ 2 + 2 * √(2 * y 2 * y 3) ^ 2) + (y 2 - y 3)) / 2 = y 2
      rw [h4]
      ring
    · show (√((y 2 - y 3) ^ 2 + 2 * √(2 * y 2 * y 3) ^ 2) - (y 2 - y 3)) / 2 = y 3
      rw [h4]
      ring

/-- On the hemisphere the inverse keeps the norm, goes to the quarter and is undone. -/
theorem unbend_spec (h3 : 0 < y 3) :
    ‖unbend y‖ = ‖y‖ ∧ 0 < unbend y 2 ∧ 0 < unbend y 3 ∧ bend (unbend y) = y := by
  have h : √(y 2 ^ 2 + 2 * y 3 ^ 2) ^ 2 = y 2 ^ 2 + 2 * y 3 ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : |y 2| < √(y 2 ^ 2 + 2 * y 3 ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    have := pow_pos h3 2
    linarith
  obtain ⟨h5, h6⟩ := abs_lt.1 h4
  refine ⟨?_, by show 0 < (_ + _) / 2; linarith, by show 0 < (_ - _) / 2; linarith, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin_four, norm_sq_fin_four]
    show y 0 ^ 2 + y 1 ^ 2 + ((√(y 2 ^ 2 + 2 * y 3 ^ 2) + y 2) / 2) ^ 2 +
      ((√(y 2 ^ 2 + 2 * y 3 ^ 2) - y 2) / 2) ^ 2 = _
    linear_combination h / 2
  · ext i
    fin_cases i
    · rfl
    · rfl
    · show (√(y 2 ^ 2 + 2 * y 3 ^ 2) + y 2) / 2 - (√(y 2 ^ 2 + 2 * y 3 ^ 2) - y 2) / 2 = y 2
      ring
    · show √(2 * ((√(y 2 ^ 2 + 2 * y 3 ^ 2) + y 2) / 2) *
        ((√(y 2 ^ 2 + 2 * y 3 ^ 2) - y 2) / 2)) = y 3
      rw [Real.sqrt_eq_iff_mul_self_eq _ h3.le]
      · linear_combination h / 2
      · have h7 : 0 < √(y 2 ^ 2 + 2 * y 3 ^ 2) + y 2 := by linarith
        have h8 : 0 < √(y 2 ^ 2 + 2 * y 3 ^ 2) - y 2 := by linarith
        positivity

/-- The map of the quarter is smooth. -/
theorem contDiffAt_bend (h2 : 0 < y 2) (h3 : 0 < y 3) : ContDiffAt ℝ ∞ bend y := by
  have h : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) y := fun i =>
    (contDiff_coord i).contDiffAt
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (h 2).sub (h 3)
  · exact ((contDiffAt_const.mul (h 2)).mul (h 3)).sqrt (by positivity)

/-- The inverse is smooth. -/
theorem contDiffAt_unbend (h3 : 0 < y 3) : ContDiffAt ℝ ∞ unbend y := by
  have h : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) y := fun i =>
    (contDiff_coord i).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => √(y 2 ^ 2 + 2 * y 3 ^ 2)) y :=
    (((h 2).pow 2).add (contDiffAt_const.mul ((h 3).pow 2))).sqrt (by positivity)
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (hr.add (h 2)).div_const 2
  · exact (hr.sub (h 2)).div_const 2

/-! ### The solid torus -/

/-- The interior of the ball without the neighbourhood of the disc. -/
theorem mem_openBall_iff (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ dottedUnknot.openBall ↔ ‖p‖ < 1 ∧ √(1 / 2) < ‖secondCoord p‖ := by
  have h : range dottedUnknot.centre = {0} := by
    have : Nonempty dottedUnknot.dotted := ⟨⟨(0 : Fin 1), trivial⟩⟩
    exact range_const
  rw [openBall, h]
  simp [dottedUnknot]

theorem sqrt_half_pos : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem sqrt_half_lt_one : √(1 / 2 : ℝ) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  norm_num

/-- The chart maps the interior of the solid torus to the open quarter. -/
theorem sphereFun_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ dottedUnknot.openBall) :
    0 < sphereFun √(1 / 2) p 2 ∧ 0 < sphereFun √(1 / 2) p 3 := by
  obtain ⟨h1, h2⟩ := (mem_openBall_iff p).1 hp
  have hp' : p ∈ hollowBall {0} √(1 / 2) := (mem_hollowBall_iff p).2 ⟨h1.le, h2.le⟩
  obtain ⟨h3, h4, h5⟩ := sphereFun_mem_quarter sqrt_half_pos sqrt_half_lt_one hp'
  have h6 : ¬ (sphereFun √(1 / 2) p 2 = 0 ∨ sphereFun √(1 / 2) p 3 = 0) := fun h =>
    ((mem_hollowSphere_iff p).1 (h5.1 h)).2.elim h1.ne h2.ne'
  exact ⟨h3.lt_of_ne fun h => h6 (Or.inl h.symm), h4.lt_of_ne fun h => h6 (Or.inr h.symm)⟩

open Classical in
/-- The component of the map in the sphere. -/
def sphereMap (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  if p ∈ dottedUnknot.openBall then bend (sphereFun √(1 / 2) p) else EuclideanSpace.single 0 1

/-- The map of the ball. -/
def ballMap : EuclideanSpace ℝ (Fin 4) → Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  toProd sphereMap

/-- The inverse of the map of the ball. -/
def ballInv (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4) :=
  ballFun √(1 / 2) ((q.1 : ℂ), unbend q.2)

theorem norm_sphereMap (p : EuclideanSpace ℝ (Fin 4)) : ‖sphereMap p‖ = 1 := by
  unfold sphereMap
  split_ifs with hp
  · obtain ⟨h2, h3⟩ := sphereFun_pos hp
    rw [(bend_spec h2 h3).1, norm_sphereFun sqrt_half_pos sqrt_half_lt_one]
  · simp

/-- The components of the map of the ball. -/
theorem coe_ballMap {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ dottedUnknot.openBall) :
    ((ballMap p).1 : ℂ) = phase (secondCoord p) ∧
      ((ballMap p).2 : EuclideanSpace ℝ (Fin 4)) = bend (sphereFun √(1 / 2) p) := by
  have h0 : secondCoord p ≠ 0 :=
    norm_pos_iff.1 (sqrt_half_pos.trans ((mem_openBall_iff p).1 hp).2)
  obtain ⟨h1, h2⟩ := coe_toProd h0 (norm_sphereMap p)
  exact ⟨h1, h2.trans (if_pos hp)⟩

/-- The map of the ball goes to the part below the level zero and is undone. -/
theorem ballInv_ballMap {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ dottedUnknot.openBall) :
    0 < ((ballMap p).2 : EuclideanSpace ℝ (Fin 4)) 3 ∧ ballInv (ballMap p) = p := by
  obtain ⟨h1, h2⟩ := coe_ballMap hp
  obtain ⟨h3, h4⟩ := sphereFun_pos hp
  obtain ⟨-, h5, h6⟩ := bend_spec h3 h4
  refine ⟨h2 ▸ h5, ?_⟩
  rw [ballInv, h1, h2, h6, ballFun_sphereFun sqrt_half_pos sqrt_half_lt_one
    (norm_pos_iff.1 (sqrt_half_pos.trans ((mem_openBall_iff p).1 hp).2))]

/-- The inverse goes to the interior of the solid torus and is undone. -/
theorem ballMap_ballInv {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : 0 < (q.2 : EuclideanSpace ℝ (Fin 4)) 3) :
    ballInv q ∈ dottedUnknot.openBall ∧ ballMap (ballInv q) = q := by
  obtain ⟨n1, p2, p3, hb⟩ := unbend_spec hq
  obtain ⟨h1, h2, h3⟩ := sphereFun_ballFun sqrt_half_pos sqrt_half_lt_one (Circle.norm_coe q.1)
    (n1.trans (mem_sphere_zero_iff_norm.1 q.2.2)) p2.le p3.le
  have h4 := (sphereFun_mem_quarter sqrt_half_pos sqrt_half_lt_one h1).2.2
  rw [h2, mem_hollowSphere_iff] at h4
  obtain ⟨h5, h6⟩ := (mem_hollowBall_iff _).1 h1
  have h7 : ballInv q ∈ dottedUnknot.openBall := (mem_openBall_iff _).2
    ⟨h5.lt_of_ne fun h => (h4.2 ⟨h1, Or.inl h⟩).elim p2.ne' p3.ne',
      h6.lt_of_ne fun h => (h4.2 ⟨h1, Or.inr h.symm⟩).elim p2.ne' p3.ne'⟩
  obtain ⟨h8, h9⟩ := coe_ballMap h7
  exact ⟨h7, Prod.ext (Circle.ext (h8.trans h3)) (Subtype.ext (h9.trans (by rw [ballInv, h2, hb])))⟩

/-- The map of the ball is smooth. -/
theorem contMDiffAt_ballMap {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ dottedUnknot.openBall) :
    ContMDiffAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ ballMap p := by
  refine contMDiffAt_toProd ⟨dottedUnknot.openBall, dottedUnknot.isOpen_openBall⟩
    (fun x hx => norm_pos_iff.1 (sqrt_half_pos.trans ((mem_openBall_iff x).1 hx).2))
    (fun x hx => ?_) norm_sphereMap hp
  obtain ⟨h2, h3⟩ := sphereFun_pos hx
  refine (ContDiffAt.contDiffWithinAt ((contDiffAt_bend h2 h3).comp x (contDiffAt_sphereFun
    sqrt_half_pos sqrt_half_lt_one (norm_pos_iff.1 (sqrt_half_pos.trans
      ((mem_openBall_iff x).1 hx).2))))).congr (fun y hy => if_pos hy) (if_pos hx)

/-- The inverse is smooth. -/
theorem contMDiffAt_ballInv {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : 0 < (q.2 : EuclideanSpace ℝ (Fin 4)) 3) :
    ContMDiffAt ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞ ballInv q := by
  obtain ⟨n1, p2, p3, -⟩ := unbend_spec hq
  have h1 := contDiffAt_ballFun (q := ((q.1 : ℂ), unbend q.2)) sqrt_half_pos sqrt_half_lt_one
    (rootDenom_pos sqrt_half_pos sqrt_half_lt_one (n1.trans (mem_sphere_zero_iff_norm.1 q.2.2))
      p2.le p3.le)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 4) => (q.1, unbend q.2))
      ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 4))) :=
    contDiffAt_fst.prodMk (ContDiffAt.comp (g := unbend) (f := Prod.snd)
      ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 4))) (contDiffAt_unbend hq) contDiffAt_snd)
  exact contMDiffAt_coords (G := ballFun √(1 / 2) ∘ fun q => (q.1, unbend q.2))
    (ContDiffAt.comp _ h1 h2)

/-- The map of the ball is a local diffeomorphism. -/
theorem bijective_mfderiv_ballMap {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ dottedUnknot.openBall) :
    Function.Bijective (mfderiv (𝓡 4) ((𝓡 1).prod (𝓡 3)) ballMap p) := by
  refine Manifold.bijective_mfderiv_of_leftInverse
    ((contMDiffAt_ballMap hp).mdifferentiableAt (by simp))
    ((contMDiffAt_ballInv (ballInv_ballMap hp).1).mdifferentiableAt (by simp)) ?_ (by simp)
  filter_upwards [dottedUnknot.isOpen_openBall.mem_nhds hp] with x hx using (ballInv_ballMap hx).2

/-- The interior of the solid torus is connected. -/
theorem isPreconnected_openBall : IsPreconnected dottedUnknot.openBall := by
  let e : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4) := fun x =>
    !₂[x.1 0, x.1 1, x.1 2 * Real.cos x.2, x.1 2 * Real.sin x.2]
  have h : dottedUnknot.openBall =
      e '' ((ball 0 1 ∩ {y | √(1 / 2) < y 2}) ×ˢ univ) := by
    ext p
    rw [mem_openBall_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(!₂[p 0, p 1, ‖secondCoord p‖], (secondCoord p).arg), ⟨⟨?_, h2⟩, trivial⟩, ?_⟩
      · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        have := norm_sq_eq p ▸ (sq_lt_one_iff₀ (norm_nonneg p)).2 h1
        exact this
      · ext i
        fin_cases i
        exacts [rfl, rfl, Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _]
    · rintro ⟨⟨y, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have h3 : ‖secondCoord (e (y, θ))‖ = y 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (sqrt_half_pos.trans h2).le, norm_secondCoord_sq]
        show (y 2 * Real.cos θ) ^ 2 + (y 2 * Real.sin θ) ^ 2 = _
        linear_combination y 2 ^ 2 * Real.cos_sq_add_sin_sq θ
      refine ⟨?_, h3 ▸ h2⟩
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three] at h1
      rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_eq, h3]
      exact h1
  rw [h]
  refine IsPreconnected.image ?_ _ ?_
  · refine IsPreconnected.prod (Convex.isPreconnected ?_) isPreconnected_univ
    exact (convex_ball 0 1).inter (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) 2).isLinear _)
  · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
    fin_cases i <;> dsimp <;> fun_prop

/-- For one of the orientations the map of the ball preserves orientation. -/
theorem exists_orientation : ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
    (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ p ∈ dottedUnknot.openBall,
      (Manifold.Orientation.euclidean 4).PreservesAt o ballMap p := by
  obtain ⟨p₀, hp₀⟩ : dottedUnknot.openBall.Nonempty :=
    ⟨_, (ballMap_ballInv (q := (1, ⟨EuclideanSpace.single 3 1, by simp⟩)) (by simp)).1⟩
  have key : ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.Orientation.euclidean 4).PreservesAt o ballMap p₀ → ∀ p ∈ dottedUnknot.openBall,
        (Manifold.Orientation.euclidean 4).PreservesAt o ballMap p := fun o h p hp =>
    h.of_isPreconnected isPreconnected_openBall (fun x hx => (contMDiffAt_ballMap hx).of_le
      (by simp)) (fun x hx => bijective_mfderiv_ballMap hx) hp₀ hp
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 3))
    (bijective_mfderiv_ballMap hp₀) with h | h
  · exact ⟨_, key _ h⟩
  · exact ⟨_, key _ h⟩

/-- The part below the level zero. -/
theorem height_neg_iff {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    height q < 0 ↔ 0 < (q.2 : EuclideanSpace ℝ (Fin 4)) 3 := by
  rw [height, neg_lt_zero, mul_pos_iff_of_pos_left (factor_pos q.1)]

/-- There is one point with given signs. -/
theorem encard_signs {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (q.1 : ℂ).re = a ∧
      (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = b}.encard = 1 := by
  have habs : ∀ {a : ℝ}, a ^ 2 = 1 → |a| = 1 := fun {a} h =>
    (pow_eq_one_iff_of_nonneg (abs_nonneg a) two_ne_zero).1 ((sq_abs a).trans h)
  have ha' : ‖(a : ℂ)‖ = 1 := (Complex.norm_real a).trans (habs ha)
  have hb' : ‖EuclideanSpace.single (3 : Fin 4) b‖ = 1 := by simpa using habs hb
  refine encard_eq_one.2 ⟨(⟨a, mem_sphere_zero_iff_norm.2 ha'⟩,
    ⟨EuclideanSpace.single 3 b, mem_sphere_zero_iff_norm.2 hb'⟩), ext fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    have h3 := re_sq_add_im_sq q.1
    have h4 := sum_sq q.2
    rw [h1, ha] at h3
    rw [h2, hb] at h4
    have k0 := sq_nonneg (q.2.1 0)
    have k1 := sq_nonneg (q.2.1 1)
    have k2 := sq_nonneg (q.2.1 2)
    refine Prod.ext (Circle.ext (Complex.ext h1 ?_)) (Subtype.ext ?_)
    · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · have z0 : q.2.1 0 ^ 2 = 0 := by linarith
      have z1 : q.2.1 1 ^ 2 = 0 := by linarith
      have z2 : q.2.1 2 ^ 2 = 0 := by linarith
      rw [pow_eq_zero_iff two_ne_zero] at z0 z1 z2
      ext i
      fin_cases i
      · simpa using z0
      · simpa using z1
      · simpa using z2
      · simpa using h2
  · rintro rfl
    exact ⟨rfl, by simp⟩

/-- The indices of the critical points. -/
theorem image_morseIndexB : Manifold.morseIndexB ((𝓡 1).prod (𝓡 3)) height ''
    {q | Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 3)) height q} = {0, 1, 3, 4} := by
  ext k
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (morse_height hq).2 with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ |
      ⟨-, -, h3, -⟩ <;> simp [h3]
  · intro hk
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ (k = 0 ∧ a = 1 ∧ b = 1 ∨
        k = 1 ∧ a = -1 ∧ b = 1 ∨ k = 3 ∧ a = -1 ∧ b = -1 ∨ k = 4 ∧ a = 1 ∧ b = -1) := by
      rcases hk with rfl | rfl | rfl | rfl
      exacts [⟨1, 1, by simp⟩, ⟨-1, 1, by simp⟩, ⟨-1, -1, by simp⟩, ⟨1, -1, by simp⟩]
    obtain ⟨q, hq⟩ := nonempty_of_encard_ne_zero ((encard_signs ha hb).trans_ne one_ne_zero)
    have hc := isCriticalPoint_height_iff.2 ⟨hq.1 ▸ ha, hq.2 ▸ hb⟩
    refine ⟨q, hc, ?_⟩
    obtain ⟨h4, h5⟩ := hq
    rcases (morse_height hc).2 with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ <;> rcases hab with ⟨rfl, h6, h7⟩ | ⟨rfl, h6, h7⟩ | ⟨rfl, h6, h7⟩ |
        ⟨rfl, h6, h7⟩ <;> first | exact h3 | linarith

/-- The function closes up the handlebody of the unknot with a dot. -/
theorem exists_isClosingFunction (η : Fin dottedUnknot.numHandles → ℂ × ℂ →
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      dottedUnknot.IsClosingFunction o ballMap η height 0 := by
  obtain ⟨o, ho⟩ := exists_orientation
  have he : IsEmpty (Fin dottedUnknot.numHandles) := Fin.isEmpty'
  have hV : IsOpen {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | height q < 0} :=
    isOpen_lt contMDiff_height.continuous continuous_const
  obtain ⟨h1, h2⟩ := isHandlebodyEmbedding_of_numHandles_eq_zero (X := dottedUnknot) rfl hV
    (fun p hp => contMDiffAt_ballMap hp)
    (fun q hq => (contMDiffAt_ballInv (height_neg_iff.1 hq)).continuousAt.continuousWithinAt)
    (fun p hp => ⟨height_neg_iff.2 (ballInv_ballMap hp).1, (ballInv_ballMap hp).2⟩)
    (fun q hq => ballMap_ballInv (height_neg_iff.1 hq)) ho η
  have hc : ∀ {a b : ℝ} {k : ℕ}, a ^ 2 = 1 → b ^ 2 = 1 →
      (∀ q, Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 3)) height q →
        (Manifold.morseIndexB ((𝓡 1).prod (𝓡 3)) height q = k ↔ (q.1 : ℂ).re = a ∧
          (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = b)) →
      {q | Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 3)) height q ∧
        Manifold.morseIndexB ((𝓡 1).prod (𝓡 3)) height q = k}.encard = 1 := by
    intro a b k ha hb h
    rw [← encard_signs ha hb]
    congr 1
    ext q
    refine ⟨fun hq => (h q hq.1).1 hq.2, fun hq => ?_⟩
    have hq' := isCriticalPoint_height_iff.2 ⟨hq.1 ▸ ha, hq.2 ▸ hb⟩
    exact ⟨hq', (h q hq').2 hq⟩
  have hcase : ∀ {k : ℕ} {a b : ℝ}, (k = 0 ∧ a = 1 ∧ b = 1 ∨ k = 1 ∧ a = -1 ∧ b = 1 ∨
      k = 4 ∧ a = 1 ∧ b = -1) → ∀ q, Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 3)) height q →
        (Manifold.morseIndexB ((𝓡 1).prod (𝓡 3)) height q = k ↔ (q.1 : ℂ).re = a ∧
          (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = b) := by
    intro k a b h q hq
    rcases (morse_height hq).2 with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ <;> rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rw [h1, h2, h3] <;> norm_num
  refine ⟨o,
    { isHandlebodyEmbedding := h1
      contMDiff := contMDiff_height
      nondegenerate := fun q hq => (morse_height hq).1
      setOf_lt := h2.symm
      lt_of_index_lt := fun p q hp hq => ?_
      lt_of_three_le := fun q hq => ?_
      encard_zero := hc (a := 1) (b := 1) (one_pow 2) (one_pow 2) (hcase (by simp))
      encard_one := ?_
      mem_ball := fun q hq h => ?_
      setOf_two := ?_
      strictAntiOn := fun j => he.elim j
      strictMonoOn := fun j => he.elim j
      encard_four := hc (a := 1) (b := -1) (one_pow 2) (by norm_num) (hcase (by simp)) }⟩
  · rcases (morse_height hp).2 with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ |
      ⟨-, -, h3, h4⟩ <;> rcases (morse_height hq).2 with ⟨-, -, h5, h6⟩ | ⟨-, -, h5, h6⟩ |
        ⟨-, -, h5, h6⟩ | ⟨-, -, h5, h6⟩ <;> rw [h3, h4, h5, h6] <;> norm_num
  · rcases (morse_height hq).2 with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ |
      ⟨-, -, h3, h4⟩ <;> rw [h3, h4] <;> norm_num
  · refine (hc (a := -1) (b := 1) (by norm_num) (one_pow 2) (hcase (by simp))).trans ?_
    have h3 : (univ : Set (Fin 1)).encard = 1 := by simp [encard_univ]
    exact h3.symm
  · have h3 : 0 < (q.2 : EuclideanSpace ℝ (Fin 4)) 3 := by
      rcases (morse_height hq).2 with ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
      · rw [h3]
        exact one_pos
      · rw [h3]
        exact one_pos
      · omega
      · omega
    obtain ⟨h4, h5⟩ := ballMap_ballInv h3
    exact ⟨⟨ballInv q, mem_closedBall_zero_iff.2 h4.1.le⟩, h4.1,
      (ball_mem_openHandlebody_iff_of_numHandles_eq_zero rfl _).2 h4, h5⟩
  · rw [range_eq_empty]
    refine eq_empty_of_forall_notMem fun q ⟨hq, h⟩ => ?_
    rcases (morse_height hq).2 with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ |
      ⟨-, -, h3, -⟩ <;> omega

end Published5.CircleSphere

end
