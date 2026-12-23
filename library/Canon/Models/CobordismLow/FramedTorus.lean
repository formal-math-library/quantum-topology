import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.Axis
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# A closed framed surface: the torus

The product of two unit circles, framed by the velocities of its two rotations, is a framed
2-bordism from the identity of the empty 0-manifold to itself.

## Main definitions

* `CobordismLow.FramedTorus.surface`: the framed torus.
* `CobordismLow.FramedTorus.cell`: the torus as a 2-bordism between empty bordisms.

## Main statements

* `CobordismLow.FramedTorus.vcomp_ne_id`: no 2-cell is an inverse of the torus.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow.FramedTorus

/-- The point of `ℓ²` with four given first coordinates. -/
def pos (x y z w : ℝ) : Ambient := x • axis 0 + y • axis 1 + z • axis 2 + w • axis 3

/-- The `i`-th coordinate of the position. -/
abbrev co (i : ℕ) (q : SurfaceSpace) : ℝ := axisCoord i q.2.2

/-- The coordinates of `pos`. -/
theorem co_pos (x y z w a b : ℝ) :
    co 0 (a, (b, pos x y z w)) = x ∧ co 1 (a, (b, pos x y z w)) = y ∧
      co 2 (a, (b, pos x y z w)) = z ∧ co 3 (a, (b, pos x y z w)) = w := by
  simp [co, pos]

/-- The product of two unit circles, at height zero and time one. -/
def torusSet : Set SurfaceSpace :=
  {q | q.1 = 0 ∧ q.2.1 = 1 ∧ co 0 q ^ 2 + co 1 q ^ 2 = 1 ∧ co 2 q ^ 2 + co 3 q ^ 2 = 1 ∧
    q.2.2 = pos (co 0 q) (co 1 q) (co 2 q) (co 3 q)}

/-- Points of the two circles give points of the torus. -/
theorem mem_torusSet {x y z w : ℝ} (h : x ^ 2 + y ^ 2 = 1) (h' : z ^ 2 + w ^ 2 = 1) :
    ((0 : ℝ), ((1 : ℝ), pos x y z w)) ∈ torusSet := by
  obtain ⟨e0, e1, e2, e3⟩ := co_pos x y z w 0 1
  refine ⟨rfl, rfl, ?_⟩
  rw [e0, e1, e2, e3]
  exact ⟨h, h', rfl⟩

/-- The chart around the positions `(c, d)` and `(c', d')` on the two circles. -/
def chart (c d c' d' : ℝ) (h : c ^ 2 + d ^ 2 = 1) (h' : c' ^ 2 + d' ^ 2 = 1) :
    SubmanifoldChart 2 torusSet where
  domain := {v | v 0 ^ 2 < 1 ∧ v 1 ^ 2 < 1}
  source := {q | (0 < c * co 0 q + d * co 1 q ∧ (c * co 1 q - d * co 0 q) ^ 2 < 1) ∧
    0 < c' * co 2 q + d' * co 3 q ∧ (c' * co 3 q - d' * co 2 q) ^ 2 < 1}
  param v := (0, (1, pos (c * Real.sqrt (1 - v 0 ^ 2) - d * v 0)
    (d * Real.sqrt (1 - v 0 ^ 2) + c * v 0) (c' * Real.sqrt (1 - v 1 ^ 2) - d' * v 1)
    (d' * Real.sqrt (1 - v 1 ^ 2) + c' * v 1)))
  coord q := ![c * co 1 q - d * co 0 q, c' * co 3 q - d' * co 2 q]
  isOpen_domain := (isOpen_lt (by fun_prop : Continuous fun v : Fin 2 → ℝ ↦ v 0 ^ 2)
    continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun v : Fin 2 → ℝ ↦ v 1 ^ 2) continuous_const)
  isOpen_source := ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : SurfaceSpace ↦ c * co 0 q + d * co 1 q)).inter
    (isOpen_lt (by fun_prop : Continuous fun q : SurfaceSpace ↦ (c * co 1 q - d * co 0 q) ^ 2)
      continuous_const)).inter
      ((isOpen_lt continuous_const
        (by fun_prop : Continuous fun q : SurfaceSpace ↦ c' * co 2 q + d' * co 3 q)).inter
        (isOpen_lt (by fun_prop : Continuous fun q : SurfaceSpace ↦
          (c' * co 3 q - d' * co 2 q) ^ 2) continuous_const))
  contDiffOn_param := fun v hv ↦ by
    have hs : ∀ i, v i ^ 2 < 1 →
        ContDiffAt ℝ ∞ (fun w : Fin 2 → ℝ ↦ Real.sqrt (1 - w i ^ 2)) v :=
      fun i hi ↦ (contDiffAt_const.sub ((contDiff_apply ℝ ℝ i).contDiffAt.pow 2)).sqrt
        (sub_pos.2 hi).ne'
    have hp : ∀ i, ContDiffAt ℝ ∞ (fun w : Fin 2 → ℝ ↦ w i) v := fun i ↦
      (contDiff_apply ℝ ℝ i).contDiffAt
    have h0 := hs 0 hv.1
    have h1 := hs 1 hv.2
    exact (contDiffAt_const.prodMk (contDiffAt_const.prodMk
      ((((((contDiffAt_const.mul h0).sub (contDiffAt_const.mul (hp 0))).smul contDiffAt_const).add
        (((contDiffAt_const.mul h0).add (contDiffAt_const.mul (hp 0))).smul contDiffAt_const)).add
        (((contDiffAt_const.mul h1).sub (contDiffAt_const.mul (hp 1))).smul contDiffAt_const)).add
        (((contDiffAt_const.mul h1).add (contDiffAt_const.mul (hp 1))).smul
          contDiffAt_const)))).contDiffWithinAt
  contDiffOn_coord := (contDiff_pi.2 fun i ↦ by
    fin_cases i <;>
      exact (contDiff_const.mul ((axisCoord _).contDiff.comp (contDiff_snd.comp contDiff_snd))).sub
        (contDiff_const.mul
          ((axisCoord _).contDiff.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
  param_mem v hv := by
    obtain ⟨e0, e1, e2, e3⟩ := co_pos (c * Real.sqrt (1 - v 0 ^ 2) - d * v 0)
      (d * Real.sqrt (1 - v 0 ^ 2) + c * v 0) (c' * Real.sqrt (1 - v 1 ^ 2) - d' * v 1)
      (d' * Real.sqrt (1 - v 1 ^ 2) + c' * v 1) 0 1
    have hp0 := sub_pos.2 hv.1
    have hp1 := sub_pos.2 hv.2
    have hq0 := Real.sq_sqrt hp0.le
    have hq1 := Real.sq_sqrt hp1.le
    have hs0 := Real.sqrt_pos.2 hp0
    have hs1 := Real.sqrt_pos.2 hp1
    refine ⟨mem_torusSet (by linear_combination (c ^ 2 + d ^ 2) * hq0 + h)
      (by linear_combination (c' ^ 2 + d' ^ 2) * hq1 + h'), ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e0, e1]; nlinarith
    · rw [e0, e1, show c * (d * Real.sqrt (1 - v 0 ^ 2) + c * v 0) -
        d * (c * Real.sqrt (1 - v 0 ^ 2) - d * v 0) = v 0 by linear_combination v 0 * h]
      exact hv.1
    · rw [e2, e3]; nlinarith
    · rw [e2, e3, show c' * (d' * Real.sqrt (1 - v 1 ^ 2) + c' * v 1) -
        d' * (c' * Real.sqrt (1 - v 1 ^ 2) - d' * v 1) = v 1 by linear_combination v 1 * h']
      exact hv.2
  coord_mem q hq := ⟨hq.1.2, hq.2.2⟩
  coord_param v hv := by
    obtain ⟨e0, e1, e2, e3⟩ := co_pos (c * Real.sqrt (1 - v 0 ^ 2) - d * v 0)
      (d * Real.sqrt (1 - v 0 ^ 2) + c * v 0) (c' * Real.sqrt (1 - v 1 ^ 2) - d' * v 1)
      (d' * Real.sqrt (1 - v 1 ^ 2) + c' * v 1) 0 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, e0, e1]
      linear_combination v 0 * h
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, e2, e3]
      linear_combination v 1 * h'
  param_coord q hq := by
    obtain ⟨⟨ht, ht', g, g', hpos⟩, ⟨p0, l0⟩, p1, l1⟩ := hq
    have r0 : Real.sqrt (1 - (c * co 1 q - d * co 0 q) ^ 2) = c * co 0 q + d * co 1 q := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) p0.le]
      linear_combination (-1 : ℝ) * (c ^ 2 + d ^ 2) * g - h
    have r1 : Real.sqrt (1 - (c' * co 3 q - d' * co 2 q) ^ 2) = c' * co 2 q + d' * co 3 q := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) p1.le]
      linear_combination (-1 : ℝ) * (c' ^ 2 + d' ^ 2) * g' - h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, r0, r1]
    refine Prod.ext ht.symm (Prod.ext ht'.symm ?_)
    show pos _ _ _ _ = q.2.2
    rw [show c * (c * co 0 q + d * co 1 q) - d * (c * co 1 q - d * co 0 q) = co 0 q by
        linear_combination co 0 q * h,
      show d * (c * co 0 q + d * co 1 q) + c * (c * co 1 q - d * co 0 q) = co 1 q by
        linear_combination co 1 q * h,
      show c' * (c' * co 2 q + d' * co 3 q) - d' * (c' * co 3 q - d' * co 2 q) = co 2 q by
        linear_combination co 2 q * h',
      show d' * (c' * co 2 q + d' * co 3 q) + c' * (c' * co 3 q - d' * co 2 q) = co 3 q by
        linear_combination co 3 q * h']
    exact hpos.symm

/-- Each point lies in the chart around it. -/
theorem mem_chart_source {q : SurfaceSpace} (hq : q ∈ torusSet) :
    q ∈ (chart _ _ _ _ hq.2.2.1 hq.2.2.2.1).source := by
  obtain ⟨-, -, g, g', -⟩ := hq
  refine ⟨⟨by nlinarith, ?_⟩, by nlinarith, ?_⟩
  · rw [show co 0 q * co 1 q - co 1 q * co 0 q = 0 by ring]; norm_num
  · rw [show co 2 q * co 3 q - co 3 q * co 2 q = 0 by ring]; norm_num

/-- The velocities of the two rotations. -/
def velocity (q : SurfaceSpace) : Fin 2 → SurfaceSpace :=
  ![(0, (0, pos (-co 1 q) (co 0 q) 0 0)), (0, (0, pos 0 0 (-co 3 q) (co 2 q)))]

/-- The velocities are tangent to the torus. -/
theorem velocity_mem {q : SurfaceSpace} (hq : q ∈ torusSet) (i : Fin 2) :
    velocity q i ∈ Submodule.span ℝ (tangentConeAt ℝ torusSet q) := by
  obtain ⟨ht, ht', g, g', hp⟩ := hq
  set x := co 0 q
  set y := co 1 q
  set z := co 2 q
  set w := co 3 q
  have key : ∀ (a b : ℝ → ℝ), (a = id ∧ b = 0) ∨ (a = 0 ∧ b = id) →
      HasDerivAt (fun θ ↦ ((0 : ℝ), ((1 : ℝ), pos
        (x * Real.cos (a θ) - y * Real.sin (a θ)) (x * Real.sin (a θ) + y * Real.cos (a θ))
        (z * Real.cos (b θ) - w * Real.sin (b θ)) (z * Real.sin (b θ) + w * Real.cos (b θ)))))
        (velocity q i) 0 →
      velocity q i ∈ Submodule.span ℝ (tangentConeAt ℝ torusSet q) := fun a b hab hc ↦ by
    refine Submodule.subset_span ?_
    have h0 : ((0 : ℝ), ((1 : ℝ), pos (x * Real.cos (a 0) - y * Real.sin (a 0))
        (x * Real.sin (a 0) + y * Real.cos (a 0)) (z * Real.cos (b 0) - w * Real.sin (b 0))
        (z * Real.sin (b 0) + w * Real.cos (b 0)))) = q := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [← hp] <;>
        exact Prod.ext ht.symm (Prod.ext ht'.symm rfl)
    have := hc.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ (0 : ℝ) by simp)
    rw [h0] at this
    refine tangentConeAt_mono ?_ (by simpa using this)
    rintro _ ⟨θ, -, rfl⟩
    exact mem_torusSet (by linear_combination (Real.cos_sq_add_sin_sq (a θ)) * (x ^ 2 + y ^ 2) + g)
      (by linear_combination (Real.cos_sq_add_sin_sq (b θ)) * (z ^ 2 + w ^ 2) + g')
  have hrot : ∀ x y : ℝ, HasDerivAt (fun θ ↦ x * Real.cos θ - y * Real.sin θ) (-y) 0 ∧
      HasDerivAt (fun θ ↦ x * Real.sin θ + y * Real.cos θ) x 0 := fun x y ↦
    ⟨((((Real.hasDerivAt_cos 0).const_mul x).sub
      ((Real.hasDerivAt_sin 0).const_mul y)).congr_deriv
        (by simp)),
      (((Real.hasDerivAt_sin 0).const_mul x).add ((Real.hasDerivAt_cos 0).const_mul y)).congr_deriv
        (by simp)⟩
  fin_cases i
  · refine key id 0 (.inl ⟨rfl, rfl⟩) ?_
    have h : HasDerivAt (fun θ ↦ pos (x * Real.cos θ - y * Real.sin θ)
        (x * Real.sin θ + y * Real.cos θ) z w) (pos (-y) x 0 0) 0 := by
      have := ((((hrot x y).1.smul_const (axis 0)).add ((hrot x y).2.smul_const (axis 1))).add
        (hasDerivAt_const (0 : ℝ) (z • axis 2))).add (hasDerivAt_const (0 : ℝ) (w • axis 3))
      exact this.congr_deriv (by simp [pos])
    have h' : HasDerivAt (fun θ : ℝ ↦ ((0 : ℝ), ((1 : ℝ),
        pos (x * Real.cos θ - y * Real.sin θ)
        (x * Real.sin θ + y * Real.cos θ) z w))) (0, (0, pos (-y) x 0 0)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk h)
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by simp)
  · refine key 0 id (.inr ⟨rfl, rfl⟩) ?_
    have h : HasDerivAt (fun θ ↦ pos x y (z * Real.cos θ - w * Real.sin θ)
        (z * Real.sin θ + w * Real.cos θ)) (pos 0 0 (-w) z) 0 := by
      have := (((hasDerivAt_const (0 : ℝ) (x • axis 0)).add
        (hasDerivAt_const (0 : ℝ) (y • axis 1))).add ((hrot z w).1.smul_const (axis 2))).add
        ((hrot z w).2.smul_const (axis 3))
      exact this.congr_deriv (by simp [pos])
    have h' : HasDerivAt (fun θ : ℝ ↦ ((0 : ℝ), ((1 : ℝ),
        pos x y (z * Real.cos θ - w * Real.sin θ)
        (z * Real.sin θ + w * Real.cos θ)))) (0, (0, pos 0 0 (-w) z)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk h)
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by simp)

/-- The velocities depend smoothly on the point. -/
theorem contDiff_velocity : ContDiff ℝ ∞ velocity := by
  have h : ∀ j, ContDiff ℝ ∞ fun q : SurfaceSpace ↦ axisCoord j q.2.2 := fun j ↦
    (axisCoord j).contDiff.comp (contDiff_snd.comp contDiff_snd)
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun q : SurfaceSpace ↦
      ((0 : ℝ), ((0 : ℝ), (-axisCoord 1 q.2.2) • axis 0 + axisCoord 0 q.2.2 • axis 1 +
        (0 : ℝ) • axis 2 + (0 : ℝ) • axis 3))
    exact contDiff_const.prodMk (contDiff_const.prodMk
      (((((h 1).neg.smul contDiff_const).add ((h 0).smul contDiff_const)).add
        contDiff_const).add contDiff_const))
  · show ContDiff ℝ ∞ fun q : SurfaceSpace ↦
      ((0 : ℝ), ((0 : ℝ), (0 : ℝ) • axis 0 + (0 : ℝ) • axis 1 +
        (-axisCoord 3 q.2.2) • axis 2 + axisCoord 2 q.2.2 • axis 3))
    exact contDiff_const.prodMk (contDiff_const.prodMk
      (((contDiff_const.add contDiff_const).add ((h 3).neg.smul contDiff_const)).add
        ((h 2).smul contDiff_const)))

open Classical in
/-- The torus framed by the velocities of its two rotations. -/
def surface : FramedSurface where
  carrier := torusSet
  frame q := if q ∈ torusSet then velocity q else 0
  isSubmanifold _ hq := ⟨_, mem_chart_source hq⟩
  contDiffOn_frame := contDiff_velocity.contDiffOn.congr fun q hq ↦ if_pos hq
  isTangentFrame p hp := by
    rw [if_pos hp]
    refine ⟨hp, LinearIndependent.pair_iff.2 fun a b hab ↦ ?_, velocity_mem hp⟩
    obtain ⟨-, -, g, g', -⟩ := hp
    have e : ∀ j, axisCoord j ((a • velocity p 0 + b • velocity p 1).2.2) = 0 := fun j ↦ by
      rw [show a • velocity p 0 + b • velocity p 1 = 0 from hab]; simp
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp [velocity, pos] at e0 e1 e2 e3
    refine ⟨?_, ?_⟩
    · rcases e0 with rfl | h0
      · rfl
      · rcases e1 with rfl | h1
        · rfl
        · rw [h0, h1] at g; norm_num at g
    · rcases e2 with rfl | h0
      · rfl
      · rcases e3 with rfl | h1
        · rfl
        · rw [h0, h1] at g'; norm_num at g'
  frame_eq_zero _ hq := if_neg hq

/-- The torus is compact. -/
theorem isCompact_torusSet : IsCompact torusSet := by
  have : torusSet = (fun a : ℝ × ℝ ↦ ((0 : ℝ), ((1 : ℝ),
      pos (Real.cos a.1) (Real.sin a.1) (Real.cos a.2) (Real.sin a.2)))) ''
        (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) := by
    ext q
    constructor
    · rintro ⟨ht, ht', g, g', hp⟩
      have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
          ∃ θ ∈ Icc (-Real.pi) Real.pi, Real.cos θ = x ∧ Real.sin θ = y := fun x y h ↦ by
        have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, show x * x + y * y = 1 by linarith]
          simp
        exact ⟨Complex.arg ⟨x, y⟩, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
          by rw [Complex.cos_arg (by rw [← norm_ne_zero_iff, hn]; norm_num), hn, div_one],
          by rw [Complex.sin_arg, hn, div_one]⟩
      obtain ⟨θ, hθ, c0, s0⟩ := key _ _ g
      obtain ⟨η, hη, c1, s1⟩ := key _ _ g'
      exact ⟨(θ, η), ⟨hθ, hη⟩,
        Prod.ext ht.symm (Prod.ext ht'.symm (by simp [c0, s0, c1, s1, ← hp]))⟩
    · rintro ⟨a, -, rfl⟩
      exact mem_torusSet (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image (by unfold pos; fun_prop)

open FramedPoints FramedSurface in
/-- The torus as a 2-endomorphism of the empty bordism. -/
def cell : FramedTwoBordism (FramedBordism.id empty) (FramedBordism.id empty) where
  toSurface := surface
  isCompact_inter K hK := isCompact_torusSet.inter_right
    (hK.isClosed.preimage continuous_heightTime)
  exists_bottom := ⟨-1, fun q hq ↦ by
    have h : q ∉ torusSet := fun h ↦ by
      have : q.1 < -1 := hq
      linarith [h.1]
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩
  exists_top := ⟨1, fun q hq ↦ by
    have h : q ∉ torusSet := fun h ↦ by
      have : 1 < q.1 := hq
      linarith [h.1]
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩
  exists_left := ⟨1, one_pos, fun q hq ↦ by
    have h : q ∉ torusSet := fun h ↦ by
      have : q.2.1 < 1 := hq
      linarith [h.2.1]
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩
  exists_right := ⟨1, fun q hq ↦ by
    have h : q ∉ torusSet := fun h ↦ by
      have : 1 < q.2.1 := hq
      linarith [h.2.1]
    exact ⟨iff_of_false h (Finset.notMem_empty _), (surface.frame_eq_zero q h).trans
      (empty.sheet.frame_eq_zero q (Finset.notMem_empty _)).symm⟩⟩

/-- The torus followed by any 2-bordism is no cylinder: it is never invertible. -/
theorem vcomp_ne_id
    (b : FramedTwoCell (FramedBordism.id FramedPoints.empty)
      (FramedBordism.id FramedPoints.empty)) :
    (FramedTwoCell.mk cell).vcomp b ≠
      FramedTwoCell.mk (FramedTwoBordism.id (FramedBordism.id FramedPoints.empty)) := by
  intro hb
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep b
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp cell T
  obtain ⟨K, -, φ, ψ, ⟨hφ, -, -⟩, -⟩ :=
    FramedTwoCell.mk_eq_mk_iff.1 ((FramedTwoCell.vcomp_mk hU).symm.trans hb)
  obtain ⟨c, k₁, k₂, hk, hS, -, hUS, -⟩ := hU
  have hp := mem_torusSet (x := 1) (y := 0) (z := 1) (w := 0) (by norm_num) (by norm_num)
  set p : SurfaceSpace := (0, (1, pos 1 0 1 0))
  have hlt : p ∈ FramedSurface.belowHeight k₂ := by
    show (0 : ℝ) < k₂
    by_contra hle
    exact Finset.notMem_empty _ ((hS p (show k₁ < (0 : ℝ) by linarith)).1.1 hp)
  exact Finset.notMem_empty _ (hφ ((hUS p hlt).1.2 hp))

end CobordismLow.FramedTorus
