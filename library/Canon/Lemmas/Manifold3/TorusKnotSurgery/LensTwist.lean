/-
The twist of the sphere that turns surgery on a torus knot into a cyclic quotient.
-/
import Canon.Lemmas.Knot.TorusKnotTube
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Module

/-!
# The twisting map of the exterior of a torus knot

Let `p`, `q`, `m` be integers and `N = 1 + m p q`.  Write a point of the 3-sphere as
`(‖z‖ α, ‖w‖ β)`, let `s` be its latitude, `2 s = arcsin (‖z‖² - ‖w‖²)`, and `e = α ^ p β ^ (-q)`,
so that the untwisted tube of the torus knot `T(p, q)` is a neighbourhood of `s = 0`, `e = 1`.
Let `σ = exp (i λ δ)`, where `δ ∈ (0, 2π]` is the angle of `e` and `λ` goes from `1` below the tube
to `0` above it.  The twisting map is

`(‖z‖ α, ‖w‖ β) ↦ (‖z‖ α ^ N σ ^ (-m q), ‖w‖ β α ^ (m p²) σ ^ (-m p))`.

It keeps `s` and `e`.  Outside the tube it is continuous and onto, and its point inverses are the
orbits of `(z, w) ↦ (ζ z, ζ ^ (-m p²) w)`, `ζ` a primitive root of unity of order `|N|`.

## Main results

* `Manifold3.TorusKnotSurgery.continuousOn_twistMap`: the map is continuous outside the tube.
* `Manifold3.TorusKnotSurgery.twistMap_eq_iff`: its point inverses.
* `Manifold3.TorusKnotSurgery.exists_twistMap_eq`: it is onto.
-/

open Metric Real Complex Set Topology
open Knot.TorusKnotTube (eps eps_pos eps_le_half)
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.TorusKnotSurgery

open Manifold3.WeightedAction (fstCoord sndCoord ofCoord)

/-- The unit sphere of `ℂ²`. -/
abbrev SphereC2 : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-! ### Directions -/

/-- The direction of a complex number, `1` for the number `0`. -/
def unitDir (z : ℂ) : Circle := Circle.exp (Complex.arg z)

/-- A number is its modulus times its direction. -/
theorem norm_mul_unitDir (z : ℂ) : (‖z‖ : ℂ) * (unitDir z : ℂ) = z := by
  rw [unitDir, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The direction of a nonzero number is the number divided by its modulus. -/
theorem coe_unitDir {z : ℂ} (hz : z ≠ 0) : (unitDir z : ℂ) = z / (‖z‖ : ℂ) := by
  rw [eq_div_iff (by simpa using hz), mul_comm, norm_mul_unitDir]

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem unitDir_ofReal_mul {r : ℝ} (hr : 0 < r) (u : Circle) : unitDir ((r : ℂ) * u) = u := by
  apply Circle.ext
  rw [coe_unitDir (mul_ne_zero (by exact_mod_cast hr.ne') u.coe_ne_zero), norm_mul,
    Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')

/-- Turning a nonzero number turns its direction. -/
theorem unitDir_mul (u : Circle) {z : ℂ} (hz : z ≠ 0) :
    unitDir ((u : ℂ) * z) = u * unitDir z := by
  apply Circle.ext
  rw [coe_unitDir (mul_ne_zero u.coe_ne_zero hz), Circle.coe_mul, coe_unitDir hz, norm_mul,
    Circle.norm_coe, one_mul, mul_div_assoc]

/-- The direction is continuous away from `0`. -/
theorem continuousOn_unitDir : ContinuousOn unitDir {z | z ≠ 0} := by
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  exact (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun z hz => by simpa using hz).congr fun z hz => coe_unitDir hz

/-- A product `‖f‖ u` is continuous as soon as `u` is continuous off the zeros of `f`. -/
theorem continuousOn_norm_mul {X : Type*} [TopologicalSpace X] {f : X → ℂ} {u : X → Circle}
    {S : Set X} (hf : Continuous f) (hu : ContinuousOn u (S ∩ {x | f x ≠ 0})) :
    ContinuousOn (fun x => (‖f x‖ : ℂ) * (u x : ℂ)) S := by
  intro x hx
  by_cases h : f x = 0
  · rw [ContinuousWithinAt, h]
    simp only [norm_zero, Complex.ofReal_zero, zero_mul]
    refine squeeze_zero_norm (a := fun y => ‖f y‖) (fun y => ?_) ?_
    · rw [norm_mul, Circle.norm_coe, Complex.norm_real, norm_norm, mul_one]
    simpa [h] using (hf.norm.continuousWithinAt (s := S) (x := x)).tendsto
  · have h1 : ContinuousWithinAt u S x :=
      (hu x ⟨hx, h⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage hf).mem_nhds h)))
    exact ((Complex.continuous_ofReal.comp hf.norm).continuousWithinAt).mul
      (continuous_subtype_val.continuousAt.comp_continuousWithinAt h1)

/-! ### Latitude, turn and shift -/

variable (p q m : ℤ)

/-- The radius of the tube of the torus knot in its coordinates `c + i s`. -/
def rad : ℝ := eps p q / √2

/-- The radius of the tube is positive. -/
theorem rad_pos : 0 < rad p q := div_pos (eps_pos p q) (by positivity)

/-- The radius of the tube is less than `eps p q`. -/
theorem rad_lt_eps : rad p q < eps p q :=
  div_lt_self (eps_pos p q) (Real.one_lt_sqrt_two)

/-- The radius of the tube is less than `1 / 2`. -/
theorem rad_lt_half : rad p q < 1 / 2 := (rad_lt_eps p q).trans_le (eps_le_half p q)

/-- The latitude `s` of the point with coordinates `z`, `w`. -/
def latitude (z w : ℂ) : ℝ := Real.arcsin (‖z‖ ^ 2 - ‖w‖ ^ 2) / 2

/-- The combination `α ^ p β ^ (-q)` of the directions, constant along the knot. -/
def turn (z w : ℂ) : Circle := unitDir z ^ p * unitDir w ^ (-q)

/-- The weight of the shift: one below the tube, zero above it. -/
def weight (s : ℝ) : ℝ := max 0 (min 1 (1 / 2 - s / rad p q))

/-- The angle in `(0, 2π]` of a point of the circle. -/
def angleRep (e : Circle) : ℝ := Complex.arg (-(e : ℂ)) + π

/-- The direction of the shift. -/
def shiftDir (s : ℝ) (e : Circle) : Circle := Circle.exp (weight p q s * angleRep e)

/-- The weight is continuous. -/
theorem continuous_weight : Continuous (weight p q) := by
  unfold weight
  fun_prop

/-- The weight is `0` from the latitude `rad / 2` upwards. -/
theorem weight_of_le {s : ℝ} (h : rad p q / 2 ≤ s) : weight p q s = 0 := by
  have := rad_pos p q
  have h1 : 1 / 2 ≤ s / rad p q := by rw [le_div_iff₀ this]; linarith
  rw [weight, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- The weight is `1` up to the latitude `-rad / 2`. -/
theorem weight_of_le_neg {s : ℝ} (h : s ≤ -(rad p q / 2)) : weight p q s = 1 := by
  have := rad_pos p q
  have h1 : s / rad p q ≤ -(1 / 2) := by rw [div_le_iff₀ this]; linarith
  rw [weight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The representative angle of a point of the circle is an angle of it. -/
theorem exp_angleRep (e : Circle) : Circle.exp (angleRep e) = e := by
  apply Circle.ext
  rw [angleRep, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_pi_mul_I]
  have h := Complex.norm_mul_exp_arg_mul_I (-(e : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [h, neg_mul_neg, mul_one]

/-- The representative angle is continuous away from `1`. -/
theorem continuousAt_angleRep {e : Circle} (he : e ≠ 1) : ContinuousAt angleRep e := by
  refine ContinuousAt.add ((Complex.continuousAt_arg ?_).comp
    (continuous_neg.comp continuous_subtype_val).continuousAt) continuousAt_const
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero, neg_nonpos] at h1 h2
  apply he
  apply Circle.ext
  have h3 := Complex.normSq_apply (e : ℂ)
  rw [Circle.normSq_coe, h2, mul_zero, add_zero] at h3
  exact Complex.ext (by simp only [Circle.coe_one, Complex.one_re]; nlinarith) (by simpa using h2)

/-- Outside the tube: no `c + i s` of modulus less than the radius has the angle `-(p² + q²) c`. -/
def OffTube (z w : ℂ) : Prop :=
  ∀ c : ℝ, c ^ 2 + latitude z w ^ 2 < rad p q ^ 2 →
    Circle.exp (-(((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * c)) ≠ turn p q z w

/-- Off the tube, within its band of latitudes, the turn is not `1`. -/
theorem turn_ne_one_of_offTube {z w : ℂ} (h : OffTube p q z w)
    (hs : |latitude z w| < rad p q) : turn p q z w ≠ 1 := fun he =>
  h 0 (by rw [zero_pow two_ne_zero, zero_add, ← sq_abs]; gcongr) (by simp [he])

/-! ### The twisting map -/

/-- The first direction of the image. -/
def twistFst (z w : ℂ) : Circle :=
  unitDir z ^ (1 + m * p * q) * shiftDir p q (latitude z w) (turn p q z w) ^ (-(m * q))

/-- The second direction of the image. -/
def twistSnd (z w : ℂ) : Circle :=
  unitDir w * unitDir z ^ (m * p * p) * shiftDir p q (latitude z w) (turn p q z w) ^ (-(m * p))

/-- The twist keeps the turn. -/
theorem twist_turn (z w : ℂ) :
    twistFst p q m z w ^ p * twistSnd p q m z w ^ (-q) = turn p q z w := by
  apply Additive.ofMul.injective
  simp only [twistFst, twistSnd, turn, ofMul_mul, ofMul_zpow]
  module

variable {p q m}

/-- Where the weight is `1` the second direction is a power of that of `w`. -/
theorem twistSnd_of_weight_eq_one {z w : ℂ} (h : weight p q (latitude z w) = 1) :
    twistSnd p q m z w = unitDir w ^ (1 + m * p * q) := by
  apply Additive.ofMul.injective
  simp only [twistSnd, shiftDir, h, one_mul, exp_angleRep, turn, ofMul_mul, ofMul_zpow]
  module

/-- Where the weight is `1` the first direction is that of `z` times a power of that of `w`. -/
theorem twistFst_of_weight_eq_one {z w : ℂ} (h : weight p q (latitude z w) = 1) :
    twistFst p q m z w = unitDir z * unitDir w ^ (m * q * q) := by
  apply Additive.ofMul.injective
  simp only [twistFst, shiftDir, h, one_mul, exp_angleRep, turn, ofMul_mul, ofMul_zpow]
  module

/-- Where the weight is `0` the first direction is a power of that of `z`. -/
theorem twistFst_of_weight_eq_zero {z w : ℂ} (h : weight p q (latitude z w) = 0) :
    twistFst p q m z w = unitDir z ^ (1 + m * p * q) := by
  simp [twistFst, shiftDir, h]

/-- Where the weight is `0` the second direction is that of `w` times a power of that of `z`. -/
theorem twistSnd_of_weight_eq_zero {z w : ℂ} (h : weight p q (latitude z w) = 0) :
    twistSnd p q m z w = unitDir w * unitDir z ^ (m * p * p) := by
  simp [twistSnd, shiftDir, h]

variable (p q m)

/-- The twisting map. -/
def twistMap (x : SphereC2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ofCoord ((‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) *
      twistFst p q m ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1))
    ((‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) *
      twistSnd p q m ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1))
    (by simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      using ComplexSphere.norm_sq_add x)

/-- The first coordinate of the image under the twisting map. -/
theorem fstCoord_twistMap (x : SphereC2) :
    fstCoord (twistMap p q m x) = (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) *
      twistFst p q m ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1) :=
  rfl

/-- The second coordinate of the image under the twisting map. -/
theorem sndCoord_twistMap (x : SphereC2) :
    sndCoord (twistMap p q m x) = (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) *
      twistSnd p q m ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1) :=
  rfl

/-- The twisting map keeps the latitude. -/
theorem latitude_twistMap (x : SphereC2) :
    latitude (fstCoord (twistMap p q m x)) (sndCoord (twistMap p q m x)) =
      latitude ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1) := by
  simp only [latitude, fstCoord_twistMap, sndCoord_twistMap, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, norm_norm]

/-- The twisting map keeps the turn. -/
theorem turn_twistMap (x : SphereC2) (h₀ : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0)
    (h₁ : (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0) :
    turn p q (fstCoord (twistMap p q m x)) (sndCoord (twistMap p q m x)) =
      turn p q ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1) := by
  rw [fstCoord_twistMap, sndCoord_twistMap]
  conv_lhs => rw [turn, unitDir_ofReal_mul (norm_pos_iff.2 h₀),
    unitDir_ofReal_mul (norm_pos_iff.2 h₁), twist_turn]

/-- The latitude is `π/4` on the circle `w = 0` and `-π/4` on the circle `z = 0`. -/
theorem ne_zero_of_abs_latitude_lt {z w : ℂ} (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    (latitude z w ≤ 1 / 2 → w ≠ 0) ∧ (-(1 / 2) ≤ latitude z w → z ≠ 0) := by
  have := Real.pi_gt_d2
  constructor
  · rintro hs rfl
    rw [latitude, norm_zero, zero_pow two_ne_zero, sub_zero,
      show ‖z‖ ^ 2 = 1 by simpa using h, Real.arcsin_one] at hs
    linarith
  · rintro hs rfl
    rw [latitude, norm_zero, zero_pow two_ne_zero, zero_sub,
      show ‖w‖ ^ 2 = 1 by simpa using h, Real.arcsin_neg_one] at hs
    linarith

/-- The part of the sphere that is mapped to the exterior of the tube. -/
def offTubeSet : Set SphereC2 :=
  {x | OffTube p q ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1)}

/-- The latitude is continuous on the sphere. -/
theorem continuous_latitude : Continuous fun x : SphereC2 =>
    latitude ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1) := by
  unfold latitude
  exact (Real.continuous_arcsin.comp (((ComplexSphere.continuous_coord 0).norm.pow 2).sub
    ((ComplexSphere.continuous_coord 1).norm.pow 2))).div_const 2

/-- The direction of a coordinate is continuous where the coordinate is not `0`. -/
theorem continuousOn_unitDir_coord (i : Fin 2) :
    ContinuousOn (fun x : SphereC2 => unitDir ((x : EuclideanSpace ℂ (Fin 2)) i))
      {x | (x : EuclideanSpace ℂ (Fin 2)) i ≠ 0} :=
  continuousOn_unitDir.comp (ComplexSphere.continuous_coord i).continuousOn fun _ hx => hx

/-- The twisting map is continuous outside the tube. -/
theorem continuousOn_twistMap : ContinuousOn (twistMap p q m) (offTubeSet p q) := by
  set c0 := fun x : SphereC2 => (x : EuclideanSpace ℂ (Fin 2)) 0 with hc0
  set c1 := fun x : SphereC2 => (x : EuclideanSpace ℂ (Fin 2)) 1 with hc1
  set lat := fun x : SphereC2 => latitude (c0 x) (c1 x) with hlat
  set P := {x : SphereC2 | rad p q / 2 ≤ lat x} with hP
  set Q := {x : SphereC2 | lat x ≤ -(rad p q / 2)} with hQ
  set B := {x : SphereC2 | |lat x| ≤ rad p q / 2} with hB
  have hPc : IsClosed P := isClosed_le continuous_const continuous_latitude
  have hQc : IsClosed Q := isClosed_le continuous_latitude continuous_const
  have hBc : IsClosed B := isClosed_le continuous_latitude.abs continuous_const
  have hr := rad_pos p q
  have hr2 := rad_lt_half p q
  -- where the coordinates do not vanish
  have hP0 : ∀ x ∈ P, c0 x ≠ 0 := fun x hx =>
    (ne_zero_of_abs_latitude_lt (ComplexSphere.norm_sq_add x)).2 (le_trans (by linarith) hx)
  have hQ1 : ∀ x ∈ Q, c1 x ≠ 0 := fun x hx =>
    (ne_zero_of_abs_latitude_lt (ComplexSphere.norm_sq_add x)).1 (le_trans hx (by linarith))
  have hB01 : ∀ x ∈ B, c0 x ≠ 0 ∧ c1 x ≠ 0 := fun x hx =>
    ⟨(ne_zero_of_abs_latitude_lt (ComplexSphere.norm_sq_add x)).2
        (by have := abs_le.1 (show |lat x| ≤ _ from hx); linarith [this.1]),
      (ne_zero_of_abs_latitude_lt (ComplexSphere.norm_sq_add x)).1
        (by have := abs_le.1 (show |lat x| ≤ _ from hx); linarith [this.2])⟩
  have hd0 := continuousOn_unitDir_coord 0
  have hd1 := continuousOn_unitDir_coord 1
  have hzpow : ∀ k : ℤ, Continuous fun u : Circle => u ^ k := fun k => continuous_zpow k
  have key : ∀ (f : SphereC2 → ℂ), Continuous f → ∀ (u : SphereC2 → Circle),
      ContinuousOn u (P ∩ {x | f x ≠ 0}) → ContinuousOn u (Q ∩ {x | f x ≠ 0}) →
      ContinuousOn u (B ∩ offTubeSet p q) →
      ContinuousOn (fun x => (‖f x‖ : ℂ) * (u x : ℂ)) (offTubeSet p q) := by
    intro f hf u h1 h2 h3
    have e1 := continuousOn_norm_mul hf h1
    have e2 := continuousOn_norm_mul hf h2
    have e3 : ContinuousOn (fun x => (‖f x‖ : ℂ) * (u x : ℂ)) (B ∩ offTubeSet p q) :=
      (Complex.continuous_ofReal.comp hf.norm).continuousOn.mul
        (continuous_subtype_val.comp_continuousOn h3)
    intro x hx
    have hcov : offTubeSet p q ⊆ (P ∪ Q) ∪ (B ∩ offTubeSet p q) := by
      intro y hy
      by_cases hyB : y ∈ B
      · exact Or.inr ⟨hyB, hy⟩
      · simp only [hB, Set.mem_ofPred_eq, abs_le, not_and_or, not_le] at hyB
        rcases hyB with h | h
        · exact Or.inl (Or.inr h.le)
        · exact Or.inl (Or.inl h.le)
    refine ContinuousWithinAt.mono ?_ (show offTubeSet p q ⊆
      (P ∩ offTubeSet p q ∪ Q ∩ offTubeSet p q) ∪ B ∩ offTubeSet p q from fun y hy => by
        rcases hcov hy with (h | h) | h
        exacts [Or.inl (Or.inl ⟨h, hy⟩), Or.inl (Or.inr ⟨h, hy⟩), Or.inr h])
    refine continuousWithinAt_union.2 ⟨continuousWithinAt_union.2 ⟨?_, ?_⟩, ?_⟩
    · by_cases h : x ∈ P
      · exact (e1 x h).mono inter_subset_left
      · exact continuousWithinAt_of_notMem_closure fun hc => h
          (hPc.closure_subset (closure_mono inter_subset_left hc))
    · by_cases h : x ∈ Q
      · exact (e2 x h).mono inter_subset_left
      · exact continuousWithinAt_of_notMem_closure fun hc => h
          (hQc.closure_subset (closure_mono inter_subset_left hc))
    · by_cases h : x ∈ B
      · exact e3 x ⟨h, hx⟩
      · exact continuousWithinAt_of_notMem_closure fun hc => h
          (hBc.closure_subset (closure_mono inter_subset_left hc))
  have hshift : ContinuousOn (fun x : SphereC2 => shiftDir p q (lat x) (turn p q (c0 x) (c1 x)))
      (B ∩ offTubeSet p q) := by
    intro x ⟨hxB, hx⟩
    have hne : turn p q (c0 x) (c1 x) ≠ 1 :=
      turn_ne_one_of_offTube p q hx (lt_of_le_of_lt hxB (by linarith))
    have ht : ContinuousWithinAt (fun x => turn p q (c0 x) (c1 x)) (B ∩ offTubeSet p q) x := by
      refine ContinuousWithinAt.mul ?_ ?_
      · exact ((hzpow p).comp_continuousOn hd0 x (hB01 x hxB).1).mono fun y hy => (hB01 y hy.1).1
      · exact ((hzpow (-q)).comp_continuousOn hd1 x (hB01 x hxB).2).mono
          fun y hy => (hB01 y hy.1).2
    exact Circle.exp.continuous.continuousAt.comp_continuousWithinAt
      (((continuous_weight p q).comp continuous_latitude).continuousWithinAt.mul
        (ContinuousAt.comp_continuousWithinAt (f := fun x => turn p q (c0 x) (c1 x))
          (continuousAt_angleRep hne) ht))
  unfold twistMap ofCoord
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  have h0 := key c0 (ComplexSphere.continuous_coord 0) (fun x => twistFst p q m (c0 x) (c1 x))
    ?_ ?_ ?_
  have h1 := key c1 (ComplexSphere.continuous_coord 1) (fun x => twistSnd p q m (c0 x) (c1 x))
    ?_ ?_ ?_
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp_continuousOn
      (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp_continuousOn h0
    · exact Complex.continuous_im.comp_continuousOn h0
    · exact Complex.continuous_re.comp_continuousOn h1
    · exact Complex.continuous_im.comp_continuousOn h1
  · refine ContinuousOn.congr (f := fun x => unitDir (c1 x) * unitDir (c0 x) ^ (m * p * p))
      ?_ fun x hx => twistSnd_of_weight_eq_zero (weight_of_le p q hx.1)
    exact (hd1.mono fun x hx => hx.2).mul
      ((hzpow _).comp_continuousOn (hd0.mono fun x hx => hP0 x hx.1))
  · refine ContinuousOn.congr (f := fun x => unitDir (c1 x) ^ (1 + m * p * q))
      ?_ fun x hx => twistSnd_of_weight_eq_one (weight_of_le_neg p q hx.1)
    exact (hzpow _).comp_continuousOn (hd1.mono fun x hx => hx.2)
  · exact ((hd1.mono fun x hx => (hB01 x hx.1).2).mul
      ((hzpow _).comp_continuousOn (hd0.mono fun x hx => (hB01 x hx.1).1))).mul
        ((hzpow _).comp_continuousOn hshift)
  · refine ContinuousOn.congr (f := fun x => unitDir (c0 x) ^ (1 + m * p * q))
      ?_ fun x hx => twistFst_of_weight_eq_zero (weight_of_le p q hx.1)
    exact (hzpow _).comp_continuousOn (hd0.mono fun x hx => hx.2)
  · refine ContinuousOn.congr (f := fun x => unitDir (c0 x) * unitDir (c1 x) ^ (m * q * q))
      ?_ fun x hx => twistFst_of_weight_eq_one (weight_of_le_neg p q hx.1)
    exact (hd0.mono fun x hx => hx.2).mul
      ((hzpow _).comp_continuousOn (hd1.mono fun x hx => hQ1 x hx.1))
  · exact ((hzpow _).comp_continuousOn (hd0.mono fun x hx => (hB01 x hx.1).1)).mul
      ((hzpow _).comp_continuousOn hshift)

/-! ### The point inverses -/

/-- The first direction of a rotated point. -/
theorem unitDir_rot_pow {N : ℤ} {ζ : Circle} (hζ : ζ ^ N = 1) (z : ℂ) (k : ℤ) :
    (‖(((ζ ^ k : Circle) : ℂ)) * z‖ : ℂ) * (unitDir (((ζ ^ k : Circle) : ℂ) * z) ^ N : Circle) =
      (‖z‖ : ℂ) * (unitDir z ^ N : Circle) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [norm_mul, Circle.norm_coe, one_mul, unitDir_mul _ hz, mul_zpow, ← zpow_mul, mul_comm k N,
    zpow_mul, hζ, one_zpow, one_mul]

variable {p q m}

/-- A number of the same modulus and a rotated direction is the rotated number. -/
theorem eq_mul_of_norm_eq {z z' : ℂ} {u : Circle} (h : ‖z'‖ = ‖z‖)
    (h' : unitDir z' = u * unitDir z) : z' = (u : ℂ) * z := by
  conv_rhs => rw [← norm_mul_unitDir z]
  rw [← norm_mul_unitDir z', h, h', Circle.coe_mul, mul_left_comm]

/-- The turn is invariant under the rotation. -/
theorem rot_turn {ζ : Circle} (hζ : ζ ^ (1 + m * p * q) = 1) (k : ℤ) {u v : Circle} :
    (ζ ^ k * u) ^ p * (ζ ^ (-(m * p * p) * k) * v) ^ (-q) = u ^ p * v ^ (-q) := by
  calc _ = (ζ ^ (1 + m * p * q)) ^ (p * k) * (u ^ p * v ^ (-q)) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow]
        module
    _ = _ := by rw [hζ, one_zpow, one_mul]

/-- The points with one image under the twisting map are the orbits of
`(z, w) ↦ (ζ z, ζ ^ (-m p²) w)`, `ζ` the primitive root of unity of order `|1 + m p q|`. -/
theorem twistMap_eq_iff (hN : 1 + m * p * q ≠ 0) (x y : SphereC2) :
    twistMap p q m x = twistMap p q m y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
        (Circle.exp (2 * π / (1 + m * p * q).natAbs) ^ k : Circle) *
          (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / (1 + m * p * q).natAbs) ^ (-(m * p * p) * k) : Circle) *
            (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  set N := 1 + m * p * q with hNdef
  set n := N.natAbs with hn
  set ζ := Circle.exp (2 * π / n) with hζdef
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.2 hN
  have hdvd : (n : ℤ) ∣ N := Int.natAbs_dvd.2 dvd_rfl
  have hζN : ζ ^ N = 1 := (Circle.exp_two_pi_div_zpow_eq_one_iff hn0 N).2 hdvd
  have hroot : ∀ v : Circle, v ^ N = 1 → ∃ k : ℤ, ζ ^ k = v := fun v hv =>
    Circle.exists_zpow_exp_two_pi_div_eq hn0 <| by
      rcases Int.natAbs_eq N with h | h <;> rw [h] at hv
      · rwa [zpow_natCast] at hv
      · rwa [zpow_neg, inv_eq_one, zpow_natCast] at hv
  set x0 := (x : EuclideanSpace ℂ (Fin 2)) 0
  set x1 := (x : EuclideanSpace ℂ (Fin 2)) 1
  set y0 := (y : EuclideanSpace ℂ (Fin 2)) 0
  set y1 := (y : EuclideanSpace ℂ (Fin 2)) 1
  have hxs : ‖x0‖ ^ 2 + ‖x1‖ ^ 2 = 1 := ComplexSphere.norm_sq_add x
  have hys : ‖y0‖ ^ 2 + ‖y1‖ ^ 2 = 1 := ComplexSphere.norm_sq_add y
  have hr := rad_pos p q
  have hr2 := rad_lt_half p q
  have := Real.pi_gt_d2
  have hlat0 : ∀ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 → z = 0 → weight p q (latitude z w) = 1 := by
    intro z w h hz
    refine weight_of_le_neg p q (le_of_not_gt fun hs => ?_)
    exact (ne_zero_of_abs_latitude_lt h).2 (by linarith) hz
  have hlat1 : ∀ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 → w = 0 → weight p q (latitude z w) = 0 := by
    intro z w h hw
    refine weight_of_le p q (le_of_not_gt fun hs => ?_)
    exact (ne_zero_of_abs_latitude_lt h).1 (by linarith) hw
  constructor
  · intro h
    have hfst := congrArg fstCoord h
    have hsnd := congrArg sndCoord h
    rw [fstCoord_twistMap, fstCoord_twistMap] at hfst
    rw [sndCoord_twistMap, sndCoord_twistMap] at hsnd
    have hn0' : ‖x0‖ = ‖y0‖ := by
      simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm] using
        congrArg norm hfst
    have hn1' : ‖x1‖ = ‖y1‖ := by
      simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm] using
        congrArg norm hsnd
    rw [← hn0'] at hfst
    rw [← hn1'] at hsnd
    rcases eq_or_ne x0 0 with hx0 | hx0
    · -- the circle `z = 0`
      have hy0 : y0 = 0 := norm_eq_zero.1 (by rw [← hn0', hx0, norm_zero])
      have hx1 : x1 ≠ 0 := fun h1 => by simp [hx0, h1] at hxs
      have hy1 : y1 ≠ 0 := fun h1 => hx1 (norm_eq_zero.1 (by rw [hn1', h1, norm_zero]))
      have e : twistSnd p q m x0 x1 = twistSnd p q m y0 y1 :=
        Circle.ext (mul_left_cancel₀ (by simpa using hx1) hsnd)
      rw [twistSnd_of_weight_eq_one (hlat0 _ _ hxs hx0),
        twistSnd_of_weight_eq_one (hlat0 _ _ hys hy0)] at e
      obtain ⟨j, hj⟩ := hroot (unitDir y1 / unitDir x1) (by rw [div_zpow, e, div_self'])
      refine ⟨-j * (m * q * q), by rw [hx0, hy0, mul_zero], ?_⟩
      have hmod : ζ ^ (-(m * p * p) * (-j * (m * q * q))) = ζ ^ j := by
        rw [show -(m * p * p) * (-j * (m * q * q)) = j + N * (j * (m * p * q - 1)) by
          rw [hNdef]; ring, zpow_add, zpow_mul, hζN, one_zpow, mul_one]
      exact eq_mul_of_norm_eq hn1'.symm (by rw [hmod, hj, div_mul_cancel])
    rcases eq_or_ne x1 0 with hx1 | hx1
    · -- the circle `w = 0`
      have hy1 : y1 = 0 := norm_eq_zero.1 (by rw [← hn1', hx1, norm_zero])
      have hy0 : y0 ≠ 0 := fun h1 => hx0 (norm_eq_zero.1 (by rw [hn0', h1, norm_zero]))
      have e : twistFst p q m x0 x1 = twistFst p q m y0 y1 :=
        Circle.ext (mul_left_cancel₀ (by simpa using hx0) hfst)
      rw [twistFst_of_weight_eq_zero (hlat1 _ _ hxs hx1),
        twistFst_of_weight_eq_zero (hlat1 _ _ hys hy1)] at e
      obtain ⟨k, hk⟩ := hroot (unitDir y0 / unitDir x0) (by rw [div_zpow, e, div_self'])
      refine ⟨k, ?_, by rw [hx1, hy1, mul_zero]⟩
      exact eq_mul_of_norm_eq hn0'.symm (by rw [hk, div_mul_cancel])
    -- off the two circles
    have hy0 : y0 ≠ 0 := fun h1 => hx0 (norm_eq_zero.1 (by rw [hn0', h1, norm_zero]))
    have hy1 : y1 ≠ 0 := fun h1 => hx1 (norm_eq_zero.1 (by rw [hn1', h1, norm_zero]))
    have e0 : twistFst p q m x0 x1 = twistFst p q m y0 y1 :=
      Circle.ext (mul_left_cancel₀ (by simpa using hx0) hfst)
    have e1 : twistSnd p q m x0 x1 = twistSnd p q m y0 y1 :=
      Circle.ext (mul_left_cancel₀ (by simpa using hx1) hsnd)
    have eL : latitude x0 x1 = latitude y0 y1 := by rw [latitude, latitude, hn0', hn1']
    have eT : turn p q x0 x1 = turn p q y0 y1 := by
      rw [← twist_turn p q m x0 x1, ← twist_turn p q m y0 y1, e0, e1]
    simp only [twistFst, twistSnd, eL, eT, mul_left_inj] at e0 e1
    obtain ⟨k, hk⟩ := hroot (unitDir y0 / unitDir x0) (by rw [div_zpow, e0, div_self'])
    refine ⟨k, ?_, ?_⟩
    · exact eq_mul_of_norm_eq hn0'.symm (by rw [hk, div_mul_cancel])
    · have : unitDir y1 = ζ ^ (-(m * p * p) * k) * unitDir x1 := by
        rw [mul_comm (-(m * p * p)) k, zpow_mul, hk]
        calc unitDir y1 = unitDir y1 * unitDir y0 ^ (m * p * p) * unitDir y0 ^ (-(m * p * p)) := by
              rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          _ = _ := by
              rw [← e1, div_zpow]
              apply Additive.ofMul.injective
              simp only [div_eq_mul_inv, ofMul_mul, ofMul_inv, ofMul_zpow]
              module
      exact eq_mul_of_norm_eq hn1'.symm this
  · rintro ⟨k, h0, h1⟩
    refine WeightedAction.ext_coord ?_ ?_ <;>
      simp only [fstCoord_twistMap, sndCoord_twistMap]
    · change (‖x0‖ : ℂ) * twistFst p q m x0 x1 = (‖y0‖ : ℂ) * twistFst p q m y0 y1
      rw [show y0 = ((ζ ^ k : Circle) : ℂ) * x0 from h0,
        show y1 = ((ζ ^ (-(m * p * p) * k) : Circle) : ℂ) * x1 from h1]
      rcases eq_or_ne x0 0 with hx0 | hx0
      · simp [hx0]
      rcases eq_or_ne x1 0 with hx1 | hx1
      · rw [twistFst_of_weight_eq_zero (hlat1 _ _ hxs hx1),
          twistFst_of_weight_eq_zero (hlat1 _ _ (by
            rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]; exact hxs)
            (by rw [hx1, mul_zero])), unitDir_rot_pow hζN]
      simp only [twistFst, latitude, turn, unitDir_mul _ hx0, unitDir_mul _ hx1, norm_mul,
        Circle.norm_coe, one_mul]
      rw [rot_turn hζN k, mul_zpow _ _ N, ← zpow_mul, mul_comm k N, zpow_mul, hζN, one_zpow,
        one_mul]
    · change (‖x1‖ : ℂ) * twistSnd p q m x0 x1 = (‖y1‖ : ℂ) * twistSnd p q m y0 y1
      rw [show y0 = ((ζ ^ k : Circle) : ℂ) * x0 from h0,
        show y1 = ((ζ ^ (-(m * p * p) * k) : Circle) : ℂ) * x1 from h1]
      rcases eq_or_ne x1 0 with hx1 | hx1
      · simp [hx1]
      rcases eq_or_ne x0 0 with hx0 | hx0
      · rw [twistSnd_of_weight_eq_one (hlat0 _ _ hxs hx0),
          twistSnd_of_weight_eq_one (hlat0 _ _ (by
            rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]; exact hxs)
            (by rw [hx0, mul_zero])), unitDir_rot_pow hζN]
      simp only [twistSnd, latitude, turn, unitDir_mul _ hx0, unitDir_mul _ hx1, norm_mul,
        Circle.norm_coe, one_mul]
      rw [rot_turn hζN k]
      congr 3
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module

/-- Every point is the image of a point of the sphere with the same latitude and turn. -/
theorem exists_twistMap_eq (hN : 1 + m * p * q ≠ 0)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ∃ x : SphereC2, twistMap p q m x = y ∧
      (OffTube p q (fstCoord y) (sndCoord y) → x ∈ offTubeSet p q) := by
  set z := fstCoord y
  set w := sndCoord y
  have hy : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := WeightedAction.norm_sq_add_norm_sq y
  set σ := shiftDir p q (latitude z w) (turn p q z w)
  obtain ⟨α, hα⟩ := exists_zpow_eq hN (unitDir z * σ ^ (m * q))
  set β : Circle := unitDir w * σ ^ (m * p) * α ^ (-(m * p * p))
  have hx : ‖(‖z‖ : ℂ) * α‖ ^ 2 + ‖(‖w‖ : ℂ) * β‖ ^ 2 = 1 := by
    simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm] using hy
  set x := ComplexSphere.mk _ _ hx
  have hL : latitude ((‖z‖ : ℂ) * α) ((‖w‖ : ℂ) * β) = latitude z w := by
    simp only [latitude, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  have htf : ∀ u : Circle, ∀ v : ℂ, v ≠ 0 → unitDir ((‖v‖ : ℂ) * u) = u := fun u v hv =>
    unitDir_ofReal_mul (norm_pos_iff.2 hv) u
  have hr := rad_pos p q
  have hr2 := rad_lt_half p q
  have := Real.pi_gt_d2
  have hT : z ≠ 0 → w ≠ 0 →
      turn p q ((‖z‖ : ℂ) * α) ((‖w‖ : ℂ) * β) = turn p q z w := fun hz hw => by
    simp only [turn, htf _ _ hz, htf _ _ hw, β]
    have hα' : α ^ (1 + m * p * q) = unitDir z * σ ^ (m * q) := hα
    calc α ^ p * (unitDir w * σ ^ (m * p) * α ^ (-(m * p * p))) ^ (-q)
        = (α ^ (1 + m * p * q)) ^ p * σ ^ (-(m * p * q)) * unitDir w ^ (-q) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_zpow]
          module
      _ = unitDir z ^ p * unitDir w ^ (-q) := by
          rw [hα']
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_zpow]
          module
  refine ⟨x, WeightedAction.ext_coord ?_ ?_, fun hoff c hc he => ?_⟩
  · rcases eq_or_ne z 0 with hz | hz
    · rw [fstCoord_twistMap]
      change _ = z
      simp [x, hz]
    have hfst : twistFst p q m ((‖z‖ : ℂ) * α) ((‖w‖ : ℂ) * β) = unitDir z := by
      rcases eq_or_ne w 0 with hw | hw
      · have h0 : weight p q (latitude z w) = 0 :=
          weight_of_le p q (le_of_not_gt fun hs =>
            (ne_zero_of_abs_latitude_lt hy).1 (by linarith) hw)
        have hσ : σ = 1 := by simp [σ, shiftDir, h0]
        rw [twistFst_of_weight_eq_zero (hL ▸ h0), htf _ _ hz]
        simpa [hσ] using hα
      · simp only [twistFst, hL, hT hz hw, htf _ _ hz]
        rw [hα, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    rw [fstCoord_twistMap]
    simp only [x, ComplexSphere.mk_zero, ComplexSphere.mk_one, hfst, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, norm_norm]
    exact norm_mul_unitDir z
  · rcases eq_or_ne w 0 with hw | hw
    · rw [sndCoord_twistMap]
      change _ = w
      simp [x, hw]
    have hsnd : twistSnd p q m ((‖z‖ : ℂ) * α) ((‖w‖ : ℂ) * β) = unitDir w := by
      rcases eq_or_ne z 0 with hz | hz
      · have h1 : weight p q (latitude z w) = 1 :=
          weight_of_le_neg p q (le_of_not_gt fun hs =>
            (ne_zero_of_abs_latitude_lt hy).2 (by linarith) hz)
        have hσ : σ = unitDir w ^ (-q) := by
          simp only [σ, shiftDir, h1, one_mul, exp_angleRep]
          simp [turn, hz, unitDir]
        rw [twistSnd_of_weight_eq_one (hL ▸ h1), htf _ _ hw]
        have hα' : α ^ (1 + m * p * q) = σ ^ (m * q) := by simpa [hz, unitDir] using hα
        calc β ^ (1 + m * p * q)
            = (unitDir w * σ ^ (m * p)) ^ (1 + m * p * q) *
                (α ^ (1 + m * p * q)) ^ (-(m * p * p)) := by
              apply Additive.ofMul.injective
              simp only [β, ofMul_mul, ofMul_zpow]
              module
          _ = unitDir w := by
              rw [hα', hσ]
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_zpow]
              module
      · simp only [twistSnd, hL, hT hz hw, htf _ _ hw, htf _ _ hz, β]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow, σ]
        module
    rw [sndCoord_twistMap]
    simp only [x, ComplexSphere.mk_zero, ComplexSphere.mk_one, hsnd, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, norm_norm]
    exact norm_mul_unitDir w
  · simp only [x, ComplexSphere.mk_zero, ComplexSphere.mk_one, hL] at hc he
    by_cases hz : z = 0
    · have := abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg c)) hc) hr.le
      exact (ne_zero_of_abs_latitude_lt hy).2 (by linarith [(abs_lt.1 this).1]) hz
    by_cases hw : w = 0
    · have := abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg c)) hc) hr.le
      exact (ne_zero_of_abs_latitude_lt hy).1 (by linarith [(abs_lt.1 this).2]) hw
    rw [hT hz hw] at he
    exact hoff c hc he

end Manifold3.TorusKnotSurgery
