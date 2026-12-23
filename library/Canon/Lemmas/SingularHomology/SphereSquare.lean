import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Homotopy.Equiv

/-!
# The squaring map of a sphere

The squaring map of the sphere `S^(d+1)` squares the complex number formed by the last two
coordinates of a point, keeps the other coordinates, and projects the result radially back to the
sphere.  For `d = 0` it is the map `z ↦ z ^ 2` of the circle.  It fixes the pole `(1, 0, …, 0)`;
for `d ≥ 1` each of the poles `(±1, 0, …, 0)` is its own only preimage; and the squaring map
commutes with the inclusion of the equator, the sphere of the vectors whose first coordinate is
zero.  The inclusion of the equator is a homotopy equivalence onto the complement of the two
poles.

## Main definitions and results

* `SphereSquare.sq d`: the squaring of the last two coordinates on `ℝ^(d+2)`.
* `SphereSquare.squareMap d`: the squaring map of the sphere `S^(d+1)`.
* `SphereSquare.pole d`: the pole `(1, 0, …, 0)` of `S^(d+1)`.
* `SphereSquare.equator d`: the inclusion of `S^(d+1)` in `S^(d+2)` as the equator, with values
  in the complement of the two poles.
* `SphereSquare.squareMap_pole`, `SphereSquare.squareMap_eq_pole_iff`,
  `SphereSquare.squareMap_eq_neg_pole_iff`: the poles and their preimages.
* `SphereSquare.squareMap_equator`: the squaring maps commute with the equator.
* `SphereSquare.exists_homotopyEquiv_equator`: the equator is a homotopy equivalence onto the
  complement of the poles.
-/

open Metric

namespace SphereSquare

/-- The squaring of the complex number formed by the last two coordinates of a vector of
`ℝ^(d+2)`, the other coordinates being kept. -/
def sq : (d : ℕ) → (Fin (d + 2) → ℝ) → Fin (d + 2) → ℝ
  | 0, p => ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1]
  | d + 1, p => Fin.cons (p 0) (sq d (Fin.tail p))

/-- On the plane the map `sq 0` is the squaring of complex numbers, `(x, y) ↦ (x² - y², 2 x y)`. -/
theorem sq_zero_apply (p : Fin 2 → ℝ) : sq 0 p = ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1] :=
  rfl

/-- The map `sq (d + 1)` keeps the first coordinate of a vector and applies `sq d` to the remaining
ones. -/
theorem sq_succ_apply (d : ℕ) (p : Fin (d + 1 + 2) → ℝ) :
    sq (d + 1) p = Fin.cons (p 0) (sq d (Fin.tail p)) :=
  rfl

/-- The map `sq d` is continuous. -/
theorem continuous_sq (d : ℕ) : Continuous (sq d) := by
  induction d with
  | zero =>
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((continuous_apply 0).pow 2).sub ((continuous_apply 1).pow 2)
    · exact (continuous_const.mul (continuous_apply 0)).mul (continuous_apply 1)
  | succ d ih =>
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_apply 0
    | succ j =>
      exact (continuous_apply j).comp
        (ih.comp (continuous_pi fun k => continuous_apply k.succ))

/-- The vector `sq d p` is zero if and only if `p` is zero. -/
theorem sq_eq_zero_iff (d : ℕ) {p : Fin (d + 2) → ℝ} : sq d p = 0 ↔ p = 0 := by
  induction d with
  | zero =>
    constructor
    · intro h
      have h0 : p 0 ^ 2 - p 1 ^ 2 = 0 := congrFun h 0
      have h1 : 2 * p 0 * p 1 = 0 := congrFun h 1
      have h1' : p 0 * p 1 = 0 := by linarith
      have h2 : p 0 = 0 ∧ p 1 = 0 := by
        rcases mul_eq_zero.1 h1' with h2 | h2
        · refine ⟨h2, ?_⟩
          rw [h2] at h0
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        · refine ⟨?_, h2⟩
          rw [h2] at h0
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      funext i
      fin_cases i
      · exact h2.1
      · exact h2.2
    · rintro rfl
      funext i
      fin_cases i <;> simp [sq]
  | succ d ih =>
    constructor
    · intro h
      have h0 : p 0 = 0 := congrFun h 0
      have ht : sq d (Fin.tail p) = 0 := funext fun j => congrFun h j.succ
      have ht' := ih.1 ht
      funext i
      induction i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun ht' j
    · rintro rfl
      have ht : sq d (Fin.tail (0 : Fin (d + 1 + 2) → ℝ)) = 0 := ih.2 rfl
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact congrFun ht j

/-- The map `sq d` takes no point of the unit sphere to the zero vector. -/
theorem toLp_sq_ne_zero (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    WithLp.toLp 2 (sq d (WithLp.ofLp p.1)) ≠ 0 := by
  rw [Ne, WithLp.toLp_eq_zero, sq_eq_zero_iff, WithLp.ofLp_eq_zero]
  exact ne_zero_of_mem_unit_sphere p

/-- The squaring map of the sphere `S^(d+1)`: the map `sq d` followed by the radial projection. -/
noncomputable def squareMap (d : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
  ⟨fun p => ⟨‖WithLp.toLp 2 (sq d (WithLp.ofLp p.1))‖⁻¹ • WithLp.toLp 2 (sq d (WithLp.ofLp p.1)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (toLp_sq_ne_zero d p))⟩, by
    have hv : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 =>
        WithLp.toLp 2 (sq d (WithLp.ofLp p.1)) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_sq d).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
    exact Continuous.subtype_mk
      ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2 (toLp_sq_ne_zero d p)).smul hv) _⟩

/-- As a vector, the value of the squaring map at a point `p` of the sphere is the vector `sq d p`
divided by its norm. -/
theorem coe_squareMap (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    (squareMap d p : EuclideanSpace ℝ (Fin (d + 2))) =
      ‖WithLp.toLp 2 (sq d (WithLp.ofLp p.1))‖⁻¹ • WithLp.toLp 2 (sq d (WithLp.ofLp p.1)) :=
  rfl

/-- The pole `(1, 0, …, 0)` of the sphere `S^(d+1)`. -/
noncomputable def pole (d : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The map `sq d` fixes the first basis vector `(1, 0, …, 0)`. -/
theorem sq_single_zero (d : ℕ) : sq d (Pi.single 0 1) = Pi.single 0 1 := by
  cases d with
  | zero =>
    funext i
    fin_cases i <;> simp [sq]
  | succ d =>
    have ht : Fin.tail (Pi.single 0 1 : Fin (d + 1 + 2) → ℝ) = 0 :=
      funext fun j => Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1
    rw [sq_succ_apply, ht, (sq_eq_zero_iff d).2 rfl]
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_ne_zero]

/-- The squaring map of the sphere fixes the pole. -/
theorem squareMap_pole (d : ℕ) : squareMap d (pole d) = pole d := by
  refine Subtype.ext ?_
  have h : WithLp.toLp 2 (sq d (WithLp.ofLp (pole d).1)) = EuclideanSpace.single 0 1 :=
    congrArg (WithLp.toLp 2) (sq_single_zero d)
  rw [coe_squareMap, h, PiLp.norm_single, norm_one, inv_one, one_smul]
  rfl

/-- The squaring map fixes the points of `S^(d+2)` all of whose coordinates but the first are
zero. -/
theorem squareMap_eq_self_of_tail_eq_zero (d : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)
    (h : Fin.tail (WithLp.ofLp p.1) = 0) : squareMap (d + 1) p = p := by
  refine Subtype.ext ?_
  have hsq : sq (d + 1) (WithLp.ofLp p.1) = WithLp.ofLp p.1 := by
    rw [sq_succ_apply, h, (sq_eq_zero_iff d).2 rfl]
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact (congrFun h j).symm
  rw [coe_squareMap, hsq, WithLp.toLp_ofLp, mem_sphere_zero_iff_norm.1 p.2, inv_one, one_smul]

/-- A point of `S^(d+2)` whose image under the squaring map has all coordinates but the first
equal to zero has this property itself. -/
theorem tail_eq_zero_of_squareMap (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)
    (h : ∀ j : Fin (d + 2), (squareMap (d + 1) p).1 j.succ = 0) :
    Fin.tail (WithLp.ofLp p.1) = 0 := by
  refine (sq_eq_zero_iff d).1 (funext fun j => ?_)
  have hj : ‖WithLp.toLp 2 (sq (d + 1) (WithLp.ofLp p.1))‖⁻¹ *
      sq d (Fin.tail (WithLp.ofLp p.1)) j = 0 := h j
  exact (mul_eq_zero.1 hj).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.2 (toLp_sq_ne_zero (d + 1) p)))

/-- Every coordinate of the pole after the first is zero. -/
theorem pole_apply_succ (d : ℕ) (j : Fin (d + 1)) : (pole d).1 j.succ = 0 :=
  Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1

/-- The coordinates of the pole after the first form the zero vector. -/
theorem tail_pole (d : ℕ) : Fin.tail (WithLp.ofLp (pole d).1) = 0 :=
  funext fun j => pole_apply_succ d j

/-- The squaring map of `S^(d+2)` takes a point to the pole if and only if the point is the pole. -/
theorem squareMap_eq_pole_iff (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1) :
    squareMap (d + 1) p = pole (d + 1) ↔ p = pole (d + 1) := by
  constructor
  · intro h
    have ht := tail_eq_zero_of_squareMap d p fun j => by rw [h]; exact pole_apply_succ (d + 1) j
    rw [← squareMap_eq_self_of_tail_eq_zero d p ht, h]
  · rintro rfl
    exact squareMap_pole (d + 1)

/-- The squaring map of `S^(d+2)` takes a point to the antipode of the pole if and only if the point
is the antipode of the pole. -/
theorem squareMap_eq_neg_pole_iff (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1) :
    squareMap (d + 1) p = -pole (d + 1) ↔ p = -pole (d + 1) := by
  have hneg : ∀ j : Fin (d + 2), (-pole (d + 1)).1 j.succ = 0 := fun j => by
    change -((pole (d + 1)).1 j.succ) = 0
    rw [pole_apply_succ, neg_zero]
  constructor
  · intro h
    have ht := tail_eq_zero_of_squareMap d p fun j => by rw [h]; exact hneg j
    rw [← squareMap_eq_self_of_tail_eq_zero d p ht, h]
  · rintro rfl
    exact squareMap_eq_self_of_tail_eq_zero d _ (funext hneg)

/-! ### The equator -/

/-- Putting a zero coordinate in front of a vector does not change its Euclidean norm. -/
theorem norm_toLp_cons_zero {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Fin.cons 0 v : Fin (n + 1) → ℝ)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp

/-- Multiplication by a real number commutes with putting a zero coordinate in front of a vector. -/
theorem smul_toLp_cons_zero {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    c • WithLp.toLp 2 (Fin.cons 0 v : Fin (n + 1) → ℝ) = WithLp.toLp 2 (Fin.cons 0 (c • v)) := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- The first coordinate of the pole is `1`. -/
theorem pole_apply_zero (d : ℕ) : (pole d).1 0 = 1 :=
  show (Pi.single 0 1 : Fin (d + 2) → ℝ) 0 = 1 from Pi.single_eq_same 0 1

/-- The first coordinate of the antipode of the pole is `-1`. -/
theorem neg_pole_apply_zero (d : ℕ) : (-pole d).1 0 = -1 := by
  change -((pole d).1 0) = -1
  rw [pole_apply_zero]

/-- The equator of `S^(d+2)`: the sphere `S^(d+1)` of the vectors with first coordinate zero, in
the complement of the two poles. -/
noncomputable def equator (d : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
        {-pole (d + 1)}ᶜ)) :=
  ⟨fun w => ⟨⟨WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp w.1)), by
        rw [mem_sphere_zero_iff_norm, norm_toLp_cons_zero, WithLp.toLp_ofLp]
        exact mem_sphere_zero_iff_norm.1 w.2⟩, by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h0 : (0 : ℝ) = (pole (d + 1)).1 0 :=
          congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1 => q.1 0) h
        exact zero_ne_one (h0.trans (pole_apply_zero (d + 1)))
      · have h0 : (0 : ℝ) = (-pole (d + 1)).1 0 :=
          congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1 => q.1 0) h
        have h1 : (0 : ℝ) = -1 := h0.trans (neg_pole_apply_zero (d + 1))
        linarith⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _) _
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ j =>
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

/-- As a vector, the point of the equator of `S^(d+2)` over a point `w` of `S^(d+1)` is `w` with a
zero coordinate put in front. -/
theorem coe_equator (d : ℕ) (w : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    ((equator d w).1 : EuclideanSpace ℝ (Fin (d + 1 + 2))) =
      WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp w.1)) :=
  rfl

/-- The squaring map of `S^(d+2)` takes the point of the equator over a point `w` of `S^(d+1)` to
the point of the equator over the image of `w` under the squaring map of `S^(d+1)`. -/
theorem squareMap_equator (d : ℕ) (w : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    squareMap (d + 1) (equator d w).1 = (equator d (squareMap d w)).1 := by
  refine Subtype.ext ?_
  have hsq : sq (d + 1) (WithLp.ofLp (equator d w).1.1) = Fin.cons 0 (sq d (WithLp.ofLp w.1)) :=
    rfl
  rw [coe_squareMap, hsq, norm_toLp_cons_zero, smul_toLp_cons_zero, coe_equator]
  rfl

/-! ### The equator is a deformation retract of the complement of the poles -/

/-- Every coordinate of the antipode of the pole after the first is zero. -/
theorem neg_pole_apply_succ (d : ℕ) (j : Fin (d + 1)) : (-pole d).1 j.succ = 0 := by
  change -((pole d).1 j.succ) = 0
  rw [pole_apply_succ, neg_zero]

/-- A point of the sphere whose coordinates other than the first are zero is one of the two
poles. -/
theorem eq_pole_or_eq_neg_pole_of_tail_eq_zero (d : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (h : Fin.tail (WithLp.ofLp p.1) = 0) :
    p = pole d ∨ p = -pole d := by
  have hz : ∀ j : Fin (d + 1), p.1 j.succ = 0 := fun j => congrFun h j
  have hn : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hn
  simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero] at hn
  rcases mul_self_eq_one_iff.1 ((pow_two (p.1 0)).symm.trans hn) with h0 | h0
  · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
    induction i using Fin.cases with
    | zero => exact h0.trans (pole_apply_zero d).symm
    | succ j => exact (hz j).trans (pole_apply_succ d j).symm
  · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
    induction i using Fin.cases with
    | zero => exact h0.trans (neg_pole_apply_zero d).symm
    | succ j => exact (hz j).trans (neg_pole_apply_succ d j).symm

/-- A point of the sphere other than the poles has a nonzero coordinate other than the first. -/
theorem toLp_tail_ne_zero (d : ℕ)
    (y : ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
      {-pole (d + 1)}ᶜ)) :
    WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1)) ≠ 0 := by
  rw [Ne, WithLp.toLp_eq_zero]
  intro h
  rcases eq_pole_or_eq_neg_pole_of_tail_eq_zero (d + 1) y.1 h with h1 | h1
  · exact y.2.1 h1
  · exact y.2.2 h1

/-- The retraction of the complement of the poles of `S^(d+2)` onto the equator: the first
coordinate is dropped, and the result is projected radially to `S^(d+1)`. -/
noncomputable def equatorRetraction (d : ℕ) :
    C(↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
        {-pole (d + 1)}ᶜ), sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
  ⟨fun y => ⟨‖WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1))‖⁻¹ •
      WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (toLp_tail_ne_zero d y))⟩, by
    have hv : Continuous fun y : ↥(({pole (d + 1)}ᶜ :
        Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩ {-pole (d + 1)}ᶜ) =>
        WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (continuous_apply j.succ).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_subtype_val)))
    exact Continuous.subtype_mk
      ((hv.norm.inv₀ fun y => norm_ne_zero_iff.2 (toLp_tail_ne_zero d y)).smul hv) _⟩

/-- The retraction onto the equator takes the point of the equator over a point `w` of `S^(d+1)`
back to `w`. -/
theorem equatorRetraction_equator (d : ℕ) (w : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    equatorRetraction d (equator d w) = w := by
  refine Subtype.ext ?_
  change ‖WithLp.toLp 2 (Fin.tail (Fin.cons 0 (WithLp.ofLp w.1) : Fin (d + 1 + 2) → ℝ))‖⁻¹ •
    WithLp.toLp 2 (Fin.tail (Fin.cons 0 (WithLp.ofLp w.1) : Fin (d + 1 + 2) → ℝ)) = w.1
  rw [Fin.tail_cons, WithLp.toLp_ofLp, mem_sphere_zero_iff_norm.1 w.2, inv_one, one_smul]

/-- The point `s • y + (1 - s) • e` of the segment from the point `e` of the equator under `y`
to the point `y` of the complement of the poles. -/
noncomputable def equatorSegment (d : ℕ) (s : unitInterval)
    (y : ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
      {-pole (d + 1)}ᶜ)) : EuclideanSpace ℝ (Fin (d + 1 + 2)) :=
  (s : ℝ) • y.1.1 + (1 - (s : ℝ)) • (equator d (equatorRetraction d y)).1.1

/-- The coordinates after the first of the point `equatorSegment d s y` are those of `y` multiplied
by `s + (1 - s) / ‖y'‖`, where `y'` is the vector of the coordinates of `y` after the first. -/
theorem toLp_tail_equatorSegment (d : ℕ) (s : unitInterval)
    (y : ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
      {-pole (d + 1)}ᶜ)) :
    WithLp.toLp 2 (Fin.tail (WithLp.ofLp (equatorSegment d s y))) =
      ((s : ℝ) + (1 - (s : ℝ)) * ‖WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1))‖⁻¹) •
        WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1)) := by
  refine PiLp.ext fun j => ?_
  change (s : ℝ) * y.1.1 j.succ + (1 - (s : ℝ)) *
      (‖WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1))‖⁻¹ * y.1.1 j.succ) =
    ((s : ℝ) + (1 - (s : ℝ)) * ‖WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1))‖⁻¹) * y.1.1 j.succ
  ring

/-- The coordinates after the first of the point `equatorSegment d s y` are not all zero. -/
theorem toLp_tail_equatorSegment_ne_zero (d : ℕ) (s : unitInterval)
    (y : ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
      {-pole (d + 1)}ᶜ)) :
    WithLp.toLp 2 (Fin.tail (WithLp.ofLp (equatorSegment d s y))) ≠ 0 := by
  rw [toLp_tail_equatorSegment]
  have hT := toLp_tail_ne_zero d y
  have hpos : 0 < ‖WithLp.toLp 2 (Fin.tail (WithLp.ofLp y.1.1))‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 hT)
  refine smul_ne_zero (ne_of_gt ?_) hT
  rcases s.2.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_add, sub_zero, one_mul]
    exact hpos
  · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.2 s.2.2) hpos.le)

/-- The point `equatorSegment d s y` is not the zero vector. -/
theorem equatorSegment_ne_zero (d : ℕ) (s : unitInterval)
    (y : ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
      {-pole (d + 1)}ᶜ)) : equatorSegment d s y ≠ 0 := fun h =>
  toLp_tail_equatorSegment_ne_zero d s y (by rw [h]; rfl)

/-- A point of the sphere with a nonzero coordinate other than the first is not a pole. -/
theorem mem_compl_poles_of_tail_ne_zero (d : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (h : Fin.tail (WithLp.ofLp p.1) ≠ 0) :
    p ∈ ({pole d}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)) ∩ {-pole d}ᶜ := by
  refine ⟨fun hp => h ?_, fun hp => h ?_⟩
  · rw [Set.mem_singleton_iff.1 hp]
    exact tail_pole d
  · rw [Set.mem_singleton_iff.1 hp]
    exact funext (neg_pole_apply_succ d)

/-- The deformation of the complement of the poles of `S^(d+2)` onto the equator: the radial
projection of the segments from the points of the equator. -/
noncomputable def equatorHomotopy (d : ℕ) :
    C(unitInterval × ↥(({pole (d + 1)}ᶜ :
        Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩ {-pole (d + 1)}ᶜ),
      ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
        {-pole (d + 1)}ᶜ)) :=
  ⟨fun q => ⟨⟨‖equatorSegment d q.1 q.2‖⁻¹ • equatorSegment d q.1 q.2, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (equatorSegment_ne_zero d q.1 q.2))⟩, by
      refine mem_compl_poles_of_tail_ne_zero (d + 1) _ fun h => ?_
      refine toLp_tail_equatorSegment_ne_zero d q.1 q.2
        ((WithLp.toLp_eq_zero 2).2 (funext fun j => ?_))
      have hj : ‖equatorSegment d q.1 q.2‖⁻¹ * equatorSegment d q.1 q.2 j.succ = 0 := congrFun h j
      exact (mul_eq_zero.1 hj).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.2 (equatorSegment_ne_zero d q.1 q.2)))⟩, by
    have hE : Continuous fun q : unitInterval × ↥(({pole (d + 1)}ᶜ :
        Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩ {-pole (d + 1)}ᶜ) =>
        equatorSegment d q.1 q.2 :=
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          (((equator d).comp (equatorRetraction d)).continuous.comp continuous_snd))))
    exact Continuous.subtype_mk (Continuous.subtype_mk
      ((hE.norm.inv₀ fun q => norm_ne_zero_iff.2 (equatorSegment_ne_zero d q.1 q.2)).smul hE) _) _⟩

/-- The inclusion `equator d` of `S^(d+1)` into the complement of the two poles of `S^(d+2)` is the
map of a homotopy equivalence. -/
theorem exists_homotopyEquiv_equator (d : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
      ↥(({pole (d + 1)}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 2))) 1)) ∩
        {-pole (d + 1)}ᶜ), e.toFun = equator d := by
  refine ⟨⟨equator d, equatorRetraction d, ?_, ⟨⟨equatorHomotopy d, fun y => ?_, fun y => ?_⟩⟩⟩,
    rfl⟩
  · have h : (equatorRetraction d).comp (equator d) = ContinuousMap.id _ :=
      ContinuousMap.ext (equatorRetraction_equator d)
    rw [h]
  · refine Subtype.ext (Subtype.ext ?_)
    have hs : equatorSegment d 0 y = (equator d (equatorRetraction d y)).1.1 := by
      simp [equatorSegment]
    change ‖equatorSegment d 0 y‖⁻¹ • equatorSegment d 0 y = _
    rw [hs, mem_sphere_zero_iff_norm.1 (equator d (equatorRetraction d y)).1.2, inv_one, one_smul]
    rfl
  · refine Subtype.ext (Subtype.ext ?_)
    have hs : equatorSegment d 1 y = y.1.1 := by
      simp [equatorSegment]
    change ‖equatorSegment d 1 y‖⁻¹ • equatorSegment d 1 y = _
    rw [hs, mem_sphere_zero_iff_norm.1 y.1.2, inv_one, one_smul]
    rfl

end SphereSquare
