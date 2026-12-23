import Canon.Manifold.FramingHomotopy
import Canon.Manifold.Framing.Sanity
import Canon.Lemmas.Manifold.FramingPath
import Canon.Lemmas.Manifold.FramingWinding

/-!
# Tests for homotopies of framings

* A framing is homotopic to itself, and only framings are: the relation holds between `F` and
  `F` exactly when `F` is a framing. It is symmetric and transitive, so it is an equivalence
  relation on the framings for one orientation.
* A family of framings obtained from a framing `F` by a continuous family of linear
  automorphisms of positive determinant is a homotopy; so `F` is homotopic to `2 F`, and the
  identity trivialisation of `ℝⁿ` is homotopic to twice itself by a homotopy which is not
  constant.
* The identity trivialisation of `ℝ³` is not homotopic to minus the identity, which reverses the
  orientation, nor to the discontinuous trivialisation which is the identity on a half space and
  twice the identity elsewhere; framings homotopic for an orientation are not homotopic for the
  reversed one.
* On a surface a framing is homotopic to the framing turned by a constant angle. On the torus
  `ℝ² / ℤ²` the coordinate frame and the frame turned at the point `(x, y)` by the angle `2πx`
  are framings for one orientation which are not homotopic: being framings for the same
  orientation is not enough.
-/

namespace Manifold

open scoped Manifold
open Module

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {F F₀ F₁ F₂ : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- Property. The first end of a homotopy of framings is a framing. -/
theorem isFraming_left_of_framingHomotopic (h : FramingHomotopic o F₀ F₁) : IsFraming o F₀ := by
  obtain ⟨G, -, hG, h0, -⟩ := h
  exact h0 ▸ hG 0

/-- Property. The second end of a homotopy of framings is a framing. -/
theorem isFraming_right_of_framingHomotopic (h : FramingHomotopic o F₀ F₁) :
    IsFraming o F₁ := by
  obtain ⟨G, -, hG, -, h1⟩ := h
  exact h1 ▸ hG 1

/-- Property. A framing is homotopic to itself, by the constant homotopy. -/
theorem framingHomotopic_refl (h : IsFraming o F) : FramingHomotopic o F F :=
  exists_framingPath_refl h

/-- Property. A frame field is homotopic to itself exactly when it is a framing. -/
theorem framingHomotopic_self_iff : FramingHomotopic o F F ↔ IsFraming o F :=
  ⟨isFraming_left_of_framingHomotopic, framingHomotopic_refl⟩

/-- Property. The relation is symmetric: a homotopy run backwards is a homotopy. -/
theorem framingHomotopic_comm : FramingHomotopic o F₀ F₁ ↔ FramingHomotopic o F₁ F₀ :=
  ⟨exists_framingPath_symm, exists_framingPath_symm⟩

/-- Property. The relation is transitive: two homotopies, each run at double speed, follow
one another. -/
theorem framingHomotopic_trans (h : FramingHomotopic o F₀ F₁) (h' : FramingHomotopic o F₁ F₂) :
    FramingHomotopic o F₀ F₂ :=
  exists_framingPath_trans h h'

/-- Property. A continuous family `A t p` of linear automorphisms of `ℝⁿ` of positive
determinant, applied before a framing `F`, gives a homotopy of framings from `A 0 p ∘ F p` to
`A 1 p ∘ F p`. -/
theorem framingHomotopic_of_family (h : IsFraming o F)
    (A : unitInterval → M → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) => A q.1.1 q.1.2 q.2)
    (hdet : ∀ t p, 0 < LinearMap.det
      (A t p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    FramingHomotopic o (fun p => (A 0 p).trans (F p)) (fun p => (A 1 p).trans (F p)) := by
  refine ⟨fun t p => (A t p).trans (F p), ?_, fun t => ?_, rfl, rfl⟩
  · have hm : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        ((q.1.2, A q.1.1 q.1.2 q.2) : M × EuclideanSpace ℝ (Fin n)) :=
      (continuous_snd.comp continuous_fst).prodMk hA
    exact h.1.comp hm
  · have hAt : Continuous fun q : M × EuclideanSpace ℝ (Fin n) => A t q.1 q.2 := by
      have hm : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
          (((t, q.1), q.2) : (unitInterval × M) × EuclideanSpace ℝ (Fin n)) :=
        (continuous_const.prodMk continuous_fst).prodMk continuous_snd
      exact hA.comp hm
    exact h.trans_of_forall_det_pos (A t) hAt (hdet t)

/-- The multiplication of `ℝⁿ` by `1 + t`, for `t` in the unit interval, as a linear
automorphism. -/
noncomputable def framingScale (n : ℕ) (t : unitInterval) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (1 + (t : ℝ))
    (by have := t.2.1; positivity)

/-- The multiplication by `1 + t` has positive determinant. -/
theorem det_framingScale_pos (n : ℕ) (t : unitInterval) :
    0 < LinearMap.det
      (framingScale n t : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  have e : (framingScale n t : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (1 + (t : ℝ)) • LinearMap.id := by
    ext v
    simp [framingScale]
  rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have := t.2.1
  positivity

/-- Example. Every framing `F` is homotopic to the framing `2 F`, whose vector fields are twice
those of `F`: the framings `(1 + t) F` form a homotopy which is not constant. -/
theorem framingHomotopic_two_smul (h : IsFraming o F) :
    FramingHomotopic o F
      (fun p => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) 2 two_ne_zero).trans
        (F p)) := by
  have key := framingHomotopic_of_family h (fun t _ => framingScale n t)
    (by
      have hm : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
          (1 + (q.1.1 : ℝ)) • q.2 :=
        (continuous_const.add (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).smul continuous_snd
      exact hm)
    (fun t _ => det_framingScale_pos n t)
  have e0 : (fun p => (framingScale n 0).trans (F p)) = F := by
    funext p
    ext v
    simp [framingScale]
  have e1 : (fun p => (framingScale n 1).trans (F p)) =
      fun p => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) 2 two_ne_zero).trans
        (F p) := by
    funext p
    ext v
    simp only [framingScale, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      Set.Icc.coe_one]
    norm_num
  rw [e0, e1] at key
  exact key

/-- Example. On `ℝⁿ` with its standard orientation the identity trivialisation is homotopic
to twice the identity, two different framings. -/
theorem framingHomotopic_euclidean_two_smul (n : ℕ) :
    FramingHomotopic (Orientation.euclidean n)
      (fun _ : EuclideanSpace ℝ (Fin n) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (fun _ : EuclideanSpace ℝ (Fin n) =>
        LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) 2 two_ne_zero) :=
  framingHomotopic_two_smul (isFraming_euclidean_refl_standard n)

/-- Non-example. On `ℝ³` with its standard orientation the identity trivialisation is not
homotopic to minus the identity, which reverses the orientation and so is not a framing. -/
theorem not_framingHomotopic_euclidean_neg :
    ¬ FramingHomotopic (Orientation.euclidean 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.neg ℝ) := fun h =>
  not_isFraming_euclidean_neg _ (fun _ => rfl) (isFraming_right_of_framingHomotopic h)

/-- Non-example. On `ℝ³` the identity trivialisation is not homotopic to the trivialisation
which is the identity on a half space and twice the identity elsewhere: the latter is not
continuous. -/
theorem not_framingHomotopic_euclidean_ite :
    ¬ FramingHomotopic (Orientation.euclidean 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        if p 0 ≤ 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero) := fun h =>
  not_isFraming_euclidean_ite _ (isFraming_right_of_framingHomotopic h)

/-- Property. Framings which are homotopic for an orientation of a nonempty manifold are not
homotopic for the reversed orientation: they are not framings for it. -/
theorem not_framingHomotopic_neg [Nonempty M] (h : FramingHomotopic o F₀ F₁) :
    ¬ FramingHomotopic (-o) F₀ F₁ := fun h' =>
  (isFraming_left_of_framingHomotopic h).not_neg (isFraming_left_of_framingHomotopic h')

/-- Property. The second end of a homotopy of framings for `o` carries the standard
orientation of `ℝⁿ` to the orientation `o` at every point. -/
theorem orientation_map_of_framingHomotopic (h : FramingHomotopic o F₀ F₁) (p : M) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (F₁ p)
      ((Orientation.euclidean n).toFun 0) = o.toFun p :=
  (isFraming_right_of_framingHomotopic h).2 p

/-- Property. On a surface a framing is homotopic to the framing turned by a constant angle
`θ`: the framings turned by the angles `tθ` form a homotopy. Here `circleTurn a` is the rotation
of the plane which is the multiplication by the unit complex number `a`. -/
theorem framingHomotopic_circleTurn {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace I p}
    (h : IsFraming o F) (θ : ℝ) :
    FramingHomotopic o F (fun p => (circleTurn (Circle.exp θ)).trans (F p)) := by
  have key := framingHomotopic_of_family h
    (fun (t : unitInterval) (_ : M) => circleTurn (Circle.exp ((t : ℝ) * θ)))
    (by
      have h1 : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 2) =>
          ((Circle.exp ((q.1.1 : ℝ) * θ), q.2) : Circle × EuclideanSpace ℝ (Fin 2)) :=
        (Circle.exp.continuous.comp ((continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)).mul continuous_const)).prodMk continuous_snd
      exact Continuous.comp
        (g := fun q : Circle × EuclideanSpace ℝ (Fin 2) => circleTurn q.1 q.2) (f := fun q :
          (unitInterval × M) × EuclideanSpace ℝ (Fin 2) =>
            ((Circle.exp ((q.1.1 : ℝ) * θ), q.2) : Circle × EuclideanSpace ℝ (Fin 2)))
        continuous_circleTurn h1)
    (fun t _ => by rw [det_circleTurn]; exact one_pos)
  have e0 : (fun p => (circleTurn (Circle.exp (((0 : unitInterval) : ℝ) * θ))).trans (F p)) =
      F := by
    funext p
    rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, circleTurn_one]
    rfl
  have e1 : (fun p => (circleTurn (Circle.exp (((1 : unitInterval) : ℝ) * θ))).trans (F p)) =
      fun p => (circleTurn (Circle.exp θ)).trans (F p) := by
    simp
  rw [e0, e1] at key
  exact key

/-- Non-example (two framings for one orientation which are not homotopic). On the torus
`ℝ² / ℤ²` with its standard orientation, the coordinate frame and the frame which is turned at
the image of the point `x` of the plane by the angle `2πx₀` are both framings, and they are
not homotopic: along the circle `x₁ = 0` the first vector of the second frame winds once
around the origin, and such a loop cannot be deformed into a constant one inside the punctured
plane. -/
theorem not_framingHomotopic_flatTorus_rotationFrame :
    IsFraming (FlatTorus.orientation 2)
        (fun _ : FlatTorus 2 => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      IsFraming (FlatTorus.orientation 2) (fun q => FlatTorus.rotationFrame q) ∧
      (∀ x v : EuclideanSpace ℝ (Fin 2), FlatTorus.rotationFrame (FlatTorus.proj x) v =
        !₂[Real.cos (2 * Real.pi * x 0) * v 0 - Real.sin (2 * Real.pi * x 0) * v 1,
          Real.sin (2 * Real.pi * x 0) * v 0 + Real.cos (2 * Real.pi * x 0) * v 1]) ∧
      ¬ FramingHomotopic (FlatTorus.orientation 2)
        (fun _ : FlatTorus 2 => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun q => FlatTorus.rotationFrame q) :=
  ⟨FlatTorus.isFraming_refl, FlatTorus.isFraming_rotationFrame, FlatTorus.rotationFrame_proj,
    fun ⟨G, hc, _, h0, h1⟩ => FlatTorus.not_exists_framePath_rotationFrame ⟨G, hc, h0, h1⟩⟩

end Manifold
