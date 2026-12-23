/-
The cup product of the two angles of a handle on the fundamental cycle of the standard surface
of genus two, and the surfaces that carry the class of a fibre of a product with this surface.
-/
import Canon.Lemmas.SingularHomology.GenusTwoClass
import Canon.Lemmas.SingularHomology.SurfaceClassPieces
import Canon.Lemmas.Surface.StandardCupVanishing
import Canon.Surface.ChiMinus

/-!
# The cup product of the angles of a handle on the surface of genus two

On the standard surface of genus two the angle around a hole and the angle dual to the circle of
that hole are two maps to the circle.  Their cup product, evaluated on the signed sum of the
`32` triangles of `AlgebraicTopology.genusTwoTriangle`, is `4 π²`: each triangle lies in a
closed octant, on which both maps have continuous logarithms given by branches of the argument
on closed half planes, so the cup product on a triangle is read off from the values of these
branches at its vertices; only one triangle in each of the four octants on the side of the hole
contributes, `π²` each.

## Main definitions and results

* `AlgebraicTopology.halfArg e w`: a branch of the argument that is continuous on the closed
  upper (`e = 1`) or lower (`e = -1`) half plane without the origin.
* `AlgebraicTopology.circleCup_eq_halfArg`: the cup product of the directions of two complex
  functions on a triangle that each of the functions maps into a closed half plane.
* `AlgebraicTopology.sum_circleCup_genusTwoTriangle`: the value `4 π²` on the fundamental cycle,
  for the hole at `ε/2`.
* `AlgebraicTopology.sum_circleCup_angleDir_heightDir`: the same for the maps
  `Surface.angleDir 2 i` and `Surface.heightDir 2 i`.
* `AlgebraicTopology.circleCup_homology_eq_zero_of_pieces`: the functional on second homology
  given by the cup product of these two maps, pulled back along a map to the surface of genus
  two, vanishes on a class carried by a surface whose pieces have genus at most `1` or are sent
  to points.
* `AlgebraicTopology.circleCup_homology_eq_zero_of_hasChiMinus`: the functional on second
  homology given by the cup product of these two maps, pulled back along a map to the surface
  of genus two, vanishes on every class carried by a closed surface of complexity less than
  `2`, that is, by a union of spheres and tori.
* `AlgebraicTopology.exists_isSurfaceClass_standard_two_prod_singleton`: in a product of the
  surface of genus two with a space, a slice carries a class all of whose carriers have
  complexity at least `2`.
-/

namespace AlgebraicTopology

open GenusTwo

/-! ### A continuous argument on a closed half plane -/

/-- A branch of the argument that is continuous on a closed half plane without the origin: the
upper half plane for the sign `1` and the lower one for `-1`.  It vanishes on the positive real
axis. -/
noncomputable def halfArg (e : ℤˣ) (w : ℂ) : ℝ :=
  Complex.arg (-(((e : ℤ) : ℝ) : ℂ) * Complex.I * w) + ((e : ℤ) : ℝ) * (Real.pi / 2)

/-- The branch `halfArg e` is an argument: `e^{i halfArg e w} = w / |w|` for `w ≠ 0`. -/
theorem exp_halfArg (e : ℤˣ) {w : ℂ} (hw : w ≠ 0) :
    (Circle.exp (halfArg e w) : ℂ) = w / ‖w‖ := by
  have hn : ‖-(((e : ℤ) : ℝ) : ℂ) * Complex.I * w‖ = ‖w‖ := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have h1 := Complex.norm_mul_exp_arg_mul_I (-(((e : ℤ) : ℝ) : ℂ) * Complex.I * w)
  rw [hn] at h1
  have h2 : Complex.exp ((((e : ℤ) : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) =
      (((e : ℤ) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases Int.units_eq_one_or e with rfl | rfl
    · simp
    · simp
  have hw' : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
    exact hw
  rw [Circle.coe_exp, halfArg, Complex.ofReal_add, add_mul, Complex.exp_add, h2,
    eq_div_iff hw']
  have h3 : (((e : ℤ) : ℝ) : ℂ) * (((e : ℤ) : ℝ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  calc Complex.exp ((Complex.arg (-(((e : ℤ) : ℝ) : ℂ) * Complex.I * w) : ℝ) * Complex.I) *
        ((((e : ℤ) : ℝ) : ℂ) * Complex.I) * (‖w‖ : ℝ)
      = ((‖w‖ : ℝ) * Complex.exp ((Complex.arg (-(((e : ℤ) : ℝ) : ℂ) * Complex.I * w) : ℝ) *
          Complex.I)) * ((((e : ℤ) : ℝ) : ℂ) * Complex.I) := by ring
    _ = -(((e : ℤ) : ℝ) : ℂ) * Complex.I * w * ((((e : ℤ) : ℝ) : ℂ) * Complex.I) := by rw [h1]
    _ = -((((e : ℤ) : ℝ) : ℂ) * (((e : ℤ) : ℝ) : ℂ)) * (Complex.I * Complex.I) * w := by ring
    _ = w := by rw [h3, Complex.I_mul_I]; ring

/-- The branch `halfArg e` is continuous along a continuous family of nonzero complex numbers in the
closed half plane of the sign `e`. -/
theorem continuous_halfArg_comp {T : Type*} [TopologicalSpace T] (e : ℤˣ) {W : T → ℂ}
    (hW : Continuous W) (h0 : ∀ t, W t ≠ 0) (him : ∀ t, 0 ≤ ((e : ℤ) : ℝ) * (W t).im) :
    Continuous fun t => halfArg e (W t) := by
  unfold halfArg
  refine Continuous.add ?_ continuous_const
  refine continuous_iff_continuousAt.2 fun t => ?_
  have he : ((e : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  have hmem : -(((e : ℤ) : ℝ) : ℂ) * Complex.I * W t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    have hre : (-(((e : ℤ) : ℝ) : ℂ) * Complex.I * W t).re = ((e : ℤ) : ℝ) * (W t).im := by
      simp
    have him' : (-(((e : ℤ) : ℝ) : ℂ) * Complex.I * W t).im = -(((e : ℤ) : ℝ) * (W t).re) := by
      simp
    rw [hre, him']
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : ((e : ℤ) : ℝ) * (W t).im = 0 := le_antisymm h1 (him t)
    have h4 : (W t).im = 0 := by simpa [he] using h3
    have h5 : (W t).re = 0 := by simpa [he] using h2
    exact h0 t (Complex.ext h5 h4)
  exact ContinuousAt.comp (f := fun t => -(((e : ℤ) : ℝ) : ℂ) * Complex.I * W t)
    (Complex.continuousAt_arg hmem) (continuous_const.mul hW).continuousAt

/-- The branch `halfArg e` vanishes on the positive real axis. -/
theorem halfArg_of_pos (e : ℤˣ) {a : ℝ} (ha : 0 < a) : halfArg e (⟨a, 0⟩ : ℂ) = 0 := by
  have h : -(((e : ℤ) : ℝ) : ℂ) * Complex.I * (⟨a, 0⟩ : ℂ) =
      ((a : ℝ) : ℂ) * (-(((e : ℤ) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [mul_comm]
  rw [halfArg, h, Complex.arg_real_mul _ ha]
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [Complex.arg_neg_I]
  · simp [Complex.arg_I]

/-- The branch `halfArg e` has the value `e π` on the negative real axis. -/
theorem halfArg_of_neg (e : ℤˣ) {a : ℝ} (ha : a < 0) :
    halfArg e (⟨a, 0⟩ : ℂ) = ((e : ℤ) : ℝ) * Real.pi := by
  have h : -(((e : ℤ) : ℝ) : ℂ) * Complex.I * (⟨a, 0⟩ : ℂ) =
      ((-a : ℝ) : ℂ) * ((((e : ℤ) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [mul_comm]
  rw [halfArg, h, Complex.arg_real_mul _ (neg_pos.2 ha)]
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [Complex.arg_I]
  · simp [Complex.arg_neg_I]
    ring

/-- The branch `halfArg e` has the same value at two real numbers of the same sign. -/
theorem halfArg_eq_of_mul_pos (e : ℤˣ) {a b : ℝ} (h : 0 < a * b) :
    halfArg e (⟨a, 0⟩ : ℂ) = halfArg e (⟨b, 0⟩ : ℂ) := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [halfArg_of_pos e ha, halfArg_of_pos e hb]
  · rw [halfArg_of_neg e ha, halfArg_of_neg e hb]

/-- A point of the circle that is a positive multiple of a complex number is its direction. -/
theorem ne_zero_and_coe_eq_div_norm {z : Circle} {W : ℂ}
    (h : ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (z : ℂ) = W) : W ≠ 0 ∧ (z : ℂ) = W / ‖W‖ := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  have hn : ‖(ρ : ℂ) * (z : ℂ)‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  refine ⟨mul_ne_zero hρ' (Circle.coe_ne_zero z), ?_⟩
  rw [hn, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hρ']

/-- The cup product of two maps to the circle on a singular triangle, when the maps are the
directions of two complex functions each of which keeps the triangle in a closed half plane. -/
theorem circleCup_eq_halfArg {X : Type} [TopologicalSpace X] (u v : C(X, Circle))
    (σ : C(stdSimplex ℝ (Fin 3), X)) {W₁ W₂ : X → ℂ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hu : ∀ x, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (u x : ℂ) = W₁ x)
    (hv : ∀ x, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (v x : ℂ) = W₂ x) (e₁ e₂ : ℤˣ)
    (h₁ : ∀ t, 0 ≤ ((e₁ : ℤ) : ℝ) * (W₁ (σ t)).im)
    (h₂ : ∀ t, 0 ≤ ((e₂ : ℤ) : ℝ) * (W₂ (σ t)).im) :
    circleCup u v σ =
      (halfArg e₁ (W₁ (σ (stdSimplex.vertex 1))) - halfArg e₁ (W₁ (σ (stdSimplex.vertex 0)))) *
        (halfArg e₂ (W₂ (σ (stdSimplex.vertex 2))) -
          halfArg e₂ (W₂ (σ (stdSimplex.vertex 1)))) := by
  refine circleCup_eq u v σ (θ₁ := fun t => halfArg e₁ (W₁ (σ t)))
    (θ₂ := fun t => halfArg e₂ (W₂ (σ t)))
    (continuous_halfArg_comp e₁ (hW₁.comp σ.continuous)
      (fun t => (ne_zero_and_coe_eq_div_norm (hu (σ t))).1) h₁)
    (continuous_halfArg_comp e₂ (hW₂.comp σ.continuous)
      (fun t => (ne_zero_and_coe_eq_div_norm (hv (σ t))).1) h₂) (fun t => ?_) (fun t => ?_)
  · obtain ⟨h0, h⟩ := ne_zero_and_coe_eq_div_norm (hu (σ t))
    exact Circle.ext ((exp_halfArg e₁ h0).trans h.symm)
  · obtain ⟨h0, h⟩ := ne_zero_and_coe_eq_div_norm (hv (σ t))
    exact Circle.ext ((exp_halfArg e₂ h0).trans h.symm)

/-! ### The cup product on the triangles of the surface of genus two -/

namespace GenusTwo

/-- The factor of the hole at `ε/2` of the polynomial of the standard surface of genus two,
minus the product of its other two factors: positive on the unit circle and on the circle of the
other hole, negative on the circle of the hole at `ε/2`. -/
noncomputable def dualRe (ε : ℤˣ) (x y : ℝ) : ℝ :=
  ((x - ((ε : ℤ) : ℝ) / 2) ^ 2 + y ^ 2 - 1 / 36) -
    (1 - x ^ 2 - y ^ 2) * ((x + ((ε : ℤ) : ℝ) / 2) ^ 2 + y ^ 2 - 1 / 36)

/-- The square of a sign is `1`. -/
theorem unitsInt_cast_mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- The function `dualRe ε` is positive on the unit circle. -/
theorem dualRe_pos_of_sq_add_sq (ε e e' : ℤˣ) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    0 < dualRe ε (((e : ℤ) : ℝ) * x) (((e' : ℤ) : ℝ) * y) := by
  have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hx1 : -1 ≤ x ∧ x ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  unfold dualRe
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
    rcases Int.units_eq_one_or e' with rfl | rfl <;> push_cast <;> nlinarith

end GenusTwo

section Value

variable (ε : ℤˣ) (s : Fin 3 → ℤˣ)

/-- The angle around the hole at `ε/2` at the vertex `a` of the triangle `k` of the octant `s`,
in the branch of the half plane of the octant. -/
noncomputable def vertexAngle (k : Fin 4) (a : Fin 3) : ℝ :=
  halfArg (s 1) ⟨((s 0 : ℤ) : ℝ) * vertexPoint k a 0 - ((ε : ℤ) : ℝ) / 2,
    ((s 1 : ℤ) : ℝ) * vertexPoint k a 1⟩

/-- The angle dual to the circle of the hole at `ε/2` at the vertex `a` of the triangle `k` of
the octant `s`, in the branch of the half plane of the octant. -/
noncomputable def vertexDual (k : Fin 4) (a : Fin 3) : ℝ :=
  halfArg (s 2) ⟨dualRe ε (((s 0 : ℤ) : ℝ) * vertexPoint k a 0)
    (((s 1 : ℤ) : ℝ) * vertexPoint k a 1), ((s 2 : ℤ) : ℝ) * vertexPoint k a 2⟩

/-- At a vertex on the plane `y = 0` the angle around the hole is the branch `halfArg` at a real
number. -/
theorem vertexAngle_of_snd_eq_zero {k : Fin 4} {a : Fin 3} (h : vertexPoint k a 1 = 0) :
    vertexAngle ε s k a =
      halfArg (s 1) ⟨((s 0 : ℤ) : ℝ) * vertexPoint k a 0 - ((ε : ℤ) : ℝ) / 2, 0⟩ := by
  rw [vertexAngle, h, mul_zero]

/-- At a vertex on the unit circle of the plane `z = 0` the dual angle vanishes. -/
theorem vertexDual_of_sq_add_sq {k : Fin 4} {a : Fin 3}
    (h : vertexPoint k a 0 ^ 2 + vertexPoint k a 1 ^ 2 = 1) (hz : vertexPoint k a 2 = 0) :
    vertexDual ε s k a = 0 := by
  rw [vertexDual, hz, mul_zero]
  exact halfArg_of_pos _ (dualRe_pos_of_sq_add_sq ε (s 0) (s 1) h)

variable {ε}

/-- The cup product of the two angles of the handle at `ε/2` on a triangle of the standard
surface of genus two, in terms of the angles at the vertices. -/
theorem circleCup_genusTwoTriangle {u v : C(Surface.standard 2, Circle)}
    (hu : ∀ q : Surface.standard 2, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (u q : ℂ) =
      ⟨(q : EuclideanSpace ℝ (Fin 3)) 0 - ((ε : ℤ) : ℝ) / 2, (q : EuclideanSpace ℝ (Fin 3)) 1⟩)
    (hv : ∀ q : Surface.standard 2, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (v q : ℂ) =
      ⟨dualRe ε ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1),
        (q : EuclideanSpace ℝ (Fin 3)) 2⟩) (k : Fin 4) :
    circleCup u v (genusTwoTriangle s k) =
      (vertexAngle ε s k 1 - vertexAngle ε s k 0) * (vertexDual ε s k 2 - vertexDual ε s k 1) := by
  have hc : ∀ c : Fin 3, Continuous fun q : Surface.standard 2 =>
      (q : EuclideanSpace ℝ (Fin 3)) c := fun c =>
    ((continuous_apply c).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hmk : ∀ {f g : Surface.standard 2 → ℝ}, Continuous f → Continuous g →
      Continuous fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  have h1 : Continuous fun q : Surface.standard 2 =>
      (⟨(q : EuclideanSpace ℝ (Fin 3)) 0 - ((ε : ℤ) : ℝ) / 2,
        (q : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) :=
    hmk ((hc 0).sub continuous_const) (hc 1)
  have h2 : Continuous fun q : Surface.standard 2 =>
      (⟨dualRe ε ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1),
        (q : EuclideanSpace ℝ (Fin 3)) 2⟩ : ℂ) := by
    refine hmk ?_ (hc 2)
    have h0 := hc 0
    have h1 := hc 1
    unfold dualRe
    fun_prop
  have h := circleCup_eq_halfArg u v (genusTwoTriangle s k) h1 h2 hu hv (s 1) (s 2)
    (fun t => genusTwoTriangle_mul_nonneg s k t 1) (fun t => genusTwoTriangle_mul_nonneg s k t 2)
  simp only [genusTwoTriangle_vertex, signFlip_apply] at h
  exact h

variable (ε)

/-- The vertices `0` and `1` of the triangle `0` have the same angle around the hole. -/
theorem vertexAngle_zero_one : vertexAngle ε s 0 1 = vertexAngle ε s 0 0 := by
  rw [vertexAngle_of_snd_eq_zero ε s (by simp [vertexPoint]),
    vertexAngle_of_snd_eq_zero ε s (by simp [vertexPoint])]
  refine halfArg_eq_of_mul_pos _ ?_
  have h1 : vertexPoint 0 1 0 = 1 / 3 := by simp [vertexPoint]
  have h0 : vertexPoint 0 0 0 = 0 := by simp [vertexPoint]
  rw [h1, h0]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or (s 0) with h | h <;>
    rw [h] <;> norm_num

/-- The square of `√5 / 3` is `5 / 9`. -/
theorem sq_sqrt_five_div_three : (Real.sqrt 5 / 3) ^ 2 = 5 / 9 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The dual angle vanishes at the vertices `2` and `1` of the triangle `2`. -/
theorem vertexDual_two : vertexDual ε s 2 2 = 0 ∧ vertexDual ε s 2 1 = 0 := by
  refine ⟨vertexDual_of_sq_add_sq ε s (by simp [vertexPoint]) (by simp [vertexPoint]),
    vertexDual_of_sq_add_sq ε s ?_ (by simp [vertexPoint])⟩
  have h0 : vertexPoint 2 1 0 = 2 / 3 := by simp [vertexPoint]
  have h1 : vertexPoint 2 1 1 = Real.sqrt 5 / 3 := by simp [vertexPoint]
  rw [h0, h1, sq_sqrt_five_div_three]
  norm_num

/-- The dual angle vanishes at the vertices `2` and `1` of the triangle `3`. -/
theorem vertexDual_three : vertexDual ε s 3 2 = 0 ∧ vertexDual ε s 3 1 = 0 := by
  refine ⟨vertexDual_of_sq_add_sq ε s ?_ (by simp [vertexPoint]),
    vertexDual_of_sq_add_sq ε s (by simp [vertexPoint]) (by simp [vertexPoint])⟩
  have h0 : vertexPoint 3 2 0 = 2 / 3 := by simp [vertexPoint]
  have h1 : vertexPoint 3 2 1 = Real.sqrt 5 / 3 := by simp [vertexPoint]
  rw [h0, h1, sq_sqrt_five_div_three]
  norm_num

/-- The contribution of the triangle `(M, B, P)` of the octant `s`: it is `π²` in the four
octants on the side of the hole at `ε/2` and `0` in the others. -/
theorem prod_mul_vertexAngle_one :
    ((((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) : ℝ) * ((vertexAngle ε s 1 1 - vertexAngle ε s 1 0) *
      (vertexDual ε s 1 2 - vertexDual ε s 1 1)) = if s 0 = ε then Real.pi ^ 2 else 0 := by
  have hP : vertexDual ε s 1 2 = 0 :=
    vertexDual_of_sq_add_sq ε s (by simp [vertexPoint]) (by simp [vertexPoint])
  have hB : vertexAngle ε s 1 1 =
      halfArg (s 1) ⟨((s 0 : ℤ) : ℝ) * (2 / 3) - ((ε : ℤ) : ℝ) / 2, 0⟩ := by
    rw [vertexAngle_of_snd_eq_zero ε s (by simp [vertexPoint])]
    have h0 : vertexPoint 1 1 0 = 2 / 3 := by simp [vertexPoint]
    rw [h0]
  have hM : vertexAngle ε s 1 0 =
      halfArg (s 1) ⟨((s 0 : ℤ) : ℝ) * (1 / 3) - ((ε : ℤ) : ℝ) / 2, 0⟩ := by
    rw [vertexAngle_of_snd_eq_zero ε s (by simp [vertexPoint])]
    have h0 : vertexPoint 1 0 0 = 1 / 3 := by simp [vertexPoint]
    rw [h0]
  have hD : vertexDual ε s 1 1 =
      halfArg (s 2) ⟨dualRe ε (((s 0 : ℤ) : ℝ) * (2 / 3)) 0, 0⟩ := by
    have h0 : vertexPoint 1 1 0 = 2 / 3 := by simp [vertexPoint]
    have h1 : vertexPoint 1 1 1 = 0 := by simp [vertexPoint]
    have h2 : vertexPoint 1 1 2 = 0 := by simp [vertexPoint]
    rw [vertexDual, h0, h1, h2, mul_zero, mul_zero]
  have e1 := unitsInt_cast_mul_self (s 1)
  have e2 := unitsInt_cast_mul_self (s 2)
  rw [hP, hB, hM, hD, Fin.prod_univ_three]
  by_cases h : s 0 = ε
  · rw [if_pos h, h]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [halfArg_of_pos _ (by norm_num), halfArg_of_neg _ (by norm_num),
        halfArg_of_neg _ (by unfold dualRe; norm_num)]
      push_cast
      linear_combination (Real.pi ^ 2 * ((s 2 : ℤ) : ℝ) * ((s 2 : ℤ) : ℝ)) * e1 + Real.pi ^ 2 * e2
    · rw [halfArg_of_neg _ (by norm_num), halfArg_of_pos _ (by norm_num),
        halfArg_of_neg _ (by unfold dualRe; norm_num)]
      push_cast
      linear_combination (Real.pi ^ 2 * ((s 2 : ℤ) : ℝ) * ((s 2 : ℤ) : ℝ)) * e1 + Real.pi ^ 2 * e2
  · rw [if_neg h]
    have h' : s 0 = -ε := Int.units_ne_iff_eq_neg.1 h
    have h3 : halfArg (s 1) ⟨((s 0 : ℤ) : ℝ) * (2 / 3) - ((ε : ℤ) : ℝ) / 2, 0⟩ =
        halfArg (s 1) ⟨((s 0 : ℤ) : ℝ) * (1 / 3) - ((ε : ℤ) : ℝ) / 2, 0⟩ := by
      refine halfArg_eq_of_mul_pos _ ?_
      rw [h']
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    rw [h3, sub_self, zero_mul, mul_zero]

variable {ε}

/-- **The value of the cup product on the fundamental cycle.**  On the standard surface of genus
two let `u` be the direction of `x + i y - ε/2`, the angle around the hole at `ε/2`, and `v` the
direction of `h + i z`, where `h` is the factor of that hole minus the product of the other two
factors of the polynomial; `v` is dual to the circle of the hole.  Then the cup product of `u`
and `v` takes the value `4 π²` on the signed sum of the `32` triangles. -/
theorem sum_circleCup_genusTwoTriangle {u v : C(Surface.standard 2, Circle)}
    (hu : ∀ q : Surface.standard 2, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (u q : ℂ) =
      ⟨(q : EuclideanSpace ℝ (Fin 3)) 0 - ((ε : ℤ) : ℝ) / 2, (q : EuclideanSpace ℝ (Fin 3)) 1⟩)
    (hv : ∀ q : Surface.standard 2, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (v q : ℂ) =
      ⟨dualRe ε ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1),
        (q : EuclideanSpace ℝ (Fin 3)) 2⟩) :
    ∑ i : (Fin 3 → ℤˣ) × Fin 4, ((((∏ a, i.1 a : ℤˣ) : ℤˣ) : ℤ) : ℝ) *
      circleCup u v (genusTwoTriangle i.1 i.2) = 4 * Real.pi ^ 2 := by
  have key : ∀ s : Fin 3 → ℤˣ, ∑ k : Fin 4, ((((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) : ℝ) *
      circleCup u v (genusTwoTriangle s k) = if s 0 = ε then Real.pi ^ 2 else 0 := by
    intro s
    rw [Fin.sum_univ_four, circleCup_genusTwoTriangle s hu hv 0,
      circleCup_genusTwoTriangle s hu hv 1, circleCup_genusTwoTriangle s hu hv 2,
      circleCup_genusTwoTriangle s hu hv 3, vertexAngle_zero_one, (vertexDual_two ε s).1,
      (vertexDual_two ε s).2, (vertexDual_three ε s).1, (vertexDual_three ε s).2,
      prod_mul_vertexAngle_one]
    simp
  have hcard : (Finset.univ.filter fun s : Fin 3 → ℤˣ => s 0 = ε).card = 4 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun s _ => key s, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcard]
  norm_num

end Value

/-! ### The angle and height maps of the standard surface -/

/-- The sign of the centre of a hole of the standard surface of genus two: the hole of index
`0` is the one at `-1/2`, the hole of index `1` the one at `1/2`. -/
theorem doubleAngle_standard_two (i : Fin 2) (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLog.doubleAngle (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / (2 : ℕ)) i q =
      ⟨q 0 - ((![-1, 1] i : ℤˣ) : ℤ) / 2, q 1⟩ := by
  unfold ContinuousLog.doubleAngle ContinuousLog.planeProj
  fin_cases i
  · apply Complex.ext
    · simp
      norm_num
    · simp
  · apply Complex.ext
    · simp
      norm_num
    · simp

/-- For the two holes of the standard surface of genus two, at `-1 / 2` and `1 / 2` with the radius
`1 / 6`, the complex number `ContinuousLog.doubleHeight` at a point `q` has the real part `dualRe`
and the imaginary part `q 2`. -/
theorem doubleHeight_standard_two (i : Fin 2) (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLog.doubleHeight (fun i : Fin 2 => -1 + (2 * (i : ℝ) + 1) / (2 : ℕ))
      (fun _ : Fin 2 => 1 / (3 * ((2 : ℕ) : ℝ))) i q =
      ⟨dualRe (![-1, 1] i) (q 0) (q 1), q 2⟩ := by
  unfold ContinuousLog.doubleHeight ContinuousLog.holeHeight ContinuousLog.holeFactor
    ContinuousLog.outerFactor ContinuousLog.planeProj dualRe
  fin_cases i
  · apply Complex.ext
    · have h : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      simp [h]
      ring
    · simp
  · apply Complex.ext
    · have h : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      simp [h]
      ring
    · simp

/-- **The cup product of the angle and height maps of a hole of the standard surface of genus
two takes the value `4 π²` on the signed sum of the `32` triangles.** -/
theorem sum_circleCup_angleDir_heightDir (i : Fin 2) :
    ∑ j : (Fin 3 → ℤˣ) × Fin 4, ((((∏ a, j.1 a : ℤˣ) : ℤˣ) : ℤ) : ℝ) *
      circleCup (Surface.angleDir 2 i) (Surface.heightDir 2 i) (genusTwoTriangle j.1 j.2) =
        4 * Real.pi ^ 2 := by
  have key : ∀ {F : Surface.standard 2 → ℂ} (hF : Continuous F) (h0 : ∀ q, F q ≠ 0)
      (q : Surface.standard 2), ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (circleDir F hF h0 q : ℂ) = F q :=
    fun {F} hF h0 q => ⟨‖F q‖, norm_pos_iff.2 (h0 q), by
      rw [coe_circleDir, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 q)))]⟩
  refine sum_circleCup_genusTwoTriangle (ε := ![-1, 1] i) (fun q => ?_) (fun q => ?_)
  · obtain ⟨ρ, hρ, h⟩ := key ((ContinuousLog.continuous_doubleAngle _ i).comp
      continuous_subtype_val) (fun q => ContinuousLog.doubleAngle_ne_zero
        (Surface.isHoleData_standard 2) i q.2) q
    exact ⟨ρ, hρ, h.trans (doubleAngle_standard_two i q.1)⟩
  · obtain ⟨ρ, hρ, h⟩ := key ((ContinuousLog.continuous_doubleHeight _ _ i).comp
      continuous_subtype_val) (fun q => ContinuousLog.doubleHeight_ne_zero
        (Surface.isHoleData_standard 2) i q.2) q
    exact ⟨ρ, hρ, h.trans (doubleHeight_standard_two i q.1)⟩

/-! ### The class of a fibre needs genus two -/

/-- **Spheres, tori and pieces collapsed to a point are invisible to the cup product of a
handle.**  Let `φ` be a continuous map from a space `X` to the standard surface of genus two and
let `Φ` be the functional on the second homology of `X` given by the cup product of the angle map
and the height map of the first hole, composed with `φ`.  Suppose that a surface `S` in `X`
carrying a class `α` is cut into open pieces each of which has genus at most `1` or is sent to a
single point by `φ`.  Then `Φ` vanishes on `α`. -/
theorem circleCup_homology_eq_zero_of_pieces {X : Type} [TopologicalSpace X]
    (φ : C(X, Surface.standard 2))
    (Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℝ)
    (hΦ : ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 2)
      {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 2).hom z =
          ∑ i, m i • simplexChain (σ i) →
      Φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 2).hom z) =
          ∑ i, (m i : ℝ) * circleCup ((Surface.angleDir 2 0).comp φ)
            ((Surface.heightDir 2 0).comp φ) (σ i))
    {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)}
    (hα : IsSurfaceClass S α) {k : ℕ} (C : Fin k → Set S) (g n : Fin k → ℕ)
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = Set.univ) (htype : ∀ j, Surface.IsOfType (C j) (g j) (n j) 0)
    (hsmall : ∀ j, g j ≤ 1 ∨ ∃ q : Surface.standard 2, ∀ x : S, x ∈ C j → φ (x : X) = q) :
    Φ α = 0 := by
  obtain ⟨γ, hγ, hα'⟩ := hα.exists_sum_of_partition C hopen hdisj hcover
  rw [hα', map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨-, -, k', σ, ε, -, -, -, -, z, hz, hzγ⟩ := hγ j
  rw [← hzγ, circleCup_homology_map _ _ _ Φ hΦ z σ (fun i => ((ε i : ℤˣ) : ℤ)) hz]
  have hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(C j))).d 2 1).hom
        (∑ i, ((ε i : ℤˣ) : ℤ) • simplexChain (σ i)) = 0 := by
    rw [← hz]
    exact d_iCycles_apply z
  rcases hsmall j with hg | ⟨q, hq⟩
  · have hpl : ∀ s : ↥(C j), Surface.IsPlanarAt s := fun s =>
      (Surface.isPlanarAt_subtype_iff (hopen j)).1 (hα.2.1 s.1)
    obtain ⟨hn, ⟨e⟩⟩ := (htype j).homeomorph_standard_of_isPlanarAt hpl
    obtain ⟨v₁, v₂, hgen⟩ := Surface.exists_circle_generators_of_homeomorph_standard hg e
    exact Surface.sum_circleCup_angleDir_heightDir_eq_zero v₁ v₂ hgen (φ.comp _) σ _ hd
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = Surface.angleDir 2 0 q := Circle.exp_surjective _
    refine sum_circleCup_eq_zero_of_log_left _ _ (ContinuousMap.const _ θ) (fun x => ?_) σ _ hd
    show Circle.exp θ = Surface.angleDir 2 0 (φ ((x : S) : X))
    rw [hq x x.2]
    exact hθ

/-- **Surfaces of small complexity are invisible to the cup product of a handle.**  Let `φ` be a
continuous map from a space `X` to the standard surface of genus two and let `Φ` be the
functional on the second homology of `X` given by the cup product of the angle map and the
height map of the first hole, composed with `φ`.  Then `Φ` vanishes on every class carried by a
closed surface in `X` of complexity less than `2`: the pieces of such a surface are spheres and
tori, on which every map to the circle is a product of powers of two maps and of a map with a
logarithm. -/
theorem circleCup_homology_eq_zero_of_hasChiMinus {X : Type} [TopologicalSpace X]
    (φ : C(X, Surface.standard 2))
    (Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℝ)
    (hΦ : ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 2)
      {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 2).hom z =
          ∑ i, m i • simplexChain (σ i) →
      Φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 2).hom z) =
          ∑ i, (m i : ℝ) * circleCup ((Surface.angleDir 2 0).comp φ)
            ((Surface.heightDir 2 0).comp φ) (σ i))
    {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)}
    (hα : IsSurfaceClass S α) {c : ℕ} (hc : Surface.HasChiMinus S c) (hc2 : c < 2) :
    Φ α = 0 := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hsum⟩ := hc
  refine circleCup_homology_eq_zero_of_pieces φ Φ hΦ hα C g n hopen hdisj hcover htype
    fun j => Or.inl ?_
  have h1 : Surface.chiMinusOfType (g j) (n j) ≤ c := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun i => Surface.chiMinusOfType (g i) (n i))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold Surface.chiMinusOfType at h1
  omega

/-- **A class that needs genus two.**  Let a cycle of the standard surface of genus two be
given on which the cup product of the angle map and the height map of the first hole does not
vanish.  Then every closed surface in the product of the surface with a space `P` that carries
the image of the class of the cycle under the inclusion of a slice has complexity at least
`2`. -/
theorem two_le_of_isSurfaceClass_of_circleCup_ne_zero {P : Type} [TopologicalSpace P] (p : P)
    {ι : Type} [Fintype ι] (τ : ι → C(stdSimplex ℝ (Fin 3), Surface.standard 2)) (m : ι → ℤ)
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).cycles 2)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).iCycles 2).hom z =
        ∑ i, m i • simplexChain (τ i))
    (hne : ∑ i, (m i : ℝ) * circleCup (Surface.angleDir 2 0) (Surface.heightDir 2 0) (τ i) ≠ 0)
    {S : Set (Surface.standard 2 × P)} {c : ℕ}
    (hS : IsSurfaceClass S ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
        (⟨fun x => (x, p), continuous_id.prodMk continuous_const⟩ :
          C(Surface.standard 2, Surface.standard 2 × P)))).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).homologyπ 2).hom
            z)))
    (hc : Surface.HasChiMinus S c) : 2 ≤ c := by
  by_contra hlt
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_homology
    ((Surface.angleDir 2 0).comp
      (ContinuousMap.fst : C(Surface.standard 2 × P, Surface.standard 2)))
    ((Surface.heightDir 2 0).comp
      (ContinuousMap.fst : C(Surface.standard 2 × P, Surface.standard 2)))
  have h0 := circleCup_homology_eq_zero_of_hasChiMinus ContinuousMap.fst Φ hΦ hS hc
    (not_le.1 hlt)
  rw [circleCup_homology_map _ _ _ Φ hΦ z τ m hz] at h0
  exact hne h0

/-- **The fibre of a product with the surface of genus two.**  For every space `P` and point
`p`, the slice `Σ₂ × {p}` of the product of the standard closed surface of genus two with `P`
carries a class of the second homology group of the product such that every closed surface
carrying this class has complexity at least `2`: the class is not carried by a union of spheres
and tori. -/
theorem exists_isSurfaceClass_standard_two_prod_singleton {P : Type} [TopologicalSpace P]
    (p : P) :
    ∃ α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2 × P)),
      IsSurfaceClass ((Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P)) α ∧
      ∀ (S : Set (Surface.standard 2 × P)) (c : ℕ), IsSurfaceClass S α →
        Surface.HasChiMinus S c → 2 ≤ c := by
  obtain ⟨z, hz, hS⟩ := exists_isSurfaceClass_genusTwo
  have h1 := hS.map (⟨fun x => (x, p), continuous_id.prodMk continuous_const⟩ :
    C(Surface.standard 2, Surface.standard 2 × P)) (isEmbedding_prodMkLeft p)
  have hr : (⟨fun x => (x, p), continuous_id.prodMk continuous_const⟩ :
      C(Surface.standard 2, Surface.standard 2 × P)) '' Set.univ =
      (Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P) := by
    ext ⟨x, q⟩
    simp only [Set.image_univ, Set.mem_range, ContinuousMap.coe_mk, Prod.mk.injEq,
      exists_eq_left, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact eq_comm
  rw [hr] at h1
  refine ⟨_, h1, fun S c hSα hc =>
    two_le_of_isSurfaceClass_of_circleCup_ne_zero p _ _ z hz ?_ hSα hc⟩
  rw [sum_circleCup_angleDir_heightDir 0]
  positivity

end AlgebraicTopology
