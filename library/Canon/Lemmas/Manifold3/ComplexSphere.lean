import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The unit sphere of `ℂ²` and its coordinate rotations

Lemmas on the unit sphere `Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1` of `ℂ²`, in complex
coordinates, on the rotations `(z, w) ↦ (a z, b w)` by points `a`, `b` of the unit circle, and on
the roots of unity `exp (2πi/n)` as points of the circle. They serve the quotients of the sphere by
finite groups of such rotations (lens spaces).

## Main statements

* `Circle.isPrimitiveRoot_exp_two_pi_div`: `exp (2πi/n)` is a primitive `n`-th root of unity.
* `Circle.exists_zpow_exp_two_pi_div_eq`: every `n`-th root of unity is a power of it.
* `Manifold3.ComplexSphere.mk`: the point of the sphere with given coordinates.
* `Manifold3.ComplexSphere.rot`: the rotation `(z, w) ↦ (a z, b w)` as a homeomorphism of the
  sphere.
* `Manifold3.ComplexSphere.orderOf_rot`: the rotation `(z, w) ↦ (ζ z, ζ ^ m w)` has order `n`, for
  `ζ` a primitive `n`-th root of unity.
* `Manifold3.ComplexSphere.card_fiber_of_cyclic`: the orbits of the group that it generates have
  `n` points when `m` is coprime to `n`.
-/

open Real

namespace Circle

/-- The point `exp (2πi/n)` of the circle is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_exp_two_pi_div (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (Circle.exp (2 * π / n)) n := by
  have h := Complex.isPrimitiveRoot_exp n hn
  have hc : (Circle.coeHom (Circle.exp (2 * π / n)) : ℂ) = Complex.exp (2 * π * Complex.I / n) := by
    change ((Circle.exp (2 * π / n) : Circle) : ℂ) = _
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [← hc] at h
  exact h.of_map_of_injective Circle.coe_injective

/-- An integer power of `exp (2πi/n)` is `1` exactly when `n` divides the exponent. -/
theorem exp_two_pi_div_zpow_eq_one_iff {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    Circle.exp (2 * π / n) ^ k = 1 ↔ (n : ℤ) ∣ k :=
  (isPrimitiveRoot_exp_two_pi_div n hn).zpow_eq_one_iff_dvd k

/-- Every `n`-th root of unity on the circle is a power of `exp (2πi/n)`. -/
theorem exists_zpow_exp_two_pi_div_eq {n : ℕ} (hn : n ≠ 0) {ξ : Circle} (hξ : ξ ^ n = 1) :
    ∃ k : ℤ, Circle.exp (2 * π / n) ^ k = ξ := by
  have : NeZero n := ⟨hn⟩
  have h := Complex.isPrimitiveRoot_exp n hn
  have hξ' : (ξ : ℂ) ^ n = 1 := by
    rw [← Circle.coe_pow, hξ, Circle.coe_one]
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one hξ'
  refine ⟨i, Circle.ext ?_⟩
  rw [zpow_natCast, Circle.coe_pow, Circle.coe_exp, ← hi]
  congr 2
  push_cast
  ring

/-- The point `exp (2πi/n)` of the circle is an `n`-th root of unity, also for `n = 0`. -/
theorem exp_two_pi_div_pow_self (n : ℕ) : Circle.exp (2 * π / n) ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (isPrimitiveRoot_exp_two_pi_div n hn.ne').pow_eq_one

/-- For `n = 2` the point `exp (2πi/n)` of the circle is `-1`. -/
theorem coe_exp_two_pi_div_two : ((Circle.exp (2 * π / (2 : ℕ)) : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp]
  have h : ((2 * π / (2 : ℕ) : ℝ) : ℂ) * Complex.I = π * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

end Circle

namespace Manifold3.ComplexSphere

/-- The two coordinates of a point of the unit sphere of `ℂ²` have squared norms summing to `1`. -/
theorem norm_sq_add (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℂ (Fin 2))
  rw [mem_sphere_zero_iff_norm.mp x.2, Fin.sum_univ_two] at h
  simpa using h.symm

/-- Two points of the unit sphere of `ℂ²` with the same coordinates are equal. -/
theorem ext {x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h₀ : (x : EuclideanSpace ℂ (Fin 2)) 0 = (y : EuclideanSpace ℂ (Fin 2)) 0)
    (h₁ : (x : EuclideanSpace ℂ (Fin 2)) 1 = (y : EuclideanSpace ℂ (Fin 2)) 1) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The point `(z, w)` of the unit sphere of `ℂ²`, for `‖z‖² + ‖w‖² = 1`. -/
def mk (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![z, w], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa using h⟩

/-- The first coordinate of the point `(z, w)` is `z`. -/
@[simp]
theorem mk_zero (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    (mk z w h : EuclideanSpace ℂ (Fin 2)) 0 = z :=
  rfl

/-- The second coordinate of the point `(z, w)` is `w`. -/
@[simp]
theorem mk_one (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    (mk z w h : EuclideanSpace ℂ (Fin 2)) 1 = w :=
  rfl

/-- The rotation `(z, w) ↦ (a z, b w)` of `ℂ²`, for `a` and `b` on the unit circle, as a linear
isometry. -/
noncomputable def rotLinear (a b : Circle) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 => rotation (![a, b] i)

/-- The rotation `(z, w) ↦ (a z, b w)` of the unit sphere of `ℂ²`, for `a` and `b` on the unit
circle, as a homeomorphism. -/
noncomputable def rot (a b : Circle) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  (rotLinear a b).toHomeomorph.subtype fun x => by simp

/-- The first coordinate of the rotated point is `a` times the first coordinate. -/
@[simp]
theorem rot_zero (a b : Circle) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (rot a b x : EuclideanSpace ℂ (Fin 2)) 0 = a * (x : EuclideanSpace ℂ (Fin 2)) 0 :=
  rfl

/-- The second coordinate of the rotated point is `b` times the second coordinate. -/
@[simp]
theorem rot_one (a b : Circle) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (rot a b x : EuclideanSpace ℂ (Fin 2)) 1 = b * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
  rfl

/-- Rotations compose by multiplying their parameters. -/
theorem rot_mul (a b c d : Circle) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    rot (a * c) (b * d) x = rot a b (rot c d x) := by
  apply ext <;> simp [mul_assoc]

/-- The rotation with parameters `1`, `1` is the identity. -/
@[simp]
theorem rot_one_one (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : rot 1 1 x = x := by
  apply ext <;> simp

/-- The point `(3/5, 4/5)` of the unit sphere of `ℂ²`; both its coordinates are non-zero. -/
noncomputable def samplePoint : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  mk (3 / 5) (4 / 5) (by norm_num)

/-- The first coordinate of the sample point is `3/5`. -/
@[simp]
theorem samplePoint_zero : (samplePoint : EuclideanSpace ℂ (Fin 2)) 0 = 3 / 5 :=
  rfl

/-- The second coordinate of the sample point is `4/5`. -/
@[simp]
theorem samplePoint_one : (samplePoint : EuclideanSpace ℂ (Fin 2)) 1 = 4 / 5 :=
  rfl

/-- A point of the unit sphere of `ℂ²` has a non-zero coordinate. -/
theorem coord_ne_zero (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∨ (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
  by_contra h
  push Not at h
  have := norm_sq_add x
  rw [h.1, h.2] at this
  simp at this

/-- The cyclic group generated by the rotation `(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive
`n`-th root of unity and `m` coprime to `n`, acts freely on the unit sphere of `ℂ²`: a power of
the generator that fixes a point is trivial. -/
theorem dvd_of_rot_zpow_eq {ζ : Circle} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {m : ℤ}
    (hm : IsCoprime (n : ℤ) m) {k : ℤ} {x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : rot (ζ ^ k) (ζ ^ (m * k)) x = x) : (n : ℤ) ∣ k := by
  rcases coord_ne_zero x with h₀ | h₁
  · have := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (y : EuclideanSpace ℂ (Fin 2)) 0) h
    simp only [rot_zero] at this
    have hk : ((ζ ^ k : Circle) : ℂ) = 1 := mul_right_cancel₀ h₀ (this.trans (one_mul _).symm)
    exact (hζ.zpow_eq_one_iff_dvd k).mp (Circle.ext hk)
  · have := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (y : EuclideanSpace ℂ (Fin 2)) 1) h
    simp only [rot_one] at this
    have hk : ((ζ ^ (m * k) : Circle) : ℂ) = 1 := mul_right_cancel₀ h₁ (this.trans (one_mul _).symm)
    exact hm.dvd_of_dvd_mul_left ((hζ.zpow_eq_one_iff_dvd _).mp (Circle.ext hk))

/-- The point `y` is the image of `x` under the rotation `(z, w) ↦ (a z, b w)` exactly when its
coordinates are `a x₀` and `b x₁`. -/
theorem rot_eq_iff {a b : Circle} {x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} :
    rot a b x = y ↔ (y : EuclideanSpace ℂ (Fin 2)) 0 = a * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
      (y : EuclideanSpace ℂ (Fin 2)) 1 = b * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h₁⟩
    exact ext (by rw [h₀, rot_zero]) (by rw [h₁, rot_one])

/-- The rotation `(z, w) ↦ (a z, b w)` fixes the point `(3/5, 4/5)` only for `a = b = 1`. -/
theorem rot_samplePoint_eq_iff {a b : Circle} :
    rot a b samplePoint = samplePoint ↔ a = 1 ∧ b = 1 := by
  rw [rot_eq_iff, samplePoint_zero, samplePoint_one]
  constructor
  · rintro ⟨h₀, h₁⟩
    have h35 : (3 / 5 : ℂ) ≠ 0 := by norm_num
    have h45 : (4 / 5 : ℂ) ≠ 0 := by norm_num
    exact ⟨Circle.ext (mul_right_cancel₀ h35 ((one_mul _).trans h₀)).symm,
      Circle.ext (mul_right_cancel₀ h45 ((one_mul _).trans h₁)).symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The rotations `(z, w) ↦ (a z, b w)` of the unit sphere of `ℂ²`, as a homomorphism from the
torus `Circle × Circle` to the group of homeomorphisms of the sphere. -/
noncomputable def rotHom : Circle × Circle →*
    (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun c := rot c.1 c.2
  map_one' := Homeomorph.ext rot_one_one
  map_mul' c d := Homeomorph.ext (rot_mul c.1 c.2 d.1 d.2)

/-- Different pairs `(a, b)` give different rotations. -/
theorem rotHom_injective : Function.Injective rotHom := by
  rw [injective_iff_map_eq_one]
  intro c hc
  have h := rot_samplePoint_eq_iff.mp (DFunLike.congr_fun hc samplePoint)
  exact Prod.ext h.1 h.2

/-- The powers of a rotation are the rotations by the powers of its parameters. -/
theorem rot_zpow (a b : Circle) (k : ℤ) : rot a b ^ k = rot (a ^ k) (b ^ k) :=
  (map_zpow rotHom (a, b) k).symm

/-- For a primitive `n`-th root of unity `ζ`, the rotation `(z, w) ↦ (ζ z, ζ ^ m w)` has order `n`
in the group of homeomorphisms of the sphere. -/
theorem orderOf_rot {ζ : Circle} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (m : ℤ) :
    orderOf (rot ζ (ζ ^ m)) = n := by
  have h : orderOf (rotHom (ζ, ζ ^ m)) = orderOf ((ζ, ζ ^ m) : Circle × Circle) :=
    orderOf_injective rotHom rotHom_injective _
  rw [show rot ζ (ζ ^ m) = rotHom (ζ, ζ ^ m) from rfl, h, Prod.orderOf, ← hζ.eq_orderOf]
  refine Nat.lcm_eq_left (orderOf_dvd_of_pow_eq_one ?_)
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]

/-- The point `y` is the image of `x` under an element of the cyclic group generated by the
rotation `(z, w) ↦ (a z, a ^ m w)` exactly when `y = (a ^ k x₀, a ^ (m k) x₁)` for an
integer `k`. -/
theorem exists_mem_zpowers_rot_iff (a : Circle) (m : ℤ)
    (x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (∃ g ∈ Subgroup.zpowers (rot a (a ^ m)), g x = y) ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (a ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (a ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, h⟩
    change (rot a (a ^ m) ^ k) x = y at h
    rw [rot_zpow, rot_eq_iff, ← zpow_mul] at h
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    refine ⟨rot a (a ^ m) ^ k, ⟨k, rfl⟩, ?_⟩
    rw [rot_zpow, rot_eq_iff, ← zpow_mul]
    exact h

/-- The cyclic group generated by the rotation `(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive
`n`-th root of unity and `m` coprime to `n`, acts freely on the unit sphere of `ℂ²`: two of its
elements that agree at a point are equal. -/
theorem eq_of_mem_zpowers_rot_of_apply_eq {ζ : Circle} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {m : ℤ}
    (hm : IsCoprime (n : ℤ) m)
    {g g' : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hg : g ∈ Subgroup.zpowers (rot ζ (ζ ^ m))) (hg' : g' ∈ Subgroup.zpowers (rot ζ (ζ ^ m)))
    {x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (h : g x = g' x) : g = g' := by
  obtain ⟨k, rfl⟩ := hg
  obtain ⟨l, rfl⟩ := hg'
  have h' : rot (ζ ^ (k - l)) (ζ ^ (m * (k - l))) x = x := by
    have e : rot (ζ ^ (k - l)) (ζ ^ (m * (k - l))) = (rot ζ (ζ ^ m) ^ l)⁻¹ * rot ζ (ζ ^ m) ^ k := by
      rw [← zpow_neg, ← zpow_add, rot_zpow, ← zpow_mul]
      congr 2 <;> ring
    rw [e, Homeomorph.mul_apply, Homeomorph.inv_apply]
    exact (Homeomorph.symm_apply_eq _).mpr h
  have hd := dvd_of_rot_zpow_eq hζ hm h'
  have hk : rot ζ (ζ ^ m) ^ (k - l) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_rot hζ m]
    exact hd
  rwa [zpow_sub, mul_inv_eq_one] at hk

/-- If the fibres of a map `f` on the unit sphere of `ℂ²` are the orbits of the cyclic group
generated by the rotation `(z, w) ↦ (ζ z, ζ ^ m w)`, with `ζ` a primitive `n`-th root of unity and
`m` coprime to `n`, then every fibre has `n` points. -/
theorem card_fiber_of_cyclic {X : Type*} {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
    {ζ : Circle} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {m : ℤ} (hm : IsCoprime (n : ℤ) m)
    (hf : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Nat.card (f ⁻¹' {f x}) = n := by
  have hmem : ∀ ξ : Subgroup.zpowers ζ, rot (ξ : Circle) ((ξ : Circle) ^ m) x ∈ f ⁻¹' {f x} := by
    rintro ⟨ξ, k, rfl⟩
    refine ((hf x _).mpr ⟨k, ?_, ?_⟩).symm
    · rw [rot_zero]
    · rw [rot_one, ← zpow_mul, mul_comm k m]
  have hbij : Function.Bijective
      (fun ξ : Subgroup.zpowers ζ => (⟨_, hmem ξ⟩ : f ⁻¹' {f x})) := by
    constructor
    · rintro ⟨ξ, k, rfl⟩ ⟨ξ', l, rfl⟩ h
      have h' : rot (ζ ^ k) ((ζ ^ k) ^ m) x = rot (ζ ^ l) ((ζ ^ l) ^ m) x := congrArg Subtype.val h
      have e₁ : ζ ^ l * ζ ^ (k - l) = ζ ^ k := by
        rw [← zpow_add]; congr 1; ring
      have e₂ : (ζ ^ l) ^ m * ζ ^ (m * (k - l)) = (ζ ^ k) ^ m := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add]; congr 1; ring
      have h'' : rot (ζ ^ (k - l)) (ζ ^ (m * (k - l))) x = x := by
        apply (rot (ζ ^ l) ((ζ ^ l) ^ m)).injective
        rw [← rot_mul, ← h', e₁, e₂]
      have hd := dvd_of_rot_zpow_eq hζ hm h''
      have : ζ ^ (k - l) = 1 := (hζ.zpow_eq_one_iff_dvd _).mpr hd
      rw [zpow_sub, mul_inv_eq_one] at this
      exact Subtype.ext this
    · rintro ⟨y, hy⟩
      obtain ⟨k, h₀, h₁⟩ := (hf x y).mp (Eq.symm hy)
      refine ⟨⟨ζ ^ k, k, rfl⟩, Subtype.ext (rot_eq_iff.mpr ⟨h₀, ?_⟩)⟩
      rw [h₁, ← zpow_mul, mul_comm k m]
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_zpowers, ← hζ.eq_orderOf]

end Manifold3.ComplexSphere
