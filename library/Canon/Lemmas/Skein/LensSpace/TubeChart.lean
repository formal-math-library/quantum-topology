/-
The tube chart of a presentation of a lens space: the open solid torus around the first core.
-/
import Canon.Lemmas.Skein.LensSpace.Cover
import Canon.Lemmas.Skein.LensSpace.Shell

/-!
# The tube chart of a lens space

Let `π` present the oriented three-manifold `M` as the lens space `L(p, q)`
(`Skein.Lens.IsCover`).  The *tube chart* sends the point `(l, ξ)` of the open solid torus
`(Circle × ℝ) × ℝ`, the plane being the complex line, to the point

`π ((a, a ^ q ξ) / ‖(a, a ^ q ξ)‖)`, where `a ^ p = l`.

The `p` choices of the root `a` give points of one orbit of the rotation
`(z, w) ↦ (ζ z, ζ ^ q w)`, so the value does not depend on the choice.  The tube chart is a
smooth, injective, orientation-preserving map of the open solid torus onto the complement of the
second core `π {z = 0}`, and it carries the core circle `Circle × 0` onto the first core
`π {w = 0}`.

Smoothness and orientation are read in the covering `Skein.Lens.solidCover p` of the solid torus
by `ℝ³`: the tube chart composed with it is `π` composed with the map
`s ↦ (e^{i s 0}, e^{i q s 0} (s 1 + i s 2)) / ‖·‖` of `ℝ³` into the sphere, and the position
vector and the three partial derivatives of the numerator form a frame of determinant `1`.

## Main definitions and results

* `Skein.Lens.root`, `Skein.Lens.root_pow`: a `p`-th root on the circle.
* `Skein.Lens.tubeVec`, `Skein.Lens.tubePoint`, `Skein.Lens.tubeChart`.
* `Skein.Lens.IsCover.tubeChart_eq`: the tube chart for any choice of the root.
* `Skein.Lens.IsCover.contMDiff_tubeChart`, `Skein.Lens.IsCover.injective_tubeChart`,
  `Skein.Lens.IsCover.preserves_tubeChart`, `Skein.Lens.IsCover.range_tubeChart`,
  `Skein.Lens.IsCover.image_tubeChart_core`.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### Roots on the circle -/

/-- A `p`-th root on the unit circle: `exp (i arg l / p)`. -/
def root (p : ℕ) (l : Circle) : Circle :=
  Circle.exp (Complex.arg (l : ℂ) / p)

/-- The `p`-th power of the `p`-th root of `l` is `l`, for `p ≠ 0`. -/
theorem root_pow {p : ℕ} (hp : p ≠ 0) (l : Circle) : root p l ^ p = l := by
  have h : (p : ℝ) * (Complex.arg (l : ℂ) / p) = Complex.arg (l : ℂ) := by
    field_simp
  rw [root, ← Circle.exp_natCast_mul, h, Circle.exp_arg]

/-- Two `p`-th roots of the same point of the circle differ by a power of `exp (2πi/p)`. -/
theorem exists_zpow_mul_eq_of_pow_eq {p : ℕ} (hp : p ≠ 0) {a a' : Circle} (h : a' ^ p = a ^ p) :
    ∃ k : ℤ, a' = Circle.exp (2 * Real.pi / p) ^ k * a := by
  have h1 : (a' / a) ^ p = 1 := by rw [div_pow, h, div_self']
  obtain ⟨k, hk⟩ := Circle.exists_zpow_exp_two_pi_div_eq hp h1
  exact ⟨k, by rw [hk, div_mul_cancel]⟩

/-! ### The points of the sphere over the solid torus -/

/-- The vector `(a, a ^ q ξ)` of `ℝ⁴ = ℂ²`, for `a` on the unit circle and `ξ` in the plane. -/
def tubeVec (q : ℤ) (a : Circle) (ξ : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  vec (a : ℂ) (((a ^ q : Circle) : ℂ) * ξ)

/-- The vector `(a, a ^ q ξ)` is not zero. -/
theorem tubeVec_ne_zero (q : ℤ) (a : Circle) (ξ : ℂ) : tubeVec q a ξ ≠ 0 :=
  vec_ne_zero_of_left (Circle.coe_ne_zero a) _

/-- The square of the norm of the vector `(a, a ^ q ξ)` is `1 + |ξ|²`. -/
theorem norm_sq_tubeVec (q : ℤ) (a : Circle) (ξ : ℂ) : ‖tubeVec q a ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
  rw [tubeVec, norm_sq_vec, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_pow]

/-- The norm of the vector `(a, a ^ q ξ)` is `√(1 + |ξ|²)`. -/
theorem norm_tubeVec (q : ℤ) (a : Circle) (ξ : ℂ) : ‖tubeVec q a ξ‖ = √(1 + ‖ξ‖ ^ 2) := by
  rw [← norm_sq_tubeVec q a ξ, Real.sqrt_sq (norm_nonneg _)]

/-- The point `(a, a ^ q ξ) / ‖(a, a ^ q ξ)‖` of the unit sphere. -/
def tubePoint (q : ℤ) (a : Circle) (ξ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  RP3.unitize (tubeVec q a ξ)

/-- The first complex coordinate of the point `(a, a ^ q ξ) / ‖(a, a ^ q ξ)‖`. -/
theorem fstC_tubePoint (q : ℤ) (a : Circle) (ξ : ℂ) :
    fstC (tubePoint q a ξ : EuclideanSpace ℝ (Fin 4)) = ((√(1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) * (a : ℂ) := by
  rw [tubePoint, RP3.coe_unitize (tubeVec_ne_zero q a ξ), fstC_smul, norm_tubeVec, tubeVec,
    fstC_vec]

/-- The second complex coordinate of the point `(a, a ^ q ξ) / ‖(a, a ^ q ξ)‖`. -/
theorem sndC_tubePoint (q : ℤ) (a : Circle) (ξ : ℂ) :
    sndC (tubePoint q a ξ : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) * (((a ^ q : Circle) : ℂ) * ξ) := by
  rw [tubePoint, RP3.coe_unitize (tubeVec_ne_zero q a ξ), sndC_smul, norm_tubeVec, tubeVec,
    sndC_vec]

/-- The scaling factor `1 / √(1 + |ξ|²)` is positive. -/
theorem inv_sqrt_one_add_pos (ξ : ℂ) : 0 < (√(1 + ‖ξ‖ ^ 2))⁻¹ :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The tube chart of a presentation `π` of a lens space `L(p, q)`: the point `((l, v), u)` of
the open solid torus goes to `π ((a, a ^ q ξ) / ‖(a, a ^ q ξ)‖)` with `a ^ p = l` and
`ξ = v + i u`. -/
def tubeChart (p : ℕ) (q : ℤ) (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (x : (Circle × ℝ) × ℝ) : M :=
  π (tubePoint q (root p x.1.1) ⟨x.1.2, x.2⟩)

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Changing the root `a` by a power of `exp (2πi/p)` moves the point
`(a, a ^ q ξ) / ‖(a, a ^ q ξ)‖` within its fibre. -/
theorem apply_tubePoint_zpow_mul (h : IsCover p q o π) (k : ℤ) (a : Circle) (ξ : ℂ) :
    π (tubePoint q (Circle.exp (2 * Real.pi / p) ^ k * a) ξ) = π (tubePoint q a ξ) := by
  refine ((h.eq_iff _ _).2 ⟨k, ?_, ?_⟩).symm
  · rw [fstC_tubePoint, fstC_tubePoint, Circle.coe_mul]
    ring
  · rw [sndC_tubePoint, sndC_tubePoint, mul_zpow, ← zpow_mul, mul_comm k q, Circle.coe_mul]
    ring

/-- The tube chart may be computed with any `p`-th root of the circle coordinate. -/
theorem tubeChart_eq (h : IsCover p q o π) (hp : p ≠ 0) {a l : Circle} (hal : a ^ p = l)
    (v u : ℝ) : tubeChart p q π ((l, v), u) = π (tubePoint q a ⟨v, u⟩) := by
  obtain ⟨k, hk⟩ := exists_zpow_mul_eq_of_pow_eq hp (a := root p l) (a' := a)
    (by rw [hal, root_pow hp])
  rw [tubeChart, hk, h.apply_tubePoint_zpow_mul]

/-- The tube chart is injective. -/
theorem injective_tubeChart (h : IsCover p q o π) (hp : p ≠ 0) :
    Injective (tubeChart p q π) := by
  rintro ⟨⟨l, v⟩, u⟩ ⟨⟨l', v'⟩, u'⟩ hxy
  obtain ⟨k, h0, h1⟩ := (h.eq_iff _ _).1 hxy
  rw [fstC_tubePoint, fstC_tubePoint] at h0
  rw [sndC_tubePoint, sndC_tubePoint] at h1
  set ξ : ℂ := ⟨v, u⟩ with hξ
  set ξ' : ℂ := ⟨v', u'⟩ with hξ'
  have hN := inv_sqrt_one_add_pos ξ
  have hN' := inv_sqrt_one_add_pos ξ'
  -- the scaling factors agree
  have hn : (√(1 + ‖ξ'‖ ^ 2))⁻¹ = (√(1 + ‖ξ‖ ^ 2))⁻¹ := by
    have h2 := congrArg (fun z : ℂ => ‖z‖) h0
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      one_mul, abs_of_pos hN, abs_of_pos hN'] at h2
    exact h2
  have hc : (((√(1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  -- the roots differ by the power of the root of unity
  have ha : (root p l' : ℂ) =
      ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) * (root p l : ℂ) := by
    rw [hn] at h0
    refine mul_left_cancel₀ hc ?_
    rw [h0]
    ring
  have ha' : root p l' = Circle.exp (2 * Real.pi / p) ^ k * root p l :=
    Circle.ext (by rw [ha, Circle.coe_mul])
  have hl : l' = l := by
    rw [← root_pow hp l', ha', mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul,
      zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow, one_mul, root_pow hp]
  subst hl
  have hk : Circle.exp (2 * Real.pi / p) ^ k = 1 := by
    have := ha'
    rwa [eq_comm, mul_eq_right] at this
  have hqk : Circle.exp (2 * Real.pi / p) ^ (q * k) = 1 := by
    rw [mul_comm q k, zpow_mul, hk, one_zpow]
  rw [hn, hqk, Circle.coe_one, one_mul] at h1
  have h5 : ξ' = ξ := mul_left_cancel₀ (Circle.coe_ne_zero _) (mul_left_cancel₀ hc h1)
  have hv : v' = v := congrArg Complex.re h5
  have hu : u' = u := congrArg Complex.im h5
  rw [hv, hu]

/-- The range of the tube chart is the complement of the second core. -/
theorem range_tubeChart (h : IsCover p q o π) (hp : p ≠ 0) :
    range (tubeChart p q π) = (coreB π)ᶜ := by
  ext y
  constructor
  · rintro ⟨⟨⟨l, v⟩, u⟩, rfl⟩ hB
    have h0 := (h.mem_coreB_iff _).1 hB
    rw [fstC_tubePoint] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have h2 := inv_sqrt_one_add_pos (⟨v, u⟩ : ℂ)
      have h3 : ((√(1 + ‖(⟨v, u⟩ : ℂ)‖ ^ 2))⁻¹ : ℝ) = 0 := by exact_mod_cast h1
      exact h2.ne' h3
    · exact Circle.coe_ne_zero _ h1
  · intro hy
    obtain ⟨x, rfl⟩ := h.surjective y
    have hz : fstC (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 => hy ((h.mem_coreB_iff x).2 h0)
    set z := fstC (x : EuclideanSpace ℝ (Fin 4)) with hzdef
    set w := sndC (x : EuclideanSpace ℝ (Fin 4)) with hwdef
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    set a : Circle := PlanarDomain.dir z with hadef
    have hza : ((‖z‖ : ℝ) : ℂ) * (a : ℂ) = z := PlanarDomain.norm_mul_dir hz
    set ξ : ℂ := ((a ^ q : Circle) : ℂ)⁻¹ * (((‖z‖⁻¹ : ℝ) : ℂ) * w) with hξdef
    refine ⟨((a ^ p, ξ.re), ξ.im), ?_⟩
    rw [h.tubeChart_eq hp rfl]
    congr 1
    have hvec : tubeVec q a ξ = ‖z‖⁻¹ • (x : EuclideanSpace ℝ (Fin 4)) := by
      refine ext_coords ?_ ?_
      · rw [tubeVec, fstC_vec, fstC_smul, ← hzdef]
        calc (a : ℂ) = ((‖z‖⁻¹ : ℝ) : ℂ) * (((‖z‖ : ℝ) : ℂ) * (a : ℂ)) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
                one_mul]
          _ = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by rw [hza]
      · rw [tubeVec, sndC_vec, sndC_smul, ← hwdef, hξdef, mul_inv_cancel_left₀
          (Circle.coe_ne_zero _)]
    have hη : (⟨ξ.re, ξ.im⟩ : ℂ) = ξ := Complex.eta ξ
    rw [hη, tubePoint, hvec, RP3.unitize_smul_of_pos (inv_pos.2 hr) (RP3.coe_sphere_ne_zero x),
      RP3.unitize_coe]

/-- The tube chart carries the core circle `Circle × 0` of the solid torus onto the first
core. -/
theorem image_tubeChart_core (h : IsCover p q o π) (hp : p ≠ 0) :
    tubeChart p q π '' {x : (Circle × ℝ) × ℝ | (x.1.2, x.2) = (0, 0)} = coreA π := by
  ext y
  constructor
  · rintro ⟨⟨⟨l, v⟩, u⟩, hx, rfl⟩
    simp only [mem_ofPred_eq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine (h.mem_coreA_iff _).2 ?_
    rw [sndC_tubePoint]
    have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [h0, mul_zero, mul_zero]
  · rintro ⟨x, hx, rfl⟩
    have hw : sndC (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
    have hn := norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [hw, norm_zero, mem_sphere_zero_iff_norm.1 x.2] at hn
    have hz1 : ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      have h2 : ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    set a : Circle := ⟨fstC (x : EuclideanSpace ℝ (Fin 4)), by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
      exact hz1⟩ with hadef
    refine ⟨((a ^ p, 0), 0), rfl, ?_⟩
    rw [h.tubeChart_eq hp rfl]
    congr 1
    have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    have hvec : tubeVec q a 0 = (x : EuclideanSpace ℝ (Fin 4)) := by
      refine ext_coords ?_ ?_
      · rw [tubeVec, fstC_vec]
      · rw [tubeVec, sndC_vec, mul_zero, hw]
    rw [h0, tubePoint, hvec, RP3.unitize_coe]

end IsCover

/-! ### The tube chart in the covering of the solid torus -/

/-- The vector `(e^{i s 0}, e^{i q s 0} (s 1 + i s 2))` of `ℝ⁴ = ℂ²`: the tube chart in the
covering of the solid torus by `ℝ³`, before the projection to the sphere. -/
def tubeMap (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (s 0), Real.sin (s 0),
    s 1 * Real.cos (q * s 0) - s 2 * Real.sin (q * s 0),
    s 1 * Real.sin (q * s 0) + s 2 * Real.cos (q * s 0)]

/-- The tube chart in the covering is the vector `(a, a ^ q ξ)` with `a = e^{i s 0}` and
`ξ = s 1 + i s 2`. -/
theorem tubeMap_eq (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) :
    tubeMap q s = tubeVec q (Circle.exp (s 0)) ⟨s 1, s 2⟩ := by
  rw [tubeVec, ← Circle.exp_intCast_mul, Circle.coe_exp, Circle.coe_exp]
  ext i
  fin_cases i
  · simp [tubeMap, vec, Complex.exp_ofReal_mul_I_re]
  · simp [tubeMap, vec, Complex.exp_ofReal_mul_I_im]
  · simp [tubeMap, vec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_mul]
    ring
  · simp [tubeMap, vec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_mul]
    ring

/-- The tube chart in the covering does not vanish. -/
theorem tubeMap_ne_zero (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) : tubeMap q s ≠ 0 := by
  rw [tubeMap_eq]
  exact tubeVec_ne_zero _ _ _

/-- The tube chart in the covering is smooth. -/
theorem contDiff_tubeMap (q : ℤ) : ContDiff ℝ ∞ (tubeMap q) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [tubeMap] <;> fun_prop

/-- The derivative of `t ↦ cos (c (x + t))` at `0`. -/
theorem hasDerivAt_cos_mul_add (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (c * (x + t))) (-(c * Real.sin (c * x))) 0 := by
  have hin : HasDerivAt (fun t : ℝ => c * (x + t)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).const_mul c
  have h := hin.cos
  simp only [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The derivative of `t ↦ sin (c (x + t))` at `0`. -/
theorem hasDerivAt_sin_mul_add (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (c * (x + t))) (c * Real.cos (c * x)) 0 := by
  have hin : HasDerivAt (fun t : ℝ => c * (x + t)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).const_mul c
  have h := hin.sin
  simp only [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The derivative of the tube chart in the covering along the first axis. -/
theorem hasDerivAt_tubeMap_zero (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => tubeMap q (s + t • EuclideanSpace.single 0 1))
      !₂[-Real.sin (s 0), Real.cos (s 0),
        -(q * (s 1 * Real.sin (q * s 0) + s 2 * Real.cos (q * s 0))),
        q * (s 1 * Real.cos (q * s 0) - s 2 * Real.sin (q * s 0))] 0 := by
  have hc := hasDerivAt_cos_mul_add 1 (s 0)
  have hs := hasDerivAt_sin_mul_add 1 (s 0)
  have hC := hasDerivAt_cos_mul_add q (s 0)
  have hS := hasDerivAt_sin_mul_add q (s 0)
  simp only [one_mul] at hc hs
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i <;> simp [tubeMap]
  · exact hc
  · exact hs
  · exact ((hC.const_mul _).sub (hS.const_mul _)).congr_deriv (by ring)
  · exact ((hS.const_mul _).add (hC.const_mul _)).congr_deriv (by ring)

/-- The derivative of the tube chart in the covering along the second axis. -/
theorem hasDerivAt_tubeMap_one (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => tubeMap q (s + t • EuclideanSpace.single 1 1))
      !₂[0, 0, Real.cos (q * s 0), Real.sin (q * s 0)] 0 := by
  have hid : HasDerivAt (fun t : ℝ => s 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (s 1)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i <;> simp [tubeMap]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hid.mul_const _).congr_deriv (by ring)
  · exact (hid.mul_const _).congr_deriv (by ring)

/-- The derivative of the tube chart in the covering along the third axis. -/
theorem hasDerivAt_tubeMap_two (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => tubeMap q (s + t • EuclideanSpace.single 2 1))
      !₂[0, 0, -Real.sin (q * s 0), Real.cos (q * s 0)] 0 := by
  have hid : HasDerivAt (fun t : ℝ => s 2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (s 2)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i <;> simp [tubeMap]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact ((hid.mul_const _).const_sub _).congr_deriv (by ring)
  · exact (hid.mul_const _).congr_deriv (by ring)

/-- The tube chart in the covering followed by its three partial derivatives has determinant
`1`, in particular positive. -/
theorem det_tubeMap_pos (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (tubeMap q s) fun j : Fin 3 =>
        fderiv ℝ (tubeMap q) s (EuclideanSpace.single j (1 : ℝ))) := by
  have hd := (contDiff_tubeMap q).differentiable (by simp) s
  have h0 := RP3.fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_tubeMap_zero q s)
  have h1 := RP3.fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_tubeMap_one q s)
  have h2 := RP3.fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_tubeMap_two q s)
  have hcons : (Fin.cons (tubeMap q s) (fun j : Fin 3 =>
      fderiv ℝ (tubeMap q) s (EuclideanSpace.single j (1 : ℝ))) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![tubeMap q s, fderiv ℝ (tubeMap q) s (EuclideanSpace.single 0 1),
        fderiv ℝ (tubeMap q) s (EuclideanSpace.single 1 1),
        fderiv ℝ (tubeMap q) s (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, Manifold3.det_basisFun_fin_four, h0, h1, h2]
  simp only [tubeMap]
  simp
  have e0 := Real.cos_sq_add_sin_sq (s 0)
  have e1 := Real.cos_sq_add_sin_sq (q * s 0)
  refine lt_of_lt_of_eq (?_ : (0 : ℝ) < (Real.cos (s 0) ^ 2 + Real.sin (s 0) ^ 2) *
    (Real.cos (q * s 0) ^ 2 + Real.sin (q * s 0) ^ 2)) (by ring)
  rw [e0, e1]
  norm_num

/-- The tube chart in the covering of the solid torus, as a map into the unit sphere. -/
def tubeLift (q : ℤ) (s : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  RP3.unitize (tubeMap q s)

/-- The tube chart in the covering is smooth, as a map into the sphere. -/
theorem contMDiff_tubeLift (q : ℤ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeLift q) :=
  RP3.contMDiff_unitize_comp (contDiff_tubeMap q).contMDiff (tubeMap_ne_zero q)

/-- The tube chart in the covering preserves orientation, for the standard orientations of `ℝ³`
and of the sphere. -/
theorem preserves_tubeLift (q : ℤ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) (tubeLift q) :=
  fun s => preservesAt_unitize_comp (contDiff_tubeMap q) (tubeMap_ne_zero q) s
    (det_tubeMap_pos q s)

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The tube chart composed with the covering of the solid torus by `ℝ³` is the presentation
composed with the tube chart in the covering. -/
theorem tubeChart_solidCover (h : IsCover p q o π) (hp : p ≠ 0)
    (s : EuclideanSpace ℝ (Fin 3)) :
    tubeChart p q π (solidCover p s) = π (tubeLift q s) := by
  rw [solidCover_apply, h.tubeChart_eq hp (Circle.exp_natCast_mul (s 0) p).symm, tubeLift,
    tubeMap_eq, tubePoint]

/-- The same as an equality of maps. -/
theorem tubeChart_comp_solidCover (h : IsCover p q o π) (hp : p ≠ 0) :
    tubeChart p q π ∘ solidCover p = π ∘ tubeLift q :=
  funext (h.tubeChart_solidCover hp)

/-- The tube chart is smooth. -/
theorem contMDiff_tubeChart (h : IsCover p q o π) (hp : p ≠ 0) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ (tubeChart p q π) := by
  refine (hasSmoothSections_solidCover (c := (p : ℝ)) (by exact_mod_cast hp)).contMDiff_of_comp ?_
  rw [h.tubeChart_comp_solidCover hp]
  exact h.contMDiff.comp (contMDiff_tubeLift q)

/-- The tube chart carries the orientation of the solid torus to the orientation of the
manifold. -/
theorem preserves_tubeChart (h : IsCover p q o π) (hp : p ≠ 0) :
    (thickenedOrientation annulusOrientation).Preserves o (tubeChart p q π) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  intro x
  obtain ⟨s, rfl⟩ := (hasSmoothSections_solidCover (c := (p : ℝ)) hp'.ne').surjective x
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_solidCover hp' s) ?_
    ((h.contMDiff_tubeChart hp).mdifferentiableAt (by simp))
    ((contMDiff_solidCover p).mdifferentiableAt (by simp))
  rw [h.tubeChart_comp_solidCover hp]
  exact (h.preserves _).comp (preserves_tubeLift q s)
    (h.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_tubeLift q).mdifferentiableAt (by simp))

end IsCover

end Skein.Lens
