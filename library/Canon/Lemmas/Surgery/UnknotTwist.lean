/-
The twists of the exterior of the unknot of the 3-sphere.
-/
import Canon.Lemmas.Surgery.UnknotExterior

/-!
# The twists of the exterior of the unknot

The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`. In the complex coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃` the map
`(z, w) ↦ (z (w/|w|)ᵠ, w)` is a homeomorphism of this solid torus, the `q`-fold twist. It fixes
the boundary torus as a set and carries the curve `u ↦ (z, u)/√2` to the curve
`u ↦ (z uᵠ, u)/√2`.

* `Surgery.Unknot.twistHomeo`: the `q`-fold twist of the exterior.
* `Surgery.Unknot.twist_mk_tubeFun`: the twist on the boundary torus.
-/

open Set Metric

noncomputable section

namespace Surgery.Unknot

/-- The complex coordinate `x₀ + i x₁` of a point of the exterior of the radial tube. -/
def Exterior.zCoord (x : Exterior) : ℂ := ⟨x.1.1 0, x.1.1 1⟩

/-- The complex coordinate `x₂ + i x₃` of a point of the exterior of the radial tube. -/
def Exterior.wCoord (x : Exterior) : ℂ := ⟨x.1.1 2, x.1.1 3⟩

/-- On the exterior of the radial tube the coordinate `x₂ + i x₃` does not vanish. -/
lemma Exterior.norm_wCoord_pos (x : Exterior) : 0 < ‖x.wCoord‖ := by
  have h : ‖x.wCoord‖ ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := norm_sq_complex _
  have h2 : 0 < ‖x.wCoord‖ ^ 2 := by rw [h]; exact lt_of_lt_of_le (by norm_num) x.2
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at h2; norm_num at h2

/-- The direction `(x₂ + i x₃)/|x₂ + i x₃|` of a point of the exterior of the radial tube. -/
def Exterior.dir (x : Exterior) : Circle :=
  ⟨x.wCoord / ‖x.wCoord‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm]
    exact div_self x.norm_wCoord_pos.ne'⟩

/-- The coordinates of a point of the exterior are continuous. -/
lemma Exterior.continuous_zCoord : Continuous Exterior.zCoord := by
  have h0 : Continuous (fun x : Exterior => x.1.1 0) := by fun_prop
  have h1 : Continuous (fun x : Exterior => x.1.1 1) := by fun_prop
  exact continuous_complex_mk h0 h1

/-- The coordinates of a point of the exterior are continuous. -/
lemma Exterior.continuous_wCoord : Continuous Exterior.wCoord := by
  have h2 : Continuous (fun x : Exterior => x.1.1 2) := by fun_prop
  have h3 : Continuous (fun x : Exterior => x.1.1 3) := by fun_prop
  exact continuous_complex_mk h2 h3

/-- The direction of a point of the exterior depends continuously on the point. -/
lemma Exterior.continuous_dir : Continuous Exterior.dir := by
  refine Continuous.subtype_mk ?_ _
  refine Exterior.continuous_wCoord.div ?_ fun x => ?_
  · exact Complex.continuous_ofReal.comp (continuous_norm.comp Exterior.continuous_wCoord)
  · exact Complex.ofReal_ne_zero.2 x.norm_wCoord_pos.ne'

/-- The twisted first coordinate: `(x₀ + i x₁) dᵠ`, where `d` is the direction of the point. -/
def Exterior.twistCoord (q : ℤ) (x : Exterior) : ℂ := x.zCoord * ((x.dir ^ q : Circle) : ℂ)

/-- The twisted first coordinate has the same norm as the coordinate `x₀ + i x₁`. -/
lemma Exterior.twistCoord_sq (q : ℤ) (x : Exterior) :
    (x.twistCoord q).re ^ 2 + (x.twistCoord q).im ^ 2 = x.1.1 0 ^ 2 + x.1.1 1 ^ 2 := by
  rw [← norm_sq_complex, Exterior.twistCoord, norm_mul, Circle.norm_coe, mul_one, norm_sq_complex]
  rfl

/-- The `q`-fold twist of the exterior of the radial tube of the great circle: in the complex
coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃` it is the map `(z, w) ↦ (z (w/|w|)ᵠ, w)`. -/
def twist (q : ℤ) (x : Exterior) : Exterior :=
  ⟨⟨!₂[(x.twistCoord q).re, (x.twistCoord q).im, x.1.1 2, x.1.1 3], by
    rw [mem_sphere4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Exterior.twistCoord_sq]
    exact sphere4_sq x.1⟩, by
    simp only [Matrix.cons_val]
    exact x.2⟩

/-- The twist does not change the coordinate `x₂ + i x₃`. -/
lemma wCoord_twist (q : ℤ) (x : Exterior) : (twist q x).wCoord = x.wCoord := rfl

/-- The twist does not change the direction of a point. -/
lemma dir_twist (q : ℤ) (x : Exterior) : (twist q x).dir = x.dir := rfl

/-- The twist multiplies the coordinate `x₀ + i x₁` by the `q`-th power of the direction. -/
lemma zCoord_twist (q : ℤ) (x : Exterior) :
    (twist q x).zCoord = x.zCoord * ((x.dir ^ q : Circle) : ℂ) := rfl

/-- A point of the exterior is determined by its two complex coordinates. -/
lemma Exterior.ext_coord {x y : Exterior} (hz : x.zCoord = y.zCoord) (hw : x.wCoord = y.wCoord) :
    x = y := by
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

/-- Twists compose by adding the numbers of turns. -/
lemma twist_twist (q q' : ℤ) (x : Exterior) : twist q' (twist q x) = twist (q + q') x := by
  apply Exterior.ext_coord
  · rw [zCoord_twist, zCoord_twist, zCoord_twist, dir_twist, zpow_add, Circle.coe_mul, mul_assoc]
  · rfl

/-- The twist with no turn is the identity. -/
lemma twist_zero (x : Exterior) : twist 0 x = x := by
  apply Exterior.ext_coord
  · rw [zCoord_twist, zpow_zero, Circle.coe_one, mul_one]
  · rfl

/-- The twist is continuous. -/
lemma continuous_twist (q : ℤ) : Continuous (twist q) := by
  have hd : Continuous (fun x : Exterior => ((x.dir ^ q : Circle) : ℂ)) :=
    continuous_subtype_val.comp (Exterior.continuous_dir.zpow q)
  have ht : Continuous (Exterior.twistCoord q) := Exterior.continuous_zCoord.mul hd
  have h0 : Continuous (fun x : Exterior => (x.twistCoord q).re) := Complex.continuous_re.comp ht
  have h1 : Continuous (fun x : Exterior => (x.twistCoord q).im) := Complex.continuous_im.comp ht
  have h2 : Continuous (fun x : Exterior => x.1.1 2) := by fun_prop
  have h3 : Continuous (fun x : Exterior => x.1.1 3) := by fun_prop
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  fun_prop

/-- The `q`-fold twist of the exterior of the radial tube of the great circle, as a
homeomorphism. -/
def twistHomeo (q : ℤ) : Exterior ≃ₜ Exterior where
  toFun := twist q
  invFun := twist (-q)
  left_inv x := by rw [twist_twist, add_neg_cancel, twist_zero]
  right_inv x := by rw [twist_twist, neg_add_cancel, twist_zero]
  continuous_toFun := continuous_twist q
  continuous_invFun := continuous_twist (-q)

/-- The coordinate `x₀ + i x₁` of the point `(z, w)/√(1 + |w|²)` of the tube. -/
lemma zCoord_mk_tubeFun (z : Circle) (w : ℂ)
    (h : 1 / 2 ≤ (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2) :
    Exterior.zCoord ⟨tubeFun z w, h⟩ = (z : ℂ) / (hyp w : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_ofReal_re]; rfl
  · rw [Complex.div_ofReal_im]; rfl

/-- The coordinate `x₂ + i x₃` of the point `(z, w)/√(1 + |w|²)` of the tube. -/
lemma wCoord_mk_tubeFun (z : Circle) (w : ℂ)
    (h : 1 / 2 ≤ (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2) :
    Exterior.wCoord ⟨tubeFun z w, h⟩ = w / (hyp w : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_ofReal_re]; rfl
  · rw [Complex.div_ofReal_im]; rfl

/-- The direction of the point `(z, u)/√2` of the boundary torus is `u`. -/
lemma dir_mk_tubeFun (z u : Circle)
    (h : 1 / 2 ≤ (tubeFun z (u : ℂ)).1 2 ^ 2 + (tubeFun z (u : ℂ)).1 3 ^ 2) :
    Exterior.dir ⟨tubeFun z (u : ℂ), h⟩ = u := by
  apply Subtype.ext
  show Exterior.wCoord ⟨tubeFun z (u : ℂ), h⟩ / ‖Exterior.wCoord ⟨tubeFun z (u : ℂ), h⟩‖ =
    (u : ℂ)
  rw [wCoord_mk_tubeFun, norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hyp_pos _)]
  have hp : (hyp (u : ℂ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hyp_pos _).ne'
  push_cast
  field_simp

/-- The points `(z, u)/√2`, with `z` and `u` on the unit circle, lie in the exterior. -/
lemma tubeFun_circle_mem (z u : Circle) :
    1 / 2 ≤ (tubeFun z (u : ℂ)).1 2 ^ 2 + (tubeFun z (u : ℂ)).1 3 ^ 2 :=
  ((tubeFun_radSq_eq_iff z (u : ℂ)).2 u.norm_coe).ge

/-- On the boundary torus the twist is `(z, u)/√2 ↦ (z uᵠ, u)/√2`. -/
lemma twist_mk_tubeFun (q : ℤ) (z u : Circle) :
    twist q ⟨tubeFun z (u : ℂ), tubeFun_circle_mem z u⟩ =
      ⟨tubeFun (z * u ^ q) (u : ℂ), tubeFun_circle_mem (z * u ^ q) u⟩ := by
  apply Exterior.ext_coord
  · rw [zCoord_twist, dir_mk_tubeFun, zCoord_mk_tubeFun, zCoord_mk_tubeFun, Circle.coe_mul]
    ring
  · rw [wCoord_twist, wCoord_mk_tubeFun, wCoord_mk_tubeFun]

/-- The curve `u ↦ (uᵃ, uᵇ)/√2` on the boundary torus `x₂² + x₃² = 1/2` of the exterior of the
radial tube: it runs `a` times along the longitude `u ↦ (u, 1)/√2` and `b` times along the
meridian `u ↦ (1, u)/√2` of the tube. -/
def torusCurve (a b : ℤ) (u : Circle) : Exterior :=
  ⟨tubeFun (u ^ a) ((u ^ b : Circle) : ℂ), tubeFun_circle_mem (u ^ a) (u ^ b)⟩

/-- The longitude `u ↦ (u, 1)/√2` of the radial tube is the curve with exponents `1` and `0`. -/
lemma longitude_eq_torusCurve : longitude = torusCurve 1 0 := by
  funext u
  apply Subtype.ext
  show tubeFun u 1 = tubeFun (u ^ (1 : ℤ)) ((u ^ (0 : ℤ) : Circle) : ℂ)
  rw [zpow_one, zpow_zero, Circle.coe_one]

/-- The `q`-fold twist carries the curve `u ↦ (uᵃ, uᵇ)/√2` to the curve with exponents
`a + q b` and `b`. -/
lemma twist_torusCurve (q a b : ℤ) (u : Circle) :
    twist q (torusCurve a b u) = torusCurve (a + q * b) b u := by
  show twist q ⟨tubeFun (u ^ a) ((u ^ b : Circle) : ℂ), tubeFun_circle_mem (u ^ a) (u ^ b)⟩ = _
  rw [twist_mk_tubeFun]
  apply Subtype.ext
  show tubeFun (u ^ a * (u ^ b) ^ q) ((u ^ b : Circle) : ℂ) =
    tubeFun (u ^ (a + q * b)) ((u ^ b : Circle) : ℂ)
  rw [zpow_add, ← zpow_mul, mul_comm b q]

end Surgery.Unknot
