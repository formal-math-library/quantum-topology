/-
Coordinates for the zero surgery on the unknot of the 3-sphere.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Charts of `S¹ × S²` adapted to the unknot of `S³`

The 3-sphere is the unit sphere of `ℝ⁴`, the unknot is the great circle `x₂ = x₃ = 0`, and
`ρ = √(x₂² + x₃²)`.

* `Surgery.Unknot.complHomeo`: the complement of the great circle is homeomorphic to
  `S¹ × (S² ∖ north pole)` by `x ↦ ((x₂ + i x₃)/ρ, (2x₀ρ, 2x₁ρ, 1 - 2ρ²))`.
* `Surgery.Unknot.fillHomeo`: the open solid torus `ℂ × S¹` is homeomorphic to
  `S¹ × (S² ∖ south pole)` by `(c, v) ↦ (v, (2c, 1 - |c|²)/(1 + |c|²))`.
* `Surgery.Unknot.tubeFun`: the radial tube `(z, w) ↦ (z, w)/√(1 + |w|²)` of the great circle.
* `Surgery.Unknot.fillEmb_eq_complEmb_tubeFun`: on the punctured tube the two charts differ by
  `(z, r u) ↔ (r z, u)`, which exchanges the parallel and the meridian of the tube.

Together these exhibit `S¹ × S²` as the result of removing the great circle from `S³` and gluing in
a solid torus whose meridian discs are bounded by the parallels of the radial tube.
-/

open Metric

noncomputable section

namespace Surgery.Unknot

/-- The squared norm of a vector of `ℝ⁴` is the sum of the squares of its four coordinates. -/
lemma norm_sq_eq4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_four]

/-- The squared norm of a vector of `ℝ³` is the sum of the squares of its three coordinates. -/
lemma norm_sq_eq3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

/-- A vector of `ℝ⁴` lies on the unit sphere exactly when its coordinates have squares adding up to one. -/
lemma mem_sphere4 (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq4]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [h, h0]

/-- A vector of `ℝ³` lies on the unit sphere exactly when its coordinates have squares adding up to one. -/
lemma mem_sphere3 (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq3]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [h, h0]

/-- The squared norm of a complex number in real and imaginary parts. -/
lemma norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- A complex number lies on the unit circle exactly when the squares of its real and imaginary parts add up to one. -/
lemma mem_circle_iff (z : ℂ) : z ∈ Submonoid.unitSphere ℂ ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  change z ∈ sphere (0 : ℂ) 1 ↔ _
  rw [mem_sphere_zero_iff_norm, ← norm_sq_complex]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [h, h0]

/-- The real and imaginary parts of a point of the circle have squares adding up to one. -/
lemma circle_sq (v : Circle) : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 :=
  (mem_circle_iff _).1 v.2

/-- The coordinates of a point of the 2-sphere have squares adding up to one. -/
lemma sphere3_sq (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := (mem_sphere3 _).1 p.2

/-- The coordinates of a point of the 3-sphere have squares adding up to one. -/
lemma sphere4_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := (mem_sphere4 _).1 x.2

/-- The radius `ρ = √(x₂² + x₃²)` of the last two coordinates. -/
def rad (x : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)

/-- The square of the radius `ρ` is `x₂² + x₃²`. -/
lemma rad_sq (x : EuclideanSpace ℝ (Fin 4)) : rad x ^ 2 = x 2 ^ 2 + x 3 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The radius `ρ` is nonnegative. -/
lemma rad_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ rad x := Real.sqrt_nonneg _

/-- The radius `ρ` is positive off the plane `x₂ = x₃ = 0`. -/
lemma rad_pos {x : EuclideanSpace ℝ (Fin 4)} (h : 0 < x 2 ^ 2 + x 3 ^ 2) : 0 < rad x :=
  Real.sqrt_pos.2 h

/-- The radius `ρ` depends continuously on the point. -/
lemma continuous_rad : Continuous rad := by unfold rad; fun_prop

/-- The complement of the great circle `x₂ = x₃ = 0` in the 3-sphere. -/
abbrev Compl : Type := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // 0 < x.1 2 ^ 2 + x.1 3 ^ 2}

/-- `S¹ × S²` minus the circle `S¹ × {north pole}`. -/
abbrev TargetN : Type :=
  {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // q.2.1 2 < 1}

/-- `S¹ × S²` minus the circle `S¹ × {south pole}`. -/
abbrev TargetS : Type :=
  {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // -1 < q.2.1 2}

/-- The chart of the unknot complement: `x ↦ ((x₂ + i x₃)/ρ, (2x₀ρ, 2x₁ρ, 1 - 2ρ²))`. -/
def complFun (x : Compl) : TargetN :=
  ⟨(⟨⟨x.1.1 2 / rad x.1.1, x.1.1 3 / rad x.1.1⟩, by
      rw [mem_circle_iff]
      have h := rad_pos x.2
      have h2 := rad_sq x.1.1
      field_simp
      linarith⟩,
    ⟨!₂[2 * x.1.1 0 * rad x.1.1, 2 * x.1.1 1 * rad x.1.1, 1 - 2 * rad x.1.1 ^ 2], by
      rw [mem_sphere3]
      have h2 := rad_sq x.1.1
      have h4 := sphere4_sq x.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith⟩), by
    have h := rad_pos x.2
    simp only [Matrix.cons_val]
    nlinarith⟩



/-- The radius recovered from the height on the 2-sphere: `σ = √((1 - p₂)/2)`. -/
def sig (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt ((1 - p 2) / 2)

/-- The square of `σ` is `(1 - p₂)/2` below the north pole. -/
lemma sig_sq {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 < 1) : sig p ^ 2 = (1 - p 2) / 2 :=
  Real.sq_sqrt (by linarith)

/-- The number `σ` is positive below the north pole. -/
lemma sig_pos {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 < 1) : 0 < sig p :=
  Real.sqrt_pos.2 (by linarith)

/-- The number `σ` depends continuously on the point. -/
lemma continuous_sig : Continuous sig := by unfold sig; fun_prop

/-- The algebraic identity showing that the inverse chart of the complement lands on the 3-sphere. -/
lemma aux_inv_mem (p0 p1 p2 σ a b : ℝ) (hσ : 0 < σ) (hσ2 : σ ^ 2 = (1 - p2) / 2)
    (hp : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 = 1) (hab : a ^ 2 + b ^ 2 = 1) (hp2 : p2 < 1) :
    (p0 / (2 * σ)) ^ 2 + (p1 / (2 * σ)) ^ 2 + (σ * a) ^ 2 + (σ * b) ^ 2 = 1 := by
  have e1 : (p0 / (2 * σ)) ^ 2 + (p1 / (2 * σ)) ^ 2 = (p0 ^ 2 + p1 ^ 2) / (4 * σ ^ 2) := by
    field_simp; ring
  have e2 : (σ * a) ^ 2 + (σ * b) ^ 2 = σ ^ 2 := by
    have : (σ * a) ^ 2 + (σ * b) ^ 2 = σ ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [this, hab, mul_one]
  have e3 : p0 ^ 2 + p1 ^ 2 = (1 - p2) * (1 + p2) := by nlinarith
  have hne : (1 - p2) ≠ 0 := by intro h0; linarith
  calc _ = (p0 / (2 * σ)) ^ 2 + (p1 / (2 * σ)) ^ 2 + ((σ * a) ^ 2 + (σ * b) ^ 2) := by ring
    _ = (1 - p2) * (1 + p2) / (4 * ((1 - p2) / 2)) + (1 - p2) / 2 := by rw [e1, e2, e3, hσ2]
    _ = 1 := by field_simp; ring

/-- The inverse chart: `(v, p) ↦ (p₀/(2σ), p₁/(2σ), σ v)`. -/
def complInv (q : TargetN) : Compl :=
  ⟨⟨!₂[q.1.2.1 0 / (2 * sig q.1.2.1), q.1.2.1 1 / (2 * sig q.1.2.1),
        sig q.1.2.1 * (q.1.1 : ℂ).re, sig q.1.2.1 * (q.1.1 : ℂ).im], by
      rw [mem_sphere4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact aux_inv_mem _ _ _ _ _ _ (sig_pos q.2) (sig_sq q.2) (sphere3_sq q.1.2)
        (circle_sq q.1.1) q.2⟩, by
    have h := sig_pos q.2
    have h4 := circle_sq q.1.1
    simp only [Matrix.cons_val]
    have : (sig q.1.2.1 * (q.1.1 : ℂ).re) ^ 2 + (sig q.1.2.1 * (q.1.1 : ℂ).im) ^ 2
          = sig q.1.2.1 ^ 2 * ((q.1.1 : ℂ).re ^ 2 + (q.1.1 : ℂ).im ^ 2) := by ring
    rw [this, h4, mul_one]
    positivity⟩

/-- The radius of the point that the inverse chart assigns to `(v, p)` is `σ(p)`. -/
lemma rad_complInv (q : TargetN) : rad (complInv q).1.1 = sig q.1.2.1 := by
  have h := sig_pos q.2
  have h4 := circle_sq q.1.1
  unfold rad complInv
  simp only [Matrix.cons_val]
  have : (sig q.1.2.1 * (q.1.1 : ℂ).re) ^ 2 + (sig q.1.2.1 * (q.1.1 : ℂ).im) ^ 2
        = sig q.1.2.1 ^ 2 := by
    have : (sig q.1.2.1 * (q.1.1 : ℂ).re) ^ 2 + (sig q.1.2.1 * (q.1.1 : ℂ).im) ^ 2
        = sig q.1.2.1 ^ 2 * ((q.1.1 : ℂ).re ^ 2 + (q.1.1 : ℂ).im ^ 2) := by ring
    rw [this, h4, mul_one]
  rw [this, Real.sqrt_sq h.le]

/-- The number `σ` of the image of `x` under the chart is the radius of `x`. -/
lemma sig_complFun (x : Compl) : sig (complFun x).1.2.1 = rad x.1.1 := by
  have h := rad_pos x.2
  unfold sig complFun
  simp only [Matrix.cons_val]
  have : (1 - (1 - 2 * rad x.1.1 ^ 2)) / 2 = rad x.1.1 ^ 2 := by ring
  rw [this, Real.sqrt_sq h.le]

/-- The inverse chart undoes the chart of the complement. -/
lemma complInv_complFun (x : Compl) : complInv (complFun x) = x := by
  have h := rad_pos x.2
  have hs := sig_complFun x
  apply Subtype.ext; apply Subtype.ext
  ext i
  fin_cases i
  · show (complFun x).1.2.1 0 / (2 * sig (complFun x).1.2.1) = x.1.1 0
    rw [hs]; simp only [complFun, Matrix.cons_val_zero]; field_simp
  · show (complFun x).1.2.1 1 / (2 * sig (complFun x).1.2.1) = x.1.1 1
    rw [hs]; simp only [complFun, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
  · show sig (complFun x).1.2.1 * ((complFun x).1.1 : ℂ).re = x.1.1 2
    rw [hs]; simp only [complFun]; field_simp
  · show sig (complFun x).1.2.1 * ((complFun x).1.1 : ℂ).im = x.1.1 3
    rw [hs]; simp only [complFun]; field_simp

/-- The chart of the complement undoes the inverse chart. -/
lemma complFun_complInv (q : TargetN) : complFun (complInv q) = q := by
  have h := sig_pos q.2
  have h2 := sig_sq q.2
  have hr := rad_complInv q
  apply Subtype.ext
  apply Prod.ext
  · apply Circle.ext
    apply Complex.ext
    · show (complInv q).1.1 2 / rad (complInv q).1.1 = (q.1.1 : ℂ).re
      rw [hr]; simp only [complInv, Matrix.cons_val]; field_simp
    · show (complInv q).1.1 3 / rad (complInv q).1.1 = (q.1.1 : ℂ).im
      rw [hr]; simp only [complInv, Matrix.cons_val]; field_simp
  · apply Subtype.ext
    ext i
    fin_cases i
    · show 2 * (complInv q).1.1 0 * rad (complInv q).1.1 = q.1.2.1 0
      rw [hr]; simp only [complInv, Matrix.cons_val_zero]; field_simp
    · show 2 * (complInv q).1.1 1 * rad (complInv q).1.1 = q.1.2.1 1
      rw [hr]; simp only [complInv, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
    · show 1 - 2 * rad (complInv q).1.1 ^ 2 = q.1.2.1 2
      rw [hr, h2]; ring


/-- A complex number with continuous real and imaginary parts depends continuously on the parameter. -/
lemma continuous_complex_mk {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun x => (⟨a x, b x⟩ : ℂ)) := by
  have : (fun x => (⟨a x, b x⟩ : ℂ)) = fun x => (a x : ℂ) + (b x : ℂ) * Complex.I := by
    funext x; exact Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

/-- The chart of the complement is continuous. -/
lemma continuous_complFun : Continuous complFun := by
  have hc : Continuous (fun x : Compl => x.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hrad : Continuous (fun x : Compl => rad x.1.1) := continuous_rad.comp hc
  have hne : ∀ x : Compl, rad x.1.1 ≠ 0 := fun x => (rad_pos x.2).ne'
  have h2 : Continuous (fun x : Compl => x.1.1 2) := by fun_prop
  have h3 : Continuous (fun x : Compl => x.1.1 3) := by fun_prop
  have h0 : Continuous (fun x : Compl => x.1.1 0) := by fun_prop
  have h1 : Continuous (fun x : Compl => x.1.1 1) := by fun_prop
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine Continuous.subtype_mk ?_ _
    exact continuous_complex_mk (h2.div hrad hne) (h3.div hrad hne)
  · refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The inverse chart of the complement is continuous. -/
lemma continuous_complInv : Continuous complInv := by
  have hp : Continuous (fun q : TargetN => q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hv : Continuous (fun q : TargetN => (q.1.1 : ℂ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hsig : Continuous (fun q : TargetN => sig q.1.2.1) := continuous_sig.comp hp
  have hne : ∀ q : TargetN, 2 * sig q.1.2.1 ≠ 0 := fun q => by
    have := sig_pos q.2; positivity
  have h0 : Continuous (fun q : TargetN => q.1.2.1 0) := by fun_prop
  have h1 : Continuous (fun q : TargetN => q.1.2.1 1) := by fun_prop
  have hre : Continuous (fun q : TargetN => (q.1.1 : ℂ).re) := Complex.continuous_re.comp hv
  have him : Continuous (fun q : TargetN => (q.1.1 : ℂ).im) := Complex.continuous_im.comp hv
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have h2s : Continuous (fun q : TargetN => 2 * sig q.1.2.1) := by fun_prop
  have ha : Continuous (fun q : TargetN => q.1.2.1 0 / (2 * sig q.1.2.1)) := h0.div h2s hne
  have hb : Continuous (fun q : TargetN => q.1.2.1 1 / (2 * sig q.1.2.1)) := h1.div h2s hne
  fun_prop

/-- The unknot complement in `S³` is homeomorphic to `S¹ × (S² ∖ north pole)`. -/
def complHomeo : Compl ≃ₜ TargetN where
  toFun := complFun
  invFun := complInv
  left_inv := complInv_complFun
  right_inv := complFun_complInv
  continuous_toFun := continuous_complFun
  continuous_invFun := continuous_complInv


/-- `|c|²` written in real and imaginary parts. -/
def nsq (c : ℂ) : ℝ := c.re ^ 2 + c.im ^ 2

/-- The number `|c|²` is nonnegative. -/
lemma nsq_nonneg (c : ℂ) : 0 ≤ nsq c := by unfold nsq; positivity

/-- The number `|c|²` depends continuously on `c`. -/
lemma continuous_nsq : Continuous nsq := by unfold nsq; fun_prop

/-- The algebraic identity showing that the chart of the solid torus lands on the 2-sphere. -/
lemma aux_fill_mem (a b n : ℝ) (hn : n = a ^ 2 + b ^ 2) :
    (2 * a / (1 + n)) ^ 2 + (2 * b / (1 + n)) ^ 2 + ((1 - n) / (1 + n)) ^ 2 = 1 := by
  have h : (1 + n) ≠ 0 := by
    have : 0 ≤ n := by rw [hn]; positivity
    positivity
  field_simp
  rw [hn]; ring

/-- The chart of the new solid torus: `(c, v) ↦ (v, (2c, 1 - |c|²)/(1 + |c|²))`
(inverse stereographic projection from the south pole on the first factor). -/
def fillFun (cv : ℂ × Circle) : TargetS :=
  ⟨(cv.2, ⟨!₂[2 * cv.1.re / (1 + nsq cv.1), 2 * cv.1.im / (1 + nsq cv.1),
      (1 - nsq cv.1) / (1 + nsq cv.1)], by
      rw [mem_sphere3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact aux_fill_mem _ _ _ rfl⟩), by
    have h := nsq_nonneg cv.1
    simp only [Matrix.cons_val]
    rw [lt_div_iff₀ (by positivity)]
    linarith⟩

/-- The inverse chart: stereographic projection from the south pole. -/
def fillInv (q : TargetS) : ℂ × Circle :=
  (⟨q.1.2.1 0 / (1 + q.1.2.1 2), q.1.2.1 1 / (1 + q.1.2.1 2)⟩, q.1.1)

/-- The inverse chart undoes the chart of the solid torus. -/
lemma fillInv_fillFun (cv : ℂ × Circle) : fillInv (fillFun cv) = cv := by
  have h := nsq_nonneg cv.1
  have h1 : (1 + nsq cv.1) ≠ 0 := by positivity
  have e : 1 + (1 - nsq cv.1) / (1 + nsq cv.1) = 2 / (1 + nsq cv.1) := by
    field_simp; ring
  apply Prod.ext
  · apply Complex.ext
    · show (fillFun cv).1.2.1 0 / (1 + (fillFun cv).1.2.1 2) = cv.1.re
      simp only [fillFun, Matrix.cons_val_zero, Matrix.cons_val]
      rw [e]; field_simp
    · show (fillFun cv).1.2.1 1 / (1 + (fillFun cv).1.2.1 2) = cv.1.im
      simp only [fillFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [e]; field_simp
  · rfl

/-- The squared norm of the stereographic projection of `p` from the south pole is `(1 - p₂)/(1 + p₂)`. -/
lemma nsq_fillInv (q : TargetS) :
    nsq (fillInv q).1 = (1 - q.1.2.1 2) / (1 + q.1.2.1 2) := by
  have h := q.2
  have h3 := sphere3_sq q.1.2
  have h1 : (1 + q.1.2.1 2) ≠ 0 := by intro h0; linarith
  show (q.1.2.1 0 / (1 + q.1.2.1 2)) ^ 2 + (q.1.2.1 1 / (1 + q.1.2.1 2)) ^ 2 = _
  have e3 : q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2 = (1 - q.1.2.1 2) * (1 + q.1.2.1 2) := by
    nlinarith
  have : (q.1.2.1 0 / (1 + q.1.2.1 2)) ^ 2 + (q.1.2.1 1 / (1 + q.1.2.1 2)) ^ 2
      = (q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2) / (1 + q.1.2.1 2) ^ 2 := by
    field_simp
  rw [this, e3]; field_simp

/-- The chart of the solid torus undoes the inverse chart. -/
lemma fillFun_fillInv (q : TargetS) : fillFun (fillInv q) = q := by
  have h := q.2
  have h1 : (1 + q.1.2.1 2) ≠ 0 := by intro h0; linarith
  have hn := nsq_fillInv q
  have e : 1 + nsq (fillInv q).1 = 2 / (1 + q.1.2.1 2) := by
    rw [hn]; field_simp; ring
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    ext i
    fin_cases i
    · show 2 * (fillInv q).1.re / (1 + nsq (fillInv q).1) = q.1.2.1 0
      rw [e]; simp only [fillInv]; field_simp
    · show 2 * (fillInv q).1.im / (1 + nsq (fillInv q).1) = q.1.2.1 1
      rw [e]; simp only [fillInv]; field_simp
    · show (1 - nsq (fillInv q).1) / (1 + nsq (fillInv q).1) = q.1.2.1 2
      rw [e, hn]; field_simp; ring

/-- The chart of the solid torus is continuous. -/
lemma continuous_fillFun : Continuous fillFun := by
  have hn : Continuous (fun cv : ℂ × Circle => nsq cv.1) := continuous_nsq.comp continuous_fst
  have hne : ∀ cv : ℂ × Circle, 1 + nsq cv.1 ≠ 0 := fun cv => by
    have := nsq_nonneg cv.1; positivity
  have hre : Continuous (fun cv : ℂ × Circle => cv.1.re) := Complex.continuous_re.comp continuous_fst
  have him : Continuous (fun cv : ℂ × Circle => cv.1.im) := Complex.continuous_im.comp continuous_fst
  have hd : Continuous (fun cv : ℂ × Circle => 1 + nsq cv.1) := by fun_prop
  have ha : Continuous (fun cv : ℂ × Circle => 2 * cv.1.re / (1 + nsq cv.1)) :=
    (continuous_const.mul hre).div hd hne
  have hb : Continuous (fun cv : ℂ × Circle => 2 * cv.1.im / (1 + nsq cv.1)) :=
    (continuous_const.mul him).div hd hne
  have hc : Continuous (fun cv : ℂ × Circle => (1 - nsq cv.1) / (1 + nsq cv.1)) :=
    (continuous_const.sub hn).div hd hne
  refine Continuous.subtype_mk (Continuous.prodMk continuous_snd ?_) _
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The inverse chart of the solid torus is continuous. -/
lemma continuous_fillInv : Continuous fillInv := by
  have hp : Continuous (fun q : TargetS => q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hne : ∀ q : TargetS, 1 + q.1.2.1 2 ≠ 0 := fun q => by
    have := q.2; intro h0; linarith
  have h0 : Continuous (fun q : TargetS => q.1.2.1 0) := by fun_prop
  have h1 : Continuous (fun q : TargetS => q.1.2.1 1) := by fun_prop
  have h2 : Continuous (fun q : TargetS => 1 + q.1.2.1 2) := by fun_prop
  refine Continuous.prodMk ?_ (continuous_fst.comp continuous_subtype_val)
  exact continuous_complex_mk (h0.div h2 hne) (h1.div h2 hne)

/-- The open solid torus `ℂ × S¹` is homeomorphic to `S¹ × (S² ∖ south pole)`. -/
def fillHomeo : ℂ × Circle ≃ₜ TargetS where
  toFun := fillFun
  invFun := fillInv
  left_inv := fillInv_fillFun
  right_inv := fillFun_fillInv
  continuous_toFun := continuous_fillFun
  continuous_invFun := continuous_fillInv


/-! ### The two charts cover `S¹ × S²` -/

/-- The complement of the circle over the north pole is open in `S¹ × S²`. -/
lemma isOpen_targetN :
    IsOpen {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | q.2.1 2 < 1} := by
  have : Continuous (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => q.2.1 2) := by
    fun_prop
  exact isOpen_lt this continuous_const

/-- The complement of the circle over the south pole is open in `S¹ × S²`. -/
lemma isOpen_targetS :
    IsOpen {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | -1 < q.2.1 2} := by
  have : Continuous (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => q.2.1 2) := by
    fun_prop
  exact isOpen_lt continuous_const this

/-- The open embedding of the unknot complement into `S¹ × S²`. -/
def complEmb (x : Compl) : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (complFun x).1

/-- The open embedding of the open solid torus into `S¹ × S²`. -/
def fillEmb (cv : ℂ × Circle) : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (fillFun cv).1

/-- The chart of the complement of the great circle is an open embedding into `S¹ × S²`. -/
lemma isOpenEmbedding_complEmb : Topology.IsOpenEmbedding complEmb :=
  (isOpen_targetN.isOpenEmbedding_subtypeVal).comp complHomeo.isOpenEmbedding

/-- The chart of the open solid torus is an open embedding into `S¹ × S²`. -/
lemma isOpenEmbedding_fillEmb : Topology.IsOpenEmbedding fillEmb :=
  (isOpen_targetS.isOpenEmbedding_subtypeVal).comp fillHomeo.isOpenEmbedding


/-! ### The radial tube of the great circle and the gluing -/

/-- `√(1 + |w|²)`. -/
def hyp (w : ℂ) : ℝ := Real.sqrt (1 + nsq w)

/-- The square of `√(1 + |w|²)`. -/
lemma hyp_sq (w : ℂ) : hyp w ^ 2 = 1 + nsq w :=
  Real.sq_sqrt (by have := nsq_nonneg w; positivity)

/-- The number `√(1 + |w|²)` is positive. -/
lemma hyp_pos (w : ℂ) : 0 < hyp w :=
  Real.sqrt_pos.2 (by have := nsq_nonneg w; positivity)

/-- The number `√(1 + |w|²)` depends continuously on `w`. -/
lemma continuous_hyp : Continuous hyp := by unfold hyp; have := continuous_nsq; fun_prop

/-- The radial tube of the great circle `x₂ = x₃ = 0` of `S³`:
`(z, w) ↦ (z, w)/√(1 + |w|²)`. -/
def tubeFun (z : Circle) (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(z : ℂ).re / hyp w, (z : ℂ).im / hyp w, w.re / hyp w, w.im / hyp w], by
    rw [mem_sphere4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h := hyp_pos w
    have h2 := hyp_sq w
    have h4 := circle_sq z
    have : ((z : ℂ).re / hyp w) ^ 2 + ((z : ℂ).im / hyp w) ^ 2 + (w.re / hyp w) ^ 2
        + (w.im / hyp w) ^ 2 = (((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) + nsq w) / hyp w ^ 2 := by
      unfold nsq; field_simp; ring
    rw [this, h4, h2]
    exact div_self (by have := nsq_nonneg w; positivity)⟩

/-- The squared radius of the point `(z, w)/√(1 + |w|²)` of the tube is `|w|²/(1 + |w|²)`. -/
lemma tubeFun_radSq (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 = nsq w / (1 + nsq w) := by
  have h := hyp_pos w
  have h2 := hyp_sq w
  simp only [tubeFun, Matrix.cons_val]
  rw [← h2]; unfold nsq; field_simp

/-- Off its core the radial tube lies in the complement of the great circle. -/
lemma tubeFun_mem_compl {z : Circle} {w : ℂ} (hw : w ≠ 0) :
    0 < (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 := by
  rw [tubeFun_radSq]
  have h0 : 0 < nsq w := by
    unfold nsq
    have hne : w.re ≠ 0 ∨ w.im ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw (Complex.ext hcon.1 hcon.2)
    rcases hne with h | h
    · have : 0 < w.re ^ 2 := by positivity
      positivity
    · have : 0 < w.im ^ 2 := by positivity
      positivity
  positivity

/-- The squared norm of `r u`, for `u` on the unit circle, is `r²`. -/
lemma nsq_real_mul_circle {r : ℝ} (u : Circle) : nsq ((r : ℂ) * (u : ℂ)) = r ^ 2 := by
  have h4 := circle_sq u
  unfold nsq
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have : (r * (u : ℂ).re) ^ 2 + (r * (u : ℂ).im) ^ 2 = r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) := by
    ring
  rw [this, h4, mul_one]

/-- A positive multiple of a point of the unit circle is not zero. -/
lemma real_mul_circle_ne_zero {r : ℝ} (hr : 0 < r) (u : Circle) : (r : ℂ) * (u : ℂ) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)

/-- The gluing of the surgery: on the punctured tube the two charts are related by
`(z, r u) ↔ (r z, u)`. -/
lemma fillEmb_eq_complEmb_tubeFun (z u : Circle) {r : ℝ} (hr : 0 < r) :
    fillEmb ((r : ℂ) * (z : ℂ), u) =
      complEmb ⟨tubeFun z ((r : ℂ) * (u : ℂ)), tubeFun_mem_compl (real_mul_circle_ne_zero hr u)⟩ := by
  have hz := circle_sq z
  have hu := circle_sq u
  have hn : nsq ((r : ℂ) * (u : ℂ)) = r ^ 2 := nsq_real_mul_circle u
  have hnz : nsq ((r : ℂ) * (z : ℂ)) = r ^ 2 := nsq_real_mul_circle z
  have hh := hyp_pos ((r : ℂ) * (u : ℂ))
  have hh2 : hyp ((r : ℂ) * (u : ℂ)) ^ 2 = 1 + r ^ 2 := by rw [hyp_sq, hn]
  have hrad : rad (tubeFun z ((r : ℂ) * (u : ℂ))).1 = r / hyp ((r : ℂ) * (u : ℂ)) := by
    unfold rad
    rw [tubeFun_radSq, hn, ← hh2, ← div_pow, Real.sqrt_sq (by positivity)]
  have h1 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  apply Prod.ext
  · apply Circle.ext
    apply Complex.ext
    · show (u : ℂ).re = (tubeFun z ((r : ℂ) * (u : ℂ))).1 2 / rad (tubeFun z ((r : ℂ) * (u : ℂ))).1
      rw [hrad]
      simp only [tubeFun, Matrix.cons_val, Complex.re_ofReal_mul]
      field_simp
    · show (u : ℂ).im = (tubeFun z ((r : ℂ) * (u : ℂ))).1 3 / rad (tubeFun z ((r : ℂ) * (u : ℂ))).1
      rw [hrad]
      simp only [tubeFun, Matrix.cons_val, Complex.im_ofReal_mul]
      field_simp
  · apply Subtype.ext
    ext i
    fin_cases i
    · show 2 * ((r : ℂ) * (z : ℂ)).re / (1 + nsq ((r : ℂ) * (z : ℂ))) =
        2 * (tubeFun z ((r : ℂ) * (u : ℂ))).1 0 * rad (tubeFun z ((r : ℂ) * (u : ℂ))).1
      rw [hrad, hnz, ← hh2]
      simp only [tubeFun, Matrix.cons_val_zero, Complex.re_ofReal_mul]
      field_simp
    · show 2 * ((r : ℂ) * (z : ℂ)).im / (1 + nsq ((r : ℂ) * (z : ℂ))) =
        2 * (tubeFun z ((r : ℂ) * (u : ℂ))).1 1 * rad (tubeFun z ((r : ℂ) * (u : ℂ))).1
      rw [hrad, hnz, ← hh2]
      simp only [tubeFun, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.im_ofReal_mul]
      field_simp
    · show (1 - nsq ((r : ℂ) * (z : ℂ))) / (1 + nsq ((r : ℂ) * (z : ℂ))) =
        1 - 2 * rad (tubeFun z ((r : ℂ) * (u : ℂ))).1 ^ 2
      rw [hrad, hnz, div_pow, hh2]
      field_simp
      ring


/-! ### The closed form: exterior of the tube and closed solid torus -/

/-- The height on the 2-sphere of the image of `x` under the chart of the complement is `1 - 2(x₂² + x₃²)`. -/
lemma complEmb_height (x : Compl) : (complEmb x).2.1 2 = 1 - 2 * (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) := by
  show 1 - 2 * rad x.1.1 ^ 2 = _
  rw [rad_sq]

/-- The height on the 2-sphere of the image of `(c, v)` under the chart of the solid torus is `(1 - |c|²)/(1 + |c|²)`. -/
lemma fillEmb_height (cv : ℂ × Circle) : (fillEmb cv).2.1 2 = (1 - nsq cv.1) / (1 + nsq cv.1) := rfl

/-- The number `|c|²` is the square of the norm of `c`. -/
lemma nsq_eq_norm_sq (c : ℂ) : nsq c = ‖c‖ ^ 2 := (norm_sq_complex c).symm

/-- The chart of the solid torus sends the closed unit disc bundle onto the upper hemisphere: the height is nonnegative exactly when `|c| ≤ 1`. -/
lemma fillEmb_height_nonneg_iff (cv : ℂ × Circle) : 0 ≤ (fillEmb cv).2.1 2 ↔ ‖cv.1‖ ≤ 1 := by
  rw [fillEmb_height]
  have h := nsq_nonneg cv.1
  rw [le_div_iff₀ (by positivity), zero_mul, sub_nonneg, nsq_eq_norm_sq]
  constructor
  · intro h1
    have h0 := norm_nonneg cv.1
    nlinarith
  · intro h1
    have h0 := norm_nonneg cv.1
    nlinarith

/-- The chart of the solid torus sends the boundary torus onto the equator: the height vanishes exactly when `|c| = 1`. -/
lemma fillEmb_height_eq_zero_iff (cv : ℂ × Circle) : (fillEmb cv).2.1 2 = 0 ↔ ‖cv.1‖ = 1 := by
  rw [fillEmb_height]
  have h := nsq_nonneg cv.1
  rw [div_eq_zero_iff, nsq_eq_norm_sq]
  constructor
  · rintro (h1 | h1)
    · have h0 := norm_nonneg cv.1
      nlinarith
    · exfalso; rw [nsq_eq_norm_sq] at h; linarith
  · intro h1; left; rw [h1]; norm_num

end Surgery.Unknot

end
