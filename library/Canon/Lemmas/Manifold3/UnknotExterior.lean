/-
The exterior of the unknot of the 3-sphere is a solid torus, and its spanning disc.
-/
import Canon.Lemmas.Surgery.UnknotCharts
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The exterior of the unknot and its spanning disc

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with coordinates `z = x₀ + i x₁` and
`w = x₂ + i x₃`, and the unknot is the great circle `w = 0`.  The exterior of its radial tube is
the solid torus `|w|² ≥ 1/2`, with boundary torus `|w|² = 1/2`.  The unknot bounds the disc
`w ∈ ℝ, w > 0`, whose part in the exterior is the spanning disc of the exterior.

The map `(z, w) ↦ (√2 z, w / |w|)` is a homeomorphism of the exterior onto the solid torus
`D² × S¹`, which carries the boundary torus to `∂D² × S¹` and the spanning disc to `D² × {1}`.

## Main statements

* `Manifold3.UnknotExterior.homeomorph`: the exterior is homeomorphic to `D² × S¹`.
* `Manifold3.UnknotExterior.homeomorph_image_boundary`,
  `Manifold3.UnknotExterior.homeomorph_image_spanningDisc`: the homeomorphism respects the
  boundary tori and the spanning discs.
* `Manifold3.UnknotExterior.isProperSubmanifold_spanningDisc`,
  `Manifold3.UnknotExterior.isBicollared_spanningDisc`,
  `Manifold3.UnknotExterior.isTwoSidedRel_spanningDisc`,
  `Manifold3.UnknotExterior.isLoopContractible_spanningDisc`,
  `Manifold3.UnknotExterior.isBoundaryIncompressibleRel_spanningDisc`: the spanning disc is a
  properly embedded, two-sided, incompressible and boundary-incompressible surface of the
  exterior of the unknot; it is compact and not boundary-parallel.
* `Manifold3.UnknotExterior.isEssentialDisc_spanningDisc`: the spanning disc is an essential disc
  of the exterior of the unknot.
* `Manifold3.UnknotExterior.boundary_eq_boundary`: the boundary torus is the boundary of the
  exterior as a topological `3`-manifold.
* `Manifold3.UnknotExterior.range_longitude`: the boundary of the spanning disc is the longitude
  `u ↦ (u, 1)/√2` of the unknot.
-/

open Metric Surgery.Unknot

noncomputable section

namespace Manifold3

namespace UnknotExterior

/-- The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³`: the solid torus
`x₂² + x₃² ≥ 1/2`. -/
def carrier : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2}

/-- The boundary torus `x₂² + x₃² = 1/2` of the exterior of the unknot. -/
def boundary : Set carrier := {x | x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = 1 / 2}

/-- The spanning disc of the exterior of the unknot: the points with `x₃ = 0` and `x₂ > 0`. -/
def spanningDisc : Set carrier := {x | x.1.1 3 = 0 ∧ 0 < x.1.1 2}

theorem radSq_pos (x : carrier) : 0 < x.1.1 2 ^ 2 + x.1.1 3 ^ 2 :=
  lt_of_lt_of_le (by norm_num) x.2

theorem rad_pos' (x : carrier) : 0 < rad x.1.1 := rad_pos (radSq_pos x)

theorem norm_le_one_of_sq_le {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≤ 1) : ‖z‖ ≤ 1 := by
  have h1 := norm_sq_complex z
  have h2 := norm_nonneg z
  by_contra hcon
  have h3 : 1 < ‖z‖ := not_le.1 hcon
  nlinarith

/-- The map `(z, w) ↦ (√2 z, w / |w|)` of the exterior of the unknot to `D² × S¹`. -/
def toSolidTorus (x : carrier) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨⟨Real.sqrt 2 * x.1.1 0, Real.sqrt 2 * x.1.1 1⟩, by
      rw [mem_closedBall_zero_iff]
      apply norm_le_one_of_sq_le
      have h4 := sphere4_sq x.1
      have hx := x.2
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hx' : 1 / 2 ≤ x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := hx
      show (Real.sqrt 2 * x.1.1 0) ^ 2 + (Real.sqrt 2 * x.1.1 1) ^ 2 ≤ 1
      rw [mul_pow, mul_pow, h2]
      linarith⟩,
    ⟨⟨x.1.1 2 / rad x.1.1, x.1.1 3 / rad x.1.1⟩, by
      rw [mem_circle_iff]
      have h := rad_pos' x
      have h2 := rad_sq x.1.1
      show (x.1.1 2 / rad x.1.1) ^ 2 + (x.1.1 3 / rad x.1.1) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, h2]
      exact div_self (radSq_pos x).ne'⟩)

/-- The radius `√(1 - |a|²/2)` of the second coordinate over the point `a` of the disc. -/
def height (a : ℂ) : ℝ := Real.sqrt (1 - (a.re ^ 2 + a.im ^ 2) / 2)

theorem sq_le_one_of_mem (a : closedBall (0 : ℂ) 1) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 ≤ 1 := by
  have h1 : ‖(a : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 a.2
  have h2 := norm_sq_complex (a : ℂ)
  have h3 := norm_nonneg (a : ℂ)
  nlinarith

theorem height_sq (a : closedBall (0 : ℂ) 1) :
    height a ^ 2 = 1 - ((a : ℂ).re ^ 2 + (a : ℂ).im ^ 2) / 2 := by
  have h := sq_le_one_of_mem a
  exact Real.sq_sqrt (by linarith)

theorem height_pos (a : closedBall (0 : ℂ) 1) : 0 < height a := by
  have h := sq_le_one_of_mem a
  exact Real.sqrt_pos.2 (by linarith)

theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The map `(a, u) ↦ (a / √2, √(1 - |a|²/2) u)` of `D² × S¹` to the exterior of the unknot. -/
def ofSolidTorus (p : closedBall (0 : ℂ) 1 × Circle) : carrier :=
  ⟨⟨!₂[(p.1 : ℂ).re / Real.sqrt 2, (p.1 : ℂ).im / Real.sqrt 2, height p.1 * (p.2 : ℂ).re,
      height p.1 * (p.2 : ℂ).im], by
    rw [mem_sphere4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hh := height_sq p.1
    have hu := circle_sq p.2
    rw [div_pow, div_pow, h2, mul_pow, mul_pow]
    nlinarith⟩, by
    show 1 / 2 ≤ (height p.1 * (p.2 : ℂ).re) ^ 2 + (height p.1 * (p.2 : ℂ).im) ^ 2
    have hh := height_sq p.1
    have hu := circle_sq p.2
    have ha := sq_le_one_of_mem p.1
    rw [mul_pow, mul_pow]
    nlinarith⟩

theorem ofSolidTorus_apply_zero (p : closedBall (0 : ℂ) 1 × Circle) :
    (ofSolidTorus p).1.1 0 = (p.1 : ℂ).re / Real.sqrt 2 := rfl

theorem ofSolidTorus_apply_one (p : closedBall (0 : ℂ) 1 × Circle) :
    (ofSolidTorus p).1.1 1 = (p.1 : ℂ).im / Real.sqrt 2 := rfl

theorem ofSolidTorus_apply_two (p : closedBall (0 : ℂ) 1 × Circle) :
    (ofSolidTorus p).1.1 2 = height p.1 * (p.2 : ℂ).re := rfl

theorem ofSolidTorus_apply_three (p : closedBall (0 : ℂ) 1 × Circle) :
    (ofSolidTorus p).1.1 3 = height p.1 * (p.2 : ℂ).im := rfl

theorem rad_ofSolidTorus (p : closedBall (0 : ℂ) 1 × Circle) :
    rad (ofSolidTorus p).1.1 = height p.1 := by
  unfold rad
  rw [ofSolidTorus_apply_two, ofSolidTorus_apply_three]
  have hu := circle_sq p.2
  have h : (height p.1 * (p.2 : ℂ).re) ^ 2 + (height p.1 * (p.2 : ℂ).im) ^ 2 = height p.1 ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, hu, mul_one]
  rw [h]
  exact Real.sqrt_sq (height_pos p.1).le

theorem height_toSolidTorus (x : carrier) : height (toSolidTorus x).1 = rad x.1.1 := by
  have h4 := sphere4_sq x.1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold height rad
  congr 1
  show 1 - ((Real.sqrt 2 * x.1.1 0) ^ 2 + (Real.sqrt 2 * x.1.1 1) ^ 2) / 2 = _
  rw [mul_pow, mul_pow, h2]
  linarith

theorem ofSolidTorus_toSolidTorus (x : carrier) : ofSolidTorus (toSolidTorus x) = x := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hr := (rad_pos' x).ne'
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · show Real.sqrt 2 * x.1.1 0 / Real.sqrt 2 = x.1.1 0
    field_simp
  · show Real.sqrt 2 * x.1.1 1 / Real.sqrt 2 = x.1.1 1
    field_simp
  · show height (toSolidTorus x).1 * (x.1.1 2 / rad x.1.1) = x.1.1 2
    rw [height_toSolidTorus]
    field_simp
  · show height (toSolidTorus x).1 * (x.1.1 3 / rad x.1.1) = x.1.1 3
    rw [height_toSolidTorus]
    field_simp

theorem toSolidTorus_ofSolidTorus (p : closedBall (0 : ℂ) 1 × Circle) :
    toSolidTorus (ofSolidTorus p) = p := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hh := (height_pos p.1).ne'
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext (Complex.ext ?_ ?_))
  · show Real.sqrt 2 * ((p.1 : ℂ).re / Real.sqrt 2) = (p.1 : ℂ).re
    field_simp
  · show Real.sqrt 2 * ((p.1 : ℂ).im / Real.sqrt 2) = (p.1 : ℂ).im
    field_simp
  · show height p.1 * (p.2 : ℂ).re / rad (ofSolidTorus p).1.1 = (p.2 : ℂ).re
    rw [rad_ofSolidTorus]
    field_simp
  · show height p.1 * (p.2 : ℂ).im / rad (ofSolidTorus p).1.1 = (p.2 : ℂ).im
    rw [rad_ofSolidTorus]
    field_simp

theorem continuous_toSolidTorus : Continuous toSolidTorus := by
  have hc : Continuous (fun x : carrier => x.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hrad : Continuous (fun x : carrier => rad x.1.1) := continuous_rad.comp hc
  have hne : ∀ x : carrier, rad x.1.1 ≠ 0 := fun x => (rad_pos' x).ne'
  have h0 : Continuous (fun x : carrier => x.1.1 0) := by fun_prop
  have h1 : Continuous (fun x : carrier => x.1.1 1) := by fun_prop
  have h2 : Continuous (fun x : carrier => x.1.1 2) := by fun_prop
  have h3 : Continuous (fun x : carrier => x.1.1 3) := by fun_prop
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · exact continuous_complex_mk (continuous_const.mul h0) (continuous_const.mul h1)
  · exact continuous_complex_mk (h2.div hrad hne) (h3.div hrad hne)

theorem continuous_ofSolidTorus : Continuous ofSolidTorus := by
  have ha : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hh : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => height p.1) :=
    continuous_height.comp ha
  have hare : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).re) :=
    Complex.continuous_re.comp ha
  have haim : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).im) :=
    Complex.continuous_im.comp ha
  have hure : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.2 : ℂ).re) :=
    Complex.continuous_re.comp hu
  have huim : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.2 : ℂ).im) :=
    Complex.continuous_im.comp hu
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have h0 : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).re / Real.sqrt 2) :=
    hare.div_const _
  have h1 : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).im / Real.sqrt 2) :=
    haim.div_const _
  have h2 : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => height p.1 * (p.2 : ℂ).re) :=
    hh.mul hure
  have h3 : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle => height p.1 * (p.2 : ℂ).im) :=
    hh.mul huim
  fun_prop

/-- The exterior of the unknot is homeomorphic to the solid torus `D² × S¹`, by
`(z, w) ↦ (√2 z, w / |w|)`. -/
def homeomorph : carrier ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun := toSolidTorus
  invFun := ofSolidTorus
  left_inv := ofSolidTorus_toSolidTorus
  right_inv := toSolidTorus_ofSolidTorus
  continuous_toFun := continuous_toSolidTorus
  continuous_invFun := continuous_ofSolidTorus

theorem homeomorph_apply (x : carrier) : homeomorph x = toSolidTorus x := rfl

theorem homeomorph_symm_apply (p : closedBall (0 : ℂ) 1 × Circle) :
    homeomorph.symm p = ofSolidTorus p := rfl

/-- The homeomorphism takes exactly the boundary torus of the exterior to `∂D² × S¹`. -/
theorem toSolidTorus_mem_boundary_iff (x : carrier) :
    toSolidTorus x ∈ SolidTorus.boundary ↔ x ∈ boundary := by
  show ‖((toSolidTorus x).1 : ℂ)‖ = 1 ↔ x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = 1 / 2
  have h4 := sphere4_sq x.1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖((toSolidTorus x).1 : ℂ)‖ ^ 2 = 2 * (x.1.1 0 ^ 2 + x.1.1 1 ^ 2) := by
    rw [norm_sq_complex]
    show (Real.sqrt 2 * x.1.1 0) ^ 2 + (Real.sqrt 2 * x.1.1 1) ^ 2 = _
    rw [mul_pow, mul_pow, h2]
    ring
  constructor
  · intro h
    rw [h] at hn
    linarith
  · intro h
    have h1 : ‖((toSolidTorus x).1 : ℂ)‖ ^ 2 = 1 ^ 2 := by
      rw [hn]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1

/-- The homeomorphism takes exactly the spanning disc of the exterior to `D² × {1}`. -/
theorem toSolidTorus_mem_spanningDisc_iff (x : carrier) :
    toSolidTorus x ∈ SolidTorus.spanningDisc ↔ x ∈ spanningDisc := by
  show (toSolidTorus x).2 = 1 ↔ x.1.1 3 = 0 ∧ 0 < x.1.1 2
  have hr := rad_pos' x
  constructor
  · intro h
    have hc : ((toSolidTorus x).2 : ℂ) = 1 := by
      rw [h]
      rfl
    have hre : x.1.1 2 / rad x.1.1 = 1 := (congrArg Complex.re hc).trans Complex.one_re
    have him : x.1.1 3 / rad x.1.1 = 0 := (congrArg Complex.im hc).trans Complex.one_im
    have h3 : x.1.1 3 = 0 := (div_eq_zero_iff.1 him).resolve_right hr.ne'
    have h2 : x.1.1 2 = rad x.1.1 := (div_eq_one_iff_eq hr.ne').1 hre
    exact ⟨h3, by rw [h2]; exact hr⟩
  · rintro ⟨h3, h2⟩
    have hrad : rad x.1.1 = x.1.1 2 := by
      unfold rad
      rw [h3]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq h2.le
    apply Subtype.ext
    apply Complex.ext
    · show x.1.1 2 / rad x.1.1 = ((1 : Circle) : ℂ).re
      rw [hrad, div_self h2.ne']
      simp
    · show x.1.1 3 / rad x.1.1 = ((1 : Circle) : ℂ).im
      rw [h3, zero_div]
      simp

theorem image_eq_of_forall_mem_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {S : Set X} {T : Set Y} (h : ∀ x, e x ∈ T ↔ x ∈ S) : e '' S = T := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).2 hx
  · intro hp
    exact ⟨e.symm p, (h _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply p⟩

/-- The homeomorphism of the exterior of the unknot onto `D² × S¹` carries the boundary torus
onto `∂D² × S¹`. -/
theorem homeomorph_image_boundary : homeomorph '' boundary = SolidTorus.boundary :=
  image_eq_of_forall_mem_iff homeomorph toSolidTorus_mem_boundary_iff

/-- The homeomorphism of the exterior of the unknot onto `D² × S¹` carries the spanning disc
onto `D² × {1}`. -/
theorem homeomorph_image_spanningDisc : homeomorph '' spanningDisc = SolidTorus.spanningDisc :=
  image_eq_of_forall_mem_iff homeomorph toSolidTorus_mem_spanningDisc_iff

/-! ### The spanning disc is an essential surface of the exterior -/

/-- The spanning disc of the exterior of the unknot is compact. -/
theorem isCompact_spanningDisc : IsCompact spanningDisc := by
  have h := SolidTorus.isCompact_spanningDisc.image homeomorph.symm.continuous
  rwa [← homeomorph_image_spanningDisc, Transport.symm_image_image] at h

/-- The spanning disc of the exterior of the unknot is a proper `2`-dimensional submanifold. -/
theorem isProperSubmanifold_spanningDisc : TopManifold.IsProperSubmanifold 3 2 spanningDisc := by
  rw [← TopManifold.isProperSubmanifold_image_homeomorph homeomorph, homeomorph_image_spanningDisc]
  exact isProperSubmanifold_meridianDisc 1

/-- The spanning disc of the exterior of the unknot is two-sided. -/
theorem isBicollared_spanningDisc :
    Topology.IsBicollared (Subtype.val : spanningDisc → carrier) := by
  rw [← Transport.isBicollared_image_iff homeomorph, homeomorph_image_spanningDisc]
  exact SolidTorus.isBicollared_spanningDisc

/-- The spanning disc of the exterior of the unknot is two-sided, compatibly with the boundary
torus. -/
theorem isTwoSidedRel_spanningDisc : IsTwoSidedRel boundary spanningDisc := by
  rw [← Transport.isTwoSidedRel_image_iff homeomorph, homeomorph_image_boundary,
    homeomorph_image_spanningDisc]
  exact SolidTorus.isTwoSidedRel_spanningDisc

/-- The spanning disc of the exterior of the unknot is incompressible. -/
theorem isLoopContractible_spanningDisc : IsLoopContractible spanningDisc := by
  rw [← Transport.isLoopContractible_image_iff homeomorph, homeomorph_image_spanningDisc]
  exact SolidTorus.isLoopContractible_spanningDisc

/-- The spanning disc of the exterior of the unknot is boundary-incompressible. -/
theorem isBoundaryIncompressibleRel_spanningDisc :
    IsBoundaryIncompressibleRel boundary spanningDisc := by
  rw [← Transport.isBoundaryIncompressibleRel_image_iff homeomorph, homeomorph_image_boundary,
    homeomorph_image_spanningDisc]
  exact SolidTorus.isBoundaryIncompressibleRel_spanningDisc

/-- The boundary of the exterior of the unknot, as a `3`-dimensional manifold, is its boundary
torus `x₂² + x₃² = 1/2`. -/
theorem boundary_eq_boundary : TopManifold.boundary 3 carrier = boundary := by
  rw [← TopManifold.preimage_boundary homeomorph, TopManifold.boundary_solidTorus,
    ← homeomorph.preimage_image boundary, homeomorph_image_boundary]
  rfl

/-- The spanning disc of the exterior of the unknot is an essential disc: it is properly embedded
and its boundary, a longitude of the unknot, is not contractible in the boundary torus. -/
theorem isEssentialDisc_spanningDisc : IsEssentialDisc spanningDisc := by
  rw [← isEssentialDisc_image_iff homeomorph, homeomorph_image_spanningDisc]
  exact SolidTorus.isEssentialDisc_spanningDisc

/-- The spanning disc of the exterior of the unknot is not parallel into the boundary torus. -/
theorem not_isBoundaryParallelRel_spanningDisc : ¬ IsBoundaryParallelRel boundary spanningDisc := by
  rw [← Transport.isBoundaryParallelRel_image_iff homeomorph, homeomorph_image_boundary,
    homeomorph_image_spanningDisc]
  exact SolidTorus.not_isBoundaryParallelRel_spanningDisc

/-! ### The boundary of the spanning disc -/

/-- The longitude of the unknot on the boundary torus of its exterior: the curve
`u ↦ (u, 1)/√2`. -/
def longitude (u : Circle) : carrier := ofSolidTorus (Circle.toClosedBall u, 1)

theorem continuous_longitude : Continuous longitude :=
  continuous_ofSolidTorus.comp (Circle.toClosedBall.continuous.prodMk continuous_const)

theorem toSolidTorus_longitude (u : Circle) :
    toSolidTorus (longitude u) = (Circle.toClosedBall u, 1) :=
  toSolidTorus_ofSolidTorus _

theorem injective_longitude : Function.Injective longitude := by
  intro u v h
  have h1 := congrArg toSolidTorus h
  rw [toSolidTorus_longitude, toSolidTorus_longitude] at h1
  exact Circle.isEmbedding_toClosedBall.injective (congrArg Prod.fst h1)

/-- The boundary of the spanning disc of the exterior of the unknot is the longitude. -/
theorem range_longitude : Set.range longitude = spanningDisc ∩ boundary := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(toSolidTorus_mem_spanningDisc_iff _).1 ?_, (toSolidTorus_mem_boundary_iff _).1 ?_⟩
    · rw [toSolidTorus_longitude]
      rfl
    · rw [toSolidTorus_longitude]
      exact Circle.norm_coe u
  · rintro ⟨hd, hb⟩
    have hd' : (toSolidTorus x).2 = 1 := (toSolidTorus_mem_spanningDisc_iff x).2 hd
    have hb' : ‖((toSolidTorus x).1 : ℂ)‖ = 1 := (toSolidTorus_mem_boundary_iff x).2 hb
    refine ⟨Circle.ofNormOne _ hb', ?_⟩
    have h : (Circle.toClosedBall (Circle.ofNormOne _ hb'), (1 : Circle)) = toSolidTorus x :=
      Prod.ext rfl hd'.symm
    show ofSolidTorus (Circle.toClosedBall (Circle.ofNormOne _ hb'), 1) = x
    rw [h, ofSolidTorus_toSolidTorus]

/-- The longitude is the curve `u ↦ (u, 1)/√2` of the radial tube of the unknot. -/
theorem coe_longitude (u : Circle) : (longitude u).1 = tubeFun u 1 := by
  have hu := circle_sq u
  have hheight : height (Circle.toClosedBall u : ℂ) = (Real.sqrt 2)⁻¹ := by
    unfold height
    have h1 : ((Circle.toClosedBall u : closedBall (0 : ℂ) 1) : ℂ) = (u : ℂ) := rfl
    rw [h1, hu, ← Real.sqrt_inv]
    norm_num
  have hhyp : hyp 1 = Real.sqrt 2 := by
    unfold hyp nsq
    norm_num
  apply Subtype.ext
  ext i
  fin_cases i
  · show ((Circle.toClosedBall u : closedBall (0 : ℂ) 1) : ℂ).re / Real.sqrt 2 = (u : ℂ).re / hyp 1
    rw [hhyp]
    rfl
  · show ((Circle.toClosedBall u : closedBall (0 : ℂ) 1) : ℂ).im / Real.sqrt 2 = (u : ℂ).im / hyp 1
    rw [hhyp]
    rfl
  · show height (Circle.toClosedBall u : ℂ) * ((1 : Circle) : ℂ).re = (1 : ℂ).re / hyp 1
    rw [hheight, hhyp]
    simp
  · show height (Circle.toClosedBall u : ℂ) * ((1 : Circle) : ℂ).im = (1 : ℂ).im / hyp 1
    rw [hheight, hhyp]
    simp

end UnknotExterior

end Manifold3
