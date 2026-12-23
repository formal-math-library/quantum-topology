import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.CuspDeformationTube
import Canon.Lemmas.Hyperbolic.CuspTube

/-!
# Cylindrical coordinates about a geodesic as a covering

The point at distance `r` from the vertical geodesic over `0`, at height `re w` along it and at
angle `im w` about it, has the coordinates `(exp ζ, t)` for a logarithm `ζ` and a height `t` that
depend homeomorphically on `(r, w)`. So the cylindrical coordinates are a covering of the complement
of the geodesic, and of the deleted tubes about it.

## Main definitions

* `tubePoint`: the point with given cylindrical coordinates.
* `tubeHomeomorph`: from cylindrical coordinates to logarithm and height.

## Main results

* `isCoveringMapOn_tubePoint`: the cylindrical coordinates up to a given distance cover the deleted
  tube.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Links5.ConeDeformation

/-- The point at distance `r` from the vertical geodesic over `0`, at height `re w` along it and at
angle `im w` about it. -/
def tubePoint (r : ℝ) (w : ℂ) : UpperHalfSpace :=
  UpperHalfSpace.mk (Complex.exp w * (Real.tanh r : ℂ)) (Real.exp w.re / Real.cosh r)
    (div_pos (Real.exp_pos _) (Real.cosh_pos _))

/-- The same point in the second model of hyperbolic space. -/
theorem toOther_tubePoint (r : ℝ) (w : ℂ) :
    UpperHalfSpace.toOther (tubePoint r w) = Canon.UpperHalfSpace3.axisCoordinates r w :=
  rfl

/-- Translation along the geodesic and rotation about it in cylindrical coordinates. -/
theorem axial_tubePoint (u : ℂ) (r : ℝ) (w : ℂ) :
    UpperHalfSpace.axial u (tubePoint r w) = tubePoint r (w + u) := by
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [UpperHalfSpace.axial, tubePoint, UpperHalfSpace.mk_z, Complex.exp_add]
    ring
  · simp only [UpperHalfSpace.axial, tubePoint, UpperHalfSpace.mk_t, Complex.add_re, Real.exp_add]
    ring

/-- The logarithm of the complex coordinate, and the height, of a point given by cylindrical
coordinates. -/
def tubeLog (x : ℝ × ℂ) : ℂ × ℝ :=
  (x.2 + (Real.log (Real.tanh x.1) : ℝ), Real.exp x.2.re / Real.cosh x.1)

/-- The hyperbolic tangent is continuous. -/
theorem continuous_tanh : Continuous Real.tanh := by
  simp only [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- The hyperbolic tangent of a positive number is positive. -/
theorem tanh_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hr) (Real.cosh_pos r)

/-- The logarithm is one of the complex coordinate. -/
theorem exp_tubeLog {r : ℝ} (hr : 0 < r) (w : ℂ) :
    Complex.exp (tubeLog (r, w)).1 = (tubePoint r w).z := by
  rw [tubeLog, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (tanh_pos hr)]
  rfl

/-- The ratio of the radius to the height. -/
theorem exp_re_tubeLog {r : ℝ} (hr : 0 < r) (w : ℂ) :
    Real.exp (tubeLog (r, w)).1.re = Real.sinh r * (tubeLog (r, w)).2 := by
  simp only [tubeLog, Complex.add_re, Complex.ofReal_re, Real.exp_add]
  rw [Real.exp_log (tanh_pos hr), Real.tanh_eq_sinh_div_cosh]
  ring

/-- The ratio of the radius to the height of the point. -/
theorem norm_tubePoint_z {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖(tubePoint r w).z‖ = Real.sinh r * (tubePoint r w).t := by
  rw [← exp_tubeLog hr, Complex.norm_exp, exp_re_tubeLog hr]
  rfl

/-- The homeomorphism from cylindrical coordinates to logarithm and height. -/
def tubeHomeomorph : {x : ℝ × ℂ // 0 < x.1} ≃ₜ {q : ℂ × ℝ // 0 < q.2} where
  toFun x := ⟨tubeLog x.1, div_pos (Real.exp_pos _) (Real.cosh_pos _)⟩
  invFun q := ⟨(Real.arsinh (Real.exp q.1.1.re / q.1.2),
      q.1.1 - (Real.log (Real.tanh (Real.arsinh (Real.exp q.1.1.re / q.1.2))) : ℝ)),
    Real.arsinh_pos_iff.2 (div_pos (Real.exp_pos _) q.2)⟩
  left_inv := fun ⟨⟨r, w⟩, (hr : 0 < r)⟩ => by
    have h : Real.arsinh (Real.exp (tubeLog (r, w)).1.re / (tubeLog (r, w)).2) = r := by
      rw [exp_re_tubeLog hr, mul_div_cancel_right₀, Real.arsinh_sinh]
      exact (div_pos (Real.exp_pos _) (Real.cosh_pos _)).ne'
    refine Subtype.ext (Prod.ext h ?_)
    show (tubeLog (r, w)).1 - (Real.log (Real.tanh (Real.arsinh _)) : ℝ) = w
    rw [h]
    exact add_sub_cancel_right _ _
  right_inv := fun ⟨⟨ζ, t⟩, (ht : 0 < t)⟩ => by
    have hr : 0 < Real.arsinh (Real.exp ζ.re / t) :=
      Real.arsinh_pos_iff.2 (div_pos (Real.exp_pos _) ht)
    have h1 : (tubeLog (Real.arsinh (Real.exp ζ.re / t),
        ζ - (Real.log (Real.tanh (Real.arsinh (Real.exp ζ.re / t))) : ℝ))).1 = ζ :=
      sub_add_cancel _ _
    refine Subtype.ext (Prod.ext h1 ?_)
    have h2 := exp_re_tubeLog hr (ζ - (Real.log (Real.tanh (Real.arsinh (Real.exp ζ.re / t))) : ℝ))
    rw [h1, Real.sinh_arsinh] at h2
    have := Real.exp_pos ζ.re
    field_simp at h2
    exact h2.symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine (continuous_snd.comp continuous_subtype_val).add (Complex.continuous_ofReal.comp ?_)
      refine Real.continuousOn_log.comp_continuous ?_ fun x => (tanh_pos x.2).ne'
      exact continuous_tanh.comp (continuous_fst.comp continuous_subtype_val)
    · exact (Real.continuous_exp.comp (Complex.continuous_re.comp
        (continuous_snd.comp continuous_subtype_val))).div (Real.continuous_cosh.comp
        (continuous_fst.comp continuous_subtype_val)) fun x => (Real.cosh_pos _).ne'
  continuous_invFun := by
    have h : Continuous fun q : {q : ℂ × ℝ // 0 < q.2} =>
        Real.arsinh (Real.exp q.1.1.re / q.1.2) :=
      Real.continuous_arsinh.comp ((Real.continuous_exp.comp (Complex.continuous_re.comp
        (continuous_fst.comp continuous_subtype_val))).div
          (continuous_snd.comp continuous_subtype_val) fun q => q.2.ne')
    refine Continuous.subtype_mk (h.prodMk ((continuous_fst.comp continuous_subtype_val).sub
      (Complex.continuous_ofReal.comp ?_))) _
    exact Real.continuousOn_log.comp_continuous (continuous_tanh.comp h) fun q =>
      (tanh_pos (Real.arsinh_pos_iff.2 (div_pos (Real.exp_pos _) q.2))).ne'

/-- The pairs of a distance from `0` to `R` and a complex number, the cylindrical coordinates of a
tube. -/
abbrev tubeDomain (R : ℝ) : Set (ℝ × ℂ) := Ioo 0 R ×ˢ univ

/-- The deleted tube of radius `R` about the vertical geodesic over `0`. -/
def deletedTube (R : ℝ) : Set UpperHalfSpace := {p | p.z ≠ 0 ∧ ‖p.z‖ < Real.sinh R * p.t}

/-- The deleted tube in another frame. -/
theorem image_smul_deletedTube (g : SL(2, ℂ)) (R : ℝ) :
    (fun p => g • p) '' deletedTube R =
      Metric.thickening R ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) \
        ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) := by
  ext p
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨_, smul_inv_smul g p⟩
  rw [mem_sdiff, mem_thickening_smul_setOf_z_eq_zero_iff, inv_smul_smul,
    (MulAction.injective g).mem_set_image, (MulAction.injective g).mem_set_image, and_comm]
  rfl

/-- Logarithm and height embed the cylindrical coordinates of a tube. -/
theorem isEmbedding_tubeLog (R : ℝ) : IsEmbedding fun x : tubeDomain R => tubeLog x.1 := by
  let i : tubeDomain R → {x : ℝ × ℂ // 0 < x.1} := fun x => ⟨x.1, x.2.1.1⟩
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val
  exact IsEmbedding.subtypeVal.comp (tubeHomeomorph.isEmbedding.comp hi)

/-- The logarithms and heights of the points of a deleted tube. -/
theorem range_tubeLog (R : ℝ) : range (fun x : tubeDomain R => tubeLog x.1) =
    {q : ℂ × ℝ | Real.exp q.1.re < Real.sinh R * q.2 ∧ 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨⟨⟨r, w⟩, hr, -⟩, rfl⟩
    have ht : 0 < (tubeLog (r, w)).2 := div_pos (Real.exp_pos _) (Real.cosh_pos _)
    exact ⟨(exp_re_tubeLog hr.1 w).trans_lt
      (mul_lt_mul_of_pos_right (Real.sinh_lt_sinh.2 hr.2) ht), ht⟩
  · rintro ⟨hq, ht⟩
    obtain ⟨⟨⟨r, w⟩, hr⟩, hx⟩ := tubeHomeomorph.surjective ⟨q, ht⟩
    obtain rfl : tubeLog (r, w) = q := congrArg Subtype.val hx
    refine ⟨⟨(r, w), ⟨hr, ?_⟩, trivial⟩, rfl⟩
    rw [exp_re_tubeLog hr] at hq
    exact Real.sinh_lt_sinh.1 (lt_of_mul_lt_mul_right hq ht.le)

/-- Cylindrical coordinates up to the distance `R` give points of the deleted tube. -/
theorem tubePoint_mem_deletedTube {R : ℝ} {x : ℝ × ℂ} (hx : x ∈ tubeDomain R) :
    tubePoint x.1 x.2 ∈ deletedTube R := by
  refine ⟨?_, ?_⟩
  · rw [← exp_tubeLog hx.1.1]
    exact Complex.exp_ne_zero _
  · rw [norm_tubePoint_z hx.1.1]
    exact mul_lt_mul_of_pos_right (Real.sinh_lt_sinh.2 hx.1.2) (tubePoint _ _).t_pos

/-- Every point of the deleted tube has cylindrical coordinates up to the distance `R`. -/
theorem image_tubePoint (R : ℝ) :
    (fun x : ℝ × ℂ => tubePoint x.1 x.2) '' tubeDomain R = deletedTube R := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => tubePoint_mem_deletedTube hx)
    fun p hp => ?_
  have hq : ((Complex.log p.z, p.t) : ℂ × ℝ) ∈ range fun x : tubeDomain R => tubeLog x.1 := by
    rw [range_tubeLog]
    refine ⟨?_, p.t_pos⟩
    show Real.exp (Complex.log p.z).re < _
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 hp.1)]
    exact hp.2
  obtain ⟨x, hx⟩ := hq
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
  refine ⟨x.1, x.2, UpperHalfSpace.ext ?_ h2⟩
  show (tubePoint x.1.1 x.1.2).z = p.z
  rw [← exp_tubeLog x.2.1.1, Prod.mk.eta, h1, Complex.exp_log hp.1]

/-- Cylindrical coordinates up to the distance `R` cover the deleted tube. -/
theorem isCoveringMapOn_tubePoint (R : ℝ) :
    IsCoveringMapOn ((tubeDomain R).domRestrict fun x => tubePoint x.1 x.2) (deletedTube R) := by
  have hz : Continuous fun q : UpperHalfSpace => q.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun q : UpperHalfSpace => q.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hopen : IsOpen (deletedTube R) :=
    (isOpen_ne_fun hz continuous_const).inter (isOpen_lt hz.norm (continuous_const.mul ht))
  have hmaps : ∀ x : tubeDomain R, tubePoint x.1.1 x.1.2 ∈ deletedTube R :=
    fun x => tubePoint_mem_deletedTube x.2
  refine IsCoveringMapOn.of_isCoveringMap_subtype hopen hmaps ?_
  let E : ℂ × ℝ → ℂ × ℝ := fun q => (Complex.exp q.1, q.2)
  have e : IsEmbedding UpperHalfSpace.coords := UpperHalfSpace.isOpenEmbedding_coords.isEmbedding
  have hsub : UpperHalfSpace.coords '' deletedTube R ⊆ {q : ℂ × ℝ | q.1 ≠ 0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  have hpre : E ⁻¹' (UpperHalfSpace.coords '' deletedTube R) =
      range fun x : tubeDomain R => tubeLog x.1 := by
    rw [range_tubeLog]
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      have h1 : p.z = Complex.exp q.1 := congrArg Prod.fst hpq
      have h2 : p.t = (E q).2 := congrArg Prod.snd hpq
      have h3 := hp.2
      rw [h1, h2, Complex.norm_exp] at h3
      exact ⟨h3, h2 ▸ p.t_pos⟩
    · rintro ⟨h1, h2⟩
      refine ⟨UpperHalfSpace.mk (Complex.exp q.1) q.2 h2, ⟨Complex.exp_ne_zero _, ?_⟩, rfl⟩
      show ‖Complex.exp q.1‖ < _
      rwa [Complex.norm_exp]
  have hcov : IsCoveringMap ((UpperHalfSpace.coords '' deletedTube R).restrictPreimage E) :=
    (isCoveringMapOn_prodMap_cexp.mono hsub).isCoveringMap_restrictPreimage
  refine (IsCoveringMap.homeomorph_comp_iff (e.homeomorphImage _)).1 ?_
  convert hcov.comp_homeomorph ((isEmbedding_tubeLog R).toHomeomorph.trans
    (Homeomorph.setCongr hpre.symm)) using 1
  funext x
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact (exp_tubeLog x.2.1.1 x.1.2).symm

end Links5.ConeDeformation

end
