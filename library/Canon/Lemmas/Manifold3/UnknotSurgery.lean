/-
The twist of the complement of the great circle in the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.LocallyConstant

/-!
# The twist of the complement of the great circle in the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, and the great circle is the set of its points
`(z, 0)`.  For an integer `n` the twist `(z, w) ↦ (z (w/|w|)^(-n), w)` is a diffeomorphism of the
complement of the great circle onto itself.  On the standard tube
`(t, w) ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle it sends the point with coordinates
`(n θ + t, e^{u + iθ})` to the point with coordinates `(t, e^{u + iθ})`: a curve which winds once
around the great circle and `n` times along it goes to a meridian of the tube.

These are the data which exhibit the 3-sphere as the result of the surgery with coefficient
`1 / n` on the great circle: the complement is put back by the twist, and the new solid torus is
the old tube.  The file does not depend on any definition of surgery.

## Main results

* `Manifold3.UnknotSurgery.mem_complement_greatCircle`: the complement of the great circle is the
  set of points `(z, w)` with `w ≠ 0`.
* `Manifold3.UnknotSurgery.connectedSpace_complement`: this complement is connected.
* `Manifold3.UnknotSurgery.twistMap`: the twist, as a map of the complement into the sphere.
* `Manifold3.UnknotSurgery.isOpenEmbedding_twistMap`, `Manifold3.UnknotSurgery.contMDiff_twistMap`:
  it is a smooth open embedding.
* `Manifold3.UnknotSurgery.twistMap_preserves`: it preserves every orientation of the sphere.
* `Manifold3.UnknotSurgery.range_twistMap_union_range_tubeMap`: its image and the standard tube
  cover the sphere.
* `Manifold3.UnknotSurgery.twistMap_eq_tubeMap`: the formula for the twist in the coordinates of
  the tube.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3.UnknotSurgery

open Knot.SphereTube

/-- The point of `ℝ⁴ = ℂ²` with complex coordinates `(z, w)`. -/
def ofCoords (z w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[z.re, z.im, w.re, w.im]

/-- The first complex coordinate of the point `(z, w)`. -/
theorem zCoord_ofCoords (z w : ℂ) : zCoord (ofCoords z w) = z := by
  apply Complex.ext <;> simp [zCoord, ofCoords]

/-- The second complex coordinate of the point `(z, w)`. -/
theorem wCoord_ofCoords (z w : ℂ) : wCoord (ofCoords z w) = w := by
  apply Complex.ext <;> simp [wCoord, ofCoords]

/-- A point of `ℝ⁴` is given by its two complex coordinates. -/
theorem ofCoords_zCoord_wCoord (y : EuclideanSpace ℝ (Fin 4)) :
    ofCoords (zCoord y) (wCoord y) = y := by
  ext i
  fin_cases i <;> simp [zCoord, wCoord, ofCoords]

/-- The square of the norm of a point of `ℝ⁴ = ℂ²` is the sum of the squares of the moduli of its
complex coordinates. -/
theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = ‖zCoord y‖ ^ 2 + ‖wCoord y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [Fin.sum_univ_four, zCoord, wCoord]
  ring

/-- A map into `ℝ⁴ = ℂ²` is smooth on a set when its two complex coordinates are. -/
theorem contDiff_ofCoords {f g : EuclideanSpace ℝ (Fin 4) → ℂ} {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun y => ofCoords (f y) (g y)) s := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp_contDiffOn hf
  · exact Complex.imCLM.contDiff.comp_contDiffOn hf
  · exact Complex.reCLM.contDiff.comp_contDiffOn hg
  · exact Complex.imCLM.contDiff.comp_contDiffOn hg

/-- The first complex coordinate is a smooth function on `ℝ⁴`. -/
theorem contDiff_zCoord : ContDiff ℝ ∞ zCoord := by
  have : zCoord = fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [zCoord]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff).mul contDiff_const)

/-- The second complex coordinate is a smooth function on `ℝ⁴`. -/
theorem contDiff_wCoord : ContDiff ℝ ∞ wCoord := by
  have : wCoord = fun y => ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [wCoord]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff).mul contDiff_const)

/-- The unit complex number `w / |w|` (zero for `w = 0`). -/
def phase (w : ℂ) : ℂ := w / (‖w‖ : ℂ)

/-- The phase of a non-zero complex number has modulus one. -/
theorem norm_phase {w : ℂ} (hw : w ≠ 0) : ‖phase w‖ = 1 := by
  unfold phase
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]

/-- The phase of a non-zero complex number is not zero. -/
theorem phase_ne_zero {w : ℂ} (hw : w ≠ 0) : phase w ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_phase hw]
  exact one_ne_zero

/-- The phase is a smooth function away from the origin. -/
theorem contDiffAt_phase {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ phase w := by
  unfold phase
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  have h2 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (h1.inv h2)

/-- An integral power is a smooth function of a non-zero complex number. -/
theorem contDiffAt_zpow_complex {x : ℂ} (hx : x ≠ 0) (n : ℤ) :
    ContDiffAt ℝ ∞ (fun x : ℂ => x ^ n) x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [zpow_natCast]
    exact (contDiff_id.pow m).contDiffAt
  · simp only [zpow_neg, zpow_natCast]
    exact (contDiff_id.pow m).contDiffAt.inv (pow_ne_zero m hx)

/-- The twist of `ℝ⁴ = ℂ²`: `(z, w) ↦ (z (w/|w|)^(-n), w)`. -/
def twistFun (n : ℤ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ofCoords (zCoord y * phase (wCoord y) ^ (-n)) (wCoord y)

/-- The first complex coordinate of the image of a point under the twist. -/
theorem zCoord_twistFun (n : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    zCoord (twistFun n y) = zCoord y * phase (wCoord y) ^ (-n) := zCoord_ofCoords _ _

/-- The twist does not change the second complex coordinate. -/
theorem wCoord_twistFun (n : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (twistFun n y) = wCoord y := wCoord_ofCoords _ _

/-- The twist does not change the norm of a point whose second complex coordinate is not zero. -/
theorem norm_twistFun (n : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    ‖twistFun n y‖ = ‖y‖ := by
  have h : ‖twistFun n y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq y, zCoord_twistFun, wCoord_twistFun, norm_mul, norm_zpow,
      norm_phase hy, one_zpow, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The twists by `n` and by `-n` undo each other where the second complex coordinate is not
zero. -/
theorem twistFun_twistFun (n : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    twistFun (-n) (twistFun n y) = y := by
  unfold twistFun
  rw [zCoord_ofCoords, wCoord_ofCoords, mul_assoc, ← zpow_add₀ (phase_ne_zero hy)]
  simp [ofCoords_zCoord_wCoord]

/-- The twist is smooth on the set of points whose second complex coordinate is not zero. -/
theorem contDiffOn_twistFun (n : ℤ) :
    ContDiffOn ℝ ∞ (twistFun n) {y | wCoord y ≠ 0} := by
  unfold twistFun
  apply contDiff_ofCoords
  · apply contDiff_zCoord.contDiffOn.mul
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (fun y => phase (wCoord y)) y :=
      (contDiffAt_phase hy).comp y contDiff_wCoord.contDiffAt
    exact ((contDiffAt_zpow_complex (phase_ne_zero hy) (-n)).comp y h1).contDiffWithinAt
  · exact contDiff_wCoord.contDiffOn

/-- The 3-sphere: the unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A point of the 3-sphere has norm one. -/
theorem norm_coe_S3 (x : S3) : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  simp

/-- The squares of the moduli of the complex coordinates of a point of the 3-sphere add up to
one. -/
theorem norm_sq_coords (x : S3) :
    ‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 + ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
      1 := by
  rw [← norm_sq_eq, norm_coe_S3]
  norm_num

/-- A point of the 3-sphere lies off the great circle exactly when its second complex coordinate
does not vanish. -/
theorem mem_complement_greatCircle (x : S3) :
    x ∈ greatCircle.complement ↔ wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  rw [Knot.Link.mem_complement]
  constructor
  · intro h hw
    have hz : ‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      have h1 := norm_sq_coords x
      rw [hw, norm_zero] at h1
      have h2 : ‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by linarith
      have h3 := norm_nonneg (zCoord (x : EuclideanSpace ℝ (Fin 4)))
      nlinarith
    apply h 0 (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4))))
    apply Subtype.ext
    rw [coe_greatCircle]
    have h4 := Complex.norm_mul_exp_arg_mul_I (zCoord (x : EuclideanSpace ℝ (Fin 4)))
    rw [hz, Complex.ofReal_one, one_mul] at h4
    have h5 : Complex.exp (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4))) * Complex.I) =
        ⟨Real.cos (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4)))),
          Real.sin (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4))))⟩ := by
      apply Complex.ext
      · simp [Complex.exp_ofReal_mul_I_re]
      · simp [Complex.exp_ofReal_mul_I_im]
    rw [h5] at h4
    have h6 : Real.cos (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4)))) =
        (x : EuclideanSpace ℝ (Fin 4)) 0 := congrArg Complex.re h4
    have h7 : Real.sin (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4)))) =
        (x : EuclideanSpace ℝ (Fin 4)) 1 := congrArg Complex.im h4
    have h8 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := congrArg Complex.re hw
    have h9 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.im hw
    ext i
    fin_cases i
    · simpa using h6
    · simpa using h7
    · simpa using h8.symm
    · simpa using h9.symm
  · intro hw i t h
    apply hw
    have h1 := congrArg (fun y : S3 => wCoord (y : EuclideanSpace ℝ (Fin 4))) h
    simp only [coe_greatCircle] at h1
    rw [← h1]
    apply Complex.ext <;> simp [wCoord]

/-- The second complex coordinate of a point off the great circle is not zero. -/
theorem wCoord_ne_zero (x : greatCircle.complement) :
    wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  (mem_complement_greatCircle _).1 x.2

/-- The twist maps the complement of the great circle into the 3-sphere. -/
theorem twistFun_mem_sphere (n : ℤ) (x : greatCircle.complement) :
    twistFun n ((x : S3) : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_twistFun n (wCoord_ne_zero x), norm_coe_S3]

/-- The twist of the complement of the great circle, as a map into the 3-sphere:
`(z, w) ↦ (z (w/|w|)^(-n), w)`. -/
def twistMap (n : ℤ) : greatCircle.complement → S3 :=
  Set.codRestrict
    (fun x : greatCircle.complement => twistFun n ((x : S3) : EuclideanSpace ℝ (Fin 4)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (twistFun_mem_sphere n)

/-- The point of `ℝ⁴` underlying the image of a point under the twist. -/
theorem coe_twistMap (n : ℤ) (x : greatCircle.complement) :
    ((twistMap n x : S3) : EuclideanSpace ℝ (Fin 4)) =
      twistFun n ((x : S3) : EuclideanSpace ℝ (Fin 4)) := rfl

/-- The twist maps the complement of the great circle into itself. -/
theorem twistMap_mem_complement (n : ℤ) (x : greatCircle.complement) :
    twistMap n x ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle, coe_twistMap, wCoord_twistFun]
  exact wCoord_ne_zero x

/-- The twist as a self-map of the complement of the great circle. -/
def twistSelf (n : ℤ) (x : greatCircle.complement) : greatCircle.complement :=
  ⟨twistMap n x, twistMap_mem_complement n x⟩

/-- The point of the 3-sphere underlying the image of a point under the twist. -/
theorem coe_twistSelf (n : ℤ) (x : greatCircle.complement) :
    ((twistSelf n x : greatCircle.complement) : S3) = twistMap n x := rfl

/-- The twists by `n` and by `-n` of the complement of the great circle undo each other. -/
theorem twistSelf_twistSelf (n : ℤ) (x : greatCircle.complement) :
    twistSelf (-n) (twistSelf n x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change twistFun (-n) (twistFun n ((x : S3) : EuclideanSpace ℝ (Fin 4))) = _
  exact twistFun_twistFun n (wCoord_ne_zero x)

/-- The twist is a smooth map of the complement of the great circle into the 3-sphere. -/
theorem contMDiff_twistMap (n : ℤ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (twistMap n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (twistFun n) {y | wCoord y ≠ 0} := (contDiffOn_twistFun n).contMDiffOn
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : greatCircle.complement => ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : greatCircle.complement => twistFun n ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    h1.comp_contMDiff h2 fun x => wCoord_ne_zero x
  exact h3.codRestrict_sphere _

/-- The twist is a smooth self-map of the complement of the great circle. -/
theorem contMDiff_twistSelf (n : ℤ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (twistSelf n) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_twistMap n

/-- The twist is a diffeomorphism of the complement of the great circle; its inverse is the
opposite twist. -/
def twistDiffeo (n : ℤ) : greatCircle.complement ≃ₘ⟮𝓡 3, 𝓡 3⟯ greatCircle.complement where
  toFun := twistSelf n
  invFun := twistSelf (-n)
  left_inv := twistSelf_twistSelf n
  right_inv x := by
    have h := twistSelf_twistSelf (-n) x
    rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_twistSelf n
  contMDiff_invFun := contMDiff_twistSelf (-n)

/-- The linear map `z ↦ (z, 0)` of `ℂ` into `ℝ⁴ = ℂ²`. -/
def inlCoords : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ofCoords z 0
      map_add' := fun z z' => by
        ext i
        fin_cases i <;> simp [ofCoords]
      map_smul' := fun c z => by
        ext i
        fin_cases i <;> simp [ofCoords] }

/-- The value of the linear map `z ↦ (z, 0)`. -/
theorem inlCoords_apply (z : ℂ) : inlCoords z = ofCoords z 0 := rfl

/-- The twist moves a point `(z, w)` by the vector `(z ((w/|w|)^(-n) - 1), 0)`. -/
theorem twistFun_eq_add (n : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    twistFun n y = y + inlCoords (zCoord y * (phase (wCoord y) ^ (-n) - 1)) := by
  rw [inlCoords_apply]
  ext i
  fin_cases i <;> simp [twistFun, ofCoords, zCoord, wCoord, mul_sub]

/-- The base point `(0, 1)` of `ℝ⁴ = ℂ²`. -/
def basePt : EuclideanSpace ℝ (Fin 4) := ofCoords 0 1

/-- The first complex coordinate of the base point is zero. -/
theorem zCoord_basePt : zCoord basePt = 0 := zCoord_ofCoords 0 1

/-- The second complex coordinate of the base point is one. -/
theorem wCoord_basePt : wCoord basePt = 1 := wCoord_ofCoords 0 1

/-- The phase of one is one. -/
theorem phase_one : phase 1 = 1 := by simp [phase]

/-- The twist fixes the base point. -/
theorem twistFun_basePt (n : ℤ) : twistFun n basePt = basePt := by
  unfold twistFun
  rw [zCoord_basePt, wCoord_basePt, zero_mul]
  rfl

/-- The differential of the twist at the base point `(0, 1)` is the identity. -/
theorem hasFDerivAt_twistFun_basePt (n : ℤ) :
    HasFDerivAt (twistFun n) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) basePt := by
  have hw : wCoord basePt ≠ 0 := by rw [wCoord_basePt]; exact one_ne_zero
  have hz : HasFDerivAt zCoord (fderiv ℝ zCoord basePt) basePt :=
    (contDiff_zCoord.differentiable (by simp) basePt).hasFDerivAt
  have hg : DifferentiableAt ℝ (fun y => phase (wCoord y) ^ (-n) - 1) basePt := by
    have h1 : ContDiffAt ℝ ∞ (fun y => phase (wCoord y)) basePt :=
      (contDiffAt_phase hw).comp basePt contDiff_wCoord.contDiffAt
    have h0 : ContDiffAt ℝ ∞ (fun x : ℂ => x ^ (-n)) (phase (wCoord basePt)) :=
      contDiffAt_zpow_complex (phase_ne_zero hw) (-n)
    have h2 : ContDiffAt ℝ ∞ ((fun x : ℂ => x ^ (-n)) ∘ fun y => phase (wCoord y)) basePt :=
      h0.comp basePt h1
    exact (h2.differentiableAt (by simp)).sub_const 1
  have hg0 : phase (wCoord basePt) ^ (-n) - 1 = 0 := by
    rw [wCoord_basePt, phase_one, one_zpow, sub_self]
  have hmul : HasFDerivAt (fun y => zCoord y * (phase (wCoord y) ^ (-n) - 1))
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) basePt := by
    have h := hz.mul hg.hasFDerivAt
    rw [zCoord_basePt, hg0] at h
    have e : (0 : ℂ) • fderiv ℝ (fun y => phase (wCoord y) ^ (-n) - 1) basePt +
        (0 : ℂ) • fderiv ℝ zCoord basePt = 0 := by
      ext v
      simp
    rw [e] at h
    exact h
  have hin : HasFDerivAt (fun y => inlCoords (zCoord y * (phase (wCoord y) ^ (-n) - 1)))
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) basePt := by
    have h := inlCoords.hasFDerivAt.comp basePt hmul
    rw [ContinuousLinearMap.comp_zero] at h
    exact h
  have hid : HasFDerivAt (fun y => y + inlCoords (zCoord y * (phase (wCoord y) ^ (-n) - 1)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) basePt := by
    have h := (hasFDerivAt_id basePt).add hin
    rw [add_zero] at h
    exact h
  refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact twistFun_eq_add n y

/-- The base point lies on the 3-sphere. -/
theorem basePt_mem_sphere : basePt ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := norm_sq_eq basePt
  rw [zCoord_basePt, wCoord_basePt] at h
  have h0 := norm_nonneg basePt
  have h1 : ‖basePt‖ ^ 2 = 1 := by rw [h]; simp
  nlinarith

/-- The base point `(0, 1)` as a point of the 3-sphere. -/
def baseS3 : S3 := ⟨basePt, basePt_mem_sphere⟩

/-- The base point does not lie on the great circle. -/
theorem baseS3_mem_complement : baseS3 ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle]
  change wCoord basePt ≠ 0
  rw [wCoord_basePt]
  exact one_ne_zero

/-- The base point `(0, 1)` as a point of the complement of the great circle. -/
def baseCompl : greatCircle.complement := ⟨baseS3, baseS3_mem_complement⟩

/-- The twist of the complement of the great circle fixes the base point. -/
theorem twistMap_baseCompl (n : ℤ) : twistMap n baseCompl = baseS3 :=
  Subtype.ext (twistFun_basePt n)

/-- The differential of the inclusion of the 3-sphere into `ℝ⁴` is injective at every point. -/
theorem mfderiv_coe_S3_injective (y : S3) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) y) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  convert! injective_mvfderiv_subtypeVal_sphere y

/-- The differential of the twist at the base point is the identity. -/
theorem mfderiv_twistMap_baseCompl (n : ℤ) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (twistMap n) baseCompl v = v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ∀ y : S3, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) y := fun y =>
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have htw : MDifferentiableAt (𝓡 3) (𝓡 3) (twistMap n) baseCompl :=
    (contMDiff_twistMap n).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → S3)
      baseCompl := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (twistFun n) basePt :=
    (hasFDerivAt_twistFun_basePt n).differentiableAt.mdifferentiableAt
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘ twistMap n) baseCompl =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4))
        (twistMap n baseCompl)).comp (mfderiv (𝓡 3) (𝓡 3) (twistMap n) baseCompl) :=
    mfderiv_comp baseCompl (hcoe _) htw
  have h3 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘ (Subtype.val : greatCircle.complement → S3))
        baseCompl =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4))
        baseS3).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → S3)
          baseCompl) :=
    mfderiv_comp baseCompl (hcoe _) hval
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (twistFun n ∘ (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : greatCircle.complement → S3))) baseCompl =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (twistFun n)
        basePt).comp (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘
            (Subtype.val : greatCircle.complement → S3)) baseCompl) :=
    mfderiv_comp baseCompl hF ((hcoe _).comp _ hval)
  have h4 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (twistFun n)
      basePt = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_twistFun_basePt n).fderiv
  have h5 : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → S3) baseCompl =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Manifold.mfderiv_opens_subtype_val greatCircle.complement baseCompl
  have key : ∀ y : S3, y = baseS3 → ∀ u w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) y u =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4))
          baseS3 w → u = w := by
    rintro y rfl u w h
    exact mfderiv_coe_S3_injective _ h
  refine key (twistMap n baseCompl) (twistMap_baseCompl n) _ v ?_
  have e1 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4))
      (twistMap n baseCompl) (mfderiv (𝓡 3) (𝓡 3) (twistMap n) baseCompl v) =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘ twistMap n) baseCompl v :=
    (congrArg (fun L => L v) h1).symm
  have e2 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (twistFun n ∘ (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : greatCircle.complement → S3))) baseCompl v =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : greatCircle.complement → S3)) baseCompl v := by
    have h := congrArg (fun L => L v) h2
    rw [h4] at h
    exact h
  have e3 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘
      (Subtype.val : greatCircle.complement → S3)) baseCompl v =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4))
        baseS3 v := by
    have h := congrArg (fun L => L v) h3
    rw [h5] at h
    exact h
  exact e1.trans (e2.trans e3)

/-- The differential of the twist is bijective at every point. -/
theorem bijective_mfderiv_twistMap (n : ℤ) (x : greatCircle.complement) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (twistMap n) x) := by
  have h1 : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (twistSelf n) x) :=
    ((twistDiffeo n).mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) (twistSelf n) x :=
    (contMDiff_twistSelf n).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → S3)
      (twistSelf n x) := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h2 : mfderiv (𝓡 3) (𝓡 3) ((Subtype.val : greatCircle.complement → S3) ∘ twistSelf n) x =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → S3) (twistSelf n x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (twistSelf n) x) := mfderiv_comp x hval hs
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  have h3 : ∀ v, mfderiv (𝓡 3) (𝓡 3) (twistMap n) x v = mfderiv (𝓡 3) (𝓡 3) (twistSelf n) x v :=
    fun v => congrArg (fun L => L v) h2
  have h4 : (mfderiv (𝓡 3) (𝓡 3) (twistMap n) x :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) (twistSelf n) x := funext h3
  rw [h4]
  exact h1


/-- The twist is an open embedding of the complement of the great circle into the 3-sphere. -/
theorem isOpenEmbedding_twistMap (n : ℤ) : Topology.IsOpenEmbedding (twistMap n) :=
  greatCircle.complement.isOpen.isOpenEmbedding_subtypeVal.comp
    (twistDiffeo n).toHomeomorph.isOpenEmbedding

/-- The image of the twist is the complement of the great circle. -/
theorem range_twistMap (n : ℤ) :
    Set.range (twistMap n) = (greatCircle.complement : Set S3) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact twistMap_mem_complement n y
  · intro hx
    refine ⟨twistSelf (-n) ⟨x, hx⟩, ?_⟩
    have h := twistSelf_twistSelf (-n) ⟨x, hx⟩
    rw [neg_neg] at h
    exact congrArg Subtype.val h

/-- The image of the twist and the standard tube of the great circle cover the 3-sphere. -/
theorem range_twistMap_union_range_tubeMap (n : ℤ) :
    Set.range (twistMap n) ∪ Set.range (tubeMap 0) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hx : x ∈ greatCircle.complement
  · left
    rw [range_twistMap]
    exact hx
  · right
    rw [Knot.Link.mem_complement] at hx
    push Not at hx
    obtain ⟨i, t, ht⟩ := hx
    exact ⟨(t, 0), ht⟩

/-- The phase of `exp (u + θ i)` is `exp (θ i)`. -/
theorem phase_exp (u θ : ℝ) :
    phase (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold phase
  rw [Complex.norm_exp]
  have h : ((u : ℂ) + (θ : ℂ) * Complex.I).re = u := by simp
  rw [h, Complex.ofReal_exp, Complex.exp_add, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Multiplying by a positive real number does not change the phase. -/
theorem phase_real_mul {c : ℝ} (hc : 0 < c) (w : ℂ) : phase ((c : ℂ) * w) = phase w := by
  unfold phase
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.ofReal_mul,
    mul_div_mul_left _ _ hc']

/-- The tube without twists has the disc coordinate itself as its second coordinate, before
normalisation. -/
theorem twist_zero (p : ℝ × ℂ) : Knot.SphereTube.twist 0 p = p.2 := by
  simp [Knot.SphereTube.twist]

/-- The twist carries the point of the standard tube with coordinates
`(n θ + t, exp (u + θ i))` to the point with coordinates `(t, exp (u + θ i))`. -/
theorem twistFun_tubeFun (n : ℤ) (t u θ : ℝ) :
    twistFun n (tubeFun 0 ((n : ℝ) * θ + t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      tubeFun 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hρ : rho ((n : ℝ) * θ + t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      rho (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := rfl
  have hpos := inv_pos.2 (rho_pos (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
  rw [← ofCoords_zCoord_wCoord (tubeFun 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))]
  unfold twistFun
  rw [zCoord_tubeFun, wCoord_tubeFun, zCoord_tubeFun, wCoord_tubeFun, twist_zero, twist_zero, hρ,
    phase_real_mul hpos, phase_exp, ← Complex.exp_int_mul, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The gluing rule of the surgery: the twist carries the point of the standard tube with
coordinates `(n θ + t, exp (u + θ i))` to the point with coordinates `(t, exp (u + θ i))`. -/
theorem twistMap_eq_tubeMap (n : ℤ) (y : greatCircle.complement) (t u θ : ℝ)
    (hy : (y : S3) =
      tubeMap 0 ((n : ℝ) * θ + t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    twistMap n y = tubeMap 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  apply Subtype.ext
  rw [coe_twistMap, hy, coe_tubeMap, coe_tubeMap]
  exact twistFun_tubeFun n t u θ

/-- The map of `ℝ⁴ = ℂ²` which exchanges the two complex coordinates. -/
def swapFun (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ofCoords (wCoord y) (zCoord y)

/-- The exchange of the two complex coordinates is continuous. -/
theorem continuous_swapFun : Continuous swapFun := by
  have h : ContDiffOn ℝ ∞ (fun y => ofCoords (wCoord y) (zCoord y)) Set.univ :=
    contDiff_ofCoords contDiff_wCoord.contDiffOn contDiff_zCoord.contDiffOn
  exact (contDiffOn_univ.1 h).continuous

/-- The exchange of the two complex coordinates preserves the norm. -/
theorem norm_swapFun (y : EuclideanSpace ℝ (Fin 4)) : ‖swapFun y‖ = ‖y‖ := by
  have h : ‖swapFun y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq y, swapFun, zCoord_ofCoords, wCoord_ofCoords, add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The exchange of coordinates maps the points of the standard tube into the 3-sphere. -/
theorem swapFun_tubeFun_mem_sphere (p : ℝ × ℂ) :
    swapFun (tubeFun 0 p) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_swapFun, norm_tubeFun]

/-- The exchange of coordinates maps the points of the standard tube off the great circle. -/
theorem swapFun_tubeFun_mem_complement (p : ℝ × ℂ) :
    (⟨swapFun (tubeFun 0 p), swapFun_tubeFun_mem_sphere p⟩ : S3) ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle]
  change wCoord (swapFun (tubeFun 0 p)) ≠ 0
  rw [swapFun, wCoord_ofCoords, ← norm_ne_zero_iff, norm_zCoord_tubeFun]
  exact (inv_pos.2 (rho_pos p)).ne'

/-- A parametrization of the complement of the great circle by `ℝ × ℂ`:
`(t, z) ↦ (z, e^{it}) / √(1 + |z|²)`. -/
def complMap (p : ℝ × ℂ) : greatCircle.complement :=
  ⟨⟨swapFun (tubeFun 0 p), swapFun_tubeFun_mem_sphere p⟩, swapFun_tubeFun_mem_complement p⟩

/-- The parametrization of the complement of the great circle is continuous. -/
theorem continuous_complMap : Continuous complMap :=
  ((continuous_swapFun.comp (contDiff_tubeFun 0).continuous).subtype_mk _).subtype_mk _

/-- Every point off the great circle is of the form `(z, e^{it}) / √(1 + |z|²)`. -/
theorem surjective_complMap : Function.Surjective complMap := by
  intro x
  have hw := wCoord_ne_zero x
  have hw' : 0 < ‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 hw
  have hsum := norm_sq_coords (x : S3)
  refine ⟨(Complex.arg (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))),
    zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) /
      (‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℂ)), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change swapFun (tubeFun 0 _) = ((x : S3) : EuclideanSpace ℝ (Fin 4))
  set z := zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) with hz
  set w := wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) with hwdef
  have hρ : (rho (Complex.arg w, z / (‖w‖ : ℂ)))⁻¹ = ‖w‖ := by
    have h1 : rho (Complex.arg w, z / (‖w‖ : ℂ)) ^ 2 = (‖w‖⁻¹) ^ 2 := by
      rw [rho_sq]
      simp only [norm_div, Complex.norm_real, norm_norm]
      field_simp
      linarith
    have h2 : rho (Complex.arg w, z / (‖w‖ : ℂ)) = ‖w‖⁻¹ :=
      (sq_eq_sq₀ (rho_pos _).le (inv_pos.2 hw').le).1 h1
    rw [h2, inv_inv]
  rw [← ofCoords_zCoord_wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)), swapFun, wCoord_tubeFun,
    zCoord_tubeFun, twist_zero, hρ, ← hz, ← hwdef]
  have hwc : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
  rw [mul_div_cancel₀ _ hwc, Complex.norm_mul_exp_arg_mul_I]

/-- The complement of the great circle in the 3-sphere is connected. -/
theorem connectedSpace_complement : ConnectedSpace greatCircle.complement :=
  surjective_complMap.connectedSpace continuous_complMap

/-- The twist preserves every orientation of the 3-sphere: its differential is the identity at
the fixed point `(0, 1)`, and the complement of the great circle is connected. -/
theorem twistMap_preserves (n : ℤ) (o : Manifold.Orientation (𝓡 3) S3) :
    (o.restrictOpens greatCircle.complement).Preserves o (twistMap n) := by
  have hconn : ConnectedSpace greatCircle.complement := connectedSpace_complement
  intro x
  have key : ∀ y : S3, y = baseS3 → ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, L v = v) →
      Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 3)) (E' := EuclideanSpace ℝ (Fin 3))
        (o.toFun baseS3) (o.toFun y) L := by
    rintro y rfl L hL
    have hLid : L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ContinuousLinearMap.ext hL
    rw [hLid]
    exact Manifold.CarriesOrientation.id _
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
    (o := o.restrictOpens greatCircle.complement) (o' := o) isOpen_univ isPreconnected_univ
    ((contMDiff_twistMap n).of_le (by simp)).contMDiffOn
    (fun y _ => bijective_mfderiv_twistMap n y) (Set.mem_univ baseCompl)
    (key _ (twistMap_baseCompl n) _ (mfderiv_twistMap_baseCompl n)) (Set.mem_univ x)

end Manifold3.UnknotSurgery
