/-
The shears of the complement of the great circle of the 3-sphere: every compact subset is moved
off the second great circle, so charts onto the complement of both circles induce surjections of
skein modules.
-/
import Canon.Lemmas.Skein.UnknotComplement.GeneralPosition
import Canon.Lemmas.Manifold3.UnknotSurgery

/-!
# The shears of the complement of the great circle

The complement `V` of the great circle `w = 0` of the unit sphere of `ℂ² = ℝ⁴` is an open solid
torus, whose core is the great circle `z = 0`.  For a real number `a` the shear
`(z, w) ↦ (z + a w, w)` of `ℂ²`, followed by the radial projection to the sphere, is a
diffeomorphism of `V`, with inverse the shear of parameter `-a`.  On a compact subset of `V` the
ratio `‖z‖ / ‖w‖` is bounded, so a shear of large parameter moves the compact set off the core.
Hence every framed link of `V` is isotopic to one that misses the core, and a chart of `V` whose
range is the complement of the core induces a surjection of Kauffman bracket skein modules.

## Main definitions

* `Skein.UnknotComplement.shearSelf`: the shear, as a map of the complement of the great circle.

## Main results

* `Skein.UnknotComplement.shearSelf_neg_shearSelf`, `Skein.UnknotComplement.shearSelf_zero`,
  `Skein.UnknotComplement.contMDiff_shearSelf_mul`: the shears form a smooth family of
  diffeomorphisms through the identity.
* `Skein.UnknotComplement.exists_forall_zCoord_shearSelf_ne_zero`: a compact set is moved off the
  core by a shear.
* `Skein.UnknotComplement.surjective_map_of_subset_range`: the surjection of skein modules.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube Manifold3.UnknotSurgery

/-! ### The shear of `ℝ⁴ = ℂ²` -/

/-- The shear `(z, w) ↦ (z + a w, w)` of `ℝ⁴ = ℂ²`, for a real number `a`. -/
def shearFun (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 0 + a * y 2, y 1 + a * y 3, y 2, y 3]

/-- The first complex coordinate of the sheared point. -/
theorem zCoord_shearFun (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    zCoord (shearFun a y) = zCoord y + (a : ℂ) * wCoord y := by
  apply Complex.ext <;> simp [zCoord, wCoord, shearFun]

/-- The shear does not change the second complex coordinate. -/
theorem wCoord_shearFun (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (shearFun a y) = wCoord y := by
  apply Complex.ext <;> simp [wCoord, shearFun]

/-- The shear of parameter `0` is the identity. -/
theorem shearFun_zero (y : EuclideanSpace ℝ (Fin 4)) : shearFun 0 y = y := by
  ext i
  fin_cases i <;> simp [shearFun]

/-- The shear of parameter `-a` undoes the shear of parameter `a`. -/
theorem shearFun_neg_shearFun (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    shearFun (-a) (shearFun a y) = y := by
  ext i
  fin_cases i <;> simp [shearFun]

/-- The shear commutes with scaling. -/
theorem shearFun_smul (a r : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    shearFun a (r • y) = r • shearFun a y := by
  ext i
  fin_cases i <;> simp [shearFun] <;> ring

/-- The second complex coordinate of a scaled point. -/
theorem wCoord_smul (r : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (r • y) = (r : ℂ) * wCoord y := by
  apply Complex.ext <;> simp [wCoord]

/-- The first complex coordinate of a scaled point. -/
theorem zCoord_smul (r : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    zCoord (r • y) = (r : ℂ) * zCoord y := by
  apply Complex.ext <;> simp [zCoord]

/-- The shear of a point off the plane `w = 0` is not the origin. -/
theorem shearFun_ne_zero (a : ℝ) {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    shearFun a y ≠ 0 := by
  intro h
  apply hy
  rw [← wCoord_shearFun a y, h]
  apply Complex.ext <;> simp [wCoord]

/-- The shears depend smoothly on the parameter along a line. -/
theorem contDiff_shearFun_mul (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => shearFun (p.1 * c) p.2 := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp [shearFun] <;> fun_prop

/-! ### The shear followed by the radial projection -/

/-- The shear `(z, w) ↦ (z + a w, w)` followed by the radial projection to the unit sphere. -/
def shearUnit (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ‖shearFun a y‖⁻¹ • shearFun a y

/-- The projected shear of a point off the plane `w = 0` is a unit vector. -/
theorem norm_shearUnit (a : ℝ) {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    ‖shearUnit a y‖ = 1 := by
  rw [shearUnit, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (shearFun_ne_zero a hy))]

/-- The second complex coordinate of the projected shear is a positive multiple of the one of
the point. -/
theorem wCoord_shearUnit (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (shearUnit a y) = ((‖shearFun a y‖⁻¹ : ℝ) : ℂ) * wCoord y := by
  rw [shearUnit, wCoord_smul, wCoord_shearFun]

/-- The first complex coordinate of the projected shear. -/
theorem zCoord_shearUnit (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    zCoord (shearUnit a y) =
      ((‖shearFun a y‖⁻¹ : ℝ) : ℂ) * (zCoord y + (a : ℂ) * wCoord y) := by
  rw [shearUnit, zCoord_smul, zCoord_shearFun]

/-- The projected shear of a point off the plane `w = 0` is off that plane. -/
theorem wCoord_shearUnit_ne_zero (a : ℝ) {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    wCoord (shearUnit a y) ≠ 0 := by
  rw [wCoord_shearUnit]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2
    (inv_ne_zero (norm_ne_zero_iff.2 (shearFun_ne_zero a hy)))) hy

/-- The projected shear of parameter `0` fixes the unit vectors. -/
theorem shearUnit_zero {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) : shearUnit 0 y = y := by
  rw [shearUnit, shearFun_zero, hy, inv_one, one_smul]

/-- On unit vectors off the plane `w = 0`, the projected shear of parameter `-a` undoes the one
of parameter `a`. -/
theorem shearUnit_neg_shearUnit (a : ℝ) {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (hw : wCoord y ≠ 0) : shearUnit (-a) (shearUnit a y) = y := by
  have h0 : 0 < ‖shearFun a y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (shearFun_ne_zero a hw))
  rw [shearUnit, shearUnit, shearFun_smul, shearFun_neg_shearFun, norm_smul, hy, mul_one,
    Real.norm_of_nonneg h0.le, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-- The projected shears depend smoothly on the point off the plane `w = 0` and on the parameter
along a line. -/
theorem contDiffOn_shearUnit_mul (c : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => shearUnit (p.1 * c) p.2)
      {p | wCoord p.2 ≠ 0} := by
  intro p hp
  have h0 : shearFun (p.1 * c) p.2 ≠ 0 := shearFun_ne_zero _ hp
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => shearFun (p.1 * c) p.2) p :=
    (contDiff_shearFun_mul c).contDiffAt
  have h2 : ContDiffAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ‖shearFun (p.1 * c) p.2‖) p :=
    (contDiffAt_norm ℝ h0).comp p h1
  exact ((h2.inv (norm_ne_zero_iff.2 h0)).smul h1).contDiffWithinAt

/-! ### The shear of the complement of the great circle -/

/-- The shear of parameter `a` of the complement of the great circle `w = 0` of the 3-sphere:
the point `(z, w)` goes to the unit vector in the direction of `(z + a w, w)`. -/
def shearSelf (a : ℝ) (x : greatCircle.complement) : greatCircle.complement :=
  ⟨⟨shearUnit a ((x : S3) : EuclideanSpace ℝ (Fin 4)),
      mem_sphere_zero_iff_norm.2 (norm_shearUnit a (wCoord_ne_zero x))⟩,
    (mem_complement_greatCircle _).2 (wCoord_shearUnit_ne_zero a (wCoord_ne_zero x))⟩

/-- The sheared point, as a vector of `ℝ⁴`. -/
theorem coe_shearSelf (a : ℝ) (x : greatCircle.complement) :
    (((shearSelf a x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) =
      shearUnit a ((x : S3) : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- The shear of parameter `-a` undoes the shear of parameter `a`. -/
theorem shearSelf_neg_shearSelf (a : ℝ) (x : greatCircle.complement) :
    shearSelf (-a) (shearSelf a x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_shearSelf, coe_shearSelf]
  exact shearUnit_neg_shearUnit a (norm_coe_S3 x) (wCoord_ne_zero x)

/-- The shear of parameter `0` is the identity. -/
theorem shearSelf_zero (x : greatCircle.complement) : shearSelf 0 x = x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_shearSelf]
  exact shearUnit_zero (norm_coe_S3 x)

/-- The shears of the complement of the great circle depend smoothly on the parameter along a
line. -/
theorem contMDiff_shearSelf_mul (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × greatCircle.complement => shearSelf (p.1 * c) p.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => shearUnit (p.1 * c) p.2) {p | wCoord p.2 ≠ 0} :=
    (contDiffOn_shearUnit_mul c).contMDiffOn
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun p : ℝ × greatCircle.complement =>
        (p.1, (((p.2 : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (m := ∞)).comp (contMDiff_subtype_val.comp contMDiff_snd))
  have hmem : ∀ p : ℝ × greatCircle.complement,
      (p.1, (((p.2 : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4))) ∈
        {p : ℝ × EuclideanSpace ℝ (Fin 4) | wCoord p.2 ≠ 0} := fun p => wCoord_ne_zero p.2
  have h3 := h1.comp_contMDiff h2 hmem
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (Set.codRestrict (fun p : ℝ × greatCircle.complement =>
        shearUnit (p.1 * c) (((p.2 : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        fun p => (shearSelf (p.1 * c) p.2).1.2) :=
    h3.codRestrict_sphere _
  exact (ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓡 3)
    greatCircle.complement fun p : ℝ × greatCircle.complement => shearSelf (p.1 * c) p.2).1 h4

/-- Each shear of the complement of the great circle is smooth. -/
theorem contMDiff_shearSelf (a : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (shearSelf a) := by
  have h := (contMDiff_shearSelf_mul a).comp
    (contMDiff_const.prodMk contMDiff_id :
      ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun x : greatCircle.complement => ((1 : ℝ), x))
  simpa [Function.comp_def] using h

/-! ### Moving compact sets off the core -/

/-- A compact subset of the complement of the great circle `w = 0` is moved off the great circle
`z = 0` by a shear. -/
theorem exists_forall_zCoord_shearSelf_ne_zero {K : Set greatCircle.complement}
    (hK : IsCompact K) :
    ∃ c : ℝ, ∀ x ∈ K,
      zCoord (((shearSelf c x : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  have hval : Continuous fun x : greatCircle.complement =>
      ((x : S3) : EuclideanSpace ℝ (Fin 4)) := continuous_subtype_val.comp continuous_subtype_val
  have hcont : Continuous fun x : greatCircle.complement =>
      ‖zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ /
        ‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ :=
    (contDiff_zCoord.continuous.comp hval).norm.div (contDiff_wCoord.continuous.comp hval).norm
      fun x => norm_ne_zero_iff.2 (wCoord_ne_zero x)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B + 1, fun x hx h => ?_⟩
  have hw : wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := wCoord_ne_zero x
  rw [coe_shearSelf, zCoord_shearUnit, mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero,
    norm_eq_zero] at h
  have h1 : zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) =
      -(((B + 1 : ℝ) : ℂ) * wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    eq_neg_of_add_eq_zero_left (h.resolve_left (shearFun_ne_zero _ hw))
  have h2 := hB x hx
  rw [h1, norm_neg, norm_mul, Complex.norm_real, mul_div_assoc,
    div_self (norm_ne_zero_iff.2 hw), mul_one, norm_norm, Real.norm_eq_abs] at h2
  linarith [le_abs_self (B + 1)]

/-! ### The surjection of skein modules -/

/-- **Framed links of the complement of the unknot miss its core up to isotopy.**  A smooth
injective orientation-preserving map `j` of a 3-manifold without boundary into the complement of
the great circle `w = 0` of the 3-sphere, whose range contains every point off the great circle
`z = 0`, induces a surjection of Kauffman bracket skein modules. -/
theorem surjective_map_of_subset_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {j : M → greatCircle.complement} (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j)
    (hrange : {x : greatCircle.complement |
      zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0} ⊆ range j)
    (R : Type*) [CommRing R] (A : Rˣ) : Surjective (SkeinModule.map o o' R A j) := by
  refine SkeinModule.surjective_map_of_forall_exists_family hj hinj ho (fun K hK => ?_) R A
  obtain ⟨c, hc⟩ := exists_forall_zCoord_shearSelf_ne_zero hK
  refine ⟨fun u => shearSelf (u * c), fun u => shearSelf (-(u * c)), contMDiff_shearSelf_mul c,
    fun u _ => contMDiff_shearSelf _, fun u _ x => shearSelf_neg_shearSelf _ x, fun u _ y => ?_,
    fun x => ?_, ?_⟩
  · have h := shearSelf_neg_shearSelf (-(u * c)) y
    rwa [neg_neg] at h
  · change shearSelf (0 * c) x = x
    rw [zero_mul]
    exact shearSelf_zero x
  · rintro _ ⟨x, hx, rfl⟩
    change shearSelf (1 * c) x ∈ range j
    rw [one_mul]
    exact hrange (hc x hx)

end Skein.UnknotComplement
