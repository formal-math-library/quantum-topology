import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Space off a ray as a line times the plane

Space minus the closed ray through the last basis vector is diffeomorphic to `ℝ × ℝ²`, by the
logarithm of the length and the stereographic projection of the direction. A diffeomorphism of
the plane with compact support and a compactly supported shift of the logarithm of the length
give a diffeomorphism of punctured space commuting with the dilations.

## Main definitions

* `Cone.coneMap`, `Cone.coneCoord`: the parametrisation and the coordinates;
* `Cone.offRay`: space off the ray;
* `Cone.rayExtend`: the map given by a map of the plane and a shift, fixed on the ray.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.Cone

/-- The last two coordinates. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 1, z 2]
      map_add' := fun z w => by ext l; fin_cases l <;> simp
      map_smul' := fun c z => by ext l; fin_cases l <;> simp }

/-- A height and a point of the plane as a point of space. -/
def join : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.1, q.2 0, q.2 1]
      map_add' := fun z w => by ext l; fin_cases l <;> simp
      map_smul' := fun c z => by ext l; fin_cases l <;> simp }

/-- The plane coordinates of a point. -/
@[simp]
theorem planeProj_apply (z : EuclideanSpace ℝ (Fin 3)) : planeProj z = !₂[z 1, z 2] := rfl

/-- The coordinates of a joined point. -/
@[simp]
theorem join_apply (q : ℝ × EuclideanSpace ℝ (Fin 2)) : join q = !₂[q.1, q.2 0, q.2 1] := rfl

/-- A point is its height joined with its plane coordinates. -/
theorem join_planeProj (z : EuclideanSpace ℝ (Fin 3)) : join (z 0, planeProj z) = z := by
  ext l; fin_cases l <;> simp

/-- The plane coordinates of a joined point. -/
theorem planeProj_join (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : planeProj (join (t, p)) = p := by
  ext l; fin_cases l <;> simp

/-- Space off the closed ray through the last basis vector. -/
def offRay : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 2 < ‖y‖}

/-- The complement of the ray is open. -/
theorem isOpen_offRay : IsOpen offRay :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_norm

/-- The origin lies on the ray. -/
theorem zero_notMem_offRay : (0 : EuclideanSpace ℝ (Fin 3)) ∉ offRay := by simp [offRay]

/-- A point off the ray is not the origin. -/
theorem ne_zero_of_mem_offRay {y : EuclideanSpace ℝ (Fin 3)} (h : y ∈ offRay) : y ≠ 0 :=
  fun e => zero_notMem_offRay (e ▸ h)

/-- A positive multiple lies off the ray exactly when the point does. -/
theorem exp_smul_mem_offRay_iff {t : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    exp t • y ∈ offRay ↔ y ∈ offRay := by
  simp [offRay, norm_smul, exp_pos]

/-- The parametrisation: the direction with the given stereographic projection, at the length
whose logarithm is the given height. -/
def coneMap (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (exp (z 0) / (1 + z 1 ^ 2 + z 2 ^ 2)) • !₂[2 * z 1, 2 * z 2, z 1 ^ 2 + z 2 ^ 2 - 1]

/-- The coordinates: the logarithm of the length and the projection of the direction. -/
def coneCoord (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[log ‖y‖, y 0 / (‖y‖ - y 2), y 1 / (‖y‖ - y 2)]

/-- The parametrisation is smooth. -/
theorem contDiff_coneMap : ContDiff ℝ ∞ coneMap := by
  have hp : ∀ l, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  refine ((hp 0).exp.div ((contDiff_const.add ((hp 1).pow 2)).add ((hp 2).pow 2))
    fun z => by positivity).smul ?_
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  exacts [contDiff_const.mul (hp 1), contDiff_const.mul (hp 2),
    (((hp 1).pow 2).add ((hp 2).pow 2)).sub contDiff_const]

/-- The coordinates are smooth off the ray. -/
theorem contDiffAt_coneCoord {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ offRay) :
    ContDiffAt ℝ ∞ coneCoord y := by
  have hn : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖) y :=
    contDiffAt_norm ℝ (ne_zero_of_mem_offRay hy)
  have hp : ∀ l, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z l) y := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt
  have hd : ‖y‖ - y 2 ≠ 0 := (sub_pos.2 hy).ne'
  refine (contDiffAt_piLp 2).2 fun l => ?_
  fin_cases l
  exacts [hn.log (norm_ne_zero_iff.2 (ne_zero_of_mem_offRay hy)),
    (hp 0).div (hn.sub (hp 2)) hd, (hp 1).div (hn.sub (hp 2)) hd]

/-- The length of a parametrised point. -/
theorem norm_coneMap (z : EuclideanSpace ℝ (Fin 3)) : ‖coneMap z‖ = exp (z 0) := by
  have hpos : 0 < 1 + z 1 ^ 2 + z 2 ^ 2 := by positivity
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (exp_pos _).le,
    Fin.sum_univ_three]
  simp only [coneMap, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp
  field_simp
  ring

/-- Parametrised points lie off the ray. -/
theorem coneMap_mem_offRay (z : EuclideanSpace ℝ (Fin 3)) : coneMap z ∈ offRay := by
  change coneMap z 2 < ‖coneMap z‖
  rw [norm_coneMap]
  have hpos : 0 < 1 + z 1 ^ 2 + z 2 ^ 2 := by positivity
  simp [coneMap]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  nlinarith [exp_pos (z 0)]

/-- The coordinates invert the parametrisation. -/
theorem coneCoord_coneMap (z : EuclideanSpace ℝ (Fin 3)) : coneCoord (coneMap z) = z := by
  have hpos : 0 < 1 + z 1 ^ 2 + z 2 ^ 2 := by positivity
  have hden : exp (z 0) - coneMap z 2 = 2 * exp (z 0) / (1 + z 1 ^ 2 + z 2 ^ 2) := by
    simp [coneMap]
    field_simp
    ring
  have he : exp (z 0) ≠ 0 := (exp_pos _).ne'
  ext l
  fin_cases l
  · simp [coneCoord, norm_coneMap]
  · change coneMap z 0 / (‖coneMap z‖ - coneMap z 2) = z 1
    rw [norm_coneMap, hden]
    simp [coneMap]
    field_simp
  · change coneMap z 1 / (‖coneMap z‖ - coneMap z 2) = z 2
    rw [norm_coneMap, hden]
    simp [coneMap]
    field_simp

/-- The squared length in coordinates. -/
theorem norm_sq_eq_sum (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The parametrisation inverts the coordinates off the ray. -/
theorem coneMap_coneCoord {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ offRay) :
    coneMap (coneCoord y) = y := by
  have hd : 0 < ‖y‖ - y 2 := sub_pos.2 hy
  have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_offRay hy)
  have hs := norm_sq_eq_sum y
  have hsum : 1 + (y 0 / (‖y‖ - y 2)) ^ 2 + (y 1 / (‖y‖ - y 2)) ^ 2 =
      2 * ‖y‖ / (‖y‖ - y 2) := by
    field_simp
    nlinarith
  ext l
  fin_cases l <;> simp [coneMap, coneCoord, exp_log hn, hsum] <;> field_simp
  nlinarith

/-- The parametrisation as a partial diffeomorphism onto the complement of the ray. -/
def conePartialDiffeomorph : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) ∞ where
  toFun := coneMap
  invFun := coneCoord
  source := univ
  target := offRay
  map_source' z _ := coneMap_mem_offRay z
  map_target' _ _ := mem_univ _
  left_inv' z _ := coneCoord_coneMap z
  right_inv' _ hy := coneMap_coneCoord hy
  open_source := isOpen_univ
  open_target := isOpen_offRay
  contMDiffOn_toFun := contDiff_coneMap.contMDiff.contMDiffOn
  contMDiffOn_invFun := fun _ hy => (contDiffAt_coneCoord hy).contMDiffAt.contMDiffWithinAt

/-- The parametrisation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coneMap : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ coneMap :=
  fun z => ⟨conePartialDiffeomorph, mem_univ z, fun _ _ => rfl⟩

/-- The coordinates are local diffeomorphisms off the ray. -/
theorem isLocalDiffeomorphAt_coneCoord {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ offRay) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ coneCoord y :=
  ⟨conePartialDiffeomorph.symm, hy, fun _ _ => rfl⟩

/-- Adding to the height multiplies by the exponential. -/
theorem coneMap_add_height (t : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    coneMap (join (z 0 + t, planeProj z)) = exp t • coneMap z := by
  simp [coneMap, smul_smul, exp_add]
  ring_nf

/-- Multiplying by an exponential adds to the height. -/
theorem coneCoord_exp_smul (t : ℝ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ offRay) :
    coneCoord (exp t • y) = join (coneCoord y 0 + t, planeProj (coneCoord y)) := by
  conv_lhs => rw [← coneMap_coneCoord hy, ← coneMap_add_height, coneCoord_coneMap]

/-- A map of the plane and a shift of the height as a map of space. -/
def shear (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  join (z 0 + f (planeProj z), g (planeProj z))

variable {g g' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {f : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The inverse of a shear. -/
theorem shear_shear (h : ∀ p, g' (g p) = p) (z : EuclideanSpace ℝ (Fin 3)) :
    shear g' (fun p => -f (g' p)) (shear g f z) = z := by
  have e : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), join q 0 = q.1 := fun q => rfl
  simp only [shear, planeProj_join, h, e, add_neg_cancel_right]
  exact join_planeProj z

/-- Shears are smooth. -/
theorem contDiff_shear (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shear g f) :=
  join.contDiff.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
    (hf.comp planeProj.contDiff)).prodMk (hg.comp planeProj.contDiff))

open scoped Classical in
/-- A shear in the coordinates, and the identity on the ray. -/
def rayExtend (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if y ∈ offRay then coneMap (shear g f (coneCoord y)) else y

/-- The value off the ray. -/
theorem rayExtend_of_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ offRay) :
    rayExtend g f y = coneMap (shear g f (coneCoord y)) := if_pos hy

/-- The value on the ray. -/
theorem rayExtend_of_notMem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ offRay) :
    rayExtend g f y = y := if_neg hy

/-- The inverse of the extended shear. -/
theorem rayExtend_rayExtend (h : ∀ p, g' (g p) = p) (y : EuclideanSpace ℝ (Fin 3)) :
    rayExtend g' (fun p => -f (g' p)) (rayExtend g f y) = y := by
  by_cases hy : y ∈ offRay
  · rw [rayExtend_of_mem hy, rayExtend_of_mem (coneMap_mem_offRay _), coneCoord_coneMap,
      shear_shear h, coneMap_coneCoord hy]
  · rw [rayExtend_of_notMem hy, rayExtend_of_notMem hy]

/-- The extended shear commutes with positive dilations. -/
theorem rayExtend_exp_smul (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    rayExtend g f (exp t • y) = exp t • rayExtend g f y := by
  by_cases hy : y ∈ offRay
  · have e : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), join q 0 = q.1 := fun q => rfl
    rw [rayExtend_of_mem hy, rayExtend_of_mem (exp_smul_mem_offRay_iff.2 hy),
      coneCoord_exp_smul t hy, ← coneMap_add_height]
    simp only [shear, planeProj_join, e]
    rw [add_right_comm]
  · rw [rayExtend_of_notMem hy, rayExtend_of_notMem (mt exp_smul_mem_offRay_iff.1 hy)]

/-- If the map and the shift are supported in a ball, the extended shear is the identity about
every point of the ray but the origin. -/
theorem rayExtend_eventuallyEq_id {R : ℝ} (hgR : ∀ p, R < ‖p‖ → g p = p)
    (hfR : ∀ p, R < ‖p‖ → f p = 0) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ offRay)
    (hy0 : y ≠ 0) : rayExtend g f =ᶠ[𝓝 y] id := by
  have hp : ∀ l, Continuous fun z : EuclideanSpace ℝ (Fin 3) => z l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  have h2 : ‖y‖ ≤ y 2 := not_lt.1 hy
  have hmem : R ^ 2 * (‖y‖ - y 2) < ‖y‖ + y 2 := by
    have h3 := norm_pos_iff.2 hy0
    nlinarith [sq_nonneg R]
  filter_upwards [(isOpen_lt (continuous_const.mul (continuous_norm.sub (hp 2)))
    (continuous_norm.add (hp 2))).mem_nhds hmem] with v (hv : R ^ 2 * (‖v‖ - v 2) < ‖v‖ + v 2)
  by_cases hvr : v ∈ offRay
  · have hd : 0 < ‖v‖ - v 2 := sub_pos.2 hvr
    have hsq : ‖planeProj (coneCoord v)‖ ^ 2 = (‖v‖ + v 2) / (‖v‖ - v 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have := norm_sq_eq_sum v
      simp only [coneCoord, planeProj_apply, Real.norm_eq_abs, sq_abs]
      simp
      field_simp
      nlinarith
    have hlt : R < ‖planeProj (coneCoord v)‖ := by
      refine (le_abs_self R).trans_lt (abs_lt_of_sq_lt_sq ?_ (norm_nonneg _))
      rwa [hsq, lt_div_iff₀ hd]
    rw [rayExtend_of_mem hvr, shear, hfR _ hlt, hgR _ hlt, add_zero, join_planeProj,
      coneMap_coneCoord hvr, id]
  · exact rayExtend_of_notMem hvr

end Canon.Cone
