/-
The band of the spun disc over an open interval as a product with the 2-sphere.
-/
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainProfile
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Bordism.SphereLagrangian
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Slices of spun discs

The spun disc with no holes is the 3-sphere `x² + y² + ‖v‖² = 1`.  Its part over `-1 < x < 1` is
the product of this interval with the unit sphere, by `(x, z) ↦ (x, -a z₀, a z₁, a z₂)` with
`a = √(1 - x²)`, which preserves orientation.

## Main results

* `Manifold3.GenusBound.bandChart g`: the product chart of the band.
* `Manifold3.GenusBound.preservesAt_bandChart`: it preserves orientation.
* `Manifold3.GenusBound.exists_slabChart`: the same product chart in the spun domain of any
  profile, over a slab in which it agrees with the disc.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold.SpunDomain

noncomputable section

namespace Manifold3.GenusBound

/-- The radius `√(1 - x²)` of the sphere over `x`. -/
def bandRadius (x : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2)

/-- The radius is positive inside the interval. -/
theorem bandRadius_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < bandRadius x :=
  Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

/-- The radius is smooth inside the interval. -/
theorem contDiffAt_bandRadius {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ bandRadius x :=
  (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by
    simp only [id_eq]
    nlinarith [hx.1, hx.2])

/-- The ambient form of the band chart. -/
def bandMap (q : ℝ × Space) : Ambient :=
  (!₂[q.1, -(bandRadius q.1 * q.2 0)], !₂[bandRadius q.1 * q.2 1, bandRadius q.1 * q.2 2])

/-- The squares of the coordinates of a point of the unit sphere of space add up to one. -/
theorem sum_sq_sphere (z : Metric.sphere (0 : Space) 1) :
    (z : Space) 0 ^ 2 + (z : Space) 1 ^ 2 + (z : Space) 2 ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq (z : Space)
  rw [mem_sphere_zero_iff_norm.1 z.2, PiLp.inner_apply, Fin.sum_univ_three] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  linarith

/-- The squares of the coordinates of a point of the spun disc add up to one. -/
theorem sum_sq_val {g : ℕ} (x : (isDefining_profileFun g ∅).Carrier) :
    ((isDefining_profileFun g ∅).val x).1 0 ^ 2 + ((isDefining_profileFun g ∅).val x).1 1 ^ 2 +
      ((isDefining_profileFun g ∅).val x).2 0 ^ 2 +
      ((isDefining_profileFun g ∅).val x).2 1 ^ 2 = 1 := by
  have h := (isDefining_profileFun g ∅).spinFun_val x
  simp only [spinFun, profileFun_empty, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs] at h
  linarith

/-- The band map lands in the spun disc. -/
theorem spinFun_bandMap (g : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (z : Metric.sphere (0 : Space) 1)
    :
    spinFun (profileFun g ∅) (bandMap (x, (z : Space))) = 0 := by
  have ha : bandRadius x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  simp only [spinFun, profileFun_empty, bandMap, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  simp
  linear_combination bandRadius x ^ 2 * sum_sq_sphere z + ha

/-- The inverse of the band map, in ambient coordinates. -/
def bandInv (q : Ambient) : Space :=
  (bandRadius (q.1 0))⁻¹ • !₂[-q.1 1, q.2 0, q.2 1]

/-- Over the interval the inverse lands in the unit sphere. -/
theorem norm_bandInv {g : ℕ} (x : (isDefining_profileFun g ∅).Carrier)
    (hx : ((isDefining_profileFun g ∅).val x).1 0 ∈ Ioo (-1 : ℝ) 1) :
    ‖bandInv ((isDefining_profileFun g ∅).val x)‖ = 1 := by
  have hs := sum_sq_val x
  have h1 : ‖bandInv ((isDefining_profileFun g ∅).val x)‖ ^ 2 = 1 := by
    rw [bandInv, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs, inv_pow, bandRadius,
      Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    rw [inv_mul_eq_one₀ (by nlinarith [hx.1, hx.2] : (1 : ℝ) - _ ≠ 0)]
    linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

open scoped Classical in
/-- The band chart as a map on the whole line times the sphere. -/
def bandToFun (g : ℕ) (q : ℝ × Metric.sphere (0 : Space) 1) : (isDefining_profileFun g ∅).Carrier :=
  if h : q.1 ∈ Ioo (-1 : ℝ) 1 then
    (isDefining_profileFun g ∅).point (bandMap (q.1, q.2)) (spinFun_bandMap g h q.2)
  else Classical.arbitrary _

open scoped Classical in
/-- The inverse of the band chart as a map on the whole spun disc. -/
def bandInvFun (g : ℕ) (x : (isDefining_profileFun g ∅).Carrier) : ℝ × Metric.sphere (0 : Space) 1
    :=
  if h : ((isDefining_profileFun g ∅).val x).1 0 ∈ Ioo (-1 : ℝ) 1 then
    (((isDefining_profileFun g ∅).val x).1 0,
      ⟨bandInv ((isDefining_profileFun g ∅).val x), mem_sphere_zero_iff_norm.2 (norm_bandInv x h)⟩)
  else (0, ⟨EuclideanSpace.single 0 1, by simp⟩)

/-- The values of the inverse of the band chart over the interval. -/
theorem bandInvFun_of_mem {g : ℕ} (x : (isDefining_profileFun g ∅).Carrier)
    (hx : ((isDefining_profileFun g ∅).val x).1 0 ∈ Ioo (-1 : ℝ) 1) :
    bandInvFun g x = (((isDefining_profileFun g ∅).val x).1 0,
      ⟨bandInv ((isDefining_profileFun g ∅).val x),
        mem_sphere_zero_iff_norm.2 (norm_bandInv x hx)⟩) :=
  dif_pos hx

/-- The values of the band chart over the interval. -/
theorem val_bandToFun {g : ℕ} {q : ℝ × Metric.sphere (0 : Space) 1} (hq : q.1 ∈ Ioo (-1 : ℝ) 1) :
    (isDefining_profileFun g ∅).val (bandToFun g q) = bandMap (q.1, q.2) := by
  rw [bandToFun, dif_pos hq, IsDefining.val_point]

/-- The ambient band map is smooth over the interval. -/
theorem contDiffAt_bandMap {q : ℝ × Space} (hq : q.1 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ bandMap q := by
  have ha : ContDiffAt ℝ ∞ (fun q : ℝ × Space => bandRadius q.1) q :=
    (contDiffAt_bandRadius hq).comp q contDiffAt_fst
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × Space => q.2 i) q := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  refine ContDiffAt.prodMk ?_ ?_ <;> refine (contDiffAt_piLp 2).2 fun i => ?_ <;> fin_cases i
  · simpa using contDiffAt_fst
  · simpa using (ha.mul (hc 0)).neg
  · simpa using ha.mul (hc 1)
  · simpa using ha.mul (hc 2)

/-- The ambient inverse of the band map is smooth over the interval. -/
theorem contDiffAt_bandInv {q : Ambient} (hq : q.1 0 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ bandInv q := by
  have h1 : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q : Ambient => q.1 i) q := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst).contDiffAt
  have h2 : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q : Ambient => q.2 i) q := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun q : Ambient => bandRadius (q.1 0)) q :=
    ContDiffAt.comp (g := bandRadius) (f := fun q : Ambient => q.1 0) q
      (contDiffAt_bandRadius hq) (h1 0)
  refine (hr.inv (bandRadius_pos hq).ne').smul ?_
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa using (h1 1).neg
  · simpa using h2 0
  · simpa using h2 1

/-- The part of the spun disc over the interval is open. -/
theorem isOpen_bandTarget (g : ℕ) :
    IsOpen {x : (isDefining_profileFun g ∅).Carrier |
      ((isDefining_profileFun g ∅).val x).1 0 ∈ Ioo (-1 : ℝ) 1} := by
  have h := (isDefining_profileFun g ∅).isEmbedding_val.continuous
  exact isOpen_Ioo.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h.fst)

/-- The band chart is smooth over the interval. -/
theorem contMDiffAt_bandToFun (g : ℕ) {q : ℝ × Metric.sphere (0 : Space) 1} (hq : q.1 ∈ Ioo (-1 :
    ℝ) 1) :
    ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) ∞ (bandToFun g) q := by
  have : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (isDefining_profileFun g ∅).contMDiffAt_of_comp_val ?_
  have h : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, ℝ × Space) ∞ (fun q : ℝ ×
      Metric.sphere (0 : Space) 1 => (q.1, (q.2 : Space))) q :=
    contMDiffAt_fst.prodMk_space ((contMDiff_coe_sphere _).comp q contMDiffAt_snd)
  refine ((contMDiffAt_iff_contDiffAt.2 (contDiffAt_bandMap hq)).comp q h).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hq] with r hr
  exact val_bandToFun hr

/-- The inverse of the band chart is smooth over the interval. -/
theorem contMDiffAt_bandInvFun (g : ℕ) {x : (isDefining_profileFun g ∅).Carrier}
    (hx : ((isDefining_profileFun g ∅).val x).1 0 ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt (𝓡 3) (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) ∞ (bandInvFun g) x := by
  have : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (isDefining_profileFun g ∅).Carrier := ⟨_, isOpen_bandTarget g⟩
  have hbase : ∀ y : U, ((isDefining_profileFun g ∅).val y).1 0 ∈ Ioo (-1 : ℝ) 1 := fun y => y.2
  have hfst : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun y : U => ((isDefining_profileFun g ∅).val y).1 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).contMDiff.comp
      ((isDefining_profileFun g ∅).contMDiff_val.comp contMDiff_subtype_val)
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ, Space) ∞
      fun y : U => bandInv ((isDefining_profileFun g ∅).val y) := fun y =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, Ambient)) (g := bandInv)
      (f := fun y : U => (isDefining_profileFun g ∅).val y) y
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_bandInv (hbase y)))
      (((isDefining_profileFun g ∅).contMDiff_val.comp contMDiff_subtype_val) y)
  have hmem : ∀ y : U,
      bandInv ((isDefining_profileFun g ∅).val y) ∈ Metric.sphere (0 : Space) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 (norm_bandInv _ (hbase y))
  have hU : ContMDiff (𝓡 3) (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) ∞ fun y : U => bandInvFun g y :=
      by
    convert hfst.prodMk (hm.codRestrict_sphere hmem) using 1
    funext y
    exact bandInvFun_of_mem _ (hbase y)
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 (hU ⟨x, hx⟩)

/-- **The band of the spun disc.**  The part of the spun disc over `-1 < x < 1` is the product
of the interval and the unit sphere, by `(x, z) ↦ (x, -a z₀, a z₁, a z₂)`, `a = √(1 - x²)`. -/
def bandChart (g : ℕ) :
    PartialDiffeomorph (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (ℝ × Metric.sphere (0 : Space)
        1) (isDefining_profileFun g ∅).Carrier ∞ where
  toFun := bandToFun g
  invFun := bandInvFun g
  source := Ioo (-1 : ℝ) 1 ×ˢ univ
  target := {x | ((isDefining_profileFun g ∅).val x).1 0 ∈ Ioo (-1 : ℝ) 1}
  map_source' := fun q hq => by
    rw [Set.mem_ofPred_eq, val_bandToFun hq.1]
    simpa [bandMap] using hq.1
  map_target' := fun x hx => by
    rw [Set.mem_ofPred_eq] at hx
    rw [bandInvFun, dif_pos hx]
    exact ⟨hx, mem_univ _⟩
  left_inv' := fun q hq => by
    have hm : ((isDefining_profileFun g ∅).val (bandToFun g q)).1 0 ∈ Ioo (-1 : ℝ) 1 := by
      rw [val_bandToFun hq.1]
      simpa [bandMap] using hq.1
    rw [bandInvFun, dif_pos hm]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [val_bandToFun hq.1, bandMap]
    · have ha := (bandRadius_pos hq.1).ne'
      ext i
      fin_cases i <;> simp [val_bandToFun hq.1, bandMap, bandInv, ha]
  right_inv' := fun x hx => by
    rw [Set.mem_ofPred_eq] at hx
    rw [bandInvFun, dif_pos hx]
    refine (isDefining_profileFun g ∅).val_injective ?_
    rw [val_bandToFun hx]
    have ha := (bandRadius_pos hx).ne'
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [bandMap, bandInv, ha]
  open_source := isOpen_Ioo.prod isOpen_univ
  open_target := isOpen_bandTarget g
  contMDiffOn_toFun := fun q hq => (contMDiffAt_bandToFun g hq.1).contMDiffWithinAt
  contMDiffOn_invFun := fun x hx => (contMDiffAt_bandInvFun g hx).contMDiffWithinAt

/-- The values of the band chart. -/
theorem val_bandChart {g : ℕ} {q : ℝ × Metric.sphere (0 : Space) 1} (hq : q ∈ (bandChart g).source)
    :
    (isDefining_profileFun g ∅).val (bandChart g q) = bandMap (q.1, q.2) :=
  val_bandToFun hq.1

/-- The derivative of the radius is `-x / √(1 - x²)`. -/
theorem bandRadius_mul_fderiv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    bandRadius x * fderiv ℝ bandRadius x 1 = -x := by
  have ha := bandRadius_pos hx
  have hd : HasDerivAt bandRadius (-(2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := by
    have h' := ((hasDerivAt_id x).pow 2).const_sub 1
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h'
    refine h'.sqrt fun h0 => ?_
    simp only [Pi.pow_apply, id_eq] at h0
    nlinarith [hx.1, hx.2]
  rw [← deriv, hd.deriv, show Real.sqrt (1 - x ^ 2) = bandRadius x from rfl]
  field_simp

/-- The differential of the band map. -/
theorem fderiv_bandMap_apply {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (z w : Space) (s : ℝ) :
    fderiv ℝ bandMap (x, z) (s, w) =
      (!₂[s, -(s * fderiv ℝ bandRadius x 1 * z 0 + bandRadius x * w 0)],
        !₂[s * fderiv ℝ bandRadius x 1 * z 1 + bandRadius x * w 1,
          s * fderiv ℝ bandRadius x 1 * z 2 + bandRadius x * w 2]) := by
  have hΦ : HasFDerivAt bandMap (fderiv ℝ bandMap (x, z)) (x, z) :=
    ((contDiffAt_bandMap (q := (x, z)) hx).differentiableAt (by simp)).hasFDerivAt
  have hr : HasFDerivAt (fun r : ℝ × Space => bandRadius r.1)
      ((fderiv ℝ bandRadius x).comp (ContinuousLinearMap.fst ℝ ℝ Space)) (x, z) :=
    HasFDerivAt.comp (g := bandRadius) (f := fun r : ℝ × Space => r.1) (x, z)
      ((contDiffAt_bandRadius hx).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
  have hc : ∀ i : Fin 3, HasFDerivAt (fun r : ℝ × Space => r.2 i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ Space)) (x, z) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, z) hasFDerivAt_snd
  have hs : fderiv ℝ bandRadius x s = s * fderiv ℝ bandRadius x 1 := by
    simp
  have h1 : ∀ i : Fin 2, HasFDerivAt (fun r : ℝ × Space => (bandMap r).1 i) _ (x, z) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, z) hΦ.fst)
  have h2 : ∀ i : Fin 2, HasFDerivAt (fun r : ℝ × Space => (bandMap r).2 i) _ (x, z) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, z) hΦ.snd)
  have e00 := (h1 0).unique ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, z))).congr_of_eventuallyEq
    (Eventually.of_forall fun r => by simp [bandMap]))
  have e01 := (h1 1).unique ((hr.mul (hc 0)).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun r => by simp [bandMap]))
  have e10 := (h2 0).unique ((hr.mul (hc 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => by simp [bandMap]))
  have e11 := (h2 1).unique ((hr.mul (hc 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => by simp [bandMap]))
  have a00 := congrArg (fun T : ℝ × Space →L[ℝ] ℝ => T (s, w)) e00
  have a01 := congrArg (fun T : ℝ × Space →L[ℝ] ℝ => T (s, w)) e01
  have a10 := congrArg (fun T : ℝ × Space →L[ℝ] ℝ => T (s, w)) e10
  have a11 := congrArg (fun T : ℝ × Space →L[ℝ] ℝ => T (s, w)) e11
  simp [hs] at a00 a01 a10 a11
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
  · linear_combination a00
  · linear_combination a01
  · linear_combination a10
  · linear_combination a11

/-- The tangent vectors of the unit sphere at `z` are orthogonal to `z`. -/
theorem inner_mvfderiv_coe_sphere (z : Metric.sphere (0 : Space) 1) (v : TangentSpace (𝓡 2) z) :
    inner ℝ (z : Space) (mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space) 1 → Space) z v :
        Space) = 0 := by
  have : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
  rw [← range_mvfderiv_subtypeVal (n := 2) z]
  exact ⟨v, rfl⟩

/-- **The determinant of the band frame.**  With the normal in front, the images of the direction
of the interval and of a positive frame `t₀, t₁` of the sphere have positive determinant. -/
theorem det_bandFrame_pos {x a ρ : ℝ} {z t₀ t₁ : Space} (ha : 0 < a) (hρ : a * ρ = -x)
    (hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1) (h₀ : inner ℝ z t₀ = 0) (h₁ : inner ℝ z t₁ = 0)
    (hD : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![z, t₀, t₁]) :
    0 < !![2 * x, 1, 0, 0;
      -(2 * a * z 0), -(ρ * z 0), -(a * t₀ 0), -(a * t₁ 0);
      a * z 1, ρ * z 1, a * t₀ 1, a * t₁ 1;
      a * z 2, ρ * z 2, a * t₀ 2, a * t₁ 2].det := by
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h₀ h₁
  simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply] at hD
  set D := z 0 * (t₀ 1 * t₁ 2 - t₁ 1 * t₀ 2) - t₀ 0 * (z 1 * t₁ 2 - t₁ 1 * z 2) +
    t₁ 0 * (z 1 * t₀ 2 - t₀ 1 * z 2) with hDdef
  have hD' : 0 < D := by linarith [hDdef]
  have hC : t₀ 1 * t₁ 2 - t₁ 1 * t₀ 2 = D * z 0 := by
    rw [hDdef]
    linear_combination (-(t₀ 1 * t₁ 2 - t₁ 1 * t₀ 2)) * hz -
      (z 2 * t₁ 1 - z 1 * t₁ 2) * h₀ - (z 1 * t₀ 2 - z 2 * t₀ 1) * h₁
  have key : 0 < a * D * (2 * x ^ 2 + a ^ 2 * (1 + z 0 ^ 2)) := by positivity
  refine lt_of_lt_of_eq key ?_
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove, Fin.lt_def]
  linear_combination (2 * x * a * D) * hρ - (a ^ 3 * z 0) * hC -
    (2 * x * ρ * a ^ 2 - a ^ 3) * hDdef

/-- The differential of the band chart, followed by the inclusion. -/
theorem mfderiv_val_bandChart {g : ℕ} {x : ℝ} {z : Metric.sphere (0 : Space) 1} (hq : (x, z) ∈
    (bandChart g).source)
    (w : TangentSpace (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (x, z)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (isDefining_profileFun g ∅).val (bandChart g (x, z))
      (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (bandChart g) (x, z) w) : Ambient) =
    fderiv ℝ bandMap (x, (z : Space)) (w.1, mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space)
        1 → Space) z w.2) := by
  have : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hΦ : HasFDerivAt bandMap (fderiv ℝ bandMap (x, (z : Space))) (x, (z : Space)) :=
    ((contDiffAt_bandMap (q := (x, (z : Space))) hq.1).differentiableAt (by simp)).hasFDerivAt
  have h1 : MDifferentiableAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (bandChart g) (x, z) :=
    ((bandChart g).contMDiffOn_toFun.contMDiffAt
      ((bandChart g).open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp (x, z) (g := (isDefining_profileFun g ∅).val)
    (((isDefining_profileFun g ∅).contMDiff_val _).mdifferentiableAt (by simp)) h1
  let J : ℝ × Metric.sphere (0 : Space) 1 → ℝ × Space := fun r => (r.1, (r.2 : Space))
  have hJ1 : MDifferentiableAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, ℝ) (fun r : ℝ ×
      Metric.sphere (0 : Space) 1 => r.1) (x, z) :=
    mdifferentiableAt_fst
  have hsub : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Space) (Subtype.val : Metric.sphere (0 : Space) 1 →
      Space) z :=
    ((contMDiff_coe_sphere (m := ∞)) z).mdifferentiableAt (by simp)
  have hJ2 : MDifferentiableAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, Space) (fun r : ℝ ×
      Metric.sphere (0 : Space) 1 => (r.2 : Space)) (x, z) :=
    hsub.comp (x, z) mdifferentiableAt_snd
  have hJ : mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, ℝ × Space) J (x, z) w =
      (w.1, mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space) 1 → Space) z w.2) := by
    have hJd : HasMFDerivAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, ℝ × Space) J (x, z) _ :=
      ⟨hJ1.continuousAt.prodMk hJ2.continuousAt,
        hJ1.hasMFDerivAt.2.prodMk hJ2.hasMFDerivAt.2⟩
    rw [hJd.mfderiv]
    refine Prod.ext ?_ ?_
    · change mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, ℝ) Prod.fst (x, z) w = w.1
      rw [mfderiv_fst]
      rfl
    · change mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, Space) ((Subtype.val :
          Metric.sphere (0 : Space) 1 → Space) ∘ Prod.snd) (x, z) w = _
      rw [mfderiv_comp (x, z) hsub mdifferentiableAt_snd, mfderiv_snd]
      rfl
  have h3 : (isDefining_profileFun g ∅).val ∘ bandChart g =ᶠ[𝓝 (x, z)] bandMap ∘ J := by
    filter_upwards [(bandChart g).open_source.mem_nhds hq] with r hr
    exact val_bandChart hr
  have hJd : MDifferentiableAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) 𝓘(ℝ, ℝ × Space) J (x, z) :=
      hJ1.prodMk_space hJ2
  rw [h3.mfderiv_eq, mfderiv_comp (x, z) hΦ.hasMFDerivAt.mdifferentiableAt hJd,
    hΦ.hasMFDerivAt.mfderiv] at h2
  have h4 := congrArg (fun T : TangentSpace (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (x, z) →L[ℝ]
      Ambient => T w) h2
  exact h4.symm.trans (congrArg (fderiv ℝ bandMap (x, (z : Space))) hJ)

/-- The normal of the spun disc on the band. -/
theorem normal_bandChart {g : ℕ} {x : ℝ} {z : Metric.sphere (0 : Space) 1} (hq : (x, z) ∈
    (bandChart g).source) :
    (isDefining_profileFun g ∅).normal (bandChart g (x, z)) =
      (!₂[2 * x, -(2 * bandRadius x * (z : Space) 0)],
        !₂[bandRadius x * (z : Space) 1, bandRadius x * (z : Space) 2]) := by
  have hgrad : ∀ p : Plane, (InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (profileFun g ∅) p) = (2 : ℝ) • p := fun p => by
    have hf : profileFun g ∅ = fun q : Plane => ‖q‖ ^ 2 - 1 := by
      funext q
      rw [profileFun_empty, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sq_abs]
    have hd : HasFDerivAt (fun q : Plane => ‖q‖ ^ 2 - 1) _ p :=
      ((hasFDerivAt_id p).norm_sq).sub_const 1
    apply (InnerProductSpace.toDual ℝ Plane).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hf, hd.fderiv]
    ext w
    simp
  rw [IsDefining.normal, hgrad, val_bandChart hq, bandMap]
  refine Prod.ext (PiLp.ext fun i => ?_) rfl
  fin_cases i <;> simp [mul_assoc]

/-- A frame of the band, positive for the line followed by the sphere. -/
theorem exists_bandFrame (x : ℝ) (z : Metric.sphere (0 : Space) 1) :
    ∃ (hn : finrank ℝ (ℝ × Plane) = 3) (B : Basis (Fin 3) ℝ (TangentSpace (ModelWithCorners.prod
        𝓘(ℝ, ℝ) (𝓡 2)) (x, z)))
      (v : Fin 2 → TangentSpace (𝓡 2) z),
      (lineOrientation.prod (sphereOrientation 2)).toFun (x, z) =
        (B.reindex (finCongr hn.symm)).orientation ∧
      B 0 = ((1 : ℝ), (0 : Plane)) ∧ (∀ j : Fin 2, B j.succ = ((0 : ℝ), v j)) ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![(z : Space),
        mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space) 1 → Space) z (v 0),
        mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space) 1 → Space) z (v 1)] := by
  have : Nonempty (Fin (finrank ℝ Plane)) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; exact two_pos⟩⟩
  set e : Basis (Fin (finrank ℝ Plane)) ℝ (TangentSpace (𝓡 2) z) :=
    (finBasis ℝ Plane).adjustToOrientation ((sphereOrientation 2).toFun z)
  have he : e.orientation = (sphereOrientation 2).toFun z :=
    Basis.orientation_adjustToOrientation _ _
  have ht := (basis_orientation_eq_sphereOrientation_iff 2 z e).1 he
  let e' : Basis (Fin (finrank ℝ Plane)) ℝ Plane := e
  let u : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  have hn : finrank ℝ (ℝ × Plane) = 3 := by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
  let P := (u.prod e').reindex (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Plane)
  refine ⟨hn, P.reindex (finCongr hn),
    fun j => e (finCongr finrank_euclideanSpace_fin.symm j), ?_, ?_, fun j => ?_, ?_⟩
  · rw [Manifold.Orientation.prod_toFun]
    have h1 : (P.reindex (finCongr hn)).reindex (finCongr hn.symm) = P := by
      apply Basis.eq_of_apply_eq
      intro i
      rw [Basis.reindex_apply, Basis.reindex_apply]
      exact congrArg _ (Fin.ext rfl)
    refine Eq.trans ?_ (congrArg Basis.orientation h1.symm)
    refine Eq.trans ?_ (_root_.Orientation.prod_basis_orientation u e')
    exact congrArg₂ _root_.Orientation.prod rfl he.symm
  · have hi : (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Plane).symm ((finCongr hn).symm 0) =
        Sum.inl (finCongr (finrank_self ℝ).symm 0) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
    refine (Basis.reindex_apply P _ _).trans ?_
    rw [Basis.reindex_apply, hi]
    simp [u]
  · have hi : (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Plane).symm ((finCongr hn).symm j.succ) =
        Sum.inr (finCongr finrank_euclideanSpace_fin.symm j) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
      omega
    refine (Basis.reindex_apply P _ _).trans ?_
    rw [Basis.reindex_apply, hi]
    exact Prod.ext (Basis.prod_apply_inr_fst u e' _) (Basis.prod_apply_inr_snd u e' _)
  · refine lt_of_lt_of_eq ht (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl

/-- **The band chart preserves orientation**, for the line followed by the sphere. -/
theorem preservesAt_bandChart (g : ℕ) {q : ℝ × Metric.sphere (0 : Space) 1} (hq : q ∈ (bandChart
    g).source) :
    (lineOrientation.prod (sphereOrientation 2)).PreservesAt
      (isDefining_profileFun g ∅).orientation (bandChart g) q := by
  obtain ⟨x, z⟩ := q
  obtain ⟨hn, B, v, hB, hB0, hB', ht⟩ := exists_bandFrame x z
  have hx : x ∈ Ioo (-1 : ℝ) 1 := hq.1
  have hnE : finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  let h := isDefining_profileFun g ∅
  let t : Fin 2 → Space := fun j => mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space) 1 →
      Space) z (v j)
  let ρ := fderiv ℝ bandRadius x 1
  let I : Fin 3 → Ambient := fun i => mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (bandChart g (x, z))
    (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (bandChart g) (x, z) (B i))
  have hI0 : I 0 = (!₂[(1 : ℝ), -(ρ * (z : Space) 0)], !₂[ρ * (z : Space) 1, ρ * (z : Space) 2]) :=
      by
    simp only [I]
    rw [mfderiv_val_bandChart hq, hB0, fderiv_bandMap_apply hx]
    have h0 : (mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : Space) 1 → Space) z (0 : Plane) :
        Space) = 0 := map_zero _
    simp [h0, ρ]
  have hI : ∀ j : Fin 2, I j.succ =
      (!₂[(0 : ℝ), -(bandRadius x * t j 0)], !₂[bandRadius x * t j 1, bandRadius x * t j 2]) :=
    fun j => by
      simp only [I]
      rw [mfderiv_val_bandChart hq, hB', fderiv_bandMap_apply hx]
      simp [t]
  have hframe : 0 < IsDefining.ambientBasis.det (Fin.cons (h.normal (bandChart g (x, z)))
      fun i : Fin (finrank ℝ Space) => I (finCongr hnE i)) := by
    rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr (congrArg (· + 1) hnE))]
    refine lt_of_lt_of_eq (det_bandFrame_pos (bandRadius_pos hx) (bandRadius_mul_fderiv hx)
      (sum_sq_sphere z) (inner_mvfderiv_coe_sphere z (v 0)) (inner_mvfderiv_coe_sphere z (v 1))
      ht) (congrArg Matrix.det ?_)
    ext i j
    have hj : (Fin.cons (h.normal (bandChart g (x, z))) fun i : Fin (finrank ℝ Space) =>
        I (finCongr hnE i) : Fin (finrank ℝ Space + 1) → Ambient)
          ((finCongr (congrArg (· + 1) hnE)).symm j) =
        (![h.normal (bandChart g (x, z)),
          (!₂[(1 : ℝ), -(ρ * (z : Space) 0)], !₂[ρ * (z : Space) 1, ρ * (z : Space) 2]),
          (!₂[(0 : ℝ), -(bandRadius x * t 0 0)],
            !₂[bandRadius x * t 0 1, bandRadius x * t 0 2]),
          (!₂[(0 : ℝ), -(bandRadius x * t 1 0)],
            !₂[bandRadius x * t 1 1, bandRadius x * t 1 2])] : Fin 4 → Ambient) j := by
      fin_cases j
      · rfl
      · exact hI0
      · exact hI 0
      · exact hI 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply,
      IsDefining.ambientBasis, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
      Equiv.symm_trans_apply, hj]
    fin_cases i <;> fin_cases j <;>
      simp [t, ρ, normal_bandChart hq, finSumFinEquiv, Fin.addCases]
  have hli : LinearIndependent ℝ fun i => mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3)
      (bandChart g) (x, z) (B i) := by
    have hb := (IsDefining.ambientBasis.is_basis_iff_det
      (v := Fin.cons (h.normal (bandChart g (x, z))) fun i : Fin (finrank ℝ Space) =>
        I (finCongr hnE i))).2 (isUnit_iff_ne_zero.2 hframe.ne') |>.1
    rw [linearIndependent_finCons] at hb
    have h2 := LinearIndependent.of_comp
      (ContinuousLinearMap.toLinearMap (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (bandChart g (x, z))))
      (v := fun i : Fin (finrank ℝ Space) =>
        mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (bandChart g) (x, z) (B (finCongr hnE
            i))) hb.1
    exact (linearIndependent_equiv (finCongr hnE)).1 h2
  let B' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (bandChart g (x, z))) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by
      rw [Fintype.card_fin]
      exact hnE.symm)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hnE B B' hB ?_ ?_
  · rw [IsDefining.orientation, Manifold.Orientation.ofTransverse_toFun]
    refine ((Basis.orientation_eq_rayOfNeZero_iff _ _ _).2 ?_).symm
    rw [transverseForm_apply]
    simpa [B', I, h] using hframe
  · have hB'eq : (fun i => mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (bandChart g) (x, z)
        (B i)) = B' :=
      funext fun i => by simp [B']
    rw [hB'eq, Basis.det_self]
    exact one_pos

/-- **Slices of a profile.**  Over a slab `|x - c| < δ` inside `-1 < x < 1` in which a profile
defines the same domain as the disc, its spun domain is the product of an interval and the unit
sphere: a bicollar of the slice at `c`, which preserves orientation. -/
theorem exists_slabChart {g : ℕ} (S : Finset (Fin g)) {c δ : ℝ}
    (hband : Icc (c - δ) (c + δ) ⊆ Ioo (-1 : ℝ) 1)
    (h : ∀ p : Plane, |p 0 - c| < δ → (profileFun g S p ≤ 0 ↔ profileFun g ∅ p ≤ 0)) :
    ∃ β : PartialDiffeomorph (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)) (𝓡 3) (ℝ × Metric.sphere (0 :
        Space) 1) (isDefining_profileFun g S).Carrier ∞,
      β.source = Ioo (c - δ) (c + δ) ×ˢ univ ∧
      β.target = {x | |((isDefining_profileFun g S).val x).1 0 - c| < δ} ∧
      (∀ q ∈ β.source, ((isDefining_profileFun g S).val (β q)).1 0 = q.1) ∧
      ∀ q ∈ β.source, (lineOrientation.prod (sphereOrientation 2)).PreservesAt
        (isDefining_profileFun g S).orientation β q := by
  have hU : IsOpen {p : Plane | |p 0 - c| < δ} :=
    isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs)
      continuous_const
  obtain ⟨Ψ, s, hsrc, htgt, -, -, hval, hor⟩ :=
    exists_partialDiffeomorph_profile (g := g) (g' := g) ∅ S hU fun p hp => (h p hp).symm
  set β₀ := bandChart g
  have hin : ∀ q : ℝ × Metric.sphere (0 : Space) 1, q.1 ∈ Ioo (c - δ) (c + δ) → q ∈ β₀.source ∧ β₀
      q ∈ Ψ.source := by
    intro q hq
    have h1 : q ∈ β₀.source := ⟨hband (Ioo_subset_Icc_self hq), mem_univ _⟩
    refine ⟨h1, ?_⟩
    rw [hsrc, Set.mem_ofPred_eq, Set.mem_ofPred_eq, val_bandChart h1]
    simp only [bandMap]
    simp [abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  have hfst : ∀ w ∈ Ψ.source, |((isDefining_profileFun g ∅).val w).1 0 - c| < δ := fun w hw => by
    rwa [hsrc] at hw
  refine ⟨β₀.trans Ψ, Set.ext fun q => ?_, Set.ext fun y => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · change q ∈ β₀.source ∧ β₀ q ∈ Ψ.source ↔ _
    refine ⟨fun hq => ⟨?_, mem_univ _⟩, fun hq => hin q hq.1⟩
    have := hfst _ hq.2
    rw [val_bandChart hq.1] at this
    simp only [bandMap] at this
    simp [abs_lt] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · change y ∈ Ψ.target ∧ Ψ.toPartialEquiv.symm y ∈ β₀.target ↔ _
    refine ⟨fun hy => by simpa [htgt] using hy.1, fun hy => ?_⟩
    have hyt : y ∈ Ψ.target := by rw [htgt]; exact hy
    have hx := abs_lt.1 (hfst _ (Ψ.toPartialEquiv.map_target hyt))
    exact ⟨hyt, hband ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · change ((isDefining_profileFun g S).val (Ψ (β₀ q))).1 0 = q.1
    have h2 : β₀ q ∈ Ψ.source := hq.2
    rw [hval _ h2, val_bandChart hq.1]
    simp [liftMap, bandMap]
  · have h2 : β₀ q ∈ Ψ.source := hq.2
    change Manifold.Orientation.PreservesAt (lineOrientation.prod (sphereOrientation 2)) _
      (Ψ ∘ β₀) q
    exact (hor _ h2).comp (preservesAt_bandChart g hq.1) (Ψ.mdifferentiableAt (by simp) h2)
      (β₀.mdifferentiableAt (by simp) hq.1)

end Manifold3.GenusBound
