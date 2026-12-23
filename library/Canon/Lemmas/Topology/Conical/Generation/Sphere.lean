/-
The spheres about the origin of a chart: adding a ball of a chart to a set glued from basics.
-/
import Canon.Lemmas.Topology.Conical.Generation.Band
import Canon.Lemmas.Topology.Conical.Generation.PolarEmbedding

/-!
# Spheres in a chart

In a chart the points at distance between `1` and `3` from the origin form a cylinder on the sphere
of radius `2`, whose slice charts are stereographic projections of the sphere.  So, if every open
subset of a set `A` and of the range of a chart is glued from basics, so is every open subset of
the union of `A` with the unit ball of the chart.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_subset_union_ball`.
-/

open Set Filter OpenPartialHomeomorph
open scoped NNReal

noncomputable section

namespace Topology

namespace Conical

section

variable {E : Type} [NormedAddCommGroup E]

/-- The distance to the origin of a pair of a point and a radius. -/
def radialNorm (z : E × ℝ) : ℝ :=
  Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2)

theorem continuous_radialNorm : Continuous (radialNorm : E × ℝ → ℝ) :=
  Real.continuous_sqrt.comp ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2))

variable [NormedSpace ℝ E] {X : Type}

/-- The dilation of a basic by a factor, about the origin of its cone-locus. -/
def dilate (s : ℝ) (z : E × OpenCone X) : E × OpenCone X :=
  (s • z.1, OpenCone.scale (Real.toNNReal s) z.2)

theorem radialNorm_dilate {s : ℝ} (hs : 0 ≤ s) (z : E × OpenCone X) :
    radialNorm (polarCoord (dilate s z)) = s * radialNorm (polarCoord z) := by
  show Real.sqrt (‖s • z.1‖ ^ 2 + ((OpenCone.radius (OpenCone.scale _ z.2) : ℝ≥0) : ℝ) ^ 2) =
    s * Real.sqrt (‖z.1‖ ^ 2 + (OpenCone.radius z.2 : ℝ) ^ 2)
  rw [OpenCone.radius_scale, NNReal.coe_mul, Real.coe_toNNReal _ hs, norm_smul,
    Real.norm_of_nonneg hs, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg s),
    Real.sqrt_sq hs]

theorem dilate_dilate {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (z : E × OpenCone X) :
    dilate s (dilate t z) = dilate (s * t) z := by
  simp only [dilate, smul_smul, OpenCone.scale_scale, Real.toNNReal_mul hs]

theorem dilate_one (z : E × OpenCone X) : dilate 1 z = z := by
  simp [dilate, OpenCone.scale_one]

theorem continuous_dilate₂ [TopologicalSpace X] [CompactSpace X] :
    Continuous fun z : ℝ × E × OpenCone X => dilate z.1 z.2 :=
  (continuous_fst.smul continuous_snd.fst).prodMk
    (continuous_scale₂.comp ((continuous_real_toNNReal.comp continuous_fst).prodMk
      continuous_snd.snd))

end

variable {n : ℕ}

theorem norm_sq_headTail (q : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖q‖ ^ 2 = (headTail n q).1 ^ 2 + ‖(headTail n q).2‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, headTail_apply, sq_abs]

/-- The denominator of the inverse stereographic projection. -/
def stereoDen (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : ℝ :=
  ‖(headTail n z.1).2‖ ^ 2 + z.2 ^ 2 + 1

/-- The dilation factor of the inverse stereographic projection followed by the collar. -/
def stereoFactor (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : ℝ :=
  (2 + univUnitBall (headTail n z.1).1) / stereoDen z

/-- The collar of the sphere of radius `2` read by the stereographic projection from the pole
`ε`: the first coordinate is that of the line. -/
def stereoPoint (ε : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (headTail n).symm
    (ε * (stereoFactor z * (stereoDen z - 2)), (2 * stereoFactor z) • (headTail n z.1).2)

/-- The shell between the radii `1` and `3` without the ray to the pole `ε`. -/
def stereoDomain (n : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  {y | (1 < radialNorm y ∧ radialNorm y < 3) ∧ ε * (headTail n y.1).1 < radialNorm y}

/-- The inverse of `stereoPoint`. -/
def stereoPreimage (ε : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (headTail n).symm ((univUnitBall (E := ℝ)).symm (radialNorm y - 2),
    (radialNorm y - ε * (headTail n y.1).1)⁻¹ • (headTail n y.1).2)

theorem stereoDen_pos (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : 0 < stereoDen z := by
  rw [stereoDen]
  positivity

theorem stereoFactor_pos (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : 0 < stereoFactor z :=
  div_pos (by linarith [(univUnitBall_mem_Ioo (headTail n z.1).1).1]) (stereoDen_pos z)

theorem radialNorm_stereoPoint {ε : ℝ} (hε : ε * ε = 1)
    (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    radialNorm (stereoPoint ε z, 2 * stereoFactor z * z.2) =
      2 + univUnitBall (headTail n z.1).1 := by
  have hD := stereoDen_pos z
  have hm := stereoFactor_pos z
  have hN : stereoFactor z * stereoDen z = 2 + univUnitBall (headTail n z.1).1 :=
    div_mul_cancel₀ _ hD.ne'
  rw [← hN, radialNorm, norm_sq_headTail, stereoPoint, ContinuousLinearEquiv.apply_symm_apply,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (by positivity))
  have hden : stereoDen z = ‖(headTail n z.1).2‖ ^ 2 + z.2 ^ 2 + 1 := rfl
  generalize stereoFactor z = m
  simp only [mul_pow]
  rw [show ε ^ 2 = 1 from (pow_two ε).trans hε, hden]
  ring

/-- The stereographic projection from a pole is inverse to the collar of the sphere. -/
theorem isPolarInverse_stereo {ε : ℝ} (hε : ε * ε = 1) :
    IsPolarInverse (stereoPoint (n := n) ε) (fun z => 2 * stereoFactor z) (stereoDomain n ε)
      (stereoPreimage ε) (fun y => (radialNorm y - ε * (headTail n y.1).1)⁻¹) := by
  have hhead : ContDiff ℝ (⊤ : ℕ∞) fun z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
      (headTail n z.1).1 := ((headTail n).contDiff.comp contDiff_fst).fst
  have htail : ContDiff ℝ (⊤ : ℕ∞) fun z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
      (headTail n z.1).2 := ((headTail n).contDiff.comp contDiff_fst).snd
  have hden : ContDiff ℝ (⊤ : ℕ∞) (stereoDen (n := n)) :=
    (((contDiff_norm_sq ℝ).comp htail).add (contDiff_snd.pow 2)).add contDiff_const
  have hfac : ContDiff ℝ (⊤ : ℕ∞) (stereoFactor (n := n)) :=
    (contDiff_const.add (contDiff_univUnitBall.comp hhead)).div hden fun z => (stereoDen_pos z).ne'
  have hN : ContDiffOn ℝ (⊤ : ℕ∞) radialNorm (stereoDomain n ε) :=
    (((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)).contDiffOn.sqrt
      fun y hy h => by
        have h1 : (1 : ℝ) < Real.sqrt (‖y.1‖ ^ 2 + y.2 ^ 2) := hy.1.1
        rw [show ‖y.1‖ ^ 2 + y.2 ^ 2 = 0 from h, Real.sqrt_zero] at h1
        linarith
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
      (radialNorm y - ε * (headTail n y.1).1)⁻¹) (stereoDomain n ε) :=
    (hN.sub (contDiff_const.mul hhead).contDiffOn).inv fun y hy => (sub_pos.2 hy.2).ne'
  have hball : MapsTo (fun y => radialNorm y - 2) (stereoDomain n ε)
      (Metric.ball (0 : ℝ) 1) := fun y hy => by
    rw [Real.ball_zero_eq_Ioo]
    exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  have key : ∀ z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ,
      radialNorm (stereoPoint ε z, 2 * stereoFactor z * z.2) -
        ε * (headTail n (stereoPoint ε z)).1 = 2 * stereoFactor z := fun z => by
    have hval : stereoFactor z * stereoDen z = 2 + univUnitBall (headTail n z.1).1 :=
      div_mul_cancel₀ _ (stereoDen_pos z).ne'
    rw [radialNorm_stereoPoint hε, stereoPoint, ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc,
      hε, one_mul, ← hval]
    ring
  refine ⟨(((isOpen_Ioi.preimage continuous_radialNorm).inter
      (isOpen_Iio.preimage continuous_radialNorm)).inter
      (isOpen_lt (continuous_const.mul hhead.continuous) continuous_radialNorm)), ?_,
    contDiff_const.mul hfac, ?_, hd, fun z => mul_pos two_pos (stereoFactor_pos z),
    fun y hy => inv_pos.2 (sub_pos.2 hy.2), fun z _ => ?_, fun z _ => ⟨?_, ?_⟩, fun y hy _ => ?_⟩
  · exact (headTail n).symm.contDiff.comp
      ((contDiff_const.mul (hfac.mul (hden.sub contDiff_const))).prodMk
        ((contDiff_const.mul hfac).smul htail))
  · exact (headTail n).symm.contDiff.comp_contDiffOn
      ((contDiffOn_univUnitBall_symm.comp (hN.sub contDiffOn_const) hball).prodMk
        (hd.smul htail.contDiffOn))
  · have h := univUnitBall_mem_Ioo (headTail n z.1).1
    refine ⟨⟨?_, ?_⟩, sub_pos.1 ((key z).symm ▸ mul_pos two_pos (stereoFactor_pos z))⟩ <;>
      rw [radialNorm_stereoPoint hε] <;> linarith [h.1, h.2]
  · show (headTail n).symm (_, _) = _
    rw [key, radialNorm_stereoPoint hε, add_sub_cancel_left,
      (univUnitBall (E := ℝ)).left_inv (mem_univ _)]
    rw [stereoPoint, ContinuousLinearEquiv.apply_symm_apply,
      inv_smul_smul₀ (mul_pos two_pos (stereoFactor_pos z)).ne', Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply]
  · show (_)⁻¹ * _ = _
    rw [key, inv_mul_cancel₀ (mul_pos two_pos (stereoFactor_pos z)).ne']
  · have hN2 : radialNorm y - 2 ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
    have hd0 : 0 < radialNorm y - ε * (headTail n y.1).1 := sub_pos.2 hy.2
    have hsq : radialNorm y ^ 2 =
        (headTail n y.1).1 ^ 2 + ‖(headTail n y.1).2‖ ^ 2 + y.2 ^ 2 := by
      rw [radialNorm, Real.sq_sqrt (by positivity), norm_sq_headTail]
    have hDen : stereoDen (stereoPreimage ε y,
        (radialNorm y - ε * (headTail n y.1).1)⁻¹ * y.2) =
        2 * radialNorm y / (radialNorm y - ε * (headTail n y.1).1) := by
      rw [stereoDen, stereoPreimage, ContinuousLinearEquiv.apply_symm_apply, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, mul_pow]
      field_simp
      linear_combination (-1 : ℝ) * hsq + (headTail n y.1).1 ^ 2 * hε
    have hfac' : stereoFactor (stereoPreimage ε y,
        (radialNorm y - ε * (headTail n y.1).1)⁻¹ * y.2) =
        (radialNorm y - ε * (headTail n y.1).1) / 2 := by
      have : (0 : ℝ) < radialNorm y := lt_trans one_pos hy.1.1
      rw [stereoFactor, hDen, stereoPreimage, ContinuousLinearEquiv.apply_symm_apply,
        univUnitBall_symm_apply_of_mem hN2, add_sub_cancel]
      field_simp
    refine ⟨?_, ?_⟩
    · rw [stereoPoint, hfac', hDen, stereoPreimage, ContinuousLinearEquiv.apply_symm_apply,
        smul_smul, mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel₀ hd0.ne', one_smul]
      refine ((headTail n).symm_apply_eq).2 (Prod.ext ?_ rfl)
      show ε * _ = _
      field_simp
      linear_combination (headTail n y.1).1 * hε
    · show 2 * _ * _ = _
      rw [hfac', mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel₀ hd0.ne']

/-- The first coordinate of a vector is at most its length, and attains it for one sign only. -/
theorem exists_sign_lt_radialNorm {y : EuclideanSpace ℝ (Fin (n + 1)) × ℝ}
    (hy : 0 < radialNorm y) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ε * (headTail n y.1).1 < radialNorm y := by
  rcases le_or_gt (headTail n y.1).1 0 with h | h
  · exact ⟨1, one_mul 1, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

/-- A map into the slice is an open embedding if its product with the line is one into the
cylinder. -/
theorem isOpenEmbedding_of_prod {A B P : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace P] {M : ℝ × B → P} {e : A → B} (hM : Continuous M)
    (hMi : Function.Injective M) (he : Continuous e)
    (h : IsOpenEmbedding fun z : ℝ × A => M (z.1, e z.2)) : IsOpenEmbedding e := by
  refine .of_continuous_injective_isOpenMap he (fun a b hab => ?_) fun W hW => ?_
  · exact congrArg Prod.snd (h.injective (a₁ := ((0 : ℝ), a)) (a₂ := ((0 : ℝ), b))
      (show M ((0 : ℝ), e a) = M (0, e b) by rw [hab]))
  · have : e '' W = (fun b => M ((0 : ℝ), b)) ⁻¹'
        ((fun z : ℝ × A => M (z.1, e z.2)) '' (univ ×ˢ W)) := by
      ext b
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨((0 : ℝ), a), ⟨trivial, ha⟩, rfl⟩
      · rintro ⟨⟨t, a⟩, ⟨-, ha⟩, he⟩
        exact ⟨a, ha, congrArg Prod.snd (hMi he)⟩
    rw [this]
    exact (h.isOpenMap _ (isOpen_univ.prod hW)).preimage
      (hM.comp (continuous_const.prodMk continuous_id))

/-- The dilations of the sphere of radius `2` are a cylinder: the shell between the radii `1` and
`3`. -/
theorem isOpenEmbedding_dilate_sphere {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ} :
    IsOpenEmbedding (fun x : ℝ × {z : EuclideanSpace ℝ (Fin k) × OpenCone X //
        radialNorm (polarCoord z) = 2} => dilate ((2 + univUnitBall x.1) / 2) x.2.1) ∧
      range (fun x : ℝ × {z : EuclideanSpace ℝ (Fin k) × OpenCone X //
        radialNorm (polarCoord z) = 2} => dilate ((2 + univUnitBall x.1) / 2) x.2.1) =
        {z | radialNorm (polarCoord z) ∈ Ioo (1 : ℝ) 3} := by
  let S := {z : EuclideanSpace ℝ (Fin k) × OpenCone X // radialNorm (polarCoord z) = 2}
  let B : Set (EuclideanSpace ℝ (Fin k) × OpenCone X) :=
    {z | radialNorm (polarCoord z) ∈ Ioo (1 : ℝ) 3}
  have hN : Continuous fun z : EuclideanSpace ℝ (Fin k) × OpenCone X =>
      radialNorm (polarCoord z) := continuous_radialNorm.comp continuous_polarCoord
  have hpos : ∀ t : ℝ, 0 < (2 + univUnitBall t) / 2 := fun t => by
    linarith [(univUnitBall_mem_Ioo t).1]
  have hmem : ∀ x : ℝ × S, dilate ((2 + univUnitBall x.1) / 2) x.2.1 ∈ B := fun x => by
    have := univUnitBall_mem_Ioo x.1
    show radialNorm _ ∈ Ioo (1 : ℝ) 3
    rw [radialNorm_dilate (hpos x.1).le, x.2.2]
    constructor <;> linarith [this.1, this.2]
  have hB : ∀ z : B, radialNorm (polarCoord z.1) - 2 ∈ Ioo (-1 : ℝ) 1 := fun z =>
    ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
  have hsph : ∀ z : B, radialNorm (polarCoord (dilate (2 / radialNorm (polarCoord z.1)) z.1)) = 2 :=
    fun z => by
      have : (0 : ℝ) < radialNorm (polarCoord z.1) := lt_trans one_pos z.2.1
      rw [radialNorm_dilate (by positivity), div_mul_cancel₀ _ this.ne']
  let e : ℝ × S ≃ₜ B :=
    { toFun := fun x => ⟨_, hmem x⟩
      invFun := fun z => ((univUnitBall (E := ℝ)).symm (radialNorm (polarCoord z.1) - 2),
        ⟨_, hsph z⟩)
      left_inv := fun x => by
        have h := radialNorm_dilate (hpos x.1).le x.2.1
        rw [x.2.2, div_mul_cancel₀ _ (two_ne_zero' ℝ)] at h
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show (univUnitBall (E := ℝ)).symm _ = _
          rw [h, add_sub_cancel_left, (univUnitBall (E := ℝ)).left_inv (mem_univ _)]
        · show dilate _ (dilate _ _) = _
          have := univUnitBall_mem_Ioo x.1
          rw [h, dilate_dilate (div_nonneg zero_le_two (by linarith [this.1])),
            div_mul_div_cancel₀ (by linarith [this.1]), div_self two_ne_zero, dilate_one]
      right_inv := fun z => by
        have : (0 : ℝ) < radialNorm (polarCoord z.1) := lt_trans one_pos z.2.1
        refine Subtype.ext ?_
        show dilate _ (dilate _ _) = _
        rw [univUnitBall_symm_apply_of_mem (hB z), add_sub_cancel, dilate_dilate (by positivity),
          div_mul_div_cancel₀ two_ne_zero, div_self this.ne', dilate_one]
      continuous_toFun := Continuous.subtype_mk (continuous_dilate₂.comp
        (((continuous_const.add (contDiff_univUnitBall.continuous (n := 0) |>.comp continuous_fst)
          ).div_const 2).prodMk (continuous_subtype_val.comp continuous_snd))) _
      continuous_invFun := ((univUnitBall (E := ℝ)).continuousOn_symm.comp_continuous
        ((hN.comp continuous_subtype_val).sub continuous_const) fun z => by
          rw [show (univUnitBall (E := ℝ)).target = Metric.ball 0 1 from rfl, Real.ball_zero_eq_Ioo]
          exact hB z).prodMk (Continuous.subtype_mk (continuous_dilate₂.comp
            ((continuous_const.div (hN.comp continuous_subtype_val) fun z =>
              (lt_trans one_pos z.2.1).ne').prodMk continuous_subtype_val)) _) }
  refine ⟨(isOpen_Ioo.preimage hN).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  exact (range_comp Subtype.val e).trans (by rw [e.surjective.range_eq, image_univ,
    Subtype.range_coe])

end Conical

namespace ConicallySmoothStratifiedSpace

open Conical

variable {X : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)

include hφ in
/-- The collar of the sphere of radius `2` of a chart has slice charts. -/
theorem exists_isSliceChart_sphere
    (h : {z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier //
      radialNorm (polarCoord z) = 2}) :
    ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier →
        {z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier //
          radialNorm (polarCoord z) = 2}),
      X.IsSliceChart (fun x => φ.map (dilate ((2 + univUnitBall x.1) / 2) x.2.1)) n L a σ ∧
        h ∈ range σ := by
  have := X.str.compactSpace_link hφ
  obtain ⟨k, L, a, f⟩ := φ
  obtain ⟨hM, -⟩ := isOpenEmbedding_dilate_sphere (X := L.carrier) (k := k)
  cases k with
  | zero =>
    have hO : IsOpen (univ : Set (EuclideanSpace ℝ (Fin 0))) := isOpen_univ
    let θ : OpenPartialHomeomorph ℝ ℝ := ((univUnitBall (E := ℝ)).trans
      (Homeomorph.addLeft (2 : ℝ)).toOpenPartialHomeomorph).trans Real.expPartialHomeomorph.symm
    have hpos : ∀ t : ℝ, 0 < 2 + univUnitBall t := fun t => by
      linarith [(univUnitBall_mem_Ioo t).1]
    have hθ : θ.source = univ := eq_univ_of_forall fun t => ⟨⟨mem_univ t, trivial⟩, hpos t⟩
    have hθs : IsSmoothPartialDiffeo θ :=
      ((IsSmoothPartialDiffeo.trans ⟨contDiff_univUnitBall.contDiffOn,
        contDiffOn_univUnitBall_symm⟩ ⟨(contDiff_const.add contDiff_id).contDiffOn,
          (contDiff_const.add contDiff_id).contDiffOn⟩)).trans (IsSmoothPartialDiffeo.symm
            ⟨Real.contDiff_exp.contDiffOn,
              Real.contDiffOn_log.mono fun x hx => ne_of_gt (show (0 : ℝ) < x from hx)⟩)
    have hsph : ∀ y : L.carrier,
        radialNorm (polarCoord ((0 : EuclideanSpace ℝ (Fin 0)), OpenCone.mk 2 y)) = 2 :=
      fun y => by simp [radialNorm, polarCoord]
    let e : ↥(univ : Set (EuclideanSpace ℝ (Fin 0))) × L.carrier →
        {z : EuclideanSpace ℝ (Fin 0) × OpenCone L.carrier // radialNorm (polarCoord z) = 2} :=
      fun w => ⟨(0, OpenCone.mk 2 w.2), hsph w.2⟩
    have hMe : ∀ (t : ℝ) w, dilate ((2 + univUnitBall t) / 2) (e w).1 =
        (w.1.1, OpenCone.mk (Real.toNNReal (Real.exp (θ t))) w.2) := fun t w => by
      refine Prod.ext (Subsingleton.elim _ _) ?_
      show OpenCone.scale (Real.toNNReal _) (OpenCone.mk 2 w.2) = _
      rw [OpenCone.scale_mk, show Real.exp (θ t) = (2 + univUnitBall t) from Real.exp_log (hpos t)]
      congr 1
      rw [← Real.toNNReal_ofNat 2, ← Real.toNNReal_mul (by linarith [hpos t]),
        div_mul_cancel₀ _ (two_ne_zero' ℝ)]
    have he : IsOpenEmbedding e := by
      refine isOpenEmbedding_of_prod hM.continuous hM.injective
        (Continuous.subtype_mk (continuous_const.prodMk (OpenCone.continuous_mk.comp
          (continuous_const.prodMk continuous_snd))) _) ?_
      have := (hO.isOpenEmbedding_subtypeVal.prodMap (OpenCone.isOpenEmbedding_mk_exp.comp
        ((θ.isOpenEmbedding hθ).prodMap (IsOpenEmbedding.id (X := L.carrier))))).comp
        ((Homeomorph.prodAssoc ℝ _ _).symm.trans (((Homeomorph.prodComm _ _).prodCongr
          (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _))).isOpenEmbedding
      convert this using 1
      exact funext fun z => hMe z.1 z.2
    obtain ⟨⟨p, c⟩, hc⟩ := h
    obtain ⟨y, rfl⟩ : ∃ y, c = OpenCone.mk 2 y := by
      obtain rfl : p = 0 := Subsingleton.elim _ _
      have hr : (OpenCone.radius c : ℝ) = 2 := by
        simpa [radialNorm, polarCoord] using hc
      rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
      · simp at hr
      · obtain rfl : t = 2 := NNReal.eq (by simpa using hr)
        exact ⟨y, rfl⟩
    obtain ⟨n, L', b, σ, hσ, w, hw⟩ :=
      exists_isSliceChart_radial hφ hO θ hθ hθs (⟨p, trivial⟩, y)
    refine ⟨n, L', b, e ∘ σ, ⟨he.comp hσ.1, ?_⟩, w, ?_⟩
    · convert hσ.2 using 1
      refine congrArg (fun m => (⟨n + 1, L', b, m⟩ : BasicChart ConicallySmoothStructure _))
        (funext fun z => congrArg f (hMe _ _))
    · refine Subtype.ext ?_
      show ((0 : EuclideanSpace ℝ (Fin 0)), OpenCone.mk 2 (σ w).2) = (p, _)
      rw [hw]
      exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n =>
    obtain ⟨⟨q, c⟩, hc⟩ := h
    obtain ⟨ε, hε, hlt⟩ := exists_sign_lt_radialNorm (y := polarCoord (q, c)) (by rw [hc]; norm_num)
    have hP := isPolarInverse_stereo (n := n) hε
    obtain ⟨hPs, hPst⟩ := hP.isSmoothOpenEmbedding a
    let P : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone L.carrier →
        EuclideanSpace ℝ (Fin (n + 1)) × OpenCone L.carrier :=
      polarMap (stereoPoint ε) fun z => 2 * stereoFactor z
    have hN : ∀ z, radialNorm (polarCoord (P z)) = 2 + univUnitBall (headTail n z.1).1 :=
      fun z => by
        rw [polarCoord_polarMap (hP.pos _).le]
        exact radialNorm_stereoPoint hε _
    let j : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier →
        EuclideanSpace ℝ (Fin (n + 1)) × OpenCone L.carrier :=
      fun x => ((headTail n).symm (0, x.1), x.2)
    let σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier →
        {z : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone L.carrier //
          radialNorm (polarCoord z) = 2} :=
      fun x => ⟨P (j x), by rw [hN]; simp [j, univUnitBall_apply_zero]⟩
    have hMσ : ∀ z : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone L.carrier,
        dilate ((2 + univUnitBall (headTail n z.1).1) / 2) (σ ((headTail n z.1).2, z.2)).1 =
          P z := by
      intro z
      have hlam : 0 ≤ (2 + univUnitBall (headTail n z.1).1) / 2 := by
        linarith [(univUnitBall_mem_Ioo (headTail n z.1).1).1]
      let z₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
        ((headTail n).symm (0, (headTail n z.1).2), (OpenCone.radius z.2 : ℝ))
      have hden : stereoDen z₀ = stereoDen (polarCoord z) := by
        simp [stereoDen, z₀, polarCoord]
      have hfac : stereoFactor (polarCoord z) =
          (2 + univUnitBall (headTail n z.1).1) / 2 * stereoFactor z₀ := by
        have := stereoDen_pos (polarCoord z)
        rw [stereoFactor, stereoFactor, hden]
        simp [z₀, univUnitBall_apply_zero, polarCoord]
        ring
      refine Prod.ext ?_ ?_
      · show ((2 + univUnitBall (headTail n z.1).1) / 2) • stereoPoint ε z₀ =
          stereoPoint ε (polarCoord z)
        rw [stereoPoint, stereoPoint, ← map_smul, hden, hfac]
        refine congrArg _ (Prod.ext ?_ ?_)
        · simp only [Prod.smul_mk, smul_eq_mul]
          ring
        · simp only [Prod.smul_mk, smul_smul, z₀, polarCoord,
            ContinuousLinearEquiv.apply_symm_apply]
          congr 1
          ring
      · show OpenCone.scale _ (OpenCone.scale (Real.toNNReal (2 * stereoFactor z₀)) z.2) =
          OpenCone.scale (Real.toNNReal (2 * stereoFactor (polarCoord z))) z.2
        rw [OpenCone.scale_scale, ← Real.toNNReal_mul hlam, hfac]
        ring_nf
    have hσ : IsOpenEmbedding σ := by
      refine isOpenEmbedding_of_prod hM.continuous hM.injective
        ((hPs.1.continuous.comp (((headTail n).symm.continuous.comp
          (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)).subtype_mk _) ?_
      have := hPs.1.comp (((Homeomorph.prodAssoc ℝ (EuclideanSpace ℝ (Fin n))
        (OpenCone L.carrier)).symm.trans
          ((headTail n).symm.toHomeomorph.prodCongr (Homeomorph.refl _))).isOpenEmbedding)
      convert this using 1
      funext w
      have hw := hMσ ((headTail n).symm (w.1, w.2.1), w.2.2)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hw
    refine ⟨n, L, a, σ, ⟨hσ, ?_⟩, ?_⟩
    · have key := X.str.comp_mem_charts hφ (n + 1) a (X.str.compactSpace_link hφ)
        (X.str.rank_lt_of_mem hφ) P ((X.str.isStratifiedOpenEmbedding_map hφ).comp hPst) hPs
      show _ ∈ X.str.charts
      convert key using 1
      exact congrArg (fun m => (⟨n + 1, L, a, m⟩ : BasicChart ConicallySmoothStructure _))
        (funext fun z => congrArg f (hMσ z))
    · have hmem : (q, c) ∈ range P := by
        rw [show range P = _ from hP.range_eq]
        exact ⟨by rw [hc]; norm_num, hlt⟩
      obtain ⟨z, hz⟩ := hmem
      have h0 : (headTail n z.1).1 = 0 := by
        have h2 := (hN z).symm.trans ((congrArg (fun v => radialNorm (polarCoord v)) hz).trans hc)
        refine (univUnitBall (E := ℝ)).injOn (mem_univ _) (mem_univ _) ?_
        rw [univUnitBall_apply_zero]
        linarith
      refine ⟨((headTail n z.1).2, z.2), Subtype.ext (Eq.trans ?_ hz)⟩
      refine congrArg P (Prod.ext ?_ rfl)
      show (headTail n).symm _ = _
      rw [← h0, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

include hφ in
/-- If the open subsets of `A` and those of the range of a chart are glued from basics, so are the
open subsets of the union of `A` with the unit ball of the chart. -/
theorem IsGluedFromBasics.of_subset_union_ball [SecondCountableTopology X.carrier]
    (hgood : ∀ V, IsOpen V → V ⊆ range φ.map → X.IsGluedFromBasics V) {A : Set X.carrier}
    (hA : ∀ V, IsOpen V → V ⊆ A → X.IsGluedFromBasics V) {U : Set X.carrier} (hU : IsOpen U)
    (hUA : U ⊆ A ∪ φ.map '' {z | radialNorm (polarCoord z) < 1}) : X.IsGluedFromBasics U := by
  classical
  have := X.str.compactSpace_link hφ
  have hφe := X.str.isOpenEmbedding_map hφ
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hN : Continuous fun z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier =>
      radialNorm (polarCoord z) := continuous_radialNorm.comp continuous_polarCoord
  let g : X.carrier → ℝ := fun x => if x ∈ range φ.map then
    max (-1) (min 1 (radialNorm (polarCoord (Function.invFun φ.map x)) - 2)) else 1
  have hgz : ∀ z, g (φ.map z) = max (-1) (min 1 (radialNorm (polarCoord z) - 2)) := fun z => by
    simp only [g, mem_range_self, if_true, Function.leftInverse_invFun hφe.injective z]
  have hK : IsCompact {z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier |
      radialNorm (polarCoord z) ≤ 3} := by
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin φ.dim)) 3).prod
      (OpenCone.isCompact_radius_le 3)).of_isClosed_subset (isClosed_le hN continuous_const) ?_
    intro z hz
    have h := Real.sqrt_le_iff.1 (show Real.sqrt _ ≤ (3 : ℝ) from hz)
    simp only [polarCoord] at h
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg z.1, h.2, sq_nonneg (OpenCone.radius z.2 : ℝ)]
    · show OpenCone.radius z.2 ≤ 3
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [NNReal.coe_nonneg (OpenCone.radius z.2), h.2, sq_nonneg ‖z.1‖]
  have hout : ∀ x ∉ φ.map '' {z | radialNorm (polarCoord z) ≤ 3}, g x = 1 := fun x hx => by
    by_cases hr : x ∈ range φ.map
    · obtain ⟨z, rfl⟩ := hr
      rw [hgz, min_eq_left, max_eq_right (by norm_num)]
      linarith [not_le.1 fun h : radialNorm (polarCoord z) ≤ 3 => hx ⟨z, h, rfl⟩]
    · exact if_neg hr
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x => by
    by_cases hr : x ∈ range φ.map
    · obtain ⟨z, rfl⟩ := hr
      rw [← hφe.continuousAt_iff]
      exact (continuous_const.max (continuous_const.min (hN.sub continuous_const))).continuousAt
        |>.congr (Eventually.of_forall fun w => (hgz w).symm)
    · suffices h : g =ᶠ[𝓝 x] fun _ => (1 : ℝ) from continuousAt_const.congr h.symm
      filter_upwards [(hK.image hφe.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨z, _, hz⟩ => hr ⟨z, hz⟩] with w hw using hout w hw
  obtain ⟨hM, hMr⟩ := isOpenEmbedding_dilate_sphere (X := φ.link.carrier) (k := φ.dim)
  let κ := fun x : ℝ × {z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier //
    radialNorm (polarCoord z) = 2} => φ.map (dilate ((2 + univUnitBall x.1) / 2) x.2.1)
  refine IsGluedFromBasics.of_cut hg (κ := κ) (hφe.comp hM) ?_ (fun t h => ?_)
    (exists_isSliceChart_sphere hφ) (O := A ∪ φ.map '' {z | radialNorm (polarCoord z) < 1})
    (fun V hV hVs => hgood V hV fun x hx => ?_) (fun V hV hVs => hA V hV fun x hx => ?_) hU hUA
  · rw [show κ = φ.map ∘ _ from rfl, range_comp, hMr]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, hgz, min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · intro hx
      by_cases hr : x ∈ range φ.map
      · obtain ⟨z, rfl⟩ := hr
        rw [mem_preimage, hgz] at hx
        refine mem_image_of_mem _ ⟨?_, ?_⟩
        · by_contra hc
          rw [min_eq_right (by linarith [not_lt.1 hc]), max_eq_left (by linarith [not_lt.1 hc])]
            at hx
          exact lt_irrefl _ hx.1
        · by_contra hc
          rw [min_eq_left (by linarith [not_lt.1 hc]), max_eq_right (by norm_num)] at hx
          exact lt_irrefl _ hx.2
      · rw [mem_preimage, show g x = 1 from if_neg hr] at hx
        exact absurd hx.2 (lt_irrefl _)
  · have ht := univUnitBall_mem_Ioo t
    show g (φ.map _) = _
    rw [hgz, radialNorm_dilate (by linarith [ht.1]), h.2, div_mul_cancel₀ _ (two_ne_zero' ℝ),
      add_sub_cancel_left, min_eq_right ht.2.le, max_eq_right ht.1.le]
  · by_contra hr
    have := (hVs hx).2
    rw [mem_ofPred_eq, show g x = 1 from if_neg hr] at this
    exact lt_irrefl _ this
  · obtain ⟨hO, hgx⟩ := hVs hx
    refine hO.resolve_right fun ⟨z, hz, hzx⟩ => ?_
    rw [mem_ofPred_eq] at hz hgx
    rw [← hzx, hgz, min_eq_right (by linarith), max_eq_left (by linarith)] at hgx
    exact lt_irrefl _ hgx

end ConicallySmoothStratifiedSpace

end Topology
