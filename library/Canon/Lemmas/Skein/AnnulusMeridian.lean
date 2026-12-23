/-
A ring around the standard flat annulus of Euclidean three-space.
-/
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.PlanarAnnuli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CoveringMap

/-!
# A ring around the standard flat annulus

The band `|y| ≤ 1/4` over the circle of radius `1` about `(3/2, 0, 0)` in the plane `y = 0` of
`ℝ³` misses the standard flat annulus and links it once: the two form a Hopf link.  The function
`Skein.ringFunction` vanishes only on the core of the ring and has no continuous logarithm along
the core of the annulus.

## Main definitions and statements

* `Skein.annulusRing`, `Skein.annulusWithRing`: the ring, and the ring with the annulus.
* `Skein.not_exists_log_ringFunction`: the core of the annulus winds around the ring.
* `Skein.not_disjoint_annulusRing_of_subset`: an embedded cube containing the annulus meets the
  ring.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The linear embedding of the plane `ℂ` as the plane `z = 0` of `ℝ³`. -/
def ringPlaneIncl : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun r z => by ext i; fin_cases i <;> simp }

/-- The coordinates of `ringPlaneIncl`. -/
theorem ringPlaneIncl_apply (z : ℂ) : ringPlaneIncl z = !₂[z.re, z.im, 0] := rfl

/-- The inclusion of the plane is injective. -/
theorem injective_ringPlaneIncl : Function.Injective ringPlaneIncl := fun z w h => by
  rw [ringPlaneIncl_apply, ringPlaneIncl_apply] at h
  exact Complex.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h)

/-- The linear map of `ℂ × ℝ` onto `ℝ³` which stands the plane upright and shrinks the line by
`1/4`. -/
def uprightMap : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x.1.re, x.2 / 4, x.1.im]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp; ring }

/-- The map carrying the cylinder over the unit circle to the ring. -/
def ringMap (x : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2, 0, 0] + uprightMap x

/-- The coordinates of `ringMap`. -/
theorem ringMap_apply (x : ℂ × ℝ) : ringMap x = !₂[3 / 2 + x.1.re, x.2 / 4, x.1.im] := by
  rw [ringMap, show uprightMap x = !₂[x.1.re, x.2 / 4, x.1.im] from rfl]
  ext i
  fin_cases i <;> simp

/-- The map `uprightMap` is injective. -/
theorem injective_uprightMap : Function.Injective uprightMap := fun x y h => by
  have h' : (!₂[x.1.re, x.2 / 4, x.1.im] : EuclideanSpace ℝ (Fin 3)) =
      !₂[y.1.re, y.2 / 4, y.1.im] := h
  refine Prod.ext (Complex.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h')
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h')) ?_
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'

/-- The band of the standard flat annulus, in the coordinates of `ℝ³`. -/
theorem isBandFamily_flatAnnulusBand :
    IsBandFamily (𝓡 3)
      (fun (_ : Fin 1) (p : ℝ × ℝ) => ringPlaneIncl (PlanarAnnuli.annulusBand 0 1 2 p)) :=
  (PlanarAnnuli.isBandFamily_annuli (n := 1) (c := fun _ => 0) (ρ₁ := fun _ => 1)
    (ρ₂ := fun _ => 2) (fun _ => one_pos) (fun _ => by norm_num)
    (fun i j _ _ _ _ _ => Subsingleton.elim i j)).comp_of_injOn (J := 𝓡 3)
    ringPlaneIncl.contDiff.contMDiff injective_ringPlaneIncl.injOn
    (fun x _ => by
      rw [mfderiv_eq_fderiv, ringPlaneIncl.fderiv]
      exact injective_ringPlaneIncl)
    fun x _ => BoundarylessManifold.isInteriorPoint

/-- The band of the standard flat annulus sweeps out the annulus. -/
theorem bandSet_flatAnnulusBand :
    bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => ringPlaneIncl (PlanarAnnuli.annulusBand 0 1 2 p)) =
      {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} := by
  have h := PlanarAnnuli.image_annulusBand 0 (one_pos : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  ext p
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := h.subset (mem_image_of_mem _ (mk_mem_prod (mem_univ s) (abs_le.1 ht)))
    rw [sub_zero] at h1 h2
    have e := Complex.sq_norm (PlanarAnnuli.annulusBand 0 1 2 (s, t))
    rw [Complex.normSq_apply] at e
    simp only [mem_ofPred_eq, ringPlaneIncl_apply]
    refine ⟨by simp, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨hz, hlo, hhi⟩
    set z : ℂ := ⟨p 0, p 1⟩ with hzdef
    have e : ‖z‖ ^ 2 = p 0 * p 0 + p 1 * p 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzdef]
    have h0 := norm_nonneg z
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := h.ge (show z ∈ {w : ℂ | 1 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 2} from
      ⟨by rw [sub_zero]; nlinarith, by rw [sub_zero]; nlinarith⟩)
    refine ⟨0, s, t, abs_le.2 ht, ?_⟩
    simp only [hst, ringPlaneIncl_apply]
    ext i
    fin_cases i <;> simp [hzdef, hz]

/-- The band of the ring is an embedded annulus. -/
theorem isBandFamily_annulusRing :
    IsBandFamily (𝓡 3) (fun (_ : Fin 1) (p : ℝ × ℝ) => ringMap (CircleBand.band p)) :=
  CircleBand.isBandFamily_band.comp_of_injOn (J := 𝓡 3)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_const.add uprightMap.contDiff).contMDiff)
    ((add_right_injective _).comp injective_uprightMap).injOn
    (fun x _ => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv,
        show ringMap = fun y => !₂[3 / 2, 0, 0] + uprightMap y from rfl,
        (uprightMap.hasFDerivAt.const_add _).fderiv]
      exact injective_uprightMap)
    fun x _ => BoundarylessManifold.isInteriorPoint

/-- The ring around the standard flat annulus, as a framed link. -/
def annulusRing : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  carrier := bandSet fun (_ : Fin 1) (p : ℝ × ℝ) => ringMap (CircleBand.band p)
  exists_bands := ⟨1, _, isBandFamily_annulusRing, rfl⟩

/-- The points of the ring. -/
theorem mem_annulusRing (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ (annulusRing : Set (EuclideanSpace ℝ (Fin 3))) ↔ ∃ s t : ℝ, |t| ≤ 1 ∧
      q 0 = 3 / 2 + Real.cos (2 * Real.pi * s) ∧ q 1 = t / 4 ∧
        q 2 = Real.sin (2 * Real.pi * s) := by
  have e : ∀ s t : ℝ, ringMap (CircleBand.band (s, t)) =
      !₂[3 / 2 + Real.cos (2 * Real.pi * s), t / 4, Real.sin (2 * Real.pi * s)] := fun s t => by
    rw [CircleBand.band_apply, ringMap_apply]
    simp [CircleBand.curve, Complex.exp_re, Complex.exp_im]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨s, t, ht, by simp [e], by simp [e], by simp [e]⟩
  · rintro ⟨s, t, ht, h0, h1, h2⟩
    refine ⟨0, s, t, ht, ?_⟩
    change ringMap (CircleBand.band (s, t)) = q
    rw [e]
    ext i
    fin_cases i <;> simp [h0, h1, h2]

/-- The ring misses the standard flat annulus, written out in coordinates. -/
theorem disjoint_annulusRing :
    Disjoint (annulusRing : Set (EuclideanSpace ℝ (Fin 3)))
      {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} := by
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨s, t, ht, h0, h1, h2⟩ := (mem_annulusRing q).1 hq
  obtain ⟨hz, hlo, hhi⟩ := hq'
  have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [h2] at hz
  rw [hz] at hc
  rw [abs_le] at ht
  rw [h0, h1] at hlo hhi
  have : Real.cos (2 * Real.pi * s) = 1 ∨ Real.cos (2 * Real.pi * s) = -1 := by
    have : (Real.cos (2 * Real.pi * s) - 1) * (Real.cos (2 * Real.pi * s) + 1) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h <;> rw [h] at hlo hhi <;> nlinarith

/-- The band of the standard flat annulus together with the band of the ring is a family of
bands. -/
theorem isBandFamily_annulusWithRing :
    IsBandFamily (𝓡 3) (Fin.append (fun (_ : Fin 1) (p : ℝ × ℝ) => ringPlaneIncl (PlanarAnnuli.annulusBand 0 1 2 p))
      (fun (_ : Fin 1) (p : ℝ × ℝ) => ringMap (CircleBand.band p))) :=
  isBandFamily_flatAnnulusBand.append isBandFamily_annulusRing (by
    rw [bandSet_flatAnnulusBand]
    exact disjoint_annulusRing.symm)

/-- The standard flat annulus together with the ring: a Hopf link. -/
def annulusWithRing : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  carrier := bandSet (Fin.append (fun (_ : Fin 1) (p : ℝ × ℝ) => ringPlaneIncl (PlanarAnnuli.annulusBand 0 1 2 p))
    (fun (_ : Fin 1) (p : ℝ × ℝ) => ringMap (CircleBand.band p)))
  exists_bands := ⟨_, _, isBandFamily_annulusWithRing, rfl⟩

/-- The carrier of the annulus with the ring. -/
theorem coe_annulusWithRing :
    (annulusWithRing : Set (EuclideanSpace ℝ (Fin 3))) =
      {p | p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} ∪
        (annulusRing : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [show (annulusWithRing : Set (EuclideanSpace ℝ (Fin 3))) = bandSet _ from rfl,
    bandSet_append, bandSet_flatAnnulusBand]
  rfl

/-- A continuous function on `ℝ³` vanishing only on the core of the ring. -/
def ringFunction (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(p 0 - 3 / 2) ^ 2 + p 2 ^ 2 - 1, p 1⟩

/-- The function `ringFunction` is continuous. -/
theorem continuous_ringFunction : Continuous ringFunction :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
      ((p 0 - 3 / 2) ^ 2 + p 2 ^ 2 - 1, p 1) by fun_prop)

/-- The function vanishes only on the ring. -/
theorem ringFunction_ne_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ (annulusRing : Set (EuclideanSpace ℝ (Fin 3)))) : ringFunction p ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [ringFunction, Complex.zero_re, Complex.zero_im] at hre him
  set z : ℂ := ⟨p 0 - 3 / 2, p 2⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hz,
      show (p 0 - 3 / 2) * (p 0 - 3 / 2) + p 2 * p 2 = 1 by linarith, Real.sqrt_one]
  have e0 := Complex.norm_mul_cos_arg z
  have e1 := Complex.norm_mul_sin_arg z
  rw [hn, one_mul] at e0 e1
  have e : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp
  refine hp ((mem_annulusRing p).2 ⟨Complex.arg z / (2 * Real.pi), 0, by simp, ?_, ?_, ?_⟩)
  · rw [e, e0, hz]
    ring
  · rw [him]
    ring
  · rw [e, e1, hz]

/-- The core circle of the standard flat annulus. -/
def ringLoopCore (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 * Real.cos θ, 3 / 2 * Real.sin θ, 0]

/-- **The annulus winds around the ring.**  No continuous logarithm of `ringFunction` along the
core circle of the annulus takes the same value at `-π` and at `π`. -/
theorem not_exists_log_ringFunction :
    ¬∃ l : ℝ → ℂ, Continuous l ∧
      (∀ θ ∈ Icc (-Real.pi) Real.pi, Complex.exp (l θ) = ringFunction (ringLoopCore θ)) ∧
      l (-Real.pi) = l Real.pi := by
  rintro ⟨l, hl, hexp, hper⟩
  have hpi := Real.pi_pos
  have him : ∀ θ, (ringFunction (ringLoopCore θ)).im = 3 / 2 * Real.sin θ := fun θ => by
    simp [ringFunction, ringLoopCore]
  have hends : (ringFunction (ringLoopCore Real.pi)) = (8 : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [ringFunction, ringLoopCore]
    norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hexp Real.pi ⟨by linarith, le_rfl⟩).trans
      (hends.trans (Complex.exp_log (by norm_num : (8 : ℂ) ≠ 0)).symm))
  have hlog : (Complex.log (8 : ℂ)).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    norm_num
  set m : ℝ → ℝ := fun θ => (l θ).im - k * (2 * Real.pi) with hm
  have hmc : Continuous m := (Complex.continuous_im.comp hl).sub continuous_const
  have h0 : m Real.pi = 0 := by
    simp [hm, hk, hlog]
  have h0' : m (-Real.pi) = 0 := by
    simp only [hm, hper]
    exact h0
  have hsin : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      Real.exp (l θ).re * Real.sin (m θ) = 3 / 2 * Real.sin θ := fun θ hθ => by
    rw [← him θ, ← hexp θ hθ, Complex.exp_im, hm, Real.sin_sub_int_mul_two_pi]
  have hmid : Real.exp (l 0).re * Real.cos (m 0) = -1 := by
    have h := congrArg Complex.re (hexp 0 ⟨by linarith, hpi.le⟩)
    rw [Complex.exp_re] at h
    simp only [hm, Real.cos_sub_int_mul_two_pi, h]
    simp [ringFunction, ringLoopCore]
  rcases le_total (Real.pi / 2) (m 0) with hge | hle
  · obtain ⟨θ, hθ, hv⟩ := intermediate_value_Icc (by linarith : -Real.pi ≤ 0) hmc.continuousOn
      (show Real.pi / 2 ∈ Icc (m (-Real.pi)) (m 0) from ⟨by rw [h0']; linarith, hge⟩)
    have h := hsin θ ⟨hθ.1, by linarith [hθ.2]⟩
    rw [hv, Real.sin_pi_div_two, mul_one] at h
    nlinarith [Real.exp_pos (l θ).re,
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1]
  rcases le_total (m 0) (-(Real.pi / 2)) with hle' | hge'
  · obtain ⟨θ, hθ, hv⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ Real.pi) hmc.continuousOn
      (show -(Real.pi / 2) ∈ Icc (m 0) (m Real.pi) from ⟨hle', by rw [h0]; linarith⟩)
    have h := hsin θ ⟨by linarith [hθ.1], hθ.2⟩
    rw [hv, Real.sin_neg, Real.sin_pi_div_two] at h
    nlinarith [Real.exp_pos (l θ).re, Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2]
  nlinarith [Real.exp_pos (l 0).re,
    Real.cos_nonneg_of_mem_Icc (show m 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨hge', hle⟩)]

/-- **The ring is linked with the annulus.**  The image of the cube `|pₖ| ≤ 3` under a continuous
map injective on it meets the ring as soon as it contains the standard flat annulus. -/
theorem not_disjoint_annulusRing_of_subset
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : Continuous φ)
    (hinj : InjOn φ {p | ∀ k, |p k| ≤ 3})
    (hann : {p : EuclideanSpace ℝ (Fin 3) |
        p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} ⊆
      φ '' {p | ∀ k, |p k| ≤ 3}) :
    ¬Disjoint (φ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 3})
      (annulusRing : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hd
  set B : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ k, |p k| ≤ 3} with hB
  set co : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[max (-3) (min 3 (q 0)), max (-3) (min 3 (q 1)), max (-3) (min 3 (q 2))] with hco
  have hcoc : Continuous co := by fun_prop
  have hcom : ∀ q, co q ∈ B := fun q k => by
    rw [abs_le]
    fin_cases k <;> simp [hco]
  have hcoid : ∀ q ∈ B, co q = q := fun q hq => by
    ext k
    have h := abs_le.1 (hq k)
    fin_cases k <;> simp [hco] at h ⊢ <;> simp [h.1, h.2]
  set g : EuclideanSpace ℝ (Fin 3) → ℂ := fun q => ringFunction (φ (co q)) with hg
  have hgc : Continuous g := continuous_ringFunction.comp (hφ.comp hcoc)
  have hg0 : ∀ q, g q ≠ 0 := fun q =>
    ringFunction_ne_zero (disjoint_left.1 hd (mem_image_of_mem _ (hcom q)))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ (a₀ := 0) (Complex.exp_log (hg0 0)) hg0
  have : CompactSpace B := by
    refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
    · simp only [hB, ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 9)).subset
        fun q hq => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have a0 := abs_le.1 (hq 0)
      have a1 := abs_le.1 (hq 1)
      have a2 := abs_le.1 (hq 2)
      exact ⟨by norm_num, by nlinarith⟩
  set eqv : B ≃ φ '' B := Set.BijOn.equiv φ hinj.bijOn_image with heqv
  have heqc : Continuous eqv := (hφ.comp continuous_subtype_val).subtype_mk _
  set hom := heqc.homeoOfEquivCompactToT2
  have hcore : ∀ θ, ringLoopCore θ ∈ φ '' B := fun θ => by
    refine hann ⟨by simp [ringLoopCore], ?_, ?_⟩ <;>
      simp [ringLoopCore] <;> nlinarith [Real.sin_sq_add_cos_sq θ]
  set σ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => (hom.symm ⟨ringLoopCore θ, hcore θ⟩).1 with hσ
  have hcorec : Continuous ringLoopCore := by unfold ringLoopCore; fun_prop
  have hσc : Continuous σ :=
    continuous_subtype_val.comp (hom.symm.continuous.comp (hcorec.subtype_mk _))
  have hσP : ∀ θ, φ (σ θ) = ringLoopCore θ := fun θ =>
    congrArg Subtype.val (hom.apply_symm_apply ⟨ringLoopCore θ, hcore θ⟩)
  refine not_exists_log_ringFunction ⟨fun θ => l (σ θ), l.continuous.comp hσc, fun θ _ => ?_, ?_⟩
  · rw [show Complex.exp (l (σ θ)) = g (σ θ) from congrFun hl _, hg]
    simp only
    rw [hcoid _ (Subtype.coe_prop _), hσP]
  · have e : ringLoopCore (-Real.pi) = ringLoopCore Real.pi := by simp [ringLoopCore]
    have h : σ (-Real.pi) = σ Real.pi := hinj (Subtype.coe_prop _) (Subtype.coe_prop _)
      (by rw [hσP, hσP, e])
    show l (σ (-Real.pi)) = l (σ Real.pi)
    rw [h]

/-- The standard flat annulus lies in the cube `|pₖ| ≤ 3`. -/
theorem annulus_subset_cube :
    {p : EuclideanSpace ℝ (Fin 3) |
        p 2 = 0 ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4} ⊆
      {p | ∀ k, |p k| ≤ 3} := fun p hp k => by
  obtain ⟨hz, -, h4⟩ := hp
  rw [abs_le]
  fin_cases k <;> constructor <;> simp <;> nlinarith

end Skein
