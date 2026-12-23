/-
Tests of the monopole Floer groups over the field with two elements.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.SurfaceTimesCircle
import Canon.Lemmas.Supplements.Monopole.FieldTwo
import Canon.Lemmas.Supplements.Monopole.SphereModTwo
import Canon.Lemmas.Supplements.Monopole.UniqueModTwo
import Canon.Lemmas.Manifold.TorusSlab
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.EmptyManifold
import Canon.Lemmas.MonopoleFloer.PillowTorus
import Canon.Lemmas.MonopoleFloer.Reversal.Duality
import Canon.Lemmas.MonopoleFloer.Tower.SphereGroups
import Canon.MonopoleFloer.Count.Sanity
import Canon.MonopoleFloer.Homology
import Canon.MonopoleFloer.Perturbation.Sanity
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Manifold.Orientation.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Canon.Lemmas.MonopoleFloer.FlatTorus

/-!
# Tests of the monopole Floer groups

* The groups are defined up to isomorphism, of modules over `F₂[U]` for the “to” homology.
* They come from data that belong to no other orientation and to no other spin-c structure.
* The flat three-torus with the structure of the pillowcase field, whose class is not torsion, is
  a real example: the zero perturbation gives data without generators, so both groups vanish.
* The “to” homology of the three-sphere is an infinite tower, which `U` descends, and nothing else;
  the “from” cohomology has infinite dimension.
* The product of a closed surface of genus at least two and the circle has groups of rank one.
* Duality: the “from” cohomology is the homology of the “to” complex of the reversed manifold.
* The empty manifold has no groups.
* The “to” differential of all data has square zero and commutes with `U`.
* The groups exist, and all data give isomorphic ones: those of integral monopole homology with
  coefficients in the field with two elements.
-/

noncomputable section

namespace MonopoleFloer.Homology.Sanity

open scoped Manifold ContDiff Polynomial
open Set Manifold MeasureTheory
open InstantonFloer.Closed (EmptyThreeManifold)

universe w

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- A module isomorphic over `F₂[U]` to the “to” homology is one. -/
theorem isCheckHomologyModTwo_congr {V W : ModuleCat.{w} (ZMod 2)[X]}
    (h : IsCheckHomologyModTwo o s V) (f : V ≃ₗ[(ZMod 2)[X]] W) :
    IsCheckHomologyModTwo o s W := by
  obtain ⟨hY, e, he, u, q, hd, p, σ, hσ, ⟨g⟩⟩ := h
  exact ⟨hY, e, he, u, q, hd, p, σ, hσ, ⟨g.trans f⟩⟩

/-- A vector space isomorphic to the “from” cohomology is one. -/
theorem isHatCohomologyModTwo_congr {V W : ModuleCat.{w} (ZMod 2)}
    (h : IsHatCohomologyModTwo o s V) (f : V ≃ₗ[ZMod 2] W) :
    IsHatCohomologyModTwo o s W := by
  obtain ⟨hY, e, he, u, q, hd, ⟨g⟩⟩ := h
  exact ⟨hY, e, he, u, q, hd, ⟨g.trans f⟩⟩

section Gradient

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The perturbation of the data is regular: all critical points are non-degenerate. -/
theorem isNondegenerate_of_isFloerDatum (h : IsFloerDatum o s he u q) {c : BlownUp Y}
    (hc : IsCriticalPoint he u q c) : IsNondegenerate he u q c :=
  h.2.2.2.2.1 c hc

/-- The perturbation of the data is the gradient of a gauge invariant function: gauge
transformations do not change the connection part of the perturbed gradient. -/
theorem gradient_fst_gaugeField (h : IsFloerDatum o s he u q) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {x : Field Y} (hx : IsSmoothField x) :
    (gradient he u q (gaugeField he u g x)).1 = (gradient he u q x).1 := by
  obtain ⟨-, ⟨hu, -⟩, hus, hq, -⟩ := h
  rw [FurtherProofs.MonopoleKnot.gradient_gaugeField hq hu.2.1
    (SeibergWitten.contMDiff_direction he u hus hu.2.1) hg hx]
  rfl

/-- Where the spinor vanishes the perturbation is a coclosed one-form: it is orthogonal to the
differentials of functions. -/
theorem fieldInner_frameDeriv_eq_zero (h : IsFloerDatum o s he u q) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    fieldInner e (q (a, 0)) (fun y i => frameDeriv e i f y, 0) = 0 := by
  obtain ⟨F, hF, hd⟩ := h.2.2.2.1.exists_gradient
  have hx : IsSmoothField (a, 0) := ⟨ha, contMDiff_const⟩
  have hF' (t : ℝ) : F ((a, 0) + t • (fun y i => frameDeriv e i f y, 0)) = F (a, 0) := by
    have ht : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => -(t / 2) * f y := contMDiff_const.mul hf
    rw [← hF (fun y => Complex.exp ((-(t / 2) * f y : ℝ) * Complex.I))
      ⟨(Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).comp_contMDiff ht,
        fun y => Complex.norm_exp_ofReal_mul_I _⟩ _ hx]
    refine congrArg F (Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_))
    · have h1 := SeibergWitten.frameDeriv_expI (e := e) (ht.mdifferentiableAt (by simp) (x := y)) k
      have h2 : frameDeriv e k (fun y => -(t / 2) * f y) y = -(t / 2) * frameDeriv e k f y :=
        frameDeriv_clm_apply e k (-(t / 2) • ContinuousLinearMap.id ℝ ℝ)
          (hf.mdifferentiableAt (by simp))
      simp only [gaugeField]
      rw [h1, h2, mul_smul_comm, mul_comm Complex.I, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
      simp
      ring
    · simp [gaugeField, SeibergWitten.spinorSMul]
  refine (hd _ _ hx ⟨contMDiff_pi_space.2 fun i => contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i) hf, contMDiff_const⟩).unique ?_
  simpa only [hF'] using hasDerivAt_const (0 : ℝ) (F (a, 0))

/-- Between gauge equivalent fields the perturbation does no work, so it is orthogonal to the
segment somewhere on the way: a constant perturbation is an exact two-form. -/
theorem exists_fieldInner_segment_eq_zero (h : IsFloerDatum o s he u q) {x : Field Y}
    (hx : IsSmoothField x) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    ∃ t ∈ Ioo (0 : ℝ) 1, fieldInner e (q (x + t • (gaugeField he u g x - x)))
      (gaugeField he u g x - x) = 0 := by
  obtain ⟨-, ⟨hu, -⟩, hus, hq, -⟩ := h
  obtain ⟨F, hF, hd⟩ := hq.exists_gradient
  have hgx := FurtherProofs.MonopoleKnot.isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction he u hus fun y => hu.2.1 y) hg hx
  set d := gaugeField he u g x - x with hdx
  have hds : IsSmoothField d := ⟨hgx.1.sub hx.1, hgx.2.sub hx.2⟩
  have hder (t : ℝ) :
      HasDerivAt (fun t : ℝ => F (x + t • d)) (fieldInner e (q (x + t • d)) d) t := by
    have h1 := hd _ d (isSmoothField_line hx hds t) hds
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [add_assoc, ← add_smul, add_sub_cancel]
  exact exists_hasDerivAt_eq_zero zero_lt_one (fun t _ => (hder t).continuousAt.continuousWithinAt)
    (by simp [hdx, hF g hg x hx]) fun t _ => hder t

end Gradient

section Pillow

open Manifold.FlatTorus SeibergWitten
open Count.Sanity (evalSection isBasepointSection_evalSection)

/-- The pillowcase field folded along two tori: its third coordinate `sin X sin Y` becomes
`sin X |sin Y|`, which has a corner where `sin Y` vanishes. -/
def foldedField (q : FlatTorus 3) : TangentSpace (𝓡 3) q :=
  (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
    (torusPhase (Pi.single 1 1) q).re • torusFrame 1 q +
    ((torusPhase (Pi.single 0 1) q).im * |(torusPhase (Pi.single 1 1) q).im|) • torusFrame 2 q

theorem coeff_foldedField (q : FlatTorus 3) (j : Fin 3) :
    (isLocalFrameOn_torusFrame (d := 3)).coeff j q (foldedField q) =
      ![(pillowPhase q).1.re, (pillowPhase q).2.re,
        (pillowPhase q).1.im * |(pillowPhase q).2.im|] j := by
  have hx := mem_univ q
  unfold foldedField
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx,
    (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx,
    (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx]
  fin_cases j <;> simp [pillowPhase]

/-- The folded field is continuous and has no zeros. -/
theorem isRelativeVectorField_foldedField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) foldedField := by
  refine ⟨?_, fun q h => ?_, fun q hq => ?_⟩
  · have hp (n : Fin 3 → ℤ) : Continuous (torusPhase n : FlatTorus 3 → ℂ) :=
      isQuotientMap_proj.continuous_iff.2 (contDiff_torusPhase n).continuous
    have h0 (i : Fin 3) {f : FlatTorus 3 → ℝ} (hf : Continuous f) :=
      (contMDiff_zero_iff.2 hf : ContMDiff (𝓡 3) 𝓘(ℝ) 0 f).smul_section
        ((contMDiff_torusFrame i).of_le zero_le)
    exact (((h0 0 (Complex.continuous_re.comp (hp _))).add_section
      (h0 1 (Complex.continuous_re.comp (hp _)))).add_section (h0 2
        ((Complex.continuous_im.comp (hp _)).mul
          (Complex.continuous_im.comp (hp _)).abs))).continuous
  · have hc j := (coeff_foldedField q j).symm.trans ((congrArg _ h).trans (map_zero _))
    have h0 := torusPhase_re_sq_add_im_sq (Pi.single 0 1 : Fin 3 → ℤ) q
    have h1 := torusPhase_re_sq_add_im_sq (Pi.single 1 1 : Fin 3 → ℤ) q
    rw [show (torusPhase (Pi.single 0 1) q).re = 0 from hc 0] at h0
    rw [show (torusPhase (Pi.single 1 1) q).re = 0 from hc 1] at h1
    have h2 : (torusPhase (Pi.single 0 1) q).im * |(torusPhase (Pi.single 1 1) q).im| = 0 := hc 2
    rcases mul_eq_zero.1 h2 with h2 | h2
    · simp [h2] at h0
    · simp [abs_eq_zero.1 h2] at h1
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

/-- The line on which the first coordinate is a quarter. -/
def quarterLine (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (1 / 4) + t • EuclideanSpace.single 1 1

theorem pillowPhase_quarterLine (t : ℝ) : pillowPhase (proj (quarterLine t)) =
    (Complex.I, ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩) := by
  refine Prod.ext ?_ ?_
  · have : (2 * Real.pi * Complex.I * 4⁻¹ : ℂ) = Real.pi / 2 * Complex.I := by ring
    simp [pillowPhase, torusPhase_proj, quarterLine, Fin.sum_univ_three, this]
  · have : (2 * Real.pi * Complex.I * t : ℂ) = (2 * Real.pi * t : ℝ) * Complex.I := by
      push_cast
      ring
    simp only [pillowPhase, torusPhase_proj, quarterLine, Fin.sum_univ_three]
    apply Complex.ext <;> simp [this, -Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The function `|sin (2 π t)|` has a corner at `0`. -/
theorem not_differentiableAt_abs_sin :
    ¬ DifferentiableAt ℝ (fun t : ℝ => |Real.sin (2 * Real.pi * t)|) 0 := fun h => by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => Real.arcsin t / (2 * Real.pi)) 0 :=
    (Real.differentiableAt_arcsin.2 (by norm_num)).div_const _
  refine not_differentiableAt_abs_zero ((DifferentiableAt.comp (0 : ℝ)
    (g := fun t : ℝ => |Real.sin (2 * Real.pi * t)|) (by simpa using h) h1).congr_of_eventuallyEq
      ?_)
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht
  simp [mul_div_cancel₀, Real.sin_arcsin ht.1 ht.2, Real.pi_ne_zero]

section Data

variable [m : MeasurableSpace (FlatTorus 3)] [hm : BorelSpace (FlatTorus 3)]

include hm in
/-- The pillowcase structure of the flat three-torus has no classes of critical points. -/
theorem isEmpty_criticalClass_pillow :
    IsEmpty (CriticalClass (isLocalFrameOn_torusFrame (d := 3)) pillowField 0) := by
  obtain rfl : m = FlatTorus.instMeasurableSpace := hm.measurable_eq.trans
    (show @BorelSpace _ _ (FlatTorus.instMeasurableSpace (d := 3)) from
      inferInstance).measurable_eq.symm
  exact ⟨fun a => by
    obtain ⟨⟨_, hc⟩, -⟩ := Quot.exists_rep a
    exact not_isCriticalPoint_pillow hc⟩

/-- **A real example of data:** the flat metric of the three-torus, the pillowcase field, whose
class is not torsion, and the zero perturbation. -/
theorem isFloerDatum_pillow :
    IsFloerDatum (FlatTorus.orientation 3) pillowClass (isLocalFrameOn_torusFrame (d := 3))
      pillowField 0 :=
  have h := isEmpty_criticalClass_pillow
  have hc : ∀ c, ¬ IsCriticalPoint (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 c :=
    fun c hc => h.false (Quot.mk _ ⟨c, hc⟩)
  ⟨orientation_torusFrame 3, ⟨isRelativeVectorField_pillowField, rfl⟩, contMDiff_pillowField,
    isTame_zero _ _, fun c hc' => absurd hc' (hc c), fun a => h.elim a,
    fun _ c hc' => absurd hc' (hc c)⟩

/-- **The field of the data is smooth.**  The folded field has a class, but it has a corner and
serves no data; its curvature jumps along the folds. -/
theorem not_isFloerDatum_foldedField (o : Manifold.Orientation (𝓡 3) (FlatTorus 3))
    (s : Manifold.VectorFieldClass (𝓡 3) (FlatTorus 3))
    (q : Field (FlatTorus 3) → Field (FlatTorus 3)) :
    ¬ IsFloerDatum o s (isLocalFrameOn_torusFrame (d := 3)) foldedField q := fun h => by
  have h1 := (contMDiff_iff_contDiff_comp_proj _).1
    (contMDiff_frame_coeff_apply isLocalFrameOn_torusFrame h.2.2.1 2)
  have h2 : ContDiff ℝ ∞ quarterLine := by
    unfold quarterLine
    fun_prop
  refine not_differentiableAt_abs_sin
    (((h1.comp h2).differentiable (by simp) 0).congr_of_eventuallyEq (.of_forall fun t => ?_))
  exact .symm ((coeff_foldedField _ 2).trans (by simp [pillowPhase_quarterLine]))

/-- **The perturbation of the data is regular.**  For the flat metric of the three-torus and a
parallel field the zero perturbation gives no data: the constant spinors are degenerate critical
points, which to first order they stay when the radius grows. -/
theorem not_isFloerDatum_torusFrame (o : Manifold.Orientation (𝓡 3) (FlatTorus 3))
    (s : Manifold.VectorFieldClass (𝓡 3) (FlatTorus 3)) :
    ¬ IsFloerDatum o s (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) 0 := fun h => by
  obtain rfl : m = FlatTorus.instMeasurableSpace := hm.measurable_eq.trans
    (show @BorelSpace _ _ (FlatTorus.instMeasurableSpace (d := 3)) from
      inferInstance).measurable_eq.symm
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := rfl
  have hs (s : ℝ) (y : FlatTorus 3) :
      spinorGradient isLocalFrameOn_torus (torusFrame 0) 0 ⟨0, s, fun _ => 1⟩ y = 0 := by
    simp [spinorGradient, blownPerturbation, diracOperator_torus, frameDeriv_fun_const, h0]
  have hr (s : ℝ) : rate isLocalFrameOn_torus (torusFrame 0) 0 ⟨0, s, fun _ => 1⟩ = 0 := by
    simp [rate, hs]
  have h1 (s : ℝ) : blownGradient isLocalFrameOn_torus (torusFrame 0) 0 ⟨0, s, fun _ => 1⟩ =
      (fun _ k => if k = 0 then -(s * s) else 0, 0, 0) := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · fin_cases k <;> simp [blownGradient, gradient, starCurvature_torus, BlownUp.blowDown,
        quadratic, spinorInner, spinorSMul, direction_torus, clifford, frameDeriv_fun_const, imQ_re,
        imQ_imI, imQ_imJ, imQ_imK]
    · simp [blownGradient, hr]
    · simp [blownGradient, hr, hs]
  have h2 : hessian isLocalFrameOn_torus (torusFrame 0) 0 (constantPoint 1) (0, 1, 0) =
      gaugeDirection isLocalFrameOn_torus (torusFrame 0) (constantPoint 1) fun _ => 0 := by
    have hm (s : ℝ) : (constantPoint 1).move s (0, 1, 0) = ⟨0, s, fun _ => 1⟩ := by
      simp [BlownUp.move, constantPoint]
    have hd (k : Fin 3) : deriv (fun s : ℝ => if k = 0 then -(s * s) else 0) 0 = 0 := by
      split_ifs <;> simp
    simp only [hessian, hm, h1, hd]
    simp [gaugeDirection, frameDeriv_fun_const]
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨f, -, hf⟩ := (h.2.2.2.2.1 (constantPoint 1)
    ⟨isConfiguration_constantPoint norm_one, (h1 0).trans (by simp; rfl)⟩).2 (0, 1, 0)
    ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
    ⟨_, contMDiff_const, h2⟩
  simpa [gaugeDirection] using congrArg (fun v => v.2.1) hf

/-- The value of the spinor at a point is a generic section there, as there are no trajectories. -/
theorem isGenericSection_pillow (p : FlatTorus 3) :
    IsGenericSection (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 p
      (evalSection isLocalFrameOn_torusFrame pillowField p 1) :=
  ⟨isBasepointSection_evalSection _ _ (pillowField_ne_zero p) 1,
    fun a => isEmpty_criticalClass_pillow.elim a⟩

end Data

/-- The matrix homology of an empty set of generators vanishes. -/
theorem subsingleton_matrixHomology {R : Type*} [CommRing R] {G : Type*} [IsEmpty G]
    (k : G → G → R) : Subsingleton (matrixHomology k) :=
  letI : AddCommGroup ↥(LinearMap.ker (matrixEndomorphism k)) := Submodule.addCommGroup _
  inferInstanceAs (Subsingleton (↥(LinearMap.ker (matrixEndomorphism k)) ⧸ _))

/-- The module homology of an empty set of generators vanishes. -/
theorem subsingleton_matrixModuleHomology {R : Type*} [CommRing R] {G : Type*} [IsEmpty G]
    (k v : G → G → R) : Subsingleton (matrixModuleHomology k v) :=
  haveI : Subsingleton (Module.AEval' (matrixEndomorphism v)) :=
    inferInstanceAs (Subsingleton (G →₀ R))
  inferInstanceAs (Subsingleton (↥(HeegaardFloer.stableCycles _ _) ⧸ _))

/-- **The “to” homology of the pillowcase structure of the three-torus vanishes.** -/
theorem isCheckHomologyModTwo_pillow :
    IsCheckHomologyModTwo (FlatTorus.orientation 3) pillowClass
      (ModuleCat.of (ZMod 2)[X] PUnit) := by
  obtain ⟨p⟩ : Nonempty (FlatTorus 3) := inferInstance
  let : MeasurableSpace (FlatTorus 3) := borel _
  have : BorelSpace (FlatTorus 3) := ⟨rfl⟩
  refine ⟨inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3))), torusFrame,
    isLocalFrameOn_torusFrame, pillowField, 0, isFloerDatum_pillow, p, _, isGenericSection_pillow p,
    ⟨?_⟩⟩
  have := isEmpty_criticalClass_pillow
  have := subsingleton_matrixModuleHomology (R := ZMod 2)
    (G := ↥(irreducibleClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 ∪
      stableClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0))
  exact LinearEquiv.ofSubsingleton _ _

/-- **The “from” cohomology of the pillowcase structure of the three-torus vanishes.** -/
theorem isHatCohomologyModTwo_pillow :
    IsHatCohomologyModTwo (FlatTorus.orientation 3) pillowClass
      (ModuleCat.of (ZMod 2) PUnit) := by
  let : MeasurableSpace (FlatTorus 3) := borel _
  have : BorelSpace (FlatTorus 3) := ⟨rfl⟩
  refine ⟨inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3))), torusFrame,
    isLocalFrameOn_torusFrame, pillowField, 0, isFloerDatum_pillow, ⟨?_⟩⟩
  have := isEmpty_criticalClass_pillow
  have := subsingleton_matrixHomology (R := ZMod 2)
    (G := ↥(irreducibleClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0 ∪
      unstableClasses (isLocalFrameOn_torusFrame (d := 3)) pillowField 0))
  exact LinearEquiv.ofSubsingleton _ _

/-- **A real example.**  In the coordinates of the flat three-torus the pillowcase field is
`(cos x, cos y, sin x sin y)`.  With the zero perturbation it gives data without generators, so both
groups of its class vanish. -/
theorem groups_pillow :
    (∀ x, pillowField (proj x) = !₂[Real.cos (2 * Real.pi * x 0), Real.cos (2 * Real.pi * x 1),
      Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)]) ∧
    (∀ [MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)],
      IsFloerDatum (FlatTorus.orientation 3) pillowClass (isLocalFrameOn_torusFrame (d := 3))
        pillowField 0) ∧
    IsCheckHomologyModTwo (FlatTorus.orientation 3) pillowClass (.of (ZMod 2)[X] PUnit) ∧
      IsHatCohomologyModTwo (FlatTorus.orientation 3) pillowClass (.of (ZMod 2) PUnit) := by
  refine ⟨fun x => ?_, isFloerDatum_pillow, isCheckHomologyModTwo_pillow,
    isHatCohomologyModTwo_pillow⟩
  have h (i : Fin 3) : torusPhase (Pi.single i 1) (proj x) =
      Complex.exp ((2 * Real.pi * x i : ℝ) * Complex.I) := by
    rw [torusPhase_proj]
    congr 1
    fin_cases i <;> simp [Pi.single_apply] <;> ring
  have key (a b c : ℝ) : (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
      c • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = !₂[a, b, c] := by
    ext j
    fin_cases j <;> simp
  simp only [pillowField, h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact key _ _ _

end Pillow

section Sphere

variable (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- **The “to” homology of the three-sphere** is a tower: `U` takes each vector of a basis indexed
by the natural numbers to the one before and kills the first. -/
theorem isCheckHomologyModTwo_sphere :
    IsCheckHomologyModTwo o s (.of _ (Module.AEval'
      (Finsupp.lcomapDomain Nat.succ Nat.succ_injective : Module.End (ZMod 2) (ℕ →₀ ZMod 2)))) :=
  MonopoleFloer.isCheckHomologyModTwo_sphere o s

/-- **The “from” cohomology of the three-sphere** has a basis indexed by the natural numbers. -/
theorem isHatCohomologyModTwo_sphere : IsHatCohomologyModTwo o s (.of _ (ℕ →₀ ZMod 2)) :=
  MonopoleFloer.isHatCohomologyModTwo_sphere o s

end Sphere

section Product

open FurtherProofs.PropertyP (IsCircleMap)
open FurtherProofs.MonopoleKnot (irreducibleClasses_eq_univ)

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} (hS : Surface.IsOfType S g 0 0) {η : Y → ℂ}
  {f : S × ℝ → Y} (hη : IsCircleMap η) (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
  (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
  (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I))
include hS hη hf hper hbij hηf

/-- **The product of a closed surface of genus at least two and the circle** has groups of rank one
in the spin-c structures whose first Chern class has the value `2g - 2` on the surface. -/
theorem exists_groups_product (hg : 2 ≤ g) :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) Y, HasChernValue o s η (2 * g - 2) ∧
      IsHatCohomologyModTwo o s (ModuleCat.of (ZMod 2) (ZMod 2)) ∧
        ∃ V : ModuleCat.{0} (ZMod 2)[X], IsCheckHomologyModTwo o s V ∧ Nonempty (V ≃+ ZMod 2) := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have := hS.connectedSpace
  obtain ⟨p₀⟩ := hS.connectedSpace.toNonempty
  have hY : ConnectedSpace Y := Function.Surjective.connectedSpace
    (fun y => (hbij.surjOn (mem_univ y)).imp fun _ h => h.2) hf.contMDiff.continuous
  obtain ⟨s, e, he, u, q, hs, hq, -, hσ, hi, a, ha, h0⟩ :=
    FurtherTheory.exists_isFloerDatum_product o hS hη hf hper hbij hηf hg
  obtain ⟨σ, hσ⟩ := hσ (f (p₀, 0))
  have hO (b : CriticalClass he u q) : b ∈ irreducibleClasses he u q :=
    irreducibleClasses_eq_univ hi ▸ mem_univ b
  have hn (b c : CriticalClass he u q) : parity (rigidTrajectories he u q b c) = 0 := by
    simp [ha b, ha c, h0, parity]
  let _ : Unique ↥(irreducibleClasses he u q ∪ stableClasses he u q) :=
    ⟨⟨⟨a, .inl (hO a)⟩⟩, fun b => Subtype.ext (ha b)⟩
  let _ : Unique ↥(irreducibleClasses he u q ∪ unstableClasses he u q) :=
    ⟨⟨⟨a, .inl (hO a)⟩⟩, fun b => Subtype.ext (ha b)⟩
  obtain ⟨φ⟩ := FurtherTheory.nonempty_matrixHomology_equiv_of_eq_zero (R := ZMod 2)
    (k := fun x y => hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun b c => parity (rigidTrajectories he u q b c))
      (fun b c => parity (rigidReducibleTrajectories he u q b c)) y x)
    (funext fun x => funext fun y => by rw [hatMatrix, if_pos (hO _), hn]; rfl)
  refine ⟨s, hs, ⟨hY, e, he, u, q, hq, ⟨φ.trans (Finsupp.uniqueLinearEquiv _ _ default)⟩⟩, _,
    ⟨hY, e, he, u, q, hq, _, σ, hσ, ⟨LinearEquiv.refl _ _⟩⟩, ?_⟩
  exact (FurtherTheory.nonempty_matrixModuleHomology_addEquiv_of_eq_zero (funext fun x =>
    funext fun y => by rw [checkMatrix, if_pos (hO _), hn]; rfl)).map
      (AddEquiv.trans · (Finsupp.uniqueLinearEquiv (ZMod 2) _ default).toAddEquiv)

end Product

/-- **Duality.**  The “from” cohomology of a manifold is the homology of the “to” complex of the
manifold with the opposite orientation and the opposite field. -/
theorem isHatCohomologyModTwo_iff_reverse {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [m : MeasurableSpace Y] [hm : BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {v : (x : Y) → TangentSpace (𝓡 3) x} (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (V : ModuleCat.{w} (ZMod 2)) : IsHatCohomologyModTwo o (.mk v hv) V ↔
      ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
        IsFloerDatum (-o) (.mk (-v) hv.neg) he u q ∧
          Nonempty (matrixHomology (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
            fun a b => parity (rigidReducibleTrajectories he u q a b)) ≃ₗ[ZMod 2] V) := by
  obtain rfl : m = borel Y := hm.measurable_eq
  exact isHatCohomologyModTwo_iff hv V

section Empty

variable (o : Manifold.Orientation (𝓡 3) EmptyThreeManifold)
  (s : Manifold.VectorFieldClass (𝓡 3) EmptyThreeManifold)

/-- **The empty manifold has no “from” cohomology**, not even zero: it is not connected. -/
theorem not_isHatCohomologyModTwo_empty (V : ModuleCat.{0} (ZMod 2)) :
    ¬ IsHatCohomologyModTwo o s V :=
  fun ⟨h, _⟩ => isEmptyElim h.toNonempty.some

/-- No module is the “to” homology of the empty manifold. -/
theorem not_isCheckHomologyModTwo_empty (V : ModuleCat.{0} (ZMod 2)[X]) :
    ¬ IsCheckHomologyModTwo o s V :=
  fun ⟨h, _⟩ => isEmptyElim h.toNonempty.some

end Empty

end MonopoleFloer.Homology.Sanity

namespace Supplements.Monopole

open scoped Manifold ContDiff Polynomial
open Set Manifold MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The groups belong to the oriented manifold and the structure:** they come from data that serve
no other orientation and no other structure. -/
theorem exists_isFloerDatum [m : MeasurableSpace Y] [hm : BorelSpace Y] {W : ModuleCat.{0} (ZMod 2)}
    (h : IsHatCohomologyModTwo o s W) :
    ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y),
      IsFloerDatum o s he u q ∧ ∀ o' s', IsFloerDatum o' s' he u q → o' = o ∧ s' = s := by
  obtain rfl : m = borel Y := hm.measurable_eq
  obtain ⟨-, e, he, u, q, hd, -⟩ := h
  refine ⟨e, he, u, q, hd, fun o' s' h' => ⟨Manifold.Orientation.ext fun x =>
    (h'.1 x).symm.trans (hd.1 x), ?_⟩⟩
  obtain ⟨-, ⟨_, rfl⟩, -⟩ := hd
  obtain ⟨-, ⟨_, rfl⟩, -⟩ := h'
  rfl

/-- **The “to” homology** is the integral one with coefficients in the field with two elements. -/
theorem isCheckHomologyModTwo_iff_isCheckHomology (V : ModuleCat.{0} (ZMod 2)[X]) :
    IsCheckHomologyModTwo o s V ↔ IsCheckHomology o s V :=
  ⟨fun h => have := h.1; isCheckHomology_zmodTwo_iff.2 h,
    fun h => have := h.1; isCheckHomology_zmodTwo_iff.1 h⟩

/-- **The “from” cohomology** is the integral one with coefficients in the field with two elements. -/
theorem isHatCohomologyModTwo_iff_isHatCohomology (W : ModuleCat.{0} (ZMod 2)) :
    IsHatCohomologyModTwo o s W ↔ IsHatCohomology o s W :=
  ⟨fun h => have := h.1; isHatCohomology_zmodTwo_iff.2 h,
    fun h => have := h.1; isHatCohomology_zmodTwo_iff.1 h⟩

variable [ConnectedSpace Y]

section Data

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The groups exist**, and any positive frame and smooth field of the structure give them. -/
theorem exists_groups
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) :
    (∃ V, IsCheckHomologyModTwo o (.mk u hu) V) ∧ ∃ W, IsHatCohomologyModTwo o (.mk u hu) W := by
  borelize Y
  obtain ⟨q, hq, ha⟩ := exists_isAdmissiblePerturbation (he := he) hus hu.2.1
  have h : IsFloerDatum o (.mk u hu) he u q := ⟨ho, ⟨hu, rfl⟩, hus, hq, ha⟩
  obtain ⟨σ, hσ⟩ := exists_isGenericSection hus hu.2.1 hq ha (Classical.arbitrary Y)
  exact ⟨⟨_, inferInstance, e, he, u, q, h, _, σ, hσ, ⟨LinearEquiv.refl _ _⟩⟩,
    _, inferInstance, e, he, u, q, h, ⟨LinearEquiv.refl _ _⟩⟩

variable [m : MeasurableSpace Y] [hm : BorelSpace Y]

variable (he u) in
/-- The “to” differential modulo two of the perturbation `q`. -/
def checkDifferential (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) :
    Module.End (ZMod 2) (↥(irreducibleClasses he u q ∪ stableClasses he u q) →₀ ZMod 2) :=
  matrixEndomorphism (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
    (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
    fun a b => parity (rigidReducibleTrajectories he u q a b))

variable (he u) in
/-- The action of `U` modulo two on the “to” complex, by the zeros of the section `σ`. -/
def checkAction (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (σ : BlownUp Y → ℂ) :
    Module.End (ZMod 2) (↥(irreducibleClasses he u q ∪ stableClasses he u q) →₀ ZMod 2) :=
  matrixEndomorphism (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
    (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
    (fun a b => parity (rigidReducibleTrajectories he u q a b))
    (fun a b => parity (cutTrajectories he u q σ a b))
    fun a b => parity (cutReducibleTrajectories he u q σ a b))

/-- **The “to” complex.**  The differential of all data has square zero, `U` commutes with it, and the
homology with this action of `U` is the “to” homology. -/
theorem isCheckHomologyModTwo_checkDifferential
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (h : IsFloerDatum o s he u q) {p : Y}
    {σ : BlownUp Y → ℂ} (hσ : IsGenericSection he u q p σ) :
    checkDifferential he u q ∘ₗ checkDifferential he u q = 0 ∧
      Commute (checkAction he u q σ) (checkDifferential he u q) ∧
        IsCheckHomologyModTwo o s (HeegaardFloer.polynomialHomology (checkAction he u q σ)
          (checkDifferential he u q)) := by
  refine ⟨(isComplex_checkMatrix_modTwo h).2, ?_⟩
  obtain rfl : m = borel Y := hm.measurable_eq
  exact ⟨hasChainAction o s e he u q h p σ hσ, inferInstance, e, he, u, q, h, p, σ, hσ,
    ⟨LinearEquiv.refl _ _⟩⟩

end Data

/-- **The data do not matter:** any two “to” homology groups of a structure are isomorphic, and so
are any two “from” cohomology spaces. -/
theorem nonempty_equiv_of_data {V V' : ModuleCat.{0} (ZMod 2)[X]} {W W' : ModuleCat.{0} (ZMod 2)}
    (hV : IsCheckHomologyModTwo o s V) (hV' : IsCheckHomologyModTwo o s V')
    (hW : IsHatCohomologyModTwo o s W) (hW' : IsHatCohomologyModTwo o s W') :
    Nonempty (V ≃+ V') ∧ Nonempty (W ≃ₗ[ZMod 2] W') :=
  ⟨nonempty_addEquiv_of_isCheckHomologyModTwo hV hV',
    nonempty_linearEquiv_of_isHatCohomologyModTwo hW hW'⟩

/-- **The three-sphere has the tower only:** every module that data give is isomorphic to it,
together with the action of `U`. -/
theorem nonempty_linearEquiv_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (V : ModuleCat.{0} (ZMod 2)[X]) (h : IsCheckHomologyModTwo o s V) :
    Nonempty (V ≃ₗ[(ZMod 2)[X]] Module.AEval'
      (Finsupp.lcomapDomain Nat.succ Nat.succ_injective : Module.End (ZMod 2) (ℕ →₀ ZMod 2))) :=
  (isCheckHomologyModTwo_sphere_iff o s V).1 h

end Supplements.Monopole

end
