/-
Branes on round cylinders in ℂ³.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.ConstantForm
import Canon.Lemmas.SkeinCount.CylinderRays
import Canon.Lemmas.SkeinCount.NonvanishingField
import Canon.Lemmas.SkeinCount.PuncturedPlane
import Canon.Lemmas.SkeinCount.RayLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylinder branes

The cylinders of radii `ρ s` with the field along the third coordinate and the two flaps as chain.
-/

noncomputable section

open Set AlgebraicTopology Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Cylinder

open Flat

theorem startsAlongRays (ρ : ℝ) : StartsAlongRays (cylinderMap ρ) (IM := 𝓡 3)
    (fun _ => field) (chainMap ρ) boundaryParam complexStructure :=
  exists_inward ρ

/-- The first coordinate, on `ℂ³ × ℝ`. -/
def firstCoord : C((Fin 3 → ℂ) × ℝ, ℂ) := ⟨fun q => q.1 0, by fun_prop⟩

theorem mapsTo_firstCoord (ρ : ℝ → ℝ) (hρ : ∀ s, 0 < ρ s) :
    MapsTo firstCoord (track fun s => cylinderMap (ρ s)) ({0}ᶜ : Set ℂ) := by
  intro q hq h
  have h' : ‖q.1 0‖ = ρ q.2 := ((range_cylinderMap (hρ q.2)).subset hq).1
  rw [show q.1 0 = 0 from h, norm_zero] at h'
  exact (hρ q.2).ne h'

/-- The space of the cylinders is connected: it is swept by polar coordinates. -/
instance : ConnectedSpace space := by
  let f : EuclideanSpace ℝ (Fin 3) → space := fun x =>
    ⟨WithLp.toLp 2 ![(Complex.exp ⟨x 0, x 1⟩).re, (Complex.exp ⟨x 0, x 1⟩).im, x 2], by
      rw [mem_space, planar_apply]
      exact Complex.exp_ne_zero ⟨x 0, x 1⟩⟩
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (⟨x 0, x 1⟩ : ℂ) := by
    simp_rw [← planar_apply]
    exact planar.continuous
  have hf : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    · exact Complex.continuous_re.comp (Complex.continuous_exp.comp hp)
    · exact Complex.continuous_im.comp (Complex.continuous_exp.comp hp)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine Function.Surjective.connectedSpace (f := f) (fun y => ?_) hf
  have hy : planar y.1 ≠ 0 := y.2
  refine ⟨WithLp.toLp 2 ![(Complex.log (planar y.1)).re, (Complex.log (planar y.1)).im, y.1 2],
    Subtype.ext ?_⟩
  have h := Complex.exp_log hy
  rw [← Complex.eta (Complex.log (planar y.1)), planar_apply] at h
  ext k
  fin_cases k <;> simp [f, planar_apply] at h ⊢ <;> simp [h]

/-- The brane on the cylinders of radii `ρ s`. -/
def brane (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ s, 0 < ρ s) :
    RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) space where
  contDiffAt_form := symplectic.contDiffAt_localTwoForm
  ambientOrientation := ambient
  isPositive_ambientOrientation _ x := by
    refine ⟨frame, fun i j hij => ?_, rfl⟩
    show form ![frame i, frame j] = _
    rw [frame_apply, frame_apply]
    exact form_frame (i.cast finrank_complex_three) (j.cast finrank_complex_three) hij
  map s := cylinderMap (ρ s)
  contMDiff_map := contMDiff_cylinderMap_prod ρ hρ
  isClosedEmbedding_map := isClosedEmbedding_family ρ hρ.continuous hpos
  isLagrangian s := isLagrangian (hpos s)
  orientation := orientation
  metric _ := metric
  contMDiff_metric := metric.contMDiff.comp contMDiff_snd
  vectorField _ _ := field
  contMDiff_vectorField := by
    intro p
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_snd, ?_⟩
    have h : (fun q : ℝ × space =>
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p.2
          ⟨q.2, field⟩).2) = fun _ => field := by
      funext q
      show tangentCoordChange (𝓡 3) q.2 p.2 q.2 field = field
      rw [Manifold.tangentCoordChange_opens]
      simp
    rw [h]
    exact contMDiffAt_const
  transverse_vectorField _ _ h := absurd h field_ne_zero
  Chain := Chain
  chainOrientation := chainOrientation
  chainWeight := LocallyConstant.const _ 1
  chainMap s := chainMap (ρ s)
  contMDiff_chainMap := contMDiff_chainMap_prod ρ hρ
  isProperMap_chainMap := isProperMap_chainMap ρ hρ hpos
  boundaryParam := boundaryParam
  boundaryOrientation := orientation.sum orientation
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam s m := chainMap_boundaryParam (ρ s) m
  chainMap_notMem s w hw := chainMap_notMem (hpos s) w hw
  startsAlongCovectors s := (startsAlongRays (ρ s)).startsAlongCovectors (isLagrangian (hpos s))
    (symplectic_dual (ρ s))
  isTransverse s w hw m h := absurd ⟨m, h.symm⟩ (chainMap_notMem (hpos s) w hw)
  eventually_vectorField_eq_zero s _ := .of_forall fun w hw m h =>
    absurd ⟨m, h.symm⟩ (chainMap_notMem (hpos s) w hw)
  chainComponent := LocallyConstant.const _ (Classical.arbitrary space)
  chainComponent_boundaryParam _ := Subsingleton.elim _ _

/-- The cylinder of radius one, standing still. -/
def standing : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) space :=
  brane (fun _ => 1) contDiff_const fun _ => one_pos

/-- A homomorphism of the loops of the punctured plane, pulled back to the standing cylinder. -/
def pullClass (φ : (singularChainComplexB ℤ ({0}ᶜ : Set ℂ)).homology 1 →ₗ[ℤ] ℤ) :
    standing.BoundaryGroup →ₗ[ℤ] ℤ :=
  φ ∘ₗ (HomologicalComplex.homologyMap (singularChainMap ℤ
    (restrictPair firstCoord (mapsTo_firstCoord (fun _ => 1) fun _ => one_pos))) 1).hom

/-- The cylinders of radii `exp s`. -/
def swelling : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) space :=
  brane Real.exp Real.contDiff_exp Real.exp_pos

/-- The circle of the cylinder at height `(0, 0)`. -/
def loop (θ : ℝ) : space :=
  ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ), 0], by
    rw [mem_space, planar_apply]
    intro h
    rw [Complex.ext_iff] at h
    simp at h
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]⟩

theorem cylinderMap_loop (ρ θ : ℝ) :
    cylinderMap ρ (loop θ) =
      ![(ρ : ℂ) * ⟨Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)⟩, 0, 0] := by
  have hp : planar (loop θ).1 = ⟨Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)⟩ := by
    rw [planar_apply]
    rfl
  have hn : ‖planar (loop θ).1‖ = 1 := by
    have h2 : ‖planar (loop θ).1‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hp, Complex.normSq_apply]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]
    nlinarith [norm_nonneg (planar (loop θ).1)]
  unfold cylinderMap cylinderFun
  rw [hn, hp]
  simp [loop]

theorem contMDiff_loop : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ loop := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => ((loop θ : EuclideanSpace ℝ (Fin 3))) := by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k
    · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · exact contDiff_const
  exact fun θ => contMDiffAt_iff.2
    ⟨(h.continuous.subtype_mk _).continuousAt, (contMDiffAt_iff.1 (h.contMDiff θ)).2⟩

theorem loop_add_one (θ : ℝ) : loop (θ + 1) = loop θ := by
  apply Subtype.ext
  simp [loop, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The swept cylinder over `s ∈ [0, 1]` has area not zero. -/
theorem swelling_sweep_ne_zero :
    ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, symplectic.toFun (swelling.map s (loop θ))
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) (fun s' => swelling.map s' (loop θ)) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) (fun θ' => swelling.map s (loop θ')) θ (1 : ℝ)] ≠ 0 := by
  have key : ∀ s θ : ℝ, symplectic.toFun (swelling.map s (loop θ))
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) (fun s' => swelling.map s' (loop θ)) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) (fun θ' => swelling.map s (loop θ')) θ (1 : ℝ)] =
      2 * Real.pi * Real.exp (2 * s) := by
    intro s θ
    set a := 2 * Real.pi * θ with ha
    have hs : HasDerivAt (fun s' => cylinderMap (Real.exp s') (loop θ))
        ![(Real.exp s : ℂ) * ⟨Real.cos a, Real.sin a⟩, 0, 0] s := by
      simp only [cylinderMap_loop]
      refine hasDerivAt_pi.2 fun k => ?_
      fin_cases k
      · simpa [ha] using (Real.hasDerivAt_exp s).ofReal_comp.mul_const
          (⟨Real.cos a, Real.sin a⟩ : ℂ)
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    have hθ : HasDerivAt (fun θ' => cylinderMap (Real.exp s) (loop θ'))
        ![(Real.exp s : ℂ) * ((2 * Real.pi : ℝ) * ⟨-Real.sin a, Real.cos a⟩), 0, 0] θ := by
      simp only [cylinderMap_loop]
      refine hasDerivAt_pi.2 fun k => ?_
      fin_cases k
      · have hm := (hasDerivAt_id θ).const_mul (2 * Real.pi)
        have he : (fun θ' : ℝ => (Real.exp s : ℂ) * (⟨Real.cos (2 * Real.pi * θ'),
            Real.sin (2 * Real.pi * θ')⟩ : ℂ)) = fun θ' : ℝ => (Real.exp s : ℂ) *
              (((Real.cos (2 * Real.pi * θ') : ℝ) : ℂ) +
                ((Real.sin (2 * Real.pi * θ') : ℝ) : ℂ) * Complex.I) :=
          funext fun _ => congrArg _ (Complex.ext
            (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
            (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin]))
        show HasDerivAt (fun θ' : ℝ => (Real.exp s : ℂ) * (⟨Real.cos (2 * Real.pi * θ'),
            Real.sin (2 * Real.pi * θ')⟩ : ℂ)) _ θ
        rw [he]
        refine ((hm.cos.ofReal_comp.add (hm.sin.ofReal_comp.mul_const Complex.I)).const_mul
          (Real.exp s : ℂ)).congr_deriv ?_
        apply Complex.ext <;>
          simp [ha, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_exp] <;> ring
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) (fun s' => swelling.map s' (loop θ)) s (1 : ℝ) =
        ![(Real.exp s : ℂ) * ⟨Real.cos a, Real.sin a⟩, 0, 0] := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun s' => cylinderMap (Real.exp s') (loop θ)) s (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv.trans hs.deriv
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) (fun θ' => swelling.map s (loop θ')) θ (1 : ℝ) =
        ![(Real.exp s : ℂ) * ((2 * Real.pi : ℝ) * ⟨-Real.sin a, Real.cos a⟩), 0, 0] := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun θ' => cylinderMap (Real.exp s) (loop θ')) θ (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv.trans hθ.deriv
    rw [h1, h2]
    show form ![_, _] = _
    rw [form_apply]
    simp [Fin.sum_univ_three, -Complex.ofReal_exp]
    rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add]
    linear_combination (2 * Real.pi * (Real.exp s * Real.exp s)) * Real.sin_sq_add_cos_sq a
  simp only [key, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (c := (2 : ℝ))
    (fun x => Real.exp x) two_ne_zero, integral_exp]
  simp [Real.pi_ne_zero, sub_eq_zero, Real.exp_eq_one_iff]

end SkeinsOnBranes.Cylinder
