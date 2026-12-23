import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Every component of a link with tubes has a positive meridian

The universal cover of an open tube, compressed along the core into less than one period and with
the sense of the discs chosen to respect orientation, is a copy of space in which the component is
the vertical axis.

## Main results

* `Canon.Link.IsOpenTubeFamily.axisChart_tube`: a tube is a copy of space about its component.
* `Canon.Link.IsOpenTubeFamily.exists_isMeridianLoop`: a meridian exists.
* `Canon.Link.IsOpenTubeFamily.exists_isMeridianLoop_tube`: it is the circle of a disc of the tube,
  run in one of the two senses.
-/

noncomputable section

open Set Filter
open scoped Topology Real Manifold ContDiff

namespace Canon.Link.IsOpenTubeFamily

/-- Space, compressed along the vertical axis into the coordinates of a tube; `ε` gives the sense
of the discs. -/
private def coordinates (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)

/-- The differential of the coordinates at `x`. -/
private def coordinatesDeriv (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (((1 / (1 + x 2 ^ 2)) / (2 * π)) •
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (ε • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight Complex.I)

private lemma hasFDerivAt_coordinates (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (coordinates ε) (coordinatesDeriv ε x) x := by
  have h : ∀ k : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  refine (((((h 2).arctan).mul_const (2 * π)⁻¹).congr_fderiv ?_).prodMk
    (((h 0).smul_const (1 : ℂ)).fun_add
      (((h 1).const_mul ε).smul_const Complex.I))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => Prod.ext (div_eq_mul_inv _ _)
        (Complex.ext (by simp [coordinates]) (by simp [coordinates])))
  rw [smul_smul, div_eq_mul_inv _ (2 * π), mul_comm]

private lemma contDiff_coordinates (ε : ℝ) : ContDiff ℝ ∞ (coordinates ε) := by
  show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
    ((Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩) : ℝ × ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  have h := contDiff_euclidean.1
    (contDiff_id : ContDiff ℝ ∞ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
  exact ((Real.contDiff_arctan.comp (h 2)).div_const _).prodMk
    ((Complex.ofRealCLM.contDiff.comp (h 0)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h 1))).mul contDiff_const))

private lemma coordinatesDeriv_injective {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (coordinatesDeriv ε x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 := congrArg Prod.fst hv
  have h0 := congrArg (fun p : ℝ × ℂ => p.2.re) hv
  have h1 := congrArg (fun p : ℝ × ℂ => p.2.im) hv
  simp [coordinatesDeriv, hε] at h0 h1 h2
  have hne : (1 + x 2 ^ 2 : ℝ) ≠ 0 := by positivity
  simp [hne] at h2
  ext i
  fin_cases i <;> simp [h0, h1, h2]

private lemma abs_arctan_div_lt (z : ℝ) : |Real.arctan z / (2 * π)| < 1 / 4 := by
  rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, abs_lt]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan z, Real.arctan_lt_pi_div_two z]

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

private lemma fderiv_comp_coordinates (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (τ i ∘ coordinates ε) x =
      (fderiv ℝ (τ i) (coordinates ε x)).comp (coordinatesDeriv ε x) :=
  (((hτ.smooth i).differentiable (by simp) _).hasFDerivAt.comp x
    (hasFDerivAt_coordinates ε x)).fderiv

/-- When the coordinates of a tube, with the discs run in the sense `ε`, keep the orientation
of space at the parameter `0`, they give a positive copy of space about the component, with axis
the component near that parameter. -/
theorem axisChart_tube (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) {ε : ℝ}
    (hε : ε ≠ 0) (hdet : 0 < LinearMap.det (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) =>
      τ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0).toLinearMap) :
    let φ := fun x : EuclideanSpace ℝ (Fin 3) => τ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)
    (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Function.Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      (∀ x, φ x ∈ L.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      ∀ z, φ !₂[0, 0, z] = L.curve i (Real.arctan z / (2 * π)) := by
  show (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (τ i ∘ coordinates ε) x) ∧ _
  set φ := τ i ∘ coordinates ε with hφ
  have hsmooth : ContDiff ℝ ∞ φ := (hτ.smooth i).comp (contDiff_coordinates ε)
  have hinj : Function.Injective φ := fun x y h => by
    obtain ⟨-, h2, k, hk⟩ := hτ.eq_imp i i _ _ h
    have hx := abs_lt.1 (abs_arctan_div_lt (x 2))
    have hy := abs_lt.1 (abs_arctan_div_lt (y 2))
    simp only [coordinates] at hk h2
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    ext j
    fin_cases j
    · simpa using congrArg Complex.re h2
    · simpa [hε] using congrArg Complex.im h2
    · simp [hk0, Real.pi_ne_zero] at hk
      exact hk.symm
  have hbij : ∀ x, Function.Bijective (differential (𝓡 3) (𝓡 3) φ x) := fun x => by
    rw [differential, mfderiv_eq_fderiv, hφ, fderiv_comp_coordinates hτ]
    have h : Function.Injective
        ((fderiv ℝ (τ i) (coordinates ε x)).comp (coordinatesDeriv ε x)) :=
      (hτ.deriv_bijective i _).1.comp (coordinatesDeriv_injective hε x)
    exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hsmooth.contMDiff.contMDiffOn hinj.injOn
      (fun y _ => hbij y) (mem_univ x)
  have hor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ := by
    intro x
    refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
      (fun y _ => hsmooth.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hbij y) (mem_univ 0)
      ?_ (mem_univ x)
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv]
    exact hdet
  have hmem : ∀ x, φ x ∈ L.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    constructor
    · intro h
      obtain ⟨j, t, ht⟩ : ∃ j t, L.curve j t = φ x := by simpa [Link.image] using h
      rw [← hτ.core, hφ, Function.comp_apply] at ht
      obtain ⟨-, h2, -⟩ := hτ.eq_imp j i _ _ ht
      have e0 : x 0 = 0 := (congrArg Complex.re h2).symm
      have e1 : ε * x 1 = 0 := (congrArg Complex.im h2).symm
      exact ⟨e0, (mul_eq_zero.1 e1).resolve_left hε⟩
    · rintro ⟨h0, h1⟩
      have e : φ x = L.curve i (Real.arctan (x 2) / (2 * π)) := by
        rw [← hτ.core, hφ, Function.comp_apply, coordinates, h0, h1, mul_zero]
        rfl
      rw [e]
      simp [Link.image]
  refine ⟨hloc, hinj, hor, hmem, fun z => ?_⟩
  rw [← hτ.core]
  simp
  rfl

/-- When the coordinates of a tube, with the discs run in the sense `ε`, keep the orientation
of space at the parameter `0`, the circle of the disc there, run in that sense, is a positive
meridian. -/
theorem isMeridianLoop_tube (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) {ε : ℝ}
    (hε : ε ≠ 0) (hdet : 0 < LinearMap.det (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) =>
      τ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0).toLinearMap) :
    ∃ γ : C(Circle, ↥L.imageᶜ),
      IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ ∧
        ∀ w : Circle, (γ w : EuclideanSpace ℝ (Fin 3)) = τ i (0, ⟨(w : ℂ).re, ε * (w : ℂ).im⟩) := by
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ := hτ.axisChart_tube i hε hdet
  refine ⟨⟨fun w => ⟨τ i (coordinates ε !₂[(w : ℂ).re, (w : ℂ).im, 0]), fun h => ?_⟩,
      Continuous.subtype_mk ((hτ.smooth i).continuous.comp ((contDiff_coordinates ε).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)))) _⟩,
    ⟨_, hloc, hinj, hor, hmem,
      ⟨fun z => Real.arctan z / (2 * π),
        Real.arctan_strictMono.div_const Real.two_pi_pos, by fun_prop,
        fun z => ⟨mem_univ _, haxis z⟩⟩, fun w => rfl⟩,
    fun w => by simp [coordinates]⟩
  obtain ⟨h0, h1⟩ := (hmem _).1 h
  simp at h0 h1
  exact Circle.coe_ne_zero w (Complex.ext h0 h1)

/-- One of the two senses of the discs makes the coordinates of a tube keep the orientation of
space at the parameter `0`. -/
theorem exists_det_pos (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < LinearMap.det (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) =>
      τ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0).toLinearMap := by
  show ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    0 < LinearMap.det (fderiv ℝ (τ i ∘ coordinates ε) 0).toLinearMap
  set D := fderiv ℝ (τ i) ((0, 0) : ℝ × ℂ)
  set d := fun ε : ℝ => LinearMap.det (fderiv ℝ (τ i ∘ coordinates ε) 0).toLinearMap
  have e : ∀ ε, coordinates ε 0 = (0, 0) := fun ε => by
    simp [coordinates, Complex.ext_iff]
  have hd1 : d 1 ≠ 0 := by
    have hinj : Function.Injective (fderiv ℝ (τ i ∘ coordinates 1) 0) := by
      rw [fderiv_comp_coordinates hτ]
      exact (hτ.deriv_bijective i _).1.comp (coordinatesDeriv_injective one_ne_zero _)
    exact (LinearEquiv.isUnit_det'
      (LinearEquiv.ofBijective (fderiv ℝ (τ i ∘ coordinates 1) 0).toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)).ne_zero
  have hneg : d (-1) = -d 1 := by
    simp only [d, fderiv_comp_coordinates hτ, e]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    have k : ∀ ε : ℝ, ∀ j, (D.comp (coordinatesDeriv ε 0)).toLinearMap
        (EuclideanSpace.single j 1) =
          ![D (0, 1), ε • D (0, Complex.I), (2 * π)⁻¹ • D (1, 0)] j := fun ε j => by
      rw [← D.map_smul, ← D.map_smul]
      fin_cases j <;>
        exact congrArg D (by simp [coordinatesDeriv])
    simp only [Matrix.det_fin_three, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    simp only [D] at k
    rw [k, k, k, k, k, k]
    simp
    ring
  rcases hd1.lt_or_gt with h | h
  · exact ⟨-1, Or.inr rfl, show 0 < d (-1) by rw [hneg]; linarith⟩
  · exact ⟨1, Or.inl rfl, h⟩

/-- The circle of the disc at the parameter `0` of a tube, run in the sense that respects
orientation, is a positive meridian. -/
theorem exists_isMeridianLoop_tube (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ (ε : ℝ) (γ : C(Circle, ↥L.imageᶜ)), (ε = 1 ∨ ε = -1) ∧
      IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ ∧
        ∀ w : Circle, (γ w : EuclideanSpace ℝ (Fin 3)) = τ i (0, ⟨(w : ℂ).re, ε * (w : ℂ).im⟩) := by
  obtain ⟨ε, hε1, hdet⟩ := hτ.exists_det_pos i
  obtain ⟨γ, hγ, hw⟩ := hτ.isMeridianLoop_tube i
    (show ε ≠ 0 by rcases hε1 with rfl | rfl <;> norm_num) hdet
  exact ⟨ε, γ, hε1, hγ, hw⟩

/-- Every component of a link with open tubes has a positive meridian. -/
theorem exists_isMeridianLoop (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ γ : C(Circle, ↥L.imageᶜ),
      IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ :=
  let ⟨_, γ, _, h, _⟩ := hτ.exists_isMeridianLoop_tube i
  ⟨γ, h⟩

end Canon.Link.IsOpenTubeFamily

end
