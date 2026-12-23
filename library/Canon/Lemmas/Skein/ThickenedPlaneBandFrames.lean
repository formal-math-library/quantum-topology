/-
Frame loops of the bands of the thickened Euclidean plane.
-/
import Canon.Lemmas.Skein.ThickenedPlaneFrames

/-!
# Every band of the thickened plane has a frame loop

Along the core of a band of the thickened Euclidean plane, the velocity of the core and the
derivative across the band are linearly independent, and their vector product completes them to a
positively oriented frame which depends continuously on the parameter.  So every band of the
thickened plane has a frame loop.

## Main results

* `Skein.ThickenedPlane.det_crossVector_pos`: two linearly independent vectors and their vector
  product have positive determinant.
* `Skein.ThickenedPlane.exists_isBandFrameLoop`: every band of the thickened plane has a frame
  loop.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

namespace ThickenedPlane

open Manifold FundamentalGroup

/-- The vector product of two vectors of the thickened plane, in the coordinates of the basis
`(e₀, 0)`, `(e₁, 0)`, `(0, 1)`. -/
def crossVector (v w : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[v.1 1 * w.2 - v.2 * w.1 1, v.2 * w.1 0 - v.1 0 * w.2], v.1 0 * w.1 1 - v.1 1 * w.1 0)

/-- The determinant of two vectors and their vector product is the sum of the squares of the
coordinates of the vector product. -/
theorem det_crossVector (v w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    euclideanLineBasis.det ![v, w, crossVector v w] =
      (v.1 1 * w.2 - v.2 * w.1 1) ^ 2 + (v.2 * w.1 0 - v.1 0 * w.2) ^ 2 +
        (v.1 0 * w.1 1 - v.1 1 * w.1 0) ^ 2 := by
  rw [euclideanLineBasis_det]
  simp [crossVector]
  ring

/-- The images of the two coordinate vectors under an injective linear map from the plane to the
thickened plane, with their vector product, have positive determinant. -/
theorem det_crossVector_pos {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ}
    (hD : Function.Injective D) :
    0 < euclideanLineBasis.det ![D (1, 0), D (0, 1), crossVector (D (1, 0)) (D (0, 1))] := by
  rw [det_crossVector]
  set v := D (1, 0) with hv
  set w := D (0, 1) with hw
  by_contra hneg
  have h1 : v.1 1 * w.2 - v.2 * w.1 1 = 0 := by
    nlinarith [sq_nonneg (v.1 1 * w.2 - v.2 * w.1 1), sq_nonneg (v.2 * w.1 0 - v.1 0 * w.2),
      sq_nonneg (v.1 0 * w.1 1 - v.1 1 * w.1 0)]
  have h2 : v.2 * w.1 0 - v.1 0 * w.2 = 0 := by
    nlinarith [sq_nonneg (v.1 1 * w.2 - v.2 * w.1 1), sq_nonneg (v.2 * w.1 0 - v.1 0 * w.2),
      sq_nonneg (v.1 0 * w.1 1 - v.1 1 * w.1 0)]
  have h3 : v.1 0 * w.1 1 - v.1 1 * w.1 0 = 0 := by
    nlinarith [sq_nonneg (v.1 1 * w.2 - v.2 * w.1 1), sq_nonneg (v.2 * w.1 0 - v.1 0 * w.2),
      sq_nonneg (v.1 0 * w.1 1 - v.1 1 * w.1 0)]
  have key : ∀ a c : ℝ, D (a, c) = a • v + c • w := fun a c => by
    have : ((a, c) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + c • ((0, 1) : ℝ × ℝ) := by simp
    rw [this, map_add, map_smul, map_smul]
  have hzero : ∀ a c : ℝ, a • v + c • w = 0 → a = 0 ∧ c = 0 := fun a c h => by
    have h0 : D (a, c) = D 0 := by rw [key, h, map_zero]
    have := hD h0
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have e0 : w.1 0 • v + (-v.1 0) • w = 0 := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simp; ring
      · simp; linarith
    · simp; linarith
  have e1 : w.1 1 • v + (-v.1 1) • w = 0 := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simp; linarith
      · simp; ring
    · simp; linarith
  have e2 : w.2 • v + (-v.2) • w = 0 := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simp; linarith
      · simp; linarith
    · simp; ring
  have hv0 : v = 0 := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simpa using (hzero _ _ e0).2
      · simpa using (hzero _ _ e1).2
    · simpa using (hzero _ _ e2).2
  have h10 : ((1, 0) : ℝ × ℝ) = 0 := hD (by rw [← hv, hv0, map_zero])
  exact one_ne_zero (congrArg Prod.fst h10)

/-- The vector product depends continuously on the two vectors. -/
theorem continuous_crossVector :
    Continuous fun p : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) =>
      crossVector p.1 p.2 := by
  have hc : ∀ i : Fin 2, Continuous fun p :
      (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) => p.1.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_fst)
  have hd : ∀ i : Fin 2, Continuous fun p :
      (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) => p.2.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_snd)
  have hz : Continuous fun p :
      (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) => p.1.2 :=
    continuous_snd.comp continuous_fst
  have hz' : Continuous fun p :
      (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) => p.2.2 :=
    continuous_snd.comp continuous_snd
  refine Continuous.prodMk ?_ (((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0)))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((hc 1).mul hz').sub (hz.mul (hd 1))
  · exact (hz.mul (hd 0)).sub ((hc 0).mul hz')

/-- The differential of a map from the plane to the thickened plane is its derivative as a map
of vector spaces. -/
theorem mfderiv_eq_fderiv_thickenedPlane (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (x : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b x = fderiv ℝ b x := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

/-- **Every band of the thickened plane has a frame loop**: the velocity of the core, the
derivative across the band and their vector product form a positively oriented frame at every
point of the core, and these frames form a closed curve. -/
theorem exists_isBandFrameLoop {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) :
    ∃ φ : C(Circle, OrientedFrameBundle orientation),
      IsBandFrameLoop (Manifold.Orientation.euclidean 2) finrank_eq b φ := by
  obtain ⟨hsm, hper, hinj, -, -⟩ := hb
  have hsm' : ContDiff ℝ ∞ b := by
    have h := hsm 0
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hDc : Continuous fun t : ℝ => fderiv ℝ b (t, 0) :=
    (hsm'.continuous_fderiv (by simp)).comp (by fun_prop)
  have hDinj : ∀ t, Function.Injective (fderiv ℝ b (t, 0)) := fun t => by
    have h := hinj 0 t 0 (by simp)
    rwa [mfderiv_eq_fderiv_thickenedPlane] at h
  have hshift : (fun p : ℝ × ℝ => b (p + (1, 0))) = b := funext fun p => by
    have e : p + (1, 0) = (p.1 + 1, p.2) := Prod.ext rfl (add_zero _)
    rw [e]
    exact hper 0 p.1 p.2
  have hDper : ∀ t : ℝ, fderiv ℝ b (t + 1, 0) = fderiv ℝ b (t, 0) := fun t => by
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := b) (x := (t, 0)) ((1, 0) : ℝ × ℝ)
    rw [hshift] at h
    rw [h]
    simp
  set V : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun t =>
    ![fderiv ℝ b (t, 0) (1, 0), fderiv ℝ b (t, 0) (0, 1),
      crossVector (fderiv ℝ b (t, 0) (1, 0)) (fderiv ℝ b (t, 0) (0, 1))] with hV
  have hVpos : ∀ t, 0 < euclideanLineBasis.det (V t) := fun t => det_crossVector_pos (hDinj t)
  have hVc : Continuous V := by
    have h1 : Continuous fun t : ℝ => fderiv ℝ b (t, 0) (1, 0) := hDc.clm_apply continuous_const
    have h2 : Continuous fun t : ℝ => fderiv ℝ b (t, 0) (0, 1) := hDc.clm_apply continuous_const
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact h1
    · exact h2
    · exact continuous_crossVector.comp (h1.prodMk h2)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set f : ℝ → {x : (EuclideanSpace ℝ (Fin 2) × ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) //
      0 < euclideanLineBasis.det x.2} := fun θ =>
    ⟨(b (θ / (2 * Real.pi), 0), V (θ / (2 * Real.pi))), hVpos _⟩ with hf
  have hfc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hdiv : Continuous fun θ : ℝ => θ / (2 * Real.pi) := continuous_id.div_const _
    exact (hsm'.continuous.comp (hdiv.prodMk continuous_const)).prodMk (hVc.comp hdiv)
  have hfp : Function.Periodic f (2 * Real.pi) := fun θ => by
    have e : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change b ((θ + 2 * Real.pi) / (2 * Real.pi), 0) = b (θ / (2 * Real.pi), 0)
      rw [e]
      exact hper 0 _ _
    · change V ((θ + 2 * Real.pi) / (2 * Real.pi)) = V (θ / (2 * Real.pi))
      rw [e, hV]
      simp only [hDper]
  let γ : C(Circle, {x : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) // 0 < euclideanLineBasis.det x.2}) :=
    ⟨hfp.lift ∘ AddCircle.homeomorphCircle'.symm,
      (continuous_quot_lift _ hfc).comp AddCircle.homeomorphCircle'.symm.continuous⟩
  have hγ : ∀ θ : ℝ, γ (Circle.exp θ) = f θ := fun θ => by
    change hfp.lift (AddCircle.homeomorphCircle'.symm (Circle.exp θ)) = f θ
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨frame.comp γ, fun t => ?_⟩
  have e : 2 * Real.pi * t / (2 * Real.pi) = t := by field_simp
  have hval : frame.comp γ (Circle.exp (2 * Real.pi * t)) = frame (f (2 * Real.pi * t)) := by
    rw [ContinuousMap.comp_apply, hγ]
  rw [hval]
  constructor
  · refine (frame_snd _ 0).trans (tangentBundle_mk_congr ?_ ?_)
    · change b (2 * Real.pi * t / (2 * Real.pi), 0) = b (t, 0)
      rw [e]
    · change V (2 * Real.pi * t / (2 * Real.pi)) 0 = _
      rw [e, mfderiv_eq_fderiv_thickenedPlane]
      rfl
  · refine (frame_snd _ 1).trans (tangentBundle_mk_congr ?_ ?_)
    · change b (2 * Real.pi * t / (2 * Real.pi), 0) = b (t, 0)
      rw [e]
    · change V (2 * Real.pi * t / (2 * Real.pi)) 1 = _
      rw [e, mfderiv_eq_fderiv_thickenedPlane]
      rfl

end ThickenedPlane

end Skein
