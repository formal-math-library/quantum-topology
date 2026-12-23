import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLink
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# Small loops round carried cores

The circles of the discs of thin tubes are meridians, and their longitudes link curves off the
tubes as the cores do. Under two gluings a circle of a carried core is a longitude of the old
component and its longitude is a circle of the old one, run backwards.

## Main definitions

* `Canon.Link.IsOpenTubeFamily.framedTubes`

## Main results

* `Canon.Link.IsOpenTubeFamily.linkingNumber_longitude_eq`
* `Canon.Link.IsSurgeryGluing.coreMap_apply_mul_unitPoint`
* `Canon.Link.IsSurgeryGluing.tubeSign_coresTube`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma unitPoint_periodic : Periodic unitPoint 1 := unitPoint_add_one

lemma unitPoint_ne_zero (t : ℝ) : unitPoint t ≠ 0 := fun e => by
  simpa [e] using norm_unitPoint t

lemma unitPoint_zero : unitPoint 0 = 1 := by simp [unitPoint]

/-- The circle run in a sense. -/
lemma mk_cos_sin_eq_unitPoint {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    (⟨(Circle.exp (2 * π * t) : ℂ).re, s * (Circle.exp (2 * π * t) : ℂ).im⟩ : ℂ) =
      unitPoint (s * t) := by
  have h : unitPoint (s * t) = Complex.exp (((s * (2 * π * t) : ℝ) : ℂ) * Complex.I) := by
    rw [unitPoint, Circle.coe_exp]; congr 2; push_cast; ring
  rw [h]
  rcases hs with rfl | rfl <;> apply Complex.ext <;>
    simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im]

/-- Squeezing scales the unit circle. -/
lemma squeeze_unitPoint {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    squeeze δ (unitPoint t) = ((δ * (√2)⁻¹ : ℝ) : ℂ) * unitPoint t := by
  rw [squeeze_eq hδ, norm_unitPoint, Complex.real_smul]
  norm_num

/-- Squeezing keeps the sign of a tube. -/
theorem tubeSign_comp_squeeze {f : ℝ × ℂ → E3} (hf : DifferentiableAt ℝ f (0, 0)) {δ : ℝ}
    (hδ : 0 < δ) : tubeSign (fun p => f (p.1, squeeze δ p.2)) = tubeSign f := by
  have h : HasFDerivAt (fun p : ℝ × ℂ => f (p.1, squeeze δ p.2))
      ((fderiv ℝ f (0, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((δ • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) (0, 0) := by
    refine HasFDerivAt.comp _ ?_ (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).prodMk
      ((hasFDerivAt_squeeze_zero hδ).comp ((0 : ℝ), (0 : ℂ))
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt))
    simpa [squeeze_zero] using hf.hasFDerivAt
  set D := fderiv ℝ f (0, 0) with hDdef
  have e : ∀ a b c : E3, tripleProduct a (δ • b) (δ • c) = δ ^ 2 * tripleProduct a b c :=
    fun a b c => by simp [tripleProduct, Matrix.det_fin_three]; ring
  have hsm : ∀ z : ℂ, D (0, δ • z) = δ • D (0, z) := fun z => by
    rw [← map_smul]; simp
  rw [tubeSign, tubeSign, h.fderiv, ← hDdef]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    ContinuousLinearMap.id_apply, smul_zero]
  rw [hsm 1, hsm Complex.I, e]
  have hδ2 : 0 < δ ^ 2 := by positivity
  set x := tripleProduct (D (1, 0)) (D (0, 1)) (D (0, Complex.I))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hδ2 hx), Real.sign_of_neg hx]
  · rw [hx, mul_zero]
  · rw [Real.sign_of_pos (mul_pos hδ2 hx), Real.sign_of_pos hx]

/-- A curve run in a sense links in that sense. -/
lemma linkingNumber_comp_sense {γ δ : ℝ → E3} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : AreDisjointLoops γ δ) (h' : AreDisjointLoops (fun t => γ ((s : ℝ) * t)) δ) :
    Canon.linkingNumber h' = s * Canon.linkingNumber h := by
  rcases hs with rfl | rfl
  · rw [one_mul]
    congr 1
    funext t
    simp
  · rw [neg_one_mul, ← linkingNumber_comm h', ← linkingNumber_comm h,
      ← linkingNumber_comp_neg_right h.symm]
    congr 1
    funext t
    simp

namespace Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}

/-- Squeezed tubes have the sign of the tubes. -/
theorem tubeSign_shrink (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) {δ : ℝ}
    (hδ : 0 < δ) : tubeSign (fun p => τ i (p.1, squeeze δ p.2)) = tubeSign (τ i) :=
  tubeSign_comp_squeeze ((hτ.smooth i).differentiable (by simp) _) hδ

/-- The circle of radius one of a disc, run in the sense of the tube, is a positive meridian. -/
theorem exists_circle_meridian (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ γ : C(Circle, ↥L.complement),
      IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ ∧
        ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : E3) = τ i (0, unitPoint (tubeSign (τ i) * t)) := by
  obtain ⟨γ, hγ, hw⟩ := hτ.exists_isMeridianLoop_tubeSign i
  exact ⟨γ, hγ, fun t => (hw _).trans (congrArg (fun z => τ i (0, z))
    (mk_cos_sin_eq_unitPoint (hτ.tubeSign_mul_tripleProduct_pos i (0, 0)).1 t))⟩

/-- A longitude links a curve off its tube as the core does. -/
theorem linkingNumber_longitude_eq (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    {δ : ℝ → E3} (h : AreDisjointLoops (L.curve i) δ)
    (hl : AreDisjointLoops (fun t => τ i (t, 1)) δ)
    (hoff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t s, τ i (t, (x : ℂ)) ≠ δ s) :
    Canon.linkingNumber hl = Canon.linkingNumber h := by
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have e := CircleSurgery.gaussLinkingIntegral_family_eq (F := fun y => τ i (y.2, (y.1 : ℂ)))
    ((hτ.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
    (fun x t => hτ.periodic i t _) h.contDiff_right h.periodic_right (a := 1) (b := 0)
    fun x hx t s => hoff x (by rwa [uIcc_of_ge zero_le_one] at hx) t s
  simp only [Complex.ofReal_one, Complex.ofReal_zero, hτ.core] at e
  rw [e, linkingNumber_cast]

/-- A circle of a disc does not link a curve off the disc. -/
theorem linkingNumber_circle_eq_zero (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    {δ : ℝ → E3} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hl : AreDisjointLoops (fun t => τ i (0, unitPoint (s * t))) δ)
    (hoff : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ u, τ i (0, z) ≠ δ u) :
    Canon.linkingNumber hl = 0 := by
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have e := CircleSurgery.gaussLinkingIntegral_family_eq
    (F := fun y => τ i (0, (y.1 : ℂ) * unitPoint (s * y.2)))
    ((hτ.smooth i).comp (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (contDiff_unitPoint.comp (contDiff_const.mul contDiff_snd)))))
    (fun x t => by
      rcases hs with rfl | rfl
      · simp only [one_mul, unitPoint_periodic t]
      · simp only [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring, unitPoint_periodic.sub_eq])
    hl.contDiff_right hl.periodic_right (a := 1) (b := 0) fun x hx t u => hoff _ (by
      rw [uIcc_of_ge zero_le_one] at hx
      rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact hx.2) u
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul] at e
  rw [e]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]

/-- A link with tubes, framed by them. -/
def framedTubes (hτ : L.IsOpenTubeFamily τ) : SpatialFramedLink where
  toLink := L
  framing := tubeVector τ
  isFraming := hτ.isFraming_tubeVector

/-- The tubes realise the framing numbers of the link framed by them. -/
theorem hasTubeFramings_framedTubes (hτ : L.IsOpenTubeFamily τ) :
    hτ.framedTubes.toLink.HasTubeFramings τ hτ.framedTubes.framingNumber := by
  refine ⟨hτ, fun i => ?_⟩
  have h := hτ.areDisjointLoops i (c := 1) one_ne_zero
  simp only [Complex.ofReal_one] at h
  have hd : ∀ j, AreDisjointLoops (L.curve j) fun t => τ j (t, 1) := fun j => by
    simpa using hτ.areDisjointLoops j (c := 1) one_ne_zero
  refine ⟨h, ((hτ.framedTubes).framingNumber_eq_of_hasPushOffLinking i ?_).symm⟩
  exact Link.HasTubeFramings.hasPushOffLinking
    (f := fun j => Canon.linkingNumber (hd j)) ⟨hτ, fun j => ⟨hd j, rfl⟩⟩ i

end Link.IsOpenTubeFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- Off the core a carried torus is the old tube, its factors exchanged. -/
lemma coreMap_apply_mul_unitPoint (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (i : Fin L'.numComponents) (t u : ℝ) {r : ℝ}
    (hr : 0 < r) : g.coreMap g' i (t, (r : ℂ) * unitPoint u) =
      g.exteriorCoord
        (ψ' (toSphereThree (τ' i (u, (r : ℂ) * unitPoint (-tubeSign (τ' i) * t))))) := by
  rw [coreMap, g'.gluing i _ u r hr]

/-- Squeezed tubes of carried cores are positive. -/
lemma tubeSign_coresTube (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    {i : Fin L'.numComponents} (h : σ' i (0, 0) ∈ exteriorDomain ψ σ) {δ : ℝ} (hδ : 0 < δ) :
    tubeSign (fun p => g.coreMap g' i (p.1, squeeze δ p.2)) = 1 := by
  rw [tubeSign_comp_squeeze ((g.contDiffAt_coreMap g' (i := i) (p := (0, 0))
    (by simpa using h)).1.differentiableAt (by simp)) hδ]
  exact Real.sign_of_pos (g.tripleProduct_coreMap_pos g' h)

end Link.IsSurgeryGluing

end Canon

end
