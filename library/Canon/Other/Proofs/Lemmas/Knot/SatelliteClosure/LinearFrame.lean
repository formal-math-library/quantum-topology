import Canon.Other.Proofs.Lemmas.Knot.Satellite.PatternLink
import Canon.Other.Proofs.Knot.Framed.Framing

/-!
# Linear coordinates along a framed curve

The thin patterns in a frame map only depend on its differential along the axis, and so only on
the field along which the real direction of the plane leaves the axis, up to deformation of
framings.

## Main definitions

* `Canon.linFrame`: coordinates that are linear in the plane.
* `Canon.IsFamilyInvariant`: properties kept along families of frame maps.
* `Canon.frameField`: the field along which a frame map leaves its axis.

## Main results

* `Canon.IsFamilyInvariant.linFrame_iff`, `Canon.IsFrameMap.iff_linFrame`: what is kept along
  families depends only on the homotopy class of the field.
* `Canon.isPatternModel_linFrame_iff`: positive linear coordinates with homotopic fields have the
  same models.
* `Canon.IsFrameMap.isPatternModel_iff`: a frame map has the models of its linear coordinates.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Coordinates along `c` that are linear in the plane, the two units going to `A` and `B`. -/
def linFrame (c A B : ℝ → E) (x : ℝ) (ζ : ℂ) : E := c x + ζ.re • A x + ζ.im • B x

/-- The field along which the real unit leaves the axis. -/
def frameField (G : ℝ → ℂ → E) (x : ℝ) : E := fderiv ℝ (uncurry G) (x, 0) (0, 1)

/-- The vector that completes two vectors to a positive frame. -/
def frameCompletion (a b : E) :
    E := !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- A linear map multiplies triple products by its determinant. -/
lemma triple_map (T : E →L[ℝ] E) (a b c : E) :
    triple (T a) (T b) (T c) = T.det * triple a b c := by
  have h : ∀ v : Fin 3 → E, triple (v 0) (v 1) (v 2) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v := fun v => by
    rw [Module.Basis.det_apply, Matrix.det_fin_three, triple_def]
    simp [Module.Basis.toMatrix_apply]
    ring
  simpa [← h, ContinuousLinearMap.det] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp (T : E →ₗ[ℝ] E) ![a, b, c]

/-- A triple product is linear in its last vector. -/
lemma triple_add_smul (a b x y : E) (r s : ℝ) :
    triple a b (r • x + s • y) = r * triple a b x + s * triple a b y := by
  simp [triple_def]; ring

/-- The triple product with the completion is a sum of squares. -/
lemma triple_frameCompletion (a b : E) : triple a b (frameCompletion a b) =
    (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 + (a 0 * b 1 - a 1 * b 0) ^ 2 := by
  simp [triple_def, frameCompletion]; ring

/-- Two independent vectors and their completion form a positive frame. -/
lemma triple_frameCompletion_pos {a b : E} (ha : a ≠ 0) (h : ∀ c : ℝ, b ≠ c • a) :
    0 < triple a b (frameCompletion a b) := by
  rw [triple_frameCompletion]
  by_contra hle
  have e0 : a 1 * b 2 - a 2 * b 1 = 0 := by nlinarith
  have e1 : a 2 * b 0 - a 0 * b 2 = 0 := by nlinarith
  have e2 : a 0 * b 1 - a 1 * b 0 = 0 := by nlinarith
  have hsq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≠ 0 := fun e => ha <| by
    ext i
    fin_cases i <;> simp <;> nlinarith
  refine h ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) ?_
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  rw [eq_div_iff hsq]
  fin_cases i <;> simp
  · linear_combination a 2 * e1 - a 1 * e2
  · linear_combination a 0 * e2 - a 2 * e0
  · linear_combination a 1 * e0 - a 0 * e1

/-- Vectors with non-zero triple product are independent. -/
lemma ne_smul_of_triple_ne_zero {a b c : E} (h : triple a b c ≠ 0) (r : ℝ) : b ≠ r • a := by
  rintro rfl
  exact h (by simp [triple_def]; ring)

/-- The completion is smooth. -/
lemma contDiff_frameCompletion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => frameCompletion (f x) (g x) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [frameCompletion] <;> fun_prop

section linFrame

variable {c A B : ℝ → E}

/-- Linear coordinates are smooth. -/
lemma contDiff_linFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c A B : X → E}
    {z : X → ℂ} (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ fun x => c x + (z x).re • A x + (z x).im • B x :=
  (hc.add ((Complex.reCLM.contDiff.comp hz).smul hA)).add
    ((Complex.imCLM.contDiff.comp hz).smul hB)

variable (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)

include hc hA hB in
/-- The differential of linear coordinates on the axis. -/
lemma hasFDerivAt_linFrame (x : ℝ) : HasFDerivAt (uncurry (linFrame c A B))
    (((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv c x) +
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (A x)) +
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (B x)) (x, 0) := by
  have hfst : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f →
      HasFDerivAt (fun y : ℝ × ℂ => f y.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv f x)) (x, 0) := fun {f} hf => by
    refine ((hf.differentiable (by simp) x).hasDerivAt.hasFDerivAt.comp ((x, (0 : ℂ)) : ℝ × ℂ)
      hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have h1 := hfst hc
  have h2 := ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    (x := (x, (0 : ℂ)))).smul (hfst hA)
  have h3 := ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    (x := (x, (0 : ℂ)))).smul (hfst hB)
  refine ((h1.add h2).add h3).congr_fderiv ?_
  simp

include hc hA hB in
/-- Positive linear coordinates along an embedded closed curve are a frame map. -/
theorem isFrameMap_linFrame (hcp : Periodic c 1) (hAp : Periodic A 1) (hBp : Periodic B 1)
    (hinj : ∀ x x', c x = c x' → ∃ k : ℤ, x' = x + k)
    (hpos : ∀ x, 0 < triple (deriv c x) (A x) (B x)) : IsFrameMap (linFrame c A B) := by
  refine ⟨contDiff_linFrame (hc.comp contDiff_fst) (hA.comp contDiff_fst) (hB.comp contDiff_fst)
    contDiff_snd, fun x ζ => ?_, fun x x' e => hinj x x' ?_, fun x => ?_⟩
  · simp [linFrame, hcp x, hAp x, hBp x]
  · simpa [linFrame] using e
  · rw [(hasFDerivAt_linFrame hc hA hB x).fderiv]
    simpa using hpos x

end linFrame

/-- A property of coordinates that is kept along every smooth family of frame maps. -/
def IsFamilyInvariant (Φ : (ℝ → ℂ → E) → Prop) : Prop :=
  ∀ G : ℝ → ℝ → ℂ → E, (ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2) →
    (∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u)) → (Φ (G 0) ↔ Φ (G 1))

variable {q : ℕ} {w : ℝ → ℂ} {M : Link} {c : ℝ → E} {Φ : (ℝ → ℂ → E) → Prop}

/-- Models are carried both ways along a family of coordinates. -/
theorem isPatternModel_iff_of_family {G : ℝ → ℝ → ℂ → E} (hq : 0 < q)
    (hw : ContDiff ℝ ∞ w) (hws : IsSeparatedPattern q w)
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hGf : ∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u)) :
    IsPatternModel (G 0) q w M ↔ IsPatternModel (G 1) q w M := by
  constructor <;> intro h
  · simpa using IsPatternModel.of_family (G := fun u => G (1 - u)) (w := fun _ => w)
      (hG.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
      (hw.comp contDiff_snd)
      (fun u hu => hGf _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) (fun _ _ => hws) hq
      (by simpa using h)
  · exact IsPatternModel.of_family (w := fun _ => w) hG (hw.comp contDiff_snd) hGf
      (fun _ _ => hws) hq h

/-- Positive linear coordinates along one curve with homotopic fields have the same properties
among those kept along families. -/
theorem IsFamilyInvariant.linFrame_iff (hΦ : IsFamilyInvariant Φ) {A B A' B' : ℝ → E}
    (hc : ContDiff ℝ ∞ c)
    (hcp : Periodic c 1) (hreg : ∀ x, deriv c x ≠ 0)
    (hinj : ∀ x x', c x = c x' → ∃ k : ℤ, x' = x + k) (hB : ContDiff ℝ ∞ B) (hBp : Periodic B 1)
    (hB' : ContDiff ℝ ∞ B') (hBp' : Periodic B' 1)
    (hpos : ∀ x, 0 < triple (deriv c x) (A x) (B x))
    (hpos' : ∀ x, 0 < triple (deriv c x) (A' x) (B' x)) (hom : AreFramingsHomotopic c A A') :
    Φ (linFrame c A B) ↔ Φ (linFrame c A' B') := by
  obtain ⟨W, hW, hWf, rfl, rfl⟩ := hom
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have hdp : Periodic (deriv c) 1 := fun x => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · x) (funext hcp)
  have hWu : ∀ u, ContDiff ℝ ∞ (W u) := fun u => (hWf u).smooth
  -- the completion may be straightened to the normal
  have hstr : ∀ u {B : ℝ → E}, ContDiff ℝ ∞ B → Periodic B 1 →
      (∀ x, 0 < triple (deriv c x) (W u x) (B x)) →
        (Φ (linFrame c (W u) B) ↔ Φ (linFrame c (W u) fun x => frameCompletion (deriv c x) (W u x))) := by
    intro u B hB hBp hpos
    have h := hΦ (fun v => linFrame c (W u)
      (fun x => (1 - v) • B x + v • frameCompletion (deriv c x) (W u x))) ?_ fun v hv =>
        isFrameMap_linFrame hc (hWu u)
          ((hB.const_smul (1 - v)).add ((contDiff_frameCompletion hd (hWu u)).const_smul v)) hcp
          (hWf u).periodic (fun x => by simp only [hBp x, hdp x, (hWf u).periodic x]) hinj
          fun x => ?_
    · simpa using h
    · exact contDiff_linFrame (hc.comp contDiff_snd.fst) ((hWu u).comp contDiff_snd.fst)
        (((contDiff_const.sub contDiff_fst).smul (hB.comp contDiff_snd.fst)).add
          (contDiff_fst.smul (contDiff_frameCompletion (hd.comp contDiff_snd.fst)
            ((hWu u).comp contDiff_snd.fst)))) contDiff_snd.snd
    · rw [triple_add_smul]
      rcases hv.1.eq_or_lt with rfl | h0
      · simpa using hpos x
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) (hpos x).le)
          (mul_pos h0 (triple_frameCompletion_pos (hreg x) ((hWf u).ne_smul_deriv x)))
  rw [hstr 0 hB hBp hpos, hstr 1 hB' hBp' hpos']
  have hWp : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => W y.1 y.2.1 :=
    hW.comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact hΦ (fun v => linFrame c (W v) fun x => frameCompletion (deriv c x) (W v x))
    (contDiff_linFrame (hc.comp contDiff_snd.fst) hWp
      (contDiff_frameCompletion (hd.comp contDiff_snd.fst) hWp) contDiff_snd.snd)
    fun v _ => isFrameMap_linFrame hc (hWu v) (contDiff_frameCompletion hd (hWu v)) hcp (hWf v).periodic
      (fun x => by simp only [hdp x, (hWf v).periodic x]) hinj
      fun x => triple_frameCompletion_pos (hreg x) ((hWf v).ne_smul_deriv x)

/-- Positive linear coordinates along one curve with homotopic fields have the same models. -/
theorem isPatternModel_linFrame_iff (hq : 0 < q) (hw : ContDiff ℝ ∞ w)
    (hws : IsSeparatedPattern q w) {A B A' B' : ℝ → E} (hc : ContDiff ℝ ∞ c)
    (hcp : Periodic c 1) (hreg : ∀ x, deriv c x ≠ 0)
    (hinj : ∀ x x', c x = c x' → ∃ k : ℤ, x' = x + k) (hB : ContDiff ℝ ∞ B) (hBp : Periodic B 1)
    (hB' : ContDiff ℝ ∞ B') (hBp' : Periodic B' 1)
    (hpos : ∀ x, 0 < triple (deriv c x) (A x) (B x))
    (hpos' : ∀ x, 0 < triple (deriv c x) (A' x) (B' x)) (hom : AreFramingsHomotopic c A A') :
    IsPatternModel (linFrame c A B) q w M ↔ IsPatternModel (linFrame c A' B') q w M :=
  IsFamilyInvariant.linFrame_iff (Φ := fun G => IsPatternModel G q w M)
    (fun _ => isPatternModel_iff_of_family hq hw hws) hc hcp hreg hinj hB hBp hB' hBp' hpos hpos'
    hom

namespace IsFrameMap

variable {G : ℝ → ℂ → E} (hG : IsFrameMap G)

include hG

lemma contDiff_axis : ContDiff ℝ ∞ fun x => G x 0 :=
  hG.contDiff.comp (contDiff_id.prodMk contDiff_const)

lemma periodic_axis : Periodic (fun x => G x 0) 1 := fun x => hG.periodic x 0

lemma contDiff_fderiv_apply (v : ℝ × ℂ) :
    ContDiff ℝ ∞ fun x => fderiv ℝ (uncurry G) (x, 0) v :=
  ((hG.contDiff.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
    contDiff_const

lemma periodic_fderiv_apply (v : ℝ × ℂ) :
    Periodic (fun x => fderiv ℝ (uncurry G) (x, 0) v) 1 := fun x => by
  have e : uncurry G = fun y => uncurry G (y + ((1 : ℝ), (0 : ℂ))) :=
    funext fun y => by simp [uncurry, hG.periodic]
  have h : fderiv ℝ (uncurry G) (x + 1, 0) = fderiv ℝ (uncurry G) (x, 0) := by
    conv_rhs => rw [e, fderiv_comp_add_right]
    simp
  show fderiv ℝ (uncurry G) (x + 1, 0) v = _
  rw [h]

lemma deriv_axis (x : ℝ) :
    deriv (fun x => G x 0) x = fderiv ℝ (uncurry G) (x, 0) (1, 0) := by
  have h : HasDerivAt (uncurry G ∘ fun x : ℝ => (x, (0 : ℂ)))
      (fderiv ℝ (uncurry G) (x, 0) (1, 0)) x :=
    ((hG.contDiff.differentiable (by simp)) (x, 0)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℂ)))
  exact h.deriv

lemma deriv_axis_ne_zero (x : ℝ) : deriv (fun x => G x 0) x ≠ 0 := fun h => by
  have := hG.triple_pos x
  rw [← hG.deriv_axis, h] at this
  simp [triple_def] at this

lemma isFraming_frameField : IsFraming (fun x => G x 0) (frameField G) := by
  refine ⟨hG.contDiff_fderiv_apply _, hG.periodic_fderiv_apply _, fun x r => ?_⟩
  rw [hG.deriv_axis]
  exact ne_smul_of_triple_ne_zero (hG.triple_pos x).ne' r

/-- A frame map has the properties kept along families of the linear coordinates of its
differential. -/
theorem iff_linFrame (hΦ : IsFamilyInvariant Φ) :
    Φ G ↔ Φ (linFrame (fun x => G x 0) (frameField G)
      fun x => fderiv ℝ (uncurry G) (x, 0) (0, Complex.I)) := by
  set L := linFrame (fun x => G x 0) (frameField G)
    fun x => fderiv ℝ (uncurry G) (x, 0) (0, Complex.I)
  have hL : IsFrameMap L := isFrameMap_linFrame hG.contDiff_axis (hG.contDiff_fderiv_apply _)
    (hG.contDiff_fderiv_apply _) hG.periodic_axis (hG.periodic_fderiv_apply _)
    (hG.periodic_fderiv_apply _) hG.injective_axis fun x => by
      rw [hG.deriv_axis]; exact hG.triple_pos x
  have h := hΦ (fun u x ζ => (1 - u) • G x ζ + u • L x ζ) ?_ fun u hu => ⟨?_, fun x ζ => ?_, fun x x' e => ?_, fun x => ?_⟩
  · simpa using h
  · exact (((contDiff_const.sub contDiff_fst).smul (hG.contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul (hL.contDiff.comp contDiff_snd)))
  · exact (hG.contDiff.const_smul (1 - u)).add (hL.contDiff.const_smul u)
  · simp only [hG.periodic x ζ, hL.periodic x ζ]
  · refine hG.injective_axis x x' ?_
    have e0 : ∀ y, (1 - u) • G y 0 + u • L y 0 = G y 0 := fun y => by
      simp [L, linFrame, ← add_smul]
    rwa [e0, e0] at e
  · have hd : fderiv ℝ (uncurry fun x ζ => (1 - u) • G x ζ + u • L x ζ) (x, 0) =
        fderiv ℝ (uncurry G) (x, 0) := by
      have h1 := ((hG.contDiff.differentiable (by simp)) (x, 0)).hasFDerivAt
      have h2 : HasFDerivAt (uncurry L) (fderiv ℝ (uncurry G) (x, 0)) (x, 0) := by
        refine (hasFDerivAt_linFrame hG.contDiff_axis (hG.contDiff_fderiv_apply _)
          (hG.contDiff_fderiv_apply _) x).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_)
        simp only [hG.deriv_axis]
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply,
          ← map_smul, ← map_add]
        congr 1
        refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
      refine (((h1.const_smul (1 - u)).add (h2.const_smul u)).congr_fderiv ?_).fderiv
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hd]
    exact hG.triple_pos x

/-- A frame map has the models of the linear coordinates of its differential. -/
theorem isPatternModel_iff (hq : 0 < q) (hw : ContDiff ℝ ∞ w) (hws : IsSeparatedPattern q w) :
    IsPatternModel G q w M ↔ IsPatternModel (linFrame (fun x => G x 0) (frameField G)
      fun x => fderiv ℝ (uncurry G) (x, 0) (0, Complex.I)) q w M :=
  hG.iff_linFrame (Φ := fun G => IsPatternModel G q w M)
    fun _ => isPatternModel_iff_of_family hq hw hws

end IsFrameMap

end Canon
