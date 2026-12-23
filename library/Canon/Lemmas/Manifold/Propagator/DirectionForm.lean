/-
The solid angle of a vector-valued function on a manifold.
-/
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# The solid angle of a vector-valued function

The pull-back of the solid angle form by a function `G` to three-space is smooth and closed
where `G` is smooth and not zero, changes sign with `G`, and sees only the ray of `G`.

## Main definitions and results

* `Manifold.directionAngle I G`: the pull-back.
* `Manifold.isSmoothFormOn_directionAngle`, `Manifold.extDeriv_directionAngle`.
* `Manifold.directionAngle_neg`, `Manifold.directionAngle_smul`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The solid angle form of three-space is smooth away from the origin. -/
theorem contDiffAt_solidAngleForm {y : E₃} (hy : y ≠ 0) : ContDiffAt ℝ ∞ solidAngleForm y :=
  (contDiffAt_const.mul ((contDiffAt_id.norm ℝ hy).pow 3)).inv
    (by have := norm_ne_zero_iff.2 hy; positivity) |>.smul spaceVolume.curryLeft.contDiff.contDiffAt

/-- The solid angle form, read as a form on the manifold three-space, is smooth away from the
origin. -/
theorem isSmoothFormOn_solidAngleForm :
    IsSmoothFormOn 𝓘(ℝ, E₃) ({0}ᶜ : Set E₃)
      (fun y => solidAngleForm y : (y : E₃) → TangentSpace 𝓘(ℝ, E₃) y [⋀^Fin 2]→L[ℝ] ℝ) := by
  intro y hy
  have h := formInChart_modelSpace 𝓘(ℝ, E₃) (V := ℝ) (k := 2) y solidAngleForm
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_
    (Eventually.of_forall fun z => congrFun h z) (congrFun h _)
  simpa [chartAt_self_eq] using (contDiffAt_solidAngleForm hy).contDiffWithinAt (s := univ)

/-- The pull-back of the solid angle form by a function to three-space. -/
def directionAngle (G : M → E₃) : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback I 𝓘(ℝ, E₃) G fun y => solidAngleForm y

variable {I}

/-- The value of the solid angle of a function. -/
theorem directionAngle_apply (G : M → E₃) (x : M) (v : Fin 2 → TangentSpace I x) :
    directionAngle I G x v = solidAngleForm (G x) fun i => mfderiv I 𝓘(ℝ, E₃) G x (v i) :=
  pullback_apply _ _ _ _

/-- It depends only on the germ of the function. -/
theorem directionAngle_congr {G G' : M → E₃} {x : M} (h : G =ᶠ[𝓝 x] G') :
    directionAngle I G x = directionAngle I G' x := by
  ext v
  rw [directionAngle_apply, directionAngle_apply, h.mfderiv_eq, h.self_of_nhds]

/-- On a normed space it is the solid angle on the derivative. -/
theorem directionAngle_self {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (G : P → E₃)
    (q : P) :
    directionAngle 𝓘(ℝ, P) G q =
      (show P [⋀^Fin 2]→L[ℝ] ℝ from
        (solidAngleForm (G q)).compContinuousLinearMap (fderiv ℝ G q)) := by
  ext v
  rw [directionAngle_apply, mfderiv_eq_fderiv]
  rfl

/-- The solid angle of a negated function is the negative. -/
theorem directionAngle_neg (G : M → E₃) (x : M) :
    directionAngle I (fun y => -G y) x = -directionAngle I G x := by
  have hd : mfderiv I 𝓘(ℝ, E₃) (fun y => -G y) x = -mfderiv I 𝓘(ℝ, E₃) G x :=
    mfderiv_neg
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  rw [ContinuousAlternatingMap.neg_apply, directionAngle_apply, directionAngle_apply, hd]
  let L : E →L[ℝ] E₃ := mfderiv I 𝓘(ℝ, E₃) G x
  show solidAngleForm (-G x) (⇑(-L) ∘ ![a, b]) = -solidAngleForm (G x) (⇑L ∘ ![a, b])
  have e : ∀ L : E →L[ℝ] E₃, (⇑L ∘ ![a, b] : Fin 2 → E₃) = ![L a, L b] := fun L => by
    ext i : 1
    fin_cases i <;> rfl
  rw [e, e]
  exact SolidAngle.apply_neg _ _ _

/-- Rescaling by a positive function does not change the solid angle. -/
theorem directionAngle_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → E₃}
    {c : P → ℝ} {q : P} (hG : DifferentiableAt ℝ G q) (hc : DifferentiableAt ℝ c q)
    (h : 0 < c q) :
    directionAngle 𝓘(ℝ, P) (fun x => c x • G x) q = directionAngle 𝓘(ℝ, P) G q := by
  rw [directionAngle_self, directionAngle_self]
  refine ContinuousAlternatingMap.ext fun (v : Fin 2 → P) => ?_
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  have hd : ∀ w, fderiv ℝ (fun x => c x • G x) q w =
      c q • fderiv ℝ G q w + (fderiv ℝ c q w / c q) • (c q • G q) := fun w => by
    rw [show fderiv ℝ (fun x => c x • G x) q = _ from (hc.hasFDerivAt.smul hG.hasFDerivAt).fderiv]
    simp [smul_smul, h.ne']
  have e : ∀ L : P →L[ℝ] E₃, (⇑L ∘ ![a, b] : Fin 2 → E₃) = ![L a, L b] := fun L => by
    ext i : 1
    fin_cases i <;> rfl
  show solidAngleForm (c q • G q) (⇑(fderiv ℝ (fun x => c x • G x) q) ∘ ![a, b]) =
    solidAngleForm (G q) (⇑(fderiv ℝ G q) ∘ ![a, b])
  rw [e, e, hd a, hd b, SolidAngle.apply_add_radial, SolidAngle.apply_smul _ _ _ h]

/-- The pull-back of the solid angle of a function is that of the composite. -/
theorem pullback_directionAngle_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {Q : N → M} {G : M → E₃} {q : N}
    (hG : MDifferentiableAt I 𝓘(ℝ, E₃) G (Q q)) (hQ : MDifferentiableAt J I Q q) :
    pullback J I Q (directionAngle I G) q = directionAngle J (G ∘ Q) q := by
  ext v
  rw [pullback_apply, directionAngle_apply, directionAngle_apply, mfderiv_comp q hG hQ]
  rfl

variable [IsManifold I ∞ M] {U : Set M} {G : M → E₃}

/-- The solid angle of a function is smooth where the function is smooth and not zero. -/
theorem isSmoothFormOn_directionAngle (hU : IsOpen U)
    (hG : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, E₃) ∞ G x) (h0 : ∀ x ∈ U, G x ≠ 0) :
    IsSmoothFormOn I U (directionAngle I G) :=
  isSmoothFormOn_solidAngleForm.pullback hU hG fun x hx => h0 x hx

/-- The solid angle of a function is closed where the function is smooth and not zero. -/
theorem extDeriv_directionAngle (hU : IsOpen U)
    (hG : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, E₃) ∞ G x) (h0 : ∀ x ∈ U, G x ≠ 0) {x : M} (hx : x ∈ U) :
    extDeriv I (directionAngle I G) x = 0 := by
  rw [directionAngle,
    isSmoothFormOn_solidAngleForm.extDeriv_pullback hU hG (fun y hy => h0 y hy) hx]
  ext v
  rw [pullback_apply, extDeriv_self]
  show _root_.extDeriv solidAngleForm (G x) _ = 0
  rw [SolidAngle.extDeriv_eq_zero _ (h0 x hx)]
  rfl

end Manifold

end
