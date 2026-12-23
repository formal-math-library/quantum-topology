/-
The covariant derivatives `d + A` on the product bundle over a normed space, and the commutator
of their covariant derivatives.
-/
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# The covariant derivatives `d + A` on a product bundle

Over a real normed space `E`, the product bundle `E × F` carries the covariant derivatives
`d + A`, where `A` is a one-form on `E` with values in the endomorphisms of `F`
(`Bundle.Trivial.connectionOfForm`).  This file computes the commutator of the covariant
derivatives along two vector fields, corrected by the bracket: it is `(dA + A ∧ A)(X, Y) s`, that
is `(D_X A) Y s - (D_Y A) X s + A X (A Y s) - A Y (A X s)`
(`Bundle.Trivial.connectionOfForm_curvature`), and shows that `d + A` is of class `C^n` when `A`
is, and satisfies the Leibniz rule for complex-valued functions when the fibre is complex and `A`
commutes with the complex scalars.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bundle.Trivial

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A section of the product bundle `E × F` is differentiable at a point, as a section, exactly
when it is differentiable there as a map `E → F`. -/
theorem mdifferentiableAt_section_iff {σ : (x : E) → Trivial E F x} {x : E} :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x ↔
      DifferentiableAt ℝ (σ : E → F) x := by
  rw [mdifferentiableAt_section]
  exact mdifferentiableAt_iff_differentiableAt

/-- A section of the product bundle `E × F` is of class `C^n` exactly when it is a map `E → F` of
class `C^n`. -/
theorem contMDiff_section_iff {σ : (x : E) → Trivial E F x} {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (fun y => TotalSpace.mk' F y (σ y)) ↔
      ContDiff ℝ n (σ : E → F) := by
  rw [contDiff_iff_contDiffAt]
  refine forall_congr' fun x => ?_
  rw [contMDiffAt_section]
  exact contMDiffAt_iff_contDiffAt

/-- A vector field on the normed space `E` is smooth exactly when it is a smooth map
`E → E`. -/
theorem contMDiff_vectorField_iff {X : (x : E) → TangentSpace 𝓘(ℝ, E) x} :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) E)) ↔ ContDiff ℝ ∞ (X : E → E) := by
  constructor
  · intro h
    exact contDiff_iff_contDiffAt.2 fun x => contMDiffAt_vectorSpace_iff_contDiffAt.1 (h x)
  · intro h x
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2 (contDiff_iff_contDiffAt.1 h x)

/-- On a normed space the differential `mvfderiv` of a function is its Fréchet derivative. -/
theorem mvfderiv_eq_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G)
    (x : E) : mvfderiv 𝓘(ℝ, E) g x = fderiv ℝ g x := by
  ext v
  show NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g x v) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- On a normed space the bracket of two vector fields is `[X, Y] = D_X Y - D_Y X`. -/
theorem mlieBracket_eq (X Y : (x : E) → TangentSpace 𝓘(ℝ, E) x) (x : E) :
    VectorField.mlieBracket 𝓘(ℝ, E) X Y x =
      fderiv ℝ (Y : E → E) x (X x) - fderiv ℝ (X : E → E) x (Y x) := by
  have h : VectorField.mlieBracket 𝓘(ℝ, E) X Y = VectorField.lieBracket ℝ X Y := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  rw [h]
  rfl

/-- The real connection `d + A` on the product bundle `E × F` over a normed space `E`:
`∇_v s = D_v s + A v s`, for a one-form `A` with values in the real endomorphisms of `F`. -/
def connectionOfForm (A : E → E →L[ℝ] F →L[ℝ] F) :
    CovariantDerivative 𝓘(ℝ, E) F (Trivial E F) where
  toFun σ x := fderiv ℝ (σ : E → F) x + (A x).flip (σ x)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ => by
        have h := fderiv_add (mdifferentiableAt_section_iff.1 hσ)
          (mdifferentiableAt_section_iff.1 hσ')
        show fderiv ℝ ((σ : E → F) + σ') x + (A x).flip (σ x + σ' x) = _
        rw [h, map_add]
        abel
      leibniz := fun {σ g x} hσ hg _ => by
        rw [mvfderiv_eq_fderiv]
        have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg)
          (mdifferentiableAt_section_iff.1 hσ)
        show fderiv ℝ (g • (σ : E → F)) x + (A x).flip (g x • σ x) = _
        rw [h]
        refine ContinuousLinearMap.ext fun v => ?_
        show g x • fderiv ℝ (σ : E → F) x v + fderiv ℝ g x v • σ x + A x v (g x • σ x) =
          g x • (fderiv ℝ (σ : E → F) x v + A x v (σ x)) + fderiv ℝ g x v • σ x
        rw [map_smul, smul_add]
        abel }

/-- The connection `connectionOfForm A` takes a section `σ` to `D_v σ + A x v (σ x)` at the point
`x` in the direction `v`. -/
theorem connectionOfForm_apply (A : E → E →L[ℝ] F →L[ℝ] F) (σ : (x : E) → Trivial E F x)
    (x v : E) : connectionOfForm A σ x v = fderiv ℝ (σ : E → F) x v + A x v (σ x) := rfl

/-- The connection `d + A` with a one-form `A` of class `C^n` is of class `C^n`: it carries
sections of class `C^(n + 1)` to one-forms of class `C^n` with values in the bundle. -/
theorem contMDiffCovariantDerivative_connectionOfForm {A : E → E →L[ℝ] F →L[ℝ] F}
    {n : WithTop ℕ∞} (hAs : ContDiff ℝ n A) :
    CovariantDerivative.ContMDiffCovariantDerivative (connectionOfForm A) n := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
    ContinuousLinearMap.id_comp]
  have hσ' : ContDiff ℝ (n + 1) (σ : E → F) := contMDiff_section_iff.1 hσ
  have hflip : ContDiff ℝ n (fun L : E →L[ℝ] F →L[ℝ] F => L.flip) :=
    LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] F) (F := F →L[ℝ] E →L[ℝ] F)
      (ContinuousLinearMap.flipₗᵢ ℝ E F F)
  have h1 : ContDiff ℝ n fun x => (A x).flip := hflip.comp hAs
  have h2 : ContDiff ℝ n fun x => fderiv ℝ (σ : E → F) x + (A x).flip (σ x) :=
    (hσ'.fderiv_right le_rfl).add (h1.clm_apply (hσ'.of_le le_self_add))
  exact (h2.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

/-- The derivative of `∇_Z s = D_Z s + A Z s` for the connection `d + A`. -/
theorem hasFDerivAt_connectionOfForm_apply {A : E → E →L[ℝ] F →L[ℝ] F} {Z : E → E} {σ : E → F}
    {x : E} (hA : DifferentiableAt ℝ A x) (hZ : DifferentiableAt ℝ Z x)
    (hσ : ContDiffAt ℝ 2 σ x) :
    ∃ τ' : E →L[ℝ] F, HasFDerivAt (fun y => fderiv ℝ σ y (Z y) + A y (Z y) (σ y)) τ' x ∧
      ∀ u, τ' u = fderiv ℝ (fderiv ℝ σ) x u (Z x) + fderiv ℝ σ x (fderiv ℝ Z x u)
        + fderiv ℝ A x u (Z x) (σ x) + A x (fderiv ℝ Z x u) (σ x)
        + A x (Z x) (fderiv ℝ σ x u) := by
  have hσ1 : DifferentiableAt ℝ σ x := hσ.differentiableAt (by norm_num)
  have hσ2 : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := hσ2.hasFDerivAt.clm_apply hZ.hasFDerivAt
  have hc2 := hA.hasFDerivAt.clm_apply hZ.hasFDerivAt
  have hc3 := hc2.clm_apply hσ1.hasFDerivAt
  refine ⟨_, h1.add hc3, fun u => ?_⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

/-- The commutator of the covariant derivatives of `d + A`, written with maps of normed
spaces. -/
theorem connectionOfForm_commutator {A : E → E →L[ℝ] F →L[ℝ] F} {X Y : E → E} {σ : E → F}
    {x : E} (hAd : DifferentiableAt ℝ A x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hσ : ContDiffAt ℝ 2 σ x) :
    (fderiv ℝ (fun y => fderiv ℝ σ y (Y y) + A y (Y y) (σ y)) x (X x)
        + A x (X x) (fderiv ℝ σ x (Y x) + A x (Y x) (σ x)))
      - (fderiv ℝ (fun y => fderiv ℝ σ y (X y) + A y (X y) (σ y)) x (Y x)
        + A x (Y x) (fderiv ℝ σ x (X x) + A x (X x) (σ x)))
      - (fderiv ℝ σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x))
        + A x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) (σ x)) =
      fderiv ℝ A x (X x) (Y x) (σ x) - fderiv ℝ A x (Y x) (X x) (σ x)
        + A x (X x) (A x (Y x) (σ x)) - A x (Y x) (A x (X x) (σ x)) := by
  obtain ⟨τY', hτY, hτY'⟩ := hasFDerivAt_connectionOfForm_apply hAd hY hσ
  obtain ⟨τX', hτX, hτX'⟩ := hasFDerivAt_connectionOfForm_apply hAd hX hσ
  have hsym : fderiv ℝ (fderiv ℝ σ) x (X x) (Y x) = fderiv ℝ (fderiv ℝ σ) x (Y x) (X x) :=
    (hσ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) (X x) (Y x)
  rw [hτY.fderiv, hτX.fderiv, hτY', hτX', hsym]
  simp only [map_add, map_sub, sub_apply]
  abel

/-- The derivative of a one-form with values in endomorphisms, evaluated. -/
theorem fderiv_apply_apply {A : E → E →L[ℝ] F →L[ℝ] F} {x : E} (hAd : DifferentiableAt ℝ A x)
    (v w : E) (z : F) : fderiv ℝ (fun y => A y w z) x v = fderiv ℝ A x v w z := by
  have h := (hAd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
  rw [h.fderiv]
  simp

/-- **The curvature of `d + A` is `dA + A ∧ A`.**  For the connection `∇ = d + A` on the product
bundle, vector fields `X`, `Y` differentiable at `x` and a section `s` twice continuously
differentiable at `x`,
`∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s = (D_X A) Y s - (D_Y A) X s + A X (A Y s) - A Y (A X s)` at
`x`, where `(D_v A) w z` is the derivative at `x` along `v` of the map `y ↦ A y w z`. -/
theorem connectionOfForm_curvature {A : E → E →L[ℝ] F →L[ℝ] F}
    {X Y : (x : E) → TangentSpace 𝓘(ℝ, E) x} {σ : (x : E) → Trivial E F x} {x : E}
    (hAd : DifferentiableAt ℝ A x) (hX : DifferentiableAt ℝ (X : E → E) x)
    (hY : DifferentiableAt ℝ (Y : E → E) x) (hσ : ContDiffAt ℝ 2 (σ : E → F) x) :
    connectionOfForm A (fun y => connectionOfForm A σ y (Y y)) x (X x)
        - connectionOfForm A (fun y => connectionOfForm A σ y (X y)) x (Y x)
        - connectionOfForm A σ x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x) =
      fderiv ℝ (fun y => A y (Y x) (σ x)) x (X x) - fderiv ℝ (fun y => A y (X x) (σ x)) x (Y x)
        + A x (X x) (A x (Y x) (σ x)) - A x (Y x) (A x (X x) (σ x)) := by
  have e1 : fderiv ℝ (fun y => A y (Y x) (σ x)) x (X x) = fderiv ℝ A x (X x) (Y x) (σ x) :=
    fderiv_apply_apply hAd _ _ _
  have e2 : fderiv ℝ (fun y => A y (X x) (σ x)) x (Y x) = fderiv ℝ A x (Y x) (X x) (σ x) :=
    fderiv_apply_apply hAd _ _ _
  rw [mlieBracket_eq, e1, e2]
  exact connectionOfForm_commutator hAd hX hY hσ

/-- The expression `(dA + A ∧ A)(X, Y) s` is smooth for smooth `A`, `X`, `Y`, `s`. -/
theorem contDiff_connectionOfForm_commutator {A : E → E →L[ℝ] F →L[ℝ] F} {X Y : E → E}
    {σ : E → F} (hAs : ContDiff ℝ ∞ A) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun x : E =>
      fderiv ℝ (fun y => A y (Y x) (σ x)) x (X x) - fderiv ℝ (fun y => A y (X x) (σ x)) x (Y x)
        + A x (X x) (A x (Y x) (σ x)) - A x (Y x) (A x (X x) (σ x)) := by
  have hD : ∀ {Z W : E → E}, ContDiff ℝ ∞ Z → ContDiff ℝ ∞ W →
      ContDiff ℝ ∞ fun x : E => fderiv ℝ (fun y => A y (W x) (σ x)) x (Z x) := by
    intro Z W hZ hW
    have hu : ContDiff ℝ ∞ (Function.uncurry fun (x y : E) => A y (W x) (σ x)) :=
      ((hAs.comp contDiff_snd).clm_apply (hW.comp contDiff_fst)).clm_apply
        (hσ.comp contDiff_fst)
    exact ContDiff.fderiv_apply hu contDiff_id hZ (by simp)
  exact (((hD hX hY).sub (hD hY hX)).add
    ((hAs.clm_apply hX).clm_apply ((hAs.clm_apply hY).clm_apply hσ))).sub
    ((hAs.clm_apply hY).clm_apply ((hAs.clm_apply hX).clm_apply hσ))

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The connection `d + A` on the product bundle with a complex fibre satisfies the Leibniz rule
for complex-valued functions when each `A x v` commutes with the complex scalars. -/
theorem connectionOfForm_smul_complex {A : E → E →L[ℝ] F →L[ℝ] F}
    (hA : ∀ x v (c : ℂ) z, A x v (c • z) = c • A x v z) {σ : (x : E) → Trivial E F x}
    {f : E → ℂ} {x : E}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) :
    connectionOfForm A (f • σ) x =
      f x • connectionOfForm A σ x + (mvfderiv 𝓘(ℝ, E) f x).smulRight (σ x) := by
  rw [mvfderiv_eq_fderiv]
  have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hf)
    (mdifferentiableAt_section_iff.1 hσ)
  show fderiv ℝ (f • (σ : E → F)) x + (A x).flip (f x • σ x) = _
  rw [h]
  refine ContinuousLinearMap.ext fun v => ?_
  show f x • fderiv ℝ (σ : E → F) x v + fderiv ℝ f x v • σ x + A x v (f x • σ x) =
    f x • (fderiv ℝ (σ : E → F) x v + A x v (σ x)) + fderiv ℝ f x v • σ x
  rw [hA, smul_add]
  abel

end Complex

end Bundle.Trivial
