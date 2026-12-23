/-
Directions at infinity that do not depend on the time.
-/
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Canon.Lemmas.Manifold3.KKT.Family
import Canon.Lemmas.Manifold3.KKT.Primitive.Polar
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# Boundary values that do not depend on the time

The direction in which two points tend to infinity is a smooth function of its arguments.  The solid
angle of a direction that does not depend on the time is a pull-back from the product with the line.
-/

open Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The solid angle at the first axis does not vanish on the two others. -/
theorem solidAngleForm_single_ne_zero : solidAngleForm (EuclideanSpace.single 0 1)
    ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] ≠ 0 := by
  rw [SolidAngle.apply_eq_det]
  simp [Matrix.det_fin_three]

/-- The solid angle of a linear map. -/
theorem pullSolid_continuousLinearMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] E) (q a b : P) : pullSolid L q ![a, b] = solidAngleForm (L q) ![L a, L b] :=
  congrArg (solidAngleForm (L q)) (funext fun i => by
    fin_cases i
    · exact congrArg (fun A : P →L[ℝ] E => A a) L.fderiv
    · exact congrArg (fun A : P →L[ℝ] E => A b) L.fderiv)

/-- A value of Gauss's form on the three-sphere. -/
theorem sphereForm_ne_zero (x : E) : sphereForm ((x : S), ((x + EuclideanSpace.single 0 1 : E) : S))
    ![((0, EuclideanSpace.single 1 1) : E × E), ((0, EuclideanSpace.single 2 1) : E × E)] ≠ 0 := by
  have h := pullSolid_continuousLinearMap
    (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)
    (x, x + EuclideanSpace.single 0 1) (0, EuclideanSpace.single 1 1) (0, EuclideanSpace.single 2 1)
  refine ne_of_eq_of_ne h ?_
  simpa using solidAngleForm_single_ne_zero

/-- The direction where both points tend to infinity and the first one faster is smooth. -/
theorem contDiff_fasterInfinityDirection :
    ContDiff ℝ ∞ fun q : ℝ × E × E => fasterInfinityDirection q.1 q.2.1 q.2.2 := by
  unfold fasterInfinityDirection
  exact ((contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)).smul
    (contDiff_snd.comp contDiff_snd)).sub
      (((contDiff_snd.comp contDiff_snd).norm_sq ℝ).smul (contDiff_fst.comp contDiff_snd))

/-- The solid angle of a direction that does not depend on the time. -/
theorem constantDirectionValue_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → E}
    {q : ℝ × P} (hG : DifferentiableAt ℝ G q.2) :
    constantDirectionValue G q = pullSolid (fun q : ℝ × P => G q.2) q :=
  congrArg (solidAngleForm (G q.2)).compContinuousLinearMap
    (hG.hasFDerivAt.comp q hasFDerivAt_snd).fderiv.symm

/-- The solid angle of the direction on the diagonal, read in a framing that does not depend on the
time. -/
theorem constantDirectionValue_framedDirection {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] [T1Space M] {o : Manifold.Orientation (𝓡 3) M} {e : E → M} {r : ℝ}
    {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsStandardAtInfinity o e r τ) {x₀ : M}
    {q : ℝ × E × ℝ × E} (hq : q.2 ∈ diagonalDomain e x₀) :
    constantDirectionValue (fun q : E × ℝ × E => framedDirection x₀ τ (q.1, q.2.2)) q =
      pullSolid (fun q : ℝ × E × ℝ × E => framedDirection x₀ τ (q.2.1, q.2.2.2)) q :=
  constantDirectionValue_eq ((contDiffAt_framedDirection isOpen_compl_singleton hτ.2.2.2.1 x₀
    (w := (q.2.1, q.2.2.2)) hq.1.1 hq.2.1).differentiableAt (by simp) |>.comp q.2
      (f := fun q : E × ℝ × E => (q.1, q.2.2)) (by fun_prop))

/-- An extension whose value on the faces is the solid angle of a direction. -/
theorem extendsAs_pullSolid_iff {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Ω : (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ} {Q : P → M × M}
    {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : ℝ × P → E} :
    ExtendsAs Ω Q dom depth (pullSolid G) ↔
      ∃ F : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F (Set.univ ×ˢ dom) ∧
        (∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) →
          F q = (Ω (q.1, Q q.2)).compContinuousLinearMap
            (mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w => (w.1, Q w.2)) q)) ∧
        ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
          depth i b.2 = 0 →
            F q ![a, b] = solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b] := by
  have h : ∀ q a b : ℝ × P, ⇑(fderiv ℝ G q) ∘ ![a, b] = ![fderiv ℝ G q a, fderiv ℝ G q b] :=
    fun q a b => by ext i : 1; fin_cases i <;> rfl
  simp only [ExtendsAs, pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply, h]

/-- The direction where the first point tends to infinity is differentiable. -/
theorem differentiable_firstDirection : Differentiable ℝ fun q : ℝ × E × E => -q.2.1 := by
  fun_prop

/-- The direction where both points tend to infinity is differentiable. -/
theorem differentiable_infinityDirection :
    Differentiable ℝ fun q : ℝ × ℝ × E × E => infinityDirection q.2.1 q.2.2.1 q.2.2.2 :=
  (contDiff_infinityDirection.differentiable (by simp)).comp
    (f := fun q : ℝ × ℝ × E × E => (q.2.1, q.2.2.1, q.2.2.2)) (by fun_prop)

/-- The direction where both points tend to infinity, the first one faster, is differentiable. -/
theorem differentiable_fasterInfinityDirection :
    Differentiable ℝ fun q : ℝ × ℝ × E × E => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2 :=
  (contDiff_fasterInfinityDirection.differentiable (by simp)).comp
    (f := fun q : ℝ × ℝ × E × E => (q.2.1, q.2.2.1, q.2.2.2)) (by fun_prop)

end Published5
