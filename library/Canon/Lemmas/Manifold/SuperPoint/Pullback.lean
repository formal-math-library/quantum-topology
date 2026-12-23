import Canon.Lemmas.Manifold.SuperPoint.Value

/-!
# Values of pulled back forms

A smooth map `F : M → M'` sends a point `(φ, D)` over `x₀` to the point `(φ ∘ F^*, D ∘ F^*)` over
`F x₀`, and the value of the pull-back of a form at the first is the value of the form at the
second.

## Main results

* `Manifold.SuperPoint.formValue_pullback`: the naturality of values.
-/

open Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ}

/-- Composition with a smooth map, as a homomorphism of the algebras of smooth functions. -/
def compSmoothHom (F : C^∞⟮I, M; I', M'⟯) : C^∞⟮I', M'; ℝ⟯ →ₐ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun g := g.comp F
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- Composition with a smooth map, evaluated. -/
theorem compSmoothHom_apply (F : C^∞⟮I, M; I', M'⟯) (g : C^∞⟮I', M'; ℝ⟯) (y : M) :
    compSmoothHom F g y = g (F y) :=
  rfl

/-- The pull-back of `dg₁ ∧ ⋯ ∧ dgₖ` is the product of the differentials of the composites. -/
theorem diffWedge_compSmoothHom (F : C^∞⟮I, M; I', M'⟯) (g : Fin k → C^∞⟮I', M'; ℝ⟯) (y : M)
    (v : Fin k → TangentSpace I y) :
    diffWedge I (fun a => compSmoothHom F (g a)) y v =
      diffWedge I' g (F y) fun a => mfderiv I I' F y (v a) := by
  rw [diffWedge_apply, diffWedge_apply]
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  exact mvfderiv_comp_apply y ((g a).contMDiff.mdifferentiableAt (by simp))
    (F.contMDiff.mdifferentiableAt (by simp)) (v b)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M']
  {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {x₀ : M} {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A}
  {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}

/-- **Values are natural**: the value of a pulled back form is the value of the form at the image
of the point. -/
theorem formValue_pullback (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥)
    (hx : ∀ f, ε (φ f) = f x₀) (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g)
    (hc : ∀ f g, Commute (φ f) (D g)) (ha : ∀ f g, D f * D g = -(D g * D f))
    (F : C^∞⟮I, M; I', M'⟯) (η : smoothForms I' M' k) :
    formValue x₀ φ D ⟨pullback I I' F η.1, η.2.pullback F.contMDiff⟩ =
      formValue (F x₀) (φ.comp (compSmoothHom F))
        (D.comp (compSmoothHom F).toLinearMap) η := by
  obtain ⟨f, g, hfg⟩ := exists_eventually_eq_sum_monomial I' (F x₀) η.2
  have h1 : ∀ a b, D.comp (compSmoothHom F).toLinearMap (a * b) =
      D.comp (compSmoothHom F).toLinearMap a * φ.comp (compSmoothHom F) b +
        φ.comp (compSmoothHom F) a * D.comp (compSmoothHom F).toLinearMap b := fun a b => by
    show D (compSmoothHom F (a * b)) = _
    rw [map_mul, hD]
    rfl
  rw [formValue_eq (φ := φ.comp (compSmoothHom F)) (D := D.comp (compSmoothHom F).toLinearMap)
      (x₀ := F x₀) hN (fun a => hx _) h1 (fun a b => hc _ _) (fun a b => ha _ _) η f g hfg,
    formValue_eq hN hx hD hc ha ⟨pullback I I' F η.1, η.2.pullback F.contMDiff⟩
      (fun s => compSmoothHom F (f s)) (fun s a => compSmoothHom F (g s a))]
  · rfl
  · filter_upwards [F.contMDiff.continuous.continuousAt.eventually hfg] with y hy v
    show η.1 (F y) (fun a => mfderiv I I' F y (v a)) = _
    rw [hy]
    exact Finset.sum_congr rfl fun s _ => by rw [diffWedge_compSmoothHom, compSmoothHom_apply]

end Manifold.SuperPoint

end
