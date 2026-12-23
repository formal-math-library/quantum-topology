/-
Boundary values of an antisymmetric form under the exchange of the two points.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold.Propagator.Faces

/-!
# Boundary values under the exchange of the two points

A two-form on pairs of points that changes sign when the points are exchanged has boundary values
along a polar map `Q` if and only if it has them along `Q` with the points exchanged, with the
opposite direction.

## Main results

* `Manifold.HasBoundaryValue.swap`: the boundary values after the exchange.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  {e : E₃ → M} {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {Q : P → M × M} {dom : Set P}
  {depth : Fin k → P →L[ℝ] ℝ} {G : P → E₃}

/-- **Boundary values after the exchange of the two points.** -/
theorem HasBoundaryValue.swap
    (hη : ∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ a b a' b' : E₃,
      η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')])
    (hQ : ∀ q ∈ dom, (∀ i, 0 < depth i q) →
      Q q ∈ finitePairs e ∧ MDifferentiableAt 𝓘(ℝ, P) I₂ Q q)
    (h : HasBoundaryValue η Q dom depth G) :
    HasBoundaryValue η (fun q => (Q q).swap) dom depth fun q => -G q := by
  obtain ⟨F, hF, hFQ, hFb⟩ := h
  refine ⟨fun q => -F q, hF.neg, fun q hq hd => ?_, fun i q hq hd a b ha hb => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hQ q hq hd
    let L : P →L[ℝ] E₃ × E₃ := mfderiv 𝓘(ℝ, P) I₂ Q q
    have hL : ∀ w : P, mfderiv 𝓘(ℝ, P) I₂ (fun q => (Q q).swap) q w = ((L w).2, (L w).1) :=
      fun w => by
        have h5 := ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) (Q q)).comp q h4.hasMFDerivAt).prodMk
          ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) (Q q)).comp q h4.hasMFDerivAt)
        exact congrArg (fun L : P →L[ℝ] E₃ × E₃ => L w) h5.mfderiv
    refine ContinuousAlternatingMap.ext fun v : Fin 2 → P => ?_
    have h6 : F q v = η (Q q) ![L (v 0), L (v 1)] := by
      rw [hFQ q hq hd]
      exact congrArg (η (Q q)) (by ext i : 1; fin_cases i <;> rfl)
    have h7 : (fun i => mfderiv 𝓘(ℝ, P) I₂ (fun q => (Q q).swap) q (v i)) =
        ![((L (v 0)).2, (L (v 0)).1), ((L (v 1)).2, (L (v 1)).1)] := by
      ext i : 1
      fin_cases i <;> exact hL _
    show -F q v = η (Q q).swap fun i => mfderiv 𝓘(ℝ, P) I₂ (fun q => (Q q).swap) q (v i)
    rw [h6, h7]
    exact (hη (Q q).1 (Q q).2 h1 h2 h3 _ _ _ _).symm
  · have hd' : ∀ w, fderiv ℝ (fun q => -G q) q w = -fderiv ℝ G q w := fun w => by
      rw [fderiv_fun_neg]
      rfl
    rw [ContinuousAlternatingMap.neg_apply, hFb i q hq hd a b ha hb, hd', hd']
    exact (SolidAngle.apply_neg _ _ _).symm

end Manifold
