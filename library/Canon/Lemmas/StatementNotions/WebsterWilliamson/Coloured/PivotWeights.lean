import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightTheory

/-!
# Direct images for pivots and weights

Direct images for pivots extend to other scalars. If they commute with the Frobenius automorphism,
then they restrict to the sums of its generalised eigenspaces.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.PivotImage.baseChange`: the extension of the scalars.
* `WebsterWilliamson.QuotientStack.FlagTheory.PivotImage.part`: the generalised eigenspaces for the
  eigenvalues in a set.
-/

open MvPolynomial

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack.FlagTheory.PivotImage

variable {N : ℕ} {k R : Type} [Field k] [CommRing R] {T : FlagTheory.{w} k R}
  (I : T.PivotImage (N := N))

/-- The extension of the scalars of direct images for pivots. -/
def baseChange (K : Type) [CommRing K] [Algebra R K] : (T.baseChange K).PivotImage (N := N) where
  push p hp := (I.push p hp).baseChange K
  pull_push hf hf' p hp y := by
    have h := congrArg (LinearMap.baseChange K) (LinearMap.ext (f := _ ∘ₗ _) (g := _ ∘ₗ _)
      (I.pull_push hf hf' p hp))
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact congr($h y)
  push_mul p hp := fun h y ↦ by
    have h := congrArg (LinearMap.baseChange K) (LinearMap.ext (f := _ ∘ₗ _) (g := _ ∘ₗ _)
      (I.push_mul p hp h))
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact congr($h y)
  push_eq p hp := fun {y z} h ↦ by
    let e := LinearEquiv.ofBijective _ (T.bijective_pull (p.isAffineBundle_elimination k))
    let g := e.symm.toLinearMap ∘ₗ T.pull (p.entry k).openPart.isSmooth_inclusion
    have hg : g.baseChange K z = y := by
      refine ((T.baseChange K).bijective_pull (p.isAffineBundle_elimination k)).1 (.trans ?_ h.symm)
      have h₁ : e.toLinearMap ∘ₗ g = T.pull (p.entry k).openPart.isSmooth_inclusion :=
        LinearMap.ext fun _ ↦ e.apply_symm_apply _
      exact congr($((LinearMap.baseChange_comp ..).symm.trans
        (congrArg (LinearMap.baseChange K) h₁)) z)
    have h₂ := congrArg (LinearMap.baseChange K) (LinearMap.ext (f := _ ∘ₗ g) fun z ↦
      I.push_eq p hp (y := g z) (e.apply_symm_apply _))
    rw [LinearMap.baseChange_comp, baseChange_eval, map_prod] at h₂
    simp only [map_sub, map_X] at h₂
    exact hg ▸ congr($h₂ z)

variable {I} {φ : T.Endomorphism}

theorem baseChange_push_app {V : Web N} {p : V.Pivot}
    {hp : Function.Injective (V.edge (V.left p.vertex))}
    (h : ∀ y, I.push p hp (φ.app _ y) = φ.app _ (I.push p hp y)) (K : Type) [CommRing K]
    [Algebra R K] (y : (T.baseChange K).H (p.web.stack k)) :
    (I.baseChange K).push p hp ((φ.baseChange K).app _ y) =
      (φ.baseChange K).app _ ((I.baseChange K).push p hp y) := by
  have h := congrArg (LinearMap.baseChange K) (LinearMap.ext (f := _ ∘ₗ _) (g := _ ∘ₗ _) h)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
  exact congr($h y)

variable (I) in
/-- The direct images on the sums of the generalised eigenspaces for the eigenvalues in a set. -/
def part (h : ∀ {V : Web N} (p : V.Pivot) (hp : Function.Injective (V.edge (V.left p.vertex)))
      (y : T.H (p.web.stack k)), I.push p hp (φ.app _ y) = φ.app _ (I.push p hp y)) (A : Set R) :
    (φ.part A).PivotImage (N := N) where
  push p hp := (I.push p hp).restrict fun _ ↦ apply_mem_eigenvaluePart (h p hp)
  pull_push hf hf' p hp y := Subtype.ext (I.pull_push hf hf' p hp y.1)
  push_mul p hp := fun h' y ↦ Subtype.ext (I.push_mul p hp h' y.1)
  push_eq p hp := fun h' ↦ Subtype.ext ((I.push_eq p hp congr(($h').1)).trans
    (φ.coe_eval_part ..).symm)

end WebsterWilliamson.QuotientStack.FlagTheory.PivotImage
