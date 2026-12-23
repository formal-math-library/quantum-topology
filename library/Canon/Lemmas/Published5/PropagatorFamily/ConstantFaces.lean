/-
Boundary values of families of propagators for one framing.
-/
import Canon.Lemmas.Manifold3.KKT.Families.OfPropagator
import Canon.Lemmas.Published5.PropagatorFamily.Exchange
import Canon.Lemmas.Published5.PropagatorFamily.FaceValue

/-!
# Boundary values for one framing

The boundary values of a family of propagators for one framing are the solid angles of directions
that do not depend on the time.

## Main results

* `Published5.extendsAs_diagonal`: the value on the diagonal.
* `Published5.extendsAs_firstInfinity` and its four companions: the values at infinity.
-/

open Set Manifold Manifold3.KKT
open Manifold.PropagatorSanity (pullSolid)
open scoped ContDiff

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {e : E → M} {r : ℝ}
  {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {Ω : (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

/-- On the diagonal the direction is read in the framing. -/
theorem extendsAs_diagonal [T2Space M] (h : IsFamily o e r τ directionForm Ω) (x₀ : M) :
    ExtendsAs Ω (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth
      (pullSolid fun q => framedDirection x₀ τ (q.2.1, q.2.2.2)) :=
  (h.diagonal x₀).congr_value fun _ _ hq _ a b _ _ =>
    (directionForm_framedPoint h.frame x₀ hq.1.1 hq.2.1 a b).trans
      (DFunLike.congr_fun (constantDirectionValue_framedDirection h.frame hq) ![a, b])

/-- The direction where the first point tends to infinity. -/
theorem extendsAs_firstInfinity (h : IsFamily o e r τ directionForm Ω) (x₀ : M) :
    ExtendsAs Ω (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) (pullSolid fun q => -q.2.2.1) :=
  (h.firstInfinity x₀).congr_value fun _ q _ _ a b _ _ =>
    DFunLike.congr_fun (constantDirectionValue_eq (differentiable_firstDirection q.2)) ![a, b]

/-- The direction where the second point tends to infinity. -/
theorem extendsAs_secondInfinity [T2Space M] (h : IsFamily o e r τ directionForm Ω) (x₀ : M) :
    ExtendsAs Ω (Prod.swap ∘ firstMap e x₀) (firstDomain e r x₀) (firstDepth _)
      (pullSolid fun q => q.2.2.1) :=
  (extendsAs_firstInfinity h x₀).exchange_pullSolid (fun _ => (neg_neg _).symm)
    (isPolarMap_first h.frame x₀) h.antisymm

/-- The direction where both points tend to infinity. -/
theorem extendsAs_infinity (h : IsFamily o e r τ directionForm Ω) :
    ExtendsAs Ω (infinityMap e) (infinityDomain r) (twoDepths _)
      (pullSolid fun q => infinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  h.infinity.congr_value fun _ q _ _ a b _ _ =>
    DFunLike.congr_fun (constantDirectionValue_eq (differentiable_infinityDirection q.2)) ![a, b]

/-- The direction where both points tend to infinity, the first one faster. -/
theorem extendsAs_fasterInfinity (h : IsFamily o e r τ directionForm Ω) :
    ExtendsAs Ω (fasterMap e) (fasterDomain r) (twoDepths _)
      (pullSolid fun q => fasterInfinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  h.fasterInfinity.congr_value fun _ q _ _ a b _ _ => DFunLike.congr_fun
    (constantDirectionValue_eq (differentiable_fasterInfinityDirection q.2)) ![a, b]

/-- The direction where both points tend to infinity, the second one faster. -/
theorem extendsAs_secondFaster [T2Space M] (h : IsFamily o e r τ directionForm Ω) :
    ExtendsAs Ω (Prod.swap ∘ fasterMap e) (fasterDomain r) (twoDepths _)
      (pullSolid fun q => -fasterInfinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  (extendsAs_fasterInfinity h).exchange_pullSolid (fun _ => rfl) (isPolarMap_faster h.frame)
    h.antisymm

end Published5
