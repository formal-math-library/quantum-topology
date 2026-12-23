import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover

/-!
# The two-chart complex of a twisted bundle

A line bundle on a curve with generators on two opens is given by the function by which these
differ.  The two-chart complex of the twist of a bundle by the line bundle is that of the bundle
with the sections on the second chart multiplied by this function.

## Main definitions

* `MainEquivalence.RootRatio.twistedDiff`: the complex.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.DetCohomology

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} (E : (Total f S).Modules) (W : S.left.Opens) {U₀ U₁ : X.Opens}

/-- A function on an open of the curve, on a box over it. -/
abbrev boxFunction (f : X ⟶ Spec (.of k)) (U : X.Opens) :
    Γ(X, U) →+* Γ(Total f S, box f S U W) :=
  ((pullback.fst f S.hom).appLE U (box f S U W) inf_le_left).hom

/-- The product with a function on the curve, linearly over the functions on the base. -/
def boxScale (U : X.Opens) (g : Γ(X, U)) :
    Γ(E, box f S U W) →ₗ[Γ(S.left, W)] Γ(E, box f S U W) where
  toFun s := boxFunction W f U g • s
  map_add' := smul_add _
  map_smul' r s := smul_comm (boxFunction W f U g)
    ((pullback.snd f S.hom).appLE W (box f S U W) (box_le_preimage U W) r) s

/-- The complex of two opens with the sections on the second multiplied by a function. -/
def twistedDiff (U₀ U₁ : X.Opens) (g : Γ(X, U₀ ⊓ U₁)) :
    Γ(E, box f S U₀ W) × Γ(E, box f S U₁ W) →ₗ[Γ(S.left, W)] Γ(E, box f S (U₀ ⊓ U₁) W) :=
  (boxScale E W (U₀ ⊓ U₁) g).comp ((resBox inf_le_right).comp (LinearMap.snd _ _ _)) -
    (resBox inf_le_left).comp (LinearMap.fst _ _ _)

/-- The differential of a pair. -/
theorem twistedDiff_apply (g : Γ(X, U₀ ⊓ U₁)) (s : Γ(E, box f S U₀ W) × Γ(E, box f S U₁ W)) :
    twistedDiff E W U₀ U₁ g s =
      boxFunction W f (U₀ ⊓ U₁) g • E.res (box_mono inf_le_right le_rfl) s.2 -
        E.res (box_mono inf_le_left le_rfl) s.1 :=
  rfl

end MainEquivalence.RootRatio

end
