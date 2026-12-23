import Canon.Lemmas.ClassicalLanglands.Fourier.TensorExact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedSections

/-!
# The generators of the pullback of an induced D-module

The map of `p^* M ⊗ P` to `p^*(D ⊗ M) ⊗ P` induced by the unit of induction is, on affine opens in
a frame, the inclusion of `M(U) ⊗ P(W)` in `(D(U) ⊗ M(U)) ⊗ P(W)`.

## Main results

* `ClassicalLanglands.inducedTensorUnit`: the map.
* `ClassicalLanglands.ConnectionAlong.twistSection_twistBase`: the map on affine opens.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The unit of induction on a section over an open. -/
theorem induceActionAdjunction_unit_app (M : X.left.Modules) (U : X.left.Opens) (m : Γ(M, U)) :
    (((induceActionAdjunction X).unit.app M).app U).hom m =
      inductionSection M U (inductionTmul M 1 m) :=
  rfl

/-- The map `p^* M ⊗ P ⟶ p^*(D ⊗ M) ⊗ P`. -/
abbrev inducedTensorUnit (p : Z ⟶ X) (P : Z.left.Modules) (M : X.left.Modules) :
    relativeTensor p M P ⟶ ConnectionAlong.tensorSheaf p P ((induceAction X).obj M) :=
  (moduleBimodule p P).sheafTensor.map ((induceActionAdjunction X).unit.app M).val

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable {U : X.left.Opens} {n : ℕ}
  (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (M : X.left.Modules) {p : Z ⟶ X} {P : Z.left.Modules}
  {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)

/-- On affine opens the map induced by the unit is the inclusion of the generators. -/
theorem twistSection_twistBase :
    letI := pulledModule p P h
    ∀ z : Γ(M, U) ⊗[Γ(X.left, U)] Γ(P, W),
      twistSection (P := P) Φ hΦ M h (Φ.twistBase Γ(M, U) z) =
        ((inducedTensorUnit p P M).app W).hom
          (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W
            (presheafPairing p M P h (TensorProduct.comm Γ(X.left, U) _ _ z))) := by
  let := pulledModule p P h
  intro z
  let e := twistSection (P := P) Φ hΦ M h
  refine Eq.trans ?_ (map_affinePair p P h ((induceActionAdjunction X).unit.app M)
    (TensorProduct.comm Γ(X.left, U) _ _ z)).symm
  let G : Γ(M, U) ⊗[Γ(X.left, U)] Γ(P, W) →+ Γ(tensorSheaf p P ((induceAction X).obj M), W) :=
    ((Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj
        ((forgetAction X).obj ((induceAction X).obj M)).val) W).comp
      (presheafPairing p ((forgetAction X).obj ((induceAction X).obj M)) P h)).comp
      ((LinearMap.lTensor Γ(P, W)
        ({ toFun := ((induceActionAdjunction X).unit.app M).app U
           map_add' := map_add _
           map_smul' := ((induceActionAdjunction X).unit.app M).app_smul } :
          Γ(M, U) →ₗ[Γ(X.left, U)] _)).toAddMonoidHom.comp
        (TensorProduct.comm Γ(X.left, U) Γ(M, U) Γ(P, W)).toLinearMap.toAddMonoidHom)
  change e (Φ.twistBase Γ(M, U) z) = G z
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg e (map_zero (Φ.twistBase _))).trans (map_zero e)).trans (map_zero G).symm
  | add a b ha hb =>
    exact ((congrArg e (map_add (Φ.twistBase _) a b)).trans (map_add e _ _)).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add G a b).symm)
  | tmul q t =>
    refine (twistSection_tmul Φ hΦ M h (Φ.inducedGen q) t).trans ?_
    exact congrArg (tensorSection h t) ((inducedLeftSection_gen Φ hΦ M q).trans
      (induceActionAdjunction_unit_app M U q).symm)

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
