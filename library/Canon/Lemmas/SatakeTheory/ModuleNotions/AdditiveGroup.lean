import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.TrivialTorsors
import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Characters
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The affine line as additive group

Maps from a scheme over `k` to the affine line are the functions on the scheme, so the addition of
functions makes the line a group scheme.

## Main definitions

* `SatakeTheory.additiveGroup`: the affine line as a group scheme.

## Main results

* `SatakeTheory.bijective_lineFunction`
* `SatakeTheory.lineFunction_mul`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands MonObj Opposite

namespace SatakeTheory

attribute [local instance] SplitTorus.globalAlgebra

variable {k : Type u} [Field k] {T T' : Over (Spec (CommRingCat.of k))}

/-- The function of a map to the affine line: the inverse image of the coordinate. -/
def lineFunction (f : T ⟶ affineLineOver k) : Γ(T.left, ⊤) :=
  f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv
    (MvPolynomial.X 0))

theorem lineFunction_comp (q : T' ⟶ T) (f : T ⟶ affineLineOver k) :
    lineFunction (q ≫ f) = q.left.appTop (lineFunction f) :=
  rfl

/-- A map to the affine line is a function. -/
theorem bijective_lineFunction : Function.Bijective (lineFunction (k := k) (T := T)) := by
  refine ⟨fun f g h => Over.OverMorphism.ext ?_, fun a => ?_⟩
  · have hC : ∀ f : T ⟶ affineLineOver k,
        CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv ≫ f.left.appTop =
            (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop := fun f => by
      rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Over.w f]
      rfl
    rw [← SplitTorus.toSpecΓ_SpecMap_ΓSpecIso_inv_appTop f.left,
      ← SplitTorus.toSpecΓ_SpecMap_ΓSpecIso_inv_appTop g.left]
    refine congrArg (fun φ => T.left.toSpecΓ ≫ Spec.map φ)
      (CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_))
    · exact ConcreteCategory.congr_hom ((hC f).trans (hC g).symm) c
    · obtain rfl := Subsingleton.elim i 0
      exact h
  · refine ⟨SplitTorus.toSpecGlobal T ≫ SplitTorus.specMap k (MvPolynomial.aeval fun _ => a), ?_⟩
    refine (ConcreteCategory.congr_hom (SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap (X := T.left)
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : Fin 1 => a).toRingHom))
        (MvPolynomial.X 0)).trans ?_
    exact MvPolynomial.aeval_X _ _

/-- The affine line represents the additive group of functions. -/
def lineRepresentableBy (k : Type u) [Field k] :
    ((Scheme.additiveGroup (Spec (CommRingCat.of k)) ⋙ AddCommGrpCat.toCommGrp ⋙
      forget₂ CommGrpCat GrpCat) ⋙ forget GrpCat).RepresentableBy (affineLineOver k) where
  homEquiv := (Equiv.ofBijective _ bijective_lineFunction).trans Multiplicative.ofAdd
  homEquiv_comp q f := congrArg Multiplicative.ofAdd (lineFunction_comp q f)

/-- **The additive group**: the affine line with the addition of functions. -/
@[reducible]
def additiveGroup (k : Type u) [Field k] : GrpObj (affineLineOver k) :=
  GrpObj.ofRepresentableBy _ _ (lineRepresentableBy k)

attribute [local instance] additiveGroup

/-- The function of a product of points of the additive group is the sum of the functions. -/
theorem lineFunction_mul (f g : T ⟶ affineLineOver k) :
    lineFunction (f * g) = lineFunction f + lineFunction g :=
  congrArg Multiplicative.toAdd (map_mul ((yonedaGrpObjIsoOfRepresentableBy _ _
    (lineRepresentableBy k)).app (op T)).groupIsoToMulEquiv f g)

end SatakeTheory

end
