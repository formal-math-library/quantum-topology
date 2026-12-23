import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorExtension
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# D-modules that are free on the members of a cover by two affine opens

On a scheme with affine opens `W₀`, `W₁` an operator `σ` on the overlap gives a D-module: the pairs
of an operator on `W₀` and one on `W₁`, the first times `σ` being the second on the overlap. For a
cover and an invertible function `σ` it is the D-module induced from the line bundle with the
transition function `σ`. Operators on both opens that respect `σ` and `σ'` give a map.

* `SatakeTheory.CoarseFunctor.glued`, `SatakeTheory.CoarseFunctor.gluedMap`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)

/-- The pairs of operators on two affine opens, the first one times `σ` being the second one on the
overlap. -/
def glued (σ : OperatorsOn (W₀ ⊓ W₁)) : DModule X :=
  pullback (timesOperator h₀ (h₀.inf h₁) inf_le_left σ)
    (timesOperator h₁ (h₀.inf h₁) inf_le_right 1)

/-- The first component. -/
def gluedFst (σ : OperatorsOn (W₀ ⊓ W₁)) : glued h₀ h₁ σ ⟶ extendOperators h₀ :=
  pullback.fst _ _

/-- The second component. -/
def gluedSnd (σ : OperatorsOn (W₀ ⊓ W₁)) : glued h₀ h₁ σ ⟶ extendOperators h₁ :=
  pullback.snd _ _

theorem isPullback_glued (σ : OperatorsOn (W₀ ⊓ W₁)) :
    IsPullback (gluedFst h₀ h₁ σ) (gluedSnd h₀ h₁ σ)
      (timesOperator h₀ (h₀.inf h₁) inf_le_left σ)
      (timesOperator h₁ (h₀.inf h₁) inf_le_right 1) :=
  IsPullback.of_hasPullback _ _

variable {σ σ' σ'' : OperatorsOn (W₀ ⊓ W₁)} {P₀ Q₀ : OperatorsOn W₀} {P₁ Q₁ : OperatorsOn W₁}
  (e : resOperators inf_le_left P₀ * σ' = σ * resOperators inf_le_right P₁)
  (e' : resOperators inf_le_left Q₀ * σ'' = σ' * resOperators inf_le_right Q₁)

/-- The map given by compatible operators on the two opens. -/
def gluedMap : glued h₀ h₁ σ ⟶ glued h₀ h₁ σ' :=
  pullback.map _ _ _ _ (timesOperator h₀ h₀ le_rfl P₀) (timesOperator h₁ h₁ le_rfl P₁)
    (timesOperator (h₀.inf h₁) (h₀.inf h₁) le_rfl (resOperators inf_le_right P₁))
    (by rw [timesOperator_comp, timesOperator_comp, ringRes_self, e])
    (by rw [timesOperator_comp, timesOperator_comp, map_one, one_mul, mul_one])

@[reassoc (attr := simp)]
theorem gluedMap_fst : gluedMap h₀ h₁ e ≫ gluedFst h₀ h₁ σ' =
    gluedFst h₀ h₁ σ ≫ timesOperator h₀ h₀ le_rfl P₀ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem gluedMap_snd : gluedMap h₀ h₁ e ≫ gluedSnd h₀ h₁ σ' =
    gluedSnd h₀ h₁ σ ≫ timesOperator h₁ h₁ le_rfl P₁ :=
  pullback.lift_snd _ _ _

/-- Maps to a glued module agree if their components do. -/
theorem glued_hom_ext {M : DModule X} {f g : M ⟶ glued h₀ h₁ σ}
    (h : f ≫ gluedFst h₀ h₁ σ = g ≫ gluedFst h₀ h₁ σ)
    (h' : f ≫ gluedSnd h₀ h₁ σ = g ≫ gluedSnd h₀ h₁ σ) : f = g :=
  (isPullback_glued h₀ h₁ σ).hom_ext h h'

end SatakeTheory.CoarseFunctor
