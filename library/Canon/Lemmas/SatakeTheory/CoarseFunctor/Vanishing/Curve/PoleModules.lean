import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedModule

/-!
# D-modules induced from functions with poles

Let two affine opens `W₀`, `W₁` of a scheme meet in the locus where a function `s` on `W₁` is
invertible. If they cover the scheme, the functions on `W₀` with poles of order at most `n` along
the zeros of `s` form a line bundle for every integer `n`. The D-modules induced from these line
bundles are the pairs of an operator `P` on `W₀` and one on `W₁`, the second being `P * s ^ n` on
the overlap. They grow with `n` and map to the operators on `W₀`.

* `SatakeTheory.CoarseFunctor.poleModules`: the D-modules, as a functor on the integers.
* `SatakeTheory.CoarseFunctor.poleCocone`: their maps to the operators on `W₀`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W₀ W₁ : X.left.Opens}

/-- Multiplication by functions on an open, as differential operators. -/
def functionOperator (W : X.left.Opens) : Γ(X.left, W) →+* OperatorsOn W :=
  mulOn X W

theorem resOperators_functionOperator {V W : X.left.Opens} (h : V ≤ W) (r : Γ(X.left, W)) :
    resOperators h (functionOperator W r) = functionOperator V (restrictSections X h r) :=
  restrictOperators_mulOn h r

variable {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)

include hs in
theorem isUnit_resOperators :
    IsUnit (resOperators (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (functionOperator W₁ s)) := by
  have h : restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) s =
      restrictSections X hs (restrictSections X (X.left.basicOpen_le s) s) :=
    (restrictSections_restrictSections X _ _ s).symm
  rw [resOperators_functionOperator, h]
  exact ((RingedSpace.isUnit_res_basicOpen _ s).map (restrictSections X hs)).map _

/-- The powers of the function `s` on the overlap, as operators. -/
def polePower (n : ℤ) : OperatorsOn (W₀ ⊓ W₁) :=
  ((isUnit_resOperators hs).unit ^ n : (OperatorsOn (W₀ ⊓ W₁))ˣ)

theorem polePower_mul {a b : ℤ} (h : a ≤ b) :
    resOperators inf_le_left (1 : OperatorsOn W₀) * polePower hs b =
      polePower hs a * resOperators inf_le_right (functionOperator W₁ (s ^ (b - a).toNat)) := by
  rw [map_one, one_mul, map_pow, map_pow]
  have e : b = a + (b - a).toNat := by lia
  conv_lhs => rw [e, polePower, zpow_add, zpow_natCast]
  rfl

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated] (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁)

/-- The D-modules of operators on `W₀` with poles of order at most `n` along the zeros of `s`. -/
def poleModules : ℤ ⥤ DModule X where
  obj n := glued h₀ h₁ (polePower hs n)
  map f := gluedMap h₀ h₁ (polePower_mul hs (leOfHom f))
  map_id a := glued_hom_ext h₀ h₁
    (by rw [gluedMap_fst, timesOperator_one, Category.comp_id, Category.id_comp])
    (by rw [gluedMap_snd, sub_self, Int.toNat_zero, pow_zero, map_one, timesOperator_one,
      Category.comp_id, Category.id_comp])
  map_comp {a b c} f g := glued_hom_ext h₀ h₁ (by simp [timesOperator_one]) (by
    have e : (c - a).toNat = (b - a).toNat + (c - b).toNat := by
      have := leOfHom f; have := leOfHom g; lia
    rw [Category.assoc, gluedMap_snd, gluedMap_snd, gluedMap_snd_assoc, timesOperator_comp,
      ringRes_self, e, pow_add, map_mul])

/-- The D-modules of operators with poles map to the operators on `W₀`. -/
def poleCocone : Cocone (poleModules hs h₀ h₁) where
  pt := extendOperators h₀
  ι := { app n := gluedFst h₀ h₁ _
         naturality a b f := (gluedMap_fst h₀ h₁ (polePower_mul hs (leOfHom f))).trans
          (by rw [timesOperator_one]; rfl) }

end SatakeTheory.CoarseFunctor
