/-
Commutative monoids as algebras in sets.
-/
import Canon.InfinityCat.OperadAlgebra
import Canon.Models.FurtherNotions.SetEndomorphisms.Sums

/-!
# Commutative monoids as algebras in sets

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.monoidAlgebra M`: a commutative monoid as an algebra over the
  commutative operad in the families of types with the cartesian product.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable (M : Type) [AddCommMonoid M] {K : Type 1} [Category.{0} K]

/-- The families with a copy of `M` for each index, and the sums over the fibres. -/
def copies (σ : K ⥤ FinPtd.{1}) : K ⥤ TypeProd :=
  sums (M := M) σ (fun _ _ => ⊤) fun _ _ _ _ => le_rfl

/-- A commutative monoid as an algebra in sets over the commutative operad. -/
def monoidAlgebra : NFin.{1} ⟶ nerve TypeProd :=
  nerveMap (copies M (𝟭 FinPtd.{1}))

/-- A commutative monoid is an algebra: it keeps inert edges. -/
theorem isOperadMap_monoidAlgebra : IsOperadMap (𝟙 NFin.{1}) TypeProd.proj (monoidAlgebra M) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨k, l, f, rfl⟩ := ComposableArrows.mk₁_surjective (C := FinPtd.{1}) e
  refine (congrArg (IsCoCartesianEdge TypeProd.proj)
    (nerveMap_app_mk₁ (F := copies M (𝟭 FinPtd.{1})) f)).mpr ?_
  refine isCoCartesianEdge_sumMap _ fun b => Or.inr ?_
  obtain ⟨a, ha, hu⟩ := he.1 b
  exact ⟨a, ha, rfl, fun a' ha' hne => absurd (hu a' ha') hne⟩

end FurtherNotions.SetEndomorphisms

end
