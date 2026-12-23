import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# The charts of equivalent quotient stacks

An equivalence of quotient stacks is a local equivalence. So it is fully faithful on the charts, and
the inverse image is an equivalence of the categories of sheaves on the charts.
-/

open CategoryTheory

namespace WebsterWilliamson.QuotientStack

/-- An equivalence of quotient stacks is a local equivalence. -/
theorem Map.IsEquivalence.isLocalEquivalence {k : Type} [CommRing k] {S T : QuotientStack k}
    {φ : Map S T} (hφ : φ.IsEquivalence) : φ.IsLocalEquivalence where
  existsUnique x y h := (hφ _).1 x y h
  exists_lift _ y _ _ _ := (hφ _).2 y
  exists_etale {A} _ _ y P := by
    obtain ⟨x, h, hx⟩ := (hφ A).2 y
    exact ⟨A, _, _, _, inferInstance, x, h, inferInstance, ⟨P, rfl⟩, hx.trans (mapPoint_id y).symm⟩

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} [hφ' : Fact φ.IsEquivalence] (hφ : φ.IsSmooth)

instance : (chartMap (F := F) hφ).Full := hφ'.out.isLocalEquivalence.full_chartMap F

instance : (chartMap (F := F) hφ).Faithful := hφ'.out.isLocalEquivalence.faithful_chartMap F

instance (R : Type) [CommRing R] : (inverseImage (F := F) hφ R).IsEquivalence :=
  hφ'.out.isLocalEquivalence.isEquivalence_inverseImage F R

end WebsterWilliamson.QuotientStack
